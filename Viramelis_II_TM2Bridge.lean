module
public import Viramelis_II_LocalTable
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Tactic.DeriveFintype
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace ViramelisII.TM2Bridge
open Controller
open FieldMachine (Sym Dir Tape)
open LocalTable (Act Acts Heads)
open Turing.TM2.Stmt

-- All constituent types are nonrecursive and have finitely many constructors
-- over already finite fields. These instances are only used to certify finiteness.
noncomputable instance : Fintype Slot := derive_fintype% Slot
noncomputable instance : Fintype FieldMachine.Sym := derive_fintype% FieldMachine.Sym
noncomputable instance : Fintype Dir := derive_fintype% Dir
noncomputable instance : Fintype FieldMachine.State := derive_fintype% FieldMachine.State
noncomputable instance : Fintype QueryMachine.Mode := derive_fintype% QueryMachine.Mode
noncomputable instance : Fintype QueryMachine.State := derive_fintype% QueryMachine.State
noncomputable instance : Fintype ClearMachine.State := derive_fintype% ClearMachine.State
noncomputable instance : Fintype Op := derive_fintype% Op
noncomputable instance : Fintype Local := derive_fintype% Local
noncomputable instance {PC : Type} [Fintype PC] : Fintype (Controller.Ctrl PC) := derive_fintype% (Controller.Ctrl PC)
noncomputable instance : Fintype FlagPC := derive_fintype% FlagPC
noncomputable instance : Fintype Header.PC := derive_fintype% Header.PC
noncomputable instance : Fintype RowRead.PC := derive_fintype% RowRead.PC
noncomputable instance : Fintype RowCore.PC := derive_fintype% RowCore.PC
noncomputable instance : Fintype WitnessFinal.PC := derive_fintype% WitnessFinal.PC
noncomputable instance : Fintype FlagLoop.Phase := derive_fintype% FlagLoop.Phase
noncomputable instance : Fintype Header.Phase := derive_fintype% Header.Phase
noncomputable instance : Fintype RowSingle.Phase := derive_fintype% RowSingle.Phase
noncomputable instance : Fintype RowLoop.Phase := derive_fintype% RowLoop.Phase
noncomputable instance : Fintype WitnessFinal.Phase := derive_fintype% WitnessFinal.Phase
noncomputable instance : Fintype CheckMachine.Phase := derive_fintype% CheckMachine.Phase
noncomputable instance : Fintype Act := derive_fintype% Act

inductive Idx where
  | tape (i : Slot) (right : Bool)
  | io
  deriving DecidableEq

noncomputable instance : Fintype Idx := derive_fintype% Idx

inductive LoadSlot where
  | source | first | second
  deriving DecidableEq

noncomputable instance : Fintype LoadSlot := derive_fintype% LoadSlot

inductive Label where
  | boot
  | filling (phase : LoadSlot)
  | read (q : CheckMachine.Phase)
  | perform (q : CheckMachine.Phase) (a : Acts)
  | finish (value : Bool)
  | clean (index : Fin 23) (value : Bool)

noncomputable instance : Fintype Label := derive_fintype% Label

structure Vars where
  read : Heads
  temp : Sym

noncomputable instance : Fintype Vars := derive_fintype% Vars

def blankVars : Vars := ⟨fun _ => .blank,.blank⟩
instance : Inhabited Vars := ⟨blankVars⟩

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def stackMem (g : Memory) (k : Idx) : List Sym :=
  match k with
  | .tape i false => (g i).left
  | .tape i true => (g i).right
  | .io => []

def allSlots : List Slot :=
  [.input,.vertices,.root,.count,.a,.b,.c,.d,.basis,.u,.h]

theorem allSlots_complete (i : Slot) : i ∈ allSlots := by cases i <;> decide
theorem allSlots_nodup : allSlots.Nodup := by decide

def setHead (v : Vars) (i : Slot) (s : Option Sym) : Vars :=
  {v with read := Function.update v.read i (s.getD .blank)}

def setTemp (v : Vars) (s : Option Sym) : Vars :=
  {v with temp := s.getD .blank}

def readAll : List Slot → Stmt → Stmt
  | [], s => s
  | i::is,s => peek (.tape i true) (fun v x => setHead v i x) (readAll is s)

def readVars (g : Memory) : List Slot → Vars → Vars
  | [],v => v
  | i::is,v => readVars g is (setHead v i (g i).right.head?)

theorem readAll_correct (g : Memory) (xs : List Slot) (v : Vars) (s : Stmt) :
    Turing.TM2.stepAux (readAll xs s) v (stackMem g) =
      Turing.TM2.stepAux s (readVars g xs v) (stackMem g) := by
  induction xs generalizing v with
  | nil => rfl
  | cons i xs ih => simp [readAll,readVars,stackMem,ih]

theorem readVars_point (g : Memory) (xs : List Slot) (v : Vars) (i : Slot) :
    (readVars g xs v).read i = if i ∈ xs then (g i).head else v.read i := by
  induction xs generalizing v with
  | nil => simp [readVars]
  | cons j xs ih =>
    simp only [readVars,ih,List.mem_cons,setHead]
    by_cases h : i ∈ xs
    · simp [h]
    · by_cases eq : i = j
      · subst i; simp [h,FieldMachine.Tape.head,List.headD_eq_head?_getD]
      · simp [h,eq]

theorem readVars_full (g : Memory) (v : Vars) :
    (readVars g allSlots v).read = LocalTable.heads g := by
  funext k
  simp [readVars_point,allSlots_complete,LocalTable.heads]

/-- Fixed syntax for writing a symbol under a selected tape head. -/
def writeStmt (i : Slot) (w : Option Sym) (s : Stmt) : Stmt :=
  match w with
  | none => s
  | some x => pop (.tape i true) (fun v _ => v) (push (.tape i true) (fun _ => x) s)

/-- Fixed syntax for a local head movement on a pair of finite stacks.
Empty stack pops return blank, exactly matching the logical tape model. -/
def moveStmt (i : Slot) (d : Dir) (s : Stmt) : Stmt :=
  match d with
  | .stay => s
  | .right => pop (.tape i true) setTemp (push (.tape i false) Vars.temp s)
  | .left => pop (.tape i false) setTemp (push (.tape i true) Vars.temp s)

def actStmt (i : Slot) (a : Act) (s : Stmt) : Stmt :=
  writeStmt i a.write (moveStmt i a.move s)

theorem stack_write (g : Memory) (i : Slot) (x : Sym) :
    Function.update (Function.update (stackMem g) (.tape i true) (g i).right.tail)
      (.tape i true) (x :: (g i).right.tail) =
      stackMem (put g i ((g i).write x)) := by
  funext k
  cases k with
  | io => simp [stackMem]
  | tape j side =>
    by_cases e : j = i
    · subst j; cases side <;> simp [stackMem,put,Tape.write]
    · cases side <;> simp [stackMem,put,e]

theorem stack_right (g : Memory) (i : Slot) :
    Function.update (Function.update (stackMem g) (.tape i true) (g i).right.tail)
      (.tape i false) ((g i).head :: (g i).left) =
      stackMem (put g i ((g i).move .right)) := by
  funext k
  cases k with
  | io => simp [stackMem]
  | tape j side =>
    by_cases e : j = i
    · subst j; cases side <;> simp [stackMem,put,Tape.move]
    · cases side <;> simp [stackMem,put,e]

theorem stack_left (g : Memory) (i : Slot) :
    Function.update (Function.update (stackMem g) (.tape i false) (g i).left.tail)
      (.tape i true) ((g i).left.headD .blank :: (g i).right) =
      stackMem (put g i ((g i).move .left)) := by
  funext k
  cases k with
  | io => simp [stackMem]
  | tape j side =>
    by_cases e : j = i
    · subst j; cases side <;> simp [stackMem,put,Tape.move]
    · cases side <;> simp [stackMem,put,e]

theorem write_correct (g : Memory) (i : Slot) (x : Sym) (v : Vars) (s : Stmt) :
    Turing.TM2.stepAux (writeStmt i (some x) s) v (stackMem g) =
      Turing.TM2.stepAux s v (stackMem (put g i ((g i).write x))) := by
  simp only [writeStmt,Turing.TM2.stepAux,Function.update_self]
  change Turing.TM2.stepAux s v (Function.update (Function.update (stackMem g)
    (.tape i true) (g i).right.tail) (.tape i true) (x::(g i).right.tail)) = _
  rw [stack_write]

theorem move_correct (g : Memory) (i : Slot) (d : Dir) (v : Vars) (s : Stmt) :
    ∃ V, Turing.TM2.stepAux (moveStmt i d s) v (stackMem g) =
      Turing.TM2.stepAux s V (stackMem (put g i ((g i).move d))) := by
  cases d with
  | stay =>
    have e : put g i (g i) = g := by
      funext k; by_cases eq : k = i <;> simp [put,eq]
    exact ⟨v,by simp [moveStmt,Tape.move,e]⟩
  | right =>
    let V := setTemp v (g i).right.head?
    refine ⟨V,?_⟩
    have e : V.temp = (g i).head := by simp [V,setTemp,Tape.head,List.headD_eq_head?_getD]
    simp only [moveStmt,Turing.TM2.stepAux]
    rw [Function.update_of_ne (by simp : Idx.tape i false ≠ Idx.tape i true)]
    change Turing.TM2.stepAux s V (Function.update (Function.update (stackMem g)
      (.tape i true) (g i).right.tail) (.tape i false) (V.temp :: (g i).left)) = _
    rw [e,stack_right]
  | left =>
    let V := setTemp v (g i).left.head?
    refine ⟨V,?_⟩
    have e : V.temp = (g i).left.headD .blank := by simp [V,setTemp,List.headD_eq_head?_getD]
    simp only [moveStmt,Turing.TM2.stepAux]
    rw [Function.update_of_ne (by simp : Idx.tape i true ≠ Idx.tape i false)]
    change Turing.TM2.stepAux s V (Function.update (Function.update (stackMem g)
      (.tape i false) (g i).left.tail) (.tape i true) (V.temp :: (g i).right)) = _
    rw [e,stack_left]

theorem act_correct (g : Memory) (i : Slot) (a : Act) (v : Vars) (s : Stmt) :
    ∃ V, Turing.TM2.stepAux (actStmt i a s) v (stackMem g) =
      Turing.TM2.stepAux s V (stackMem (put g i (LocalTable.applyAct a (g i)))) := by
  rcases a with ⟨w,d⟩
  cases w with
  | none => exact move_correct g i d v s
  | some x =>
    unfold actStmt
    rw [write_correct]
    obtain ⟨V,eq⟩ := move_correct (put g i ((g i).write x)) i d v s
    have e : put (put g i ((g i).write x)) i (((put g i ((g i).write x)) i).move d) =
        put g i (LocalTable.applyAct ⟨some x,d⟩ (g i)) := by
      funext k
      by_cases h : k = i <;> simp [put,LocalTable.applyAct,h]
    rw [e] at eq
    exact ⟨V,eq⟩

def batch (a : Acts) : List Slot → Stmt → Stmt
  | [],s => s
  | i::is,s => actStmt i (a i) (batch a is s)

def applyList (a : Acts) : List Slot → Memory → Memory
  | [],g => g
  | i::is,g => applyList a is (put g i (LocalTable.applyAct (a i) (g i)))

theorem batch_correct (a : Acts) (xs : List Slot) (g : Memory) (v : Vars) (s : Stmt) :
    ∃ V, Turing.TM2.stepAux (batch a xs s) v (stackMem g) =
      Turing.TM2.stepAux s V (stackMem (applyList a xs g)) := by
  induction xs generalizing g v with
  | nil => exact ⟨v,rfl⟩
  | cons i xs ih =>
    obtain ⟨V,e⟩ := act_correct g i (a i) v (batch a xs s)
    obtain ⟨W,f⟩ := ih (put g i (LocalTable.applyAct (a i) (g i))) V
    exact ⟨W,e.trans f⟩

theorem applyList_point (a : Acts) (xs : List Slot) (g : Memory) (nodup : xs.Nodup) (i : Slot) :
    applyList a xs g i = if i ∈ xs then LocalTable.applyAct (a i) (g i) else g i := by
  induction xs generalizing g with
  | nil => simp [applyList]
  | cons j xs ih =>
    have h := List.nodup_cons.mp nodup
    simp only [applyList,ih _ h.2,List.mem_cons]
    by_cases e : i = j
    · subst i; simp [h.1,put]
    · simp [put,e]

theorem applyList_full (a : Acts) (g : Memory) :
    applyList a allSlots g = LocalTable.applyActs a g := by
  funext i
  simp [applyList_point a allSlots g allSlots_nodup,allSlots_complete,LocalTable.applyActs]

def nextLabel (q : CheckMachine.Phase) (v : Vars) : Label :=
  match LocalTable.table q v.read with
  | some (r,a) => .perform r a
  | none =>
    match q with
    | .done b => .finish b
    | _ => .finish false

def destination : LoadSlot → Idx
  | .source => .tape .input true
  | .first => .tape .u true
  | .second => .tape .h true

def loadNext : LoadSlot → Label
  | .source => .filling .first
  | .first => .filling .second
  | .second => .read (CheckMachine.start [] [] []).phase

def layFences : List Slot → Stmt → Stmt
  | [], s => s
  | i::is, s => push (.tape i false) (fun _ => .fence) (layFences is s)

def loadInput (p : LoadSlot) : Stmt :=
  pop .io setTemp
    (branch (fun v => decide (v.temp = .fence))
      (.load (fun _ => blankVars) (.goto (fun _ => loadNext p)))
      (push (destination p) Vars.temp
        (.load (fun _ => blankVars) (.goto (fun _ => .filling p)))))

def tapeIndices : List Idx := allSlots.flatMap (fun i => [.tape i false,.tape i true])

theorem tapeIndices_length : tapeIndices.length = 22 := by decide
theorem tapeIndices_tape (i : Slot) (side : Bool) : Idx.tape i side ∈ tapeIndices := by
  cases i <;> cases side <;> decide
theorem tapeIndices_not_io : Idx.io ∉ tapeIndices := by decide

def idxNext (k : Fin 23) : Fin 23 := ⟨min (k.val+1) 22,by omega⟩

def markPresent (v : Vars) (x : Option Sym) : Vars :=
  {v with temp := if x.isSome then .one else .zero}

def cleanStmt (k : Fin 23) (b : Bool) : Stmt :=
  match tapeIndices[k.val]? with
  | none => push .io (fun _ => if b then .one else .zero) (.load (fun _ => blankVars) .halt)
  | some i =>
    peek i markPresent (branch (fun v => decide (v.temp = .one))
      (pop i (fun v _ => v) (.load (fun _ => blankVars) (.goto (fun _ => .clean k b))))
      (.load (fun _ => blankVars) (.goto (fun _ => .clean (idxNext k) b))))

/-- Two finite TM2 statements simulate one original local controller step.
No abstract operation on unbounded lists occurs in either statement. -/
def program : Label → Stmt
  | .boot => layFences allSlots (.goto (fun _ => .filling .source))
  | .filling p => loadInput p
  | .read q => readAll allSlots (.goto (nextLabel q))
  | .perform q a => batch a allSlots (.load (fun _ => blankVars) (.goto (fun _ => .read q)))
  | .finish b => .load (fun _ => blankVars) (.goto (fun _ => .clean 0 b))
  | .clean k b => cleanStmt k b

def encodeCfg (q : CheckMachine.Phase) (g : Memory) : Cfg :=
  ⟨some (.read q),blankVars,stackMem g⟩

theorem one_local (q r : CheckMachine.Phase) (g G : Memory)
    (e : CheckMachine.transition ⟨q,g⟩ = some ⟨r,G⟩) :
    Steps (Turing.TM2.step program) 2 (encodeCfg q g) (encodeCfg r G) := by
  rw [← LocalTable.table_agrees] at e
  cases t : LocalTable.table q (LocalTable.heads g) with
  | none => simp [LocalTable.realize,t] at e
  | some z =>
    rcases z with ⟨p,a⟩
    have eq : p = r ∧ LocalTable.applyActs a g = G := by simpa [LocalTable.realize,t] using e
    obtain ⟨rfl,rfl⟩ := eq
    let V := readVars g allSlots blankVars
    let C : Cfg := ⟨some (.perform p a),V,stackMem g⟩
    have h1 : Turing.TM2.step program (encodeCfg q g) = some C := by
      change some (Turing.TM2.stepAux (readAll allSlots (.goto (nextLabel q))) blankVars (stackMem g)) = _
      rw [readAll_correct]
      have h := readVars_full g blankVars
      simp [Turing.TM2.stepAux,nextLabel,h,t,V,C]
    have h2 : Turing.TM2.step program C = some (encodeCfg p (LocalTable.applyActs a g)) := by
      change some (Turing.TM2.stepAux (batch a allSlots _) V (stackMem g)) = _
      obtain ⟨W,f⟩ := batch_correct a allSlots g V (.load (fun _ => blankVars) (.goto (fun _ => .read p)))
      rw [f,applyList_full]
      rfl
    exact .cons h1 (.cons h2 (.nil _))

theorem simulate {x y : CheckMachine.Cfg} {t : Nat} (tr : Steps CheckMachine.transition t x y) :
    Steps (Turing.TM2.step program) (2*t) (encodeCfg x.phase x.mem) (encodeCfg y.phase y.mem) := by
  induction tr with
  | nil => exact .nil _
  | @cons k a b c e tail ih =>
    rcases a with ⟨q,g⟩
    rcases b with ⟨r,G⟩
    have z := (one_local q r g G e).thenDo ih
    simpa [Nat.mul_add,Nat.add_comm] using z

/-- Exact ordinary stack-machine simulation for arbitrary graph and witness
strings on preloaded stacks. Single-stack input initialization and final
output cleanup are still separate obligations. -/
theorem preloaded_check (s u h : List Bool) :
    ∃ t G, Steps (Turing.TM2.step program) t
      (encodeCfg (CheckMachine.start s u h).phase (CheckMachine.start s u h).mem)
      (encodeCfg (.done (Certificates.checkReject s u h)) G) ∧
      t ≤ 2*(180*s.length+h.length+60) := by
  obtain ⟨t,G,tr,_,cost⟩ := CheckMachine.check_correct_time s u h
  exact ⟨2*t,G,simulate tr,by omega⟩

/-- The state and alphabets are genuinely finite, so this is a bundled
Mathlib machine with a loader at its main label. -/
 noncomputable abbrev coreMachine : Turing.FinTM2 where
  K := Idx
  k₀ := .io
  k₁ := .io
  Γ := fun _ => Sym
  Λ := Label
  main := .boot
  σ := Vars
  initialState := blankVars
  m := program

def tapeSize (t : Tape) : Nat := t.left.length + t.right.length

theorem write_size (t : Tape) (x : Sym) : tapeSize (t.write x) ≤ tapeSize t + 1 := by
  rcases t with ⟨l,r⟩
  cases r <;> simp [tapeSize,Tape.write]

theorem move_size (t : Tape) (d : Dir) : tapeSize (t.move d) ≤ tapeSize t + 1 := by
  rcases t with ⟨l,r⟩
  cases d <;> cases l <;> cases r <;> simp [tapeSize,Tape.move] <;> omega

theorem act_size (a : Act) (t : Tape) : tapeSize (LocalTable.applyAct a t) ≤ tapeSize t + 2 := by
  rcases a with ⟨w,d⟩
  cases w with
  | none => have z := move_size t d; simp [LocalTable.applyAct] at *; omega
  | some x =>
    have w := write_size t x
    have z := move_size (t.write x) d
    simp [LocalTable.applyAct]
    omega

theorem local_size {x y : CheckMachine.Cfg}
    (e : CheckMachine.transition x = some y) (i : Slot) :
    tapeSize (y.mem i) ≤ tapeSize (x.mem i) + 2 := by
  rcases x with ⟨q,g⟩
  rcases y with ⟨r,G⟩
  rw [← LocalTable.table_agrees] at e
  cases t : LocalTable.table q (LocalTable.heads g) with
  | none => simp [LocalTable.realize,t] at e
  | some z =>
    rcases z with ⟨p,a⟩
    have eq : p = r ∧ LocalTable.applyActs a g = G := by simpa [LocalTable.realize,t] using e
    obtain ⟨rfl,rfl⟩ := eq
    exact act_size (a i) (g i)

theorem run_size {x y : CheckMachine.Cfg} {k : Nat}
    (e : Steps CheckMachine.transition k x y) (i : Slot) :
    tapeSize (y.mem i) ≤ tapeSize (x.mem i) + 2*k := by
  induction e with
  | nil => simp
  | @cons n a b c e tail ih =>
    have z := local_size e i
    omega

theorem initial_size (s u h : List Bool) (i : Slot) :
    tapeSize ((CheckMachine.start s u h).mem i) ≤ s.length + u.length + h.length + 1 := by
  cases i <;> simp [CheckMachine.start,CheckMachine.headCfg,Header.headCfg,Header.state,
    CheckMachine.initialMem,tapeSize,FieldMachine.front,FieldMachine.syms] <;> omega

/-- Each of the 22 preloaded stacks can be cleared in a number of pops
bounded linearly in the input length and the simulated transition count. -/
theorem preloaded_check_bounded (s u h : List Bool) :
    ∃ t G, Steps (Turing.TM2.step program) t
      (encodeCfg (CheckMachine.start s u h).phase (CheckMachine.start s u h).mem)
      (encodeCfg (.done (Certificates.checkReject s u h)) G) ∧
      t ≤ 2*(180*s.length+h.length+60) ∧
      (∀ i, tapeSize (G i) ≤ s.length+u.length+h.length+1+t) := by
  obtain ⟨t,G,tr,_,cost⟩ := CheckMachine.check_correct_time s u h
  refine ⟨2*t,G,simulate tr,by omega,?_⟩
  intro i
  have a := run_size tr i
  change tapeSize (G i) ≤ tapeSize ((CheckMachine.start s u h).mem i) + 2*t at a
  have b := initial_size s u h i
  omega

def bitSym (b : Bool) : Sym := if b then .one else .zero

abbrev Stacks := Idx → List Sym

def loading (l : Label) (S : Stacks) : Cfg := ⟨some l,blankVars,S⟩

theorem destination_ne (p : LoadSlot) : destination p ≠ Idx.io := by cases p <;> decide

theorem load_bit (p : LoadSlot) (S : Stacks) (b : Bool) (tail : List Sym)
    (e : S .io = bitSym b :: tail) :
    Turing.TM2.step program (loading (.filling p) S) =
      some (loading (.filling p) (Function.update (Function.update S .io tail)
        (destination p) (bitSym b :: S (destination p)))) := by
  cases b <;> simp [program,loading,loadInput,Turing.TM2.stepAux,e,setTemp,bitSym,
    Function.update_of_ne (destination_ne p)]

theorem load_fence (p : LoadSlot) (S : Stacks) (tail : List Sym)
    (e : S .io = .fence :: tail) :
    Turing.TM2.step program (loading (.filling p) S) =
      some (loading (loadNext p) (Function.update S .io tail)) := by
  simp [program,loading,loadInput,Turing.TM2.stepAux,e,setTemp]

def updateLoad (p : LoadSlot) (S : Stacks) (tail accum : List Sym) : Stacks :=
  Function.update (Function.update S .io tail) (destination p) accum

theorem updateLoad_io (p : LoadSlot) (S : Stacks) (tail accum : List Sym) :
    updateLoad p S tail accum .io = tail := by
  simp [updateLoad,Function.update_of_ne (Ne.symm (destination_ne p))]

theorem updateLoad_dst (p : LoadSlot) (S : Stacks) (tail accum : List Sym) :
    updateLoad p S tail accum (destination p) = accum := by simp [updateLoad]

theorem updateLoad_update (p : LoadSlot) (S : Stacks)
    (tail accum tail' accum' : List Sym) :
    updateLoad p (updateLoad p S tail accum) tail' accum' =
      updateLoad p S tail' accum' := by
  funext k
  by_cases a : k = destination p
  · subst k; simp [updateLoad]
  · by_cases b : k = Idx.io
    · subst k; simp [updateLoad,a]
    · simp [updateLoad,a,b]

theorem updateLoad_fence (p : LoadSlot) (S : Stacks) (tail accum rest : List Sym) :
    Function.update (updateLoad p S tail accum) .io rest = updateLoad p S rest accum := by
  funext k
  by_cases a : k = destination p
  · subst k; simp [updateLoad,destination_ne]
  · by_cases b : k = Idx.io
    · subst k; simp [updateLoad,a]
    · simp [updateLoad,a,b]

/-- A reversed bit stream is loaded with one step per input symbol and
one step for the delimiter. No operation on an unbounded word is used. -/
theorem fill (p : LoadSlot) (S : Stacks) (xs : List Bool) (tail accum : List Sym) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (loading (.filling p) (updateLoad p S (xs.map bitSym ++ .fence::tail) accum))
      (loading (loadNext p) (updateLoad p S tail ((xs.map bitSym).reverse ++ accum))) := by
  induction xs generalizing accum with
  | nil =>
    have e := load_fence p (updateLoad p S (.fence::tail) accum) tail (updateLoad_io ..)
    rw [updateLoad_fence] at e
    simpa using Steps.cons e (.nil _)
  | cons b xs ih =>
    let T := updateLoad p S ((b::xs).map bitSym ++ .fence::tail) accum
    have e := load_bit p T b (xs.map bitSym ++ .fence::tail) (by simp [T,updateLoad_io])
    rw [show T (destination p) = accum by simp [T,updateLoad_dst]] at e
    change Turing.TM2.step program (loading (.filling p) T) =
      some (loading (.filling p) (updateLoad p T (xs.map bitSym ++ .fence::tail) (bitSym b::accum))) at e
    rw [updateLoad_update] at e
    exact (by simpa [List.reverse_cons,List.append_assoc,T] using Steps.cons e (ih (bitSym b::accum)))

def layMem : List Slot → Stacks → Stacks
  | [], S => S
  | i::is, S => layMem is (Function.update S (.tape i false) (.fence :: S (.tape i false)))

theorem layFences_correct (xs : List Slot) (S : Stacks) (v : Vars) (s : Stmt) :
    Turing.TM2.stepAux (layFences xs s) v S =
      Turing.TM2.stepAux s v (layMem xs S) := by
  induction xs generalizing S with
  | nil => rfl
  | cons i xs ih => simp [layFences,layMem,ih]

theorem layMem_right (xs : List Slot) (S : Stacks) (i : Slot) :
    layMem xs S (.tape i true) = S (.tape i true) := by
  induction xs generalizing S with
  | nil => rfl
  | cons j xs ih => simp [layMem,ih]

theorem layMem_io (xs : List Slot) (S : Stacks) :
    layMem xs S .io = S .io := by
  induction xs generalizing S with
  | nil => rfl
  | cons j xs ih => simp [layMem,ih]

theorem layMem_left (xs : List Slot) (S : Stacks) (i : Slot) (nd : xs.Nodup) :
    layMem xs S (.tape i false) =
      if i ∈ xs then .fence :: S (.tape i false) else S (.tape i false) := by
  induction xs generalizing S with
  | nil => simp [layMem]
  | cons j xs ih =>
    rw [List.nodup_cons] at nd
    rw [layMem,ih _ nd.2]
    by_cases e : i = j
    · subst j; simp [nd.1]
    · simp [e]

def emptyIO (s : List Sym) : Stacks
  | .io => s
  | _ => []

def fencedIO (s : List Sym) : Stacks
  | .io => s
  | .tape _ false => [.fence]
  | .tape _ true => []

theorem boot_correct (s : List Sym) :
    Turing.TM2.step program (loading .boot (emptyIO s)) =
      some (loading (.filling .source) (fencedIO s)) := by
  change some (Turing.TM2.stepAux (layFences allSlots (.goto (fun _ => .filling .source)))
    blankVars (emptyIO s)) = _
  rw [layFences_correct]
  have eq : layMem allSlots (emptyIO s) = fencedIO s := by
    funext k
    cases k with
    | io => simp [layMem_io,emptyIO,fencedIO]
    | tape i side =>
      cases side
      · simp [layMem_left _ _ _ allSlots_nodup,allSlots_complete,emptyIO,fencedIO]
      · simp [layMem_right,emptyIO,fencedIO]
  rw [eq]; rfl

def tripleEncoding (s u h : List Bool) : List Sym :=
  s.reverse.map bitSym ++ .fence :: (u.reverse.map bitSym ++ .fence :: (h.reverse.map bitSym ++ [.fence]))

theorem triple_length (s u h : List Bool) : (tripleEncoding s u h).length =
    s.length+u.length+h.length+3 := by simp [tripleEncoding]; omega

theorem bitSym_syms (s : List Bool) : s.map bitSym = FieldMachine.syms s := rfl

theorem updateLoad_empty (p : LoadSlot) (S : Stacks) (tail : List Sym)
    (e : S (destination p) = []) :
    updateLoad p S tail [] = Function.update S .io tail := by
  funext k
  by_cases a : k = destination p
  · subst k; simp [updateLoad,e,destination_ne]
  · simp [updateLoad,a]

/-- The canonical triple encoding initializes every stack of the CHECK
machine starting from Mathlib's single input stack. -/
theorem initializeStacks (s u h : List Bool) :
    Steps (Turing.TM2.step program) ((tripleEncoding s u h).length+1)
      (loading .boot (emptyIO (tripleEncoding s u h)))
      (encodeCfg (CheckMachine.start s u h).phase (CheckMachine.start s u h).mem) := by
  let a := s.reverse.map bitSym
  let b := u.reverse.map bitSym
  let c := h.reverse.map bitSym
  let S := fencedIO (tripleEncoding s u h)
  let A := updateLoad .source S (b ++ .fence::(c ++ [.fence])) (s.map bitSym)
  let B := updateLoad .first A (c ++ [.fence]) (u.map bitSym)
  let C := updateLoad .second B [] (h.map bitSym)
  have e0 := boot_correct (tripleEncoding s u h)
  have e1 := fill .source S s.reverse (b ++ .fence::(c ++ [.fence])) []
  have e2 := fill .first A u.reverse (c ++ [.fence]) []
  have e3 := fill .second B h.reverse [] []
  have x1 : updateLoad .source S (a ++ .fence::(b ++ .fence::(c ++ [.fence]))) [] = S := by
    funext k
    cases k with
    | io => rfl
    | tape i side => cases i <;> cases side <;> rfl
  have x2 : updateLoad .first A (b ++ .fence::(c ++ [.fence])) [] = A := by
    funext k
    cases k with
    | io => rfl
    | tape i side => cases i <;> cases side <;> rfl
  have x3 : updateLoad .second B (c ++ [.fence]) [] = B := by
    funext k
    cases k with
    | io => rfl
    | tape i side => cases i <;> cases side <;> rfl
  have p1 : Steps (Turing.TM2.step program) (s.length+1)
      (loading (.filling .source) S) (loading (.filling .first) A) := by
    rw [show s.reverse.map bitSym = a by rfl, x1] at e1
    simpa [A,a,loadNext,← List.map_reverse] using e1
  have p2 : Steps (Turing.TM2.step program) (u.length+1)
      (loading (.filling .first) A) (loading (.filling .second) B) := by
    rw [show u.reverse.map bitSym = b by rfl, x2] at e2
    simpa [B,b,loadNext,← List.map_reverse] using e2
  have p3 : Steps (Turing.TM2.step program) (h.length+1)
      (loading (.filling .second) B) (loading (.read (CheckMachine.start s u h).phase) C) := by
    rw [show h.reverse.map bitSym = c by rfl, x3] at e3
    simpa [C,c,loadNext,← List.map_reverse,CheckMachine.start, CheckMachine.headCfg,Header.headCfg,Header.state] using e3
  have x4 : C = stackMem (CheckMachine.start s u h).mem := by
    funext k
    cases k with
    | io => rfl
    | tape i side => cases i <;> cases side <;> rfl
  have path := Steps.cons e0 ((p1.thenDo p2).thenDo p3)
  rw [x4] at path
  rw [triple_length]
  simpa [encodeCfg,loading, Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using path

theorem clearStep_empty (k : Fin 23) (b : Bool) (i : Idx) (S : Stacks)
    (hi : tapeIndices[k.val]? = some i) (e : S i = []) :
    Turing.TM2.step program (loading (.clean k b) S) =
      some (loading (.clean (idxNext k) b) S) := by
  simp [program,cleanStmt,hi,loading,markPresent,e]

theorem clearStep_cons (k : Fin 23) (b : Bool) (i : Idx) (S : Stacks)
    (hi : tapeIndices[k.val]? = some i) (x : Sym) (xs : List Sym)
    (e : S i = x::xs) :
    Turing.TM2.step program (loading (.clean k b) S) =
      some (loading (.clean k b) (Function.update S i xs)) := by
  simp [program,cleanStmt,hi,loading,markPresent,e]

theorem clearStack (k : Fin 23) (b : Bool) (i : Idx) (S : Stacks)
    (hi : tapeIndices[k.val]? = some i) (xs : List Sym) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (loading (.clean k b) (Function.update S i xs))
      (loading (.clean (idxNext k) b) (Function.update S i [])) := by
  induction xs with
  | nil =>
    exact Steps.cons (clearStep_empty k b i _ hi (by simp)) (.nil _)
  | cons x xs ih =>
    have e := clearStep_cons k b i (Function.update S i (x::xs)) hi x xs (by simp)
    rw [Function.update_idem] at e
    simpa using Steps.cons e ih

theorem clearStack_full (k : Fin 23) (b : Bool) (i : Idx) (S : Stacks)
    (hi : tapeIndices[k.val]? = some i) :
    Steps (Turing.TM2.step program) ((S i).length+1)
      (loading (.clean k b) S)
      (loading (.clean (idxNext k) b) (Function.update S i [])) := by
  simpa using clearStack k b i S hi (S i)

def prefixClear (n : Nat) (S : Stacks) : Stacks :=
  fun i => if i ∈ tapeIndices.take n then [] else S i

theorem prefixClear_zero (S : Stacks) : prefixClear 0 S = S := by
  funext i; simp [prefixClear]

theorem prefixClear_succ (n : Nat) (S : Stacks) (i : Idx)
    (h : tapeIndices[n]? = some i) :
    Function.update (prefixClear n S) i [] = prefixClear (n+1) S := by
  funext j
  have hn : n < tapeIndices.length := (List.getElem?_eq_some_iff.mp h).choose
  have hi : tapeIndices[n] = i := by simpa [List.getElem?_eq_getElem hn] using h
  rw [prefixClear,List.take_succ_eq_append_getElem hn,hi]
  by_cases e : j = i
  · subst j; simp
  · simp [prefixClear,e]

theorem prefixClear_bound (n : Nat) (S : Stacks) (B : Nat)
    (h : ∀ i, (S i).length ≤ B) : ∀ i, (prefixClear n S i).length ≤ B := by
  intro i
  simp only [prefixClear]
  split <;> simp [h]

theorem cleanRun (n : Nat) (hn : n ≤ 22) (b : Bool) (S : Stacks) (B : Nat)
    (h : ∀ i, (S i).length ≤ B) :
    ∃ t, Steps (Turing.TM2.step program) t
      (loading (.clean 0 b) S)
      (loading (.clean ⟨n,by omega⟩ b) (prefixClear n S)) ∧ t ≤ n*(B+1) := by
  induction n with
  | zero => exact ⟨0,by simpa [prefixClear_zero] using Steps.nil (loading (.clean 0 b) S),by simp⟩
  | succ n ih =>
    obtain ⟨t,path,ht⟩ := ih (by omega)
    have hlen : n < tapeIndices.length := by rw [tapeIndices_length]; omega
    let i := tapeIndices[n]
    let k : Fin 23 := ⟨n,by omega⟩
    have e : tapeIndices[k.val]? = some i := List.getElem?_eq_getElem hlen
    have next := clearStack_full k b i (prefixClear n S) e
    rw [prefixClear_succ n S i e] at next
    have eq : idxNext k = (⟨n+1,by omega⟩ : Fin 23) := by
      apply Fin.ext; simp [idxNext,k]; omega
    rw [eq] at next
    have bound := prefixClear_bound n S B h i
    refine ⟨t+(prefixClear n S i).length+1,?_,?_⟩
    · simpa [Nat.add_assoc,k] using path.thenDo next
    · rw [Nat.succ_mul]; omega

def outputStacks (b : Bool) : Stacks := emptyIO [bitSym b]

theorem prefixClear_end (S : Stacks) (h : S .io = []) :
    prefixClear 22 S = emptyIO [] := by
  funext i
  have e : tapeIndices.take 22 = tapeIndices := by rw [← tapeIndices_length]; simp
  cases i with
  | io => simp [prefixClear,e,tapeIndices_not_io,emptyIO,h]
  | tape j side => simp [prefixClear,e,tapeIndices_tape,emptyIO]

theorem emit (b : Bool) :
    Turing.TM2.step program (loading (.clean 22 b) (emptyIO [])) =
      some (⟨none,blankVars,outputStacks b⟩ : Cfg) := by
  have e : tapeIndices[22]? = none := by simp [tapeIndices_length]
  simp [program,cleanStmt,e,loading,outputStacks,emptyIO,bitSym]
  funext k
  cases k <;> simp [emptyIO]

theorem cleanup (G : Memory) (b : Bool) (B : Nat)
    (h : ∀ i, tapeSize (G i) ≤ B) :
    ∃ t, Steps (Turing.TM2.step program) t
      (encodeCfg (.done b) G) (⟨none,blankVars,outputStacks b⟩ : Cfg) ∧
      t ≤ 22*(B+1)+3 := by
  have r : LocalTable.table (.done b) (LocalTable.heads G) = none := rfl
  let V := readVars G allSlots blankVars
  let F : Cfg := ⟨some (.finish b),V,stackMem G⟩
  have e0 : Turing.TM2.step program (encodeCfg (.done b) G) = some F := by
    change some (Turing.TM2.stepAux (readAll allSlots (.goto (nextLabel (.done b)))) blankVars (stackMem G)) = _
    rw [readAll_correct]
    have e := readVars_full G blankVars
    simp [Turing.TM2.stepAux,nextLabel,e,r,F,V]
  have e1 : Turing.TM2.step program F = some (loading (.clean 0 b) (stackMem G)) := rfl
  have H : ∀ i, ((stackMem G) i).length ≤ B := by
    intro i
    cases i with
    | io => simp [stackMem]
    | tape j side =>
      have e := h j
      cases side <;> simp [stackMem] <;> simp [tapeSize] at e <;> omega
  obtain ⟨t,p,cost⟩ := cleanRun 22 (by decide) b (stackMem G) B H
  rw [prefixClear_end (stackMem G) rfl] at p
  refine ⟨t+3,?_,by omega⟩
  have path := Steps.cons e0 (Steps.cons e1 (p.thenDo (Steps.cons (emit b) (.nil _))))
  simpa [Nat.add_assoc] using path

/-- Complete CHECK computation, including single-stack setup and cleanup,
with an explicit linear majorant in the standard Mathlib machine. -/
theorem fullRun (s u h : List Bool) :
    ∃ t, Steps (Turing.TM2.step program) t
      (loading .boot (emptyIO (tripleEncoding s u h)))
      (⟨none,blankVars,outputStacks (Certificates.checkReject s u h)⟩ : Cfg) ∧
      t ≤ 9000*(tripleEncoding s u h).length+4000 := by
  obtain ⟨t,G,p,ht,hG⟩ := preloaded_check_bounded s u h
  obtain ⟨j,q,hj⟩ := cleanup G (Certificates.checkReject s u h)
    (s.length+u.length+h.length+1+t) hG
  refine ⟨(tripleEncoding s u h).length+1+t+j, (initializeStacks s u h).thenDo p |>.thenDo q,?_⟩
  rw [triple_length]
  omega

theorem steps_iter {C : Type} {step : C → Option C} {a b : C} {t : Nat}
    (tr : Steps step t a b) :
    (flip bind step)^[t] (some a) = some b := by
  induction tr with
  | nil => rfl
  | @cons n a b c e tail ih =>
    rw [Function.iterate_succ_apply]
    change (flip bind step)^[n] (step a) = some c
    rw [e,ih]

theorem standard_init (s : List Sym) :
    Turing.initList coreMachine s = loading .boot (emptyIO s) := by
  change (⟨some .boot,blankVars,_⟩ : Cfg) = loading .boot (emptyIO s)
  congr 1
  funext k
  cases k <;> rfl

theorem standard_halt (b : Bool) :
    Turing.haltList coreMachine [bitSym b] =
      (⟨none,blankVars,outputStacks b⟩ : Cfg) := by
  change (⟨none,blankVars,_⟩ : Cfg) = _
  congr 1
  funext k
  cases k <;> rfl

theorem standard_outputs (s u h : List Bool) :
    Nonempty (Turing.TM2OutputsInTime coreMachine (tripleEncoding s u h)
      (some [bitSym (Certificates.checkReject s u h)])
      (9000*(tripleEncoding s u h).length+4000)) := by
  obtain ⟨t,tr,cost⟩ := fullRun s u h
  have e := steps_iter tr
  constructor
  refine ⟨⟨t,?_⟩,cost⟩
  change (flip bind (Turing.TM2.step program))^[t] (some (Turing.initList coreMachine _)) =
    some (Turing.haltList coreMachine _)
  rw [standard_init,standard_halt]
  exact e

def checkInput (x : List Bool × List Bool × List Bool) : List Sym := tripleEncoding x.1 x.2.1 x.2.2
def checkOutput (b : Bool) : List Sym := [bitSym b]

def checkFn (x : List Bool × List Bool × List Bool) : Bool := Certificates.checkReject x.1 x.2.1 x.2.2

/-- Membership of the encoded deterministic CHECK witness verifier in
Mathlib's standard polynomial-time computability model. This does not yet
identify the quantified language with coNP. -/
noncomputable def checkPoly : Turing.TM2ComputableInPolyTime checkInput checkOutput checkFn where
  tm := coreMachine
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := Polynomial.C 9000 * Polynomial.X + Polynomial.C 4000
  outputsFun x := by
    rcases x with ⟨s,u,h⟩
    have H := standard_outputs s u h
    change Turing.TM2OutputsInTime coreMachine (List.map (id : Sym → Sym) (tripleEncoding s u h))
      (some (List.map (id : Sym → Sym) [bitSym (Certificates.checkReject s u h)]))
      ((Polynomial.C 9000 * Polynomial.X + Polynomial.C 4000 : Polynomial Nat).eval (tripleEncoding s u h).length)
    rw [List.map_id,List.map_id]
    simpa using Classical.choice H

/-- The encoding is provably unambiguous: delimiters never occur in
a bit field. This decoder is used only for the coding theorem. -/
def decodeField : List Sym → Option (List Bool × List Sym)
  | [] => none
  | .fence::xs => some ([],xs)
  | .blank::_ => none
  | .zero::xs => (decodeField xs).map fun (bs,ys) => (false::bs,ys)
  | .one::xs => (decodeField xs).map fun (bs,ys) => (true::bs,ys)

theorem decodeField_encode (xs : List Bool) (tail : List Sym) :
    decodeField (xs.map bitSym ++ .fence::tail) = some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [bitSym,decodeField,ih]

def decodeTriple (xs : List Sym) : Option (List Bool × List Bool × List Bool) :=
  (decodeField xs).bind fun (s,rest) =>
  (decodeField rest).bind fun (u,rest) =>
  (decodeField rest).bind fun (h,rest) =>
  if rest.isEmpty then some (s.reverse,u.reverse,h.reverse) else none

theorem decode_checkInput (x : List Bool × List Bool × List Bool) :
    decodeTriple (checkInput x) = some x := by
  rcases x with ⟨s,u,h⟩
  simp only [decodeTriple,checkInput,tripleEncoding,decodeField_encode,Option.bind_some,List.reverse_reverse,List.isEmpty_nil,ite_true]

theorem checkInput_injective : Function.Injective checkInput := by
  intro x y e
  have H := congrArg decodeTriple e
  simpa only [decode_checkInput,Option.some.injEq] using H

#print axioms checkInput_injective

/-- The two-word certificate presentation of coNP. The two words are
encoded, together with the instance, with a fixed unambiguous three-field
encoding of length |s|+|u|+|h|+3. This is the polynomial certificate
definition; the verifier must be a bundled standard Mathlib TM2. -/
def CoNPViaTwoWords (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool × List Bool → Bool) (bound : Polynomial Nat),
    Nonempty (Turing.TM2ComputableInPolyTime checkInput checkOutput V) ∧
    ∀ s, (¬ L s) ↔ ∃ u h : List Bool, u.length+h.length ≤ bound.eval s.length ∧ V (s,u,h) = true

theorem check_coNP_twoWords : CoNPViaTwoWords BitLanguage.CheckLanguage := by
  refine ⟨checkFn,Polynomial.C 2 * Polynomial.X,⟨checkPoly⟩,?_⟩
  intro s
  simpa [checkFn] using Certificates.check_reject_iff s

#print axioms check_coNP_twoWords
#print axioms checkPoly
#print axioms standard_outputs
#print axioms fullRun
#print axioms cleanup
#print axioms initializeStacks
#print axioms fill
#print axioms preloaded_check_bounded
#print axioms one_local
#print axioms simulate
#print axioms preloaded_check
end ViramelisII.TM2Bridge
