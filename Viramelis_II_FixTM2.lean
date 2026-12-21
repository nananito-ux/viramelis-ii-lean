module
public import Viramelis_II_FixStream
public import Viramelis_II_TM2Bridge

@[expose] public section
namespace ViramelisII.FixTM2
open TM2Bridge (Idx Vars blankVars bitSym Stacks setTemp setHead)
open Controller (Slot Steps)
open BitLanguage (token bitToken)
open FieldMachine (Sym)
open Turing.TM2.Stmt

noncomputable instance : Fintype FixStream.Phase := derive_fintype% FixStream.Phase

inductive Label
  | start
  | loadSettings
  | scan (p : FixStream.Phase)
  | endScan (p : FixStream.Phase)
  | clearSettings (accepted : Bool)
  | clearCounter (accepted : Bool)
  | transfer (accepted : Bool)
  | launch
  | check (q : TM2Bridge.Label)
  | invert

noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def settingsStack : Idx := .tape .basis true
def counterStack : Idx := .tape .count true
def outputStack : Idx := .tape .a true
def sourceStack : Idx := .tape .input true

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))

def isOne (v : Vars) : Bool := decide (v.temp = Sym.one)
def isFence (v : Vars) : Bool := decide (v.temp = Sym.fence)
def countEmpty (v : Vars) : Bool := decide (v.read .count = Sym.blank)
def settingsEmpty (v : Vars) : Bool := decide (v.read .basis = Sym.blank)

def copyChoose (p q : FixStream.Phase) : Stmt :=
  push outputStack Vars.temp (branch isOne (jump (.scan p)) (jump (.scan q)))

def consumeBasis : Stmt :=
  peek settingsStack (fun v x => setHead v .basis x)
    (branch settingsEmpty (jump (.scan .bad))
      (pop settingsStack setTemp
        (branch isOne
          (push outputStack (fun _ => .one) (push outputStack (fun _ => .zero) (jump (.scan .rowStart))))
          (push outputStack (fun _ => .zero) (jump (.scan .rowStart))))))

/-- The scan's syntax is bounded uniformly; only top-of-stack symbols
and finite labels are inspected, including the unary counter. -/
def scanBody : FixStream.Phase → Stmt
  | .vertices => copyChoose .vertices .root
  | .root => copyChoose .root .count
  | .count =>
    branch isOne
      (push counterStack (fun _ => .one) (push outputStack (fun _ => .one) (jump (.scan .count))))
      (push outputStack (fun _ => .zero)
        (peek counterStack (fun v x => setHead v .count x)
          (branch countEmpty (jump (.scan .rowStart)) (jump (.scan .flagA)))))
  | .flagA => copyChoose .flagA .flagB
  | .flagB =>
    branch isOne (push outputStack (fun _ => .one) (jump (.scan .flagB)))
      (pop counterStack (fun v _ => v)
        (push outputStack (fun _ => .zero)
          (peek counterStack (fun v x => setHead v .count x)
            (branch countEmpty (jump (.scan .rowStart)) (jump (.scan .flagA))))))
  | .rowStart | .rowA => copyChoose .rowA .rowB
  | .rowB => copyChoose .rowB .rowC
  | .rowC => copyChoose .rowC .rowD
  | .rowD => copyChoose .rowD .basis0
  | .basis0 => branch isOne (jump (.scan .basis1)) consumeBasis
  | .basis1 => branch isOne (jump (.scan .bad)) consumeBasis
  | .bad => jump (.scan .bad)

def scanStmt (p : FixStream.Phase) : Stmt :=
  pop .io setTemp (branch isFence (jump (.endScan p)) (scanBody p))

/-- Embed the already-verified CHECK program. Its eventual halt goes to
one final bit inversion instead of halting directly. -/
def liftStmt : TM2Bridge.Stmt → Stmt
  | .push k f t => .push k f (liftStmt t)
  | .peek k f t => .peek k f (liftStmt t)
  | .pop k f t => .pop k f (liftStmt t)
  | .load f t => .load f (liftStmt t)
  | .branch f t u => .branch f (liftStmt t) (liftStmt u)
  | .goto f => .goto (fun v => .check (f v))
  | .halt => .goto (fun _ => .invert)

def program : Label → Stmt
  | .start => jump .loadSettings
  | .loadSettings => pop .io setTemp
      (branch isFence (jump (.scan .vertices)) (push settingsStack Vars.temp (jump .loadSettings)))
  | .scan p => scanStmt p
  | .endScan p => peek settingsStack (fun v x => setHead v .basis x)
      (branch (fun v => decide (p = FixStream.Phase.rowStart) && settingsEmpty v)
        (jump (.clearSettings true)) (jump (.clearSettings false)))
  | .clearSettings ok => peek settingsStack (fun v x => setHead v .basis x)
      (branch settingsEmpty (jump (.clearCounter ok))
        (pop settingsStack (fun v _ => v) (jump (.clearSettings ok))))
  | .clearCounter ok => peek counterStack (fun v x => setHead v .count x)
      (branch countEmpty (jump (.transfer ok))
        (pop counterStack (fun v _ => v) (jump (.clearCounter ok))))
  | .transfer ok => peek outputStack setTemp
      (branch (fun v => decide (v.temp = Sym.blank)) (jump .launch)
        (pop outputStack setTemp
          (if ok then push sourceStack Vars.temp (jump (.transfer ok)) else jump (.transfer ok))))
  | .launch => liftStmt (TM2Bridge.layFences TM2Bridge.allSlots (.goto (fun _ => .filling .first)))
  | .check q => liftStmt (TM2Bridge.program q)
  | .invert => pop .io setTemp
      (branch isOne (push .io (fun _ => .zero) (.load (fun _ => blankVars) .halt))
        (push .io (fun _ => .one) (.load (fun _ => blankVars) .halt)))

def embedCfg (c : TM2Bridge.Cfg) : Cfg :=
  ⟨some (c.l.elim .invert Label.check),c.var,c.stk⟩

theorem lift_correct (t : TM2Bridge.Stmt) (v : Vars) (S : Stacks) :
    Turing.TM2.stepAux (liftStmt t) v S = embedCfg (Turing.TM2.stepAux t v S) := by
  induction t generalizing v S with
  | push k f t ih => simp [liftStmt,ih]
  | peek k f t ih => simp [liftStmt,ih]
  | pop k f t ih => simp [liftStmt,ih]
  | load f t ih => simp [liftStmt,ih]
  | branch f t u ih1 ih2 => cases e : f v <;> simp [liftStmt,e,ih1,ih2]
  | goto f => rfl
  | halt => rfl

theorem lift_trace {a b : TM2Bridge.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step TM2Bridge.program) t a b) :
    Steps (Turing.TM2.step program) t (embedCfg a) (embedCfg b) := by
  apply tr.map embedCfg
  intro a b e
  rcases a with ⟨l,v,S⟩
  cases l with
  | none => simp at e
  | some l =>
    have h : b = Turing.TM2.stepAux (TM2Bridge.program l) v S := (Option.some.inj e).symm
    subst b
    simp [embedCfg,program,lift_correct]

def loading (l : Label) (S : Stacks) : Cfg := ⟨some l,blankVars,S⟩

def preMem (s : FixStream.State) (unread : List Sym) : Stacks
  | .io => unread
  | .tape .basis true => s.settings.map bitSym
  | .tape .count true => List.replicate s.count .one
  | .tape .a true => s.out.reverse.map bitSym
  | _ => []

def preCfg (s : FixStream.State) (unread : List Sym) : Cfg :=
  loading (.scan s.phase) (preMem s unread)

set_option linter.unusedSimpArgs false in
/-- A single scan step in the bundled Mathlib model agrees with one step
of the streaming finite-control transducer. -/
theorem scan_one (s : FixStream.State) (b : Bool) (tail : List Sym) :
    Turing.TM2.step program (preCfg s (bitSym b::tail)) =
      some (preCfg (FixStream.step s b) tail) := by
  rcases s with ⟨p,k,bs,out⟩
  cases p <;> cases b <;>
    simp [preCfg,preMem,loading,program,scanStmt,scanBody,copyChoose,jump,
      isFence,isOne,bitSym,setTemp,FixStream.step,FixStream.emit,
      Turing.TM2.stepAux,settingsStack,counterStack,outputStack,
      consumeBasis,setHead,countEmpty,settingsEmpty,FixStream.putBasis]
  all_goals try (cases k <;> simp [preMem, bitSym, List.replicate_succ])
  all_goals try (cases bs <;> simp [preMem, bitSym, FixStream.putBasis,token,bitToken])
  all_goals try (rename_i hd tl; cases hd <;> simp [preMem,bitSym,token,bitToken])
  all_goals try (funext i; cases i with
    | io => simp [preMem]
    | tape j side => cases j <;> cases side <;> simp [preMem,bitSym, List.reverse_append, token,bitToken])
  case count.true.succ =>
    funext i
    cases i with
    | io => rfl
    | tape j side => cases j <;> cases side <;> simp [preMem, bitSym,List.replicate_succ,List.reverse_append]
  case flagB.false.succ =>
    rename_i n
    cases n <;> simp [List.replicate_succ]
    all_goals funext i
    all_goals cases i with
    | io => rfl
    | tape j side => cases j <;> cases side <;> simp [preMem,bitSym,List.replicate_succ,List.reverse_append]

theorem scan_run (s : FixStream.State) (xs : List Bool) (tail : List Sym) :
    Steps (Turing.TM2.step program) xs.length
      (preCfg s (xs.map bitSym ++ tail))
      (preCfg (FixStream.run s xs) tail) := by
  induction xs generalizing s with
  | nil => exact .nil _
  | cons b xs ih => exact .cons (scan_one s b (xs.map bitSym++tail)) (ih (FixStream.step s b))

def settingsCfg (acc : List Bool) (tail : List Sym) : Cfg :=
    loading .loadSettings (preMem ⟨.vertices,0,acc,[]⟩ tail)

theorem load_setting_bit (acc : List Bool) (x : Bool) (tail : List Sym) :
    Turing.TM2.step program (settingsCfg acc (bitSym x::tail)) =
      some (settingsCfg (x::acc) tail) := by
  cases x <;> simp [settingsCfg,loading,preMem,program,isFence,bitSym,setTemp,
      jump,settingsStack,Turing.TM2.stepAux]
  all_goals funext i
  all_goals cases i with
  | io => simp [preMem]
  | tape j side => cases j <;> cases side <;> simp [preMem,bitSym]

theorem load_setting_end (acc : List Bool) (tail : List Sym) :
    Turing.TM2.step program (settingsCfg acc (.fence::tail)) =
      some (preCfg (FixStream.initial acc) tail) := by
  simp [settingsCfg,loading,preCfg,preMem,program,isFence,setTemp,jump,FixStream.initial]
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem load_settings (xs acc : List Bool) (tail : List Sym) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (settingsCfg acc (xs.map bitSym ++ .fence::tail))
      (preCfg (FixStream.initial (xs.reverse ++ acc)) tail) := by
  induction xs generalizing acc with
  | nil => exact .cons (load_setting_end acc tail) (.nil _)
  | cons x xs ih =>
    have h := ih (x::acc)
    have path := Steps.cons (load_setting_bit acc x (xs.map bitSym ++ .fence::tail)) h
    simpa [List.reverse_cons,List.append_assoc] using path

def fixEncoding (s b u h : List Bool) : List Sym :=
  b.reverse.map bitSym ++ .fence::(s.map bitSym ++ .fence::
    (u.reverse.map bitSym ++ .fence::(h.reverse.map bitSym ++ [.fence])))

theorem fixEncoding_length (s b u h : List Bool) : (fixEncoding s b u h).length =
    s.length+b.length+u.length+h.length+4 := by simp [fixEncoding]; omega

theorem start_correct (bits : List Sym) :
    Turing.TM2.step program (loading .start (TM2Bridge.emptyIO bits)) =
      some (settingsCfg [] bits) := by
  change some (loading .loadSettings (TM2Bridge.emptyIO bits)) = _
  congr 2
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem scan_end (s : FixStream.State) (tail : List Sym) :
    Turing.TM2.step program (preCfg s (.fence::tail)) =
      some (loading (.endScan s.phase) (preMem s tail)) := by
  simp [preCfg,loading,preMem,program,scanStmt,isFence,setTemp,jump]
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

def accepted (s : FixStream.State) : Bool :=
  decide (s.phase = .rowStart ∧ s.settings = [])

theorem scan_end_accepted (s : FixStream.State) (tail : List Sym) :
    Turing.TM2.step program (loading (.endScan s.phase) (preMem s tail)) =
      some (loading (.clearSettings (accepted s)) (preMem s tail)) := by
  rcases s with ⟨p,k,bs,out⟩
  cases bs with
  | nil => by_cases hp : p = .rowStart <;> simp [program,loading,preMem,setHead,settingsEmpty,accepted,jump,settingsStack,hp]
  | cons x bs => cases x <;> simp [program,loading,preMem,setHead,settingsEmpty,accepted,jump,settingsStack,bitSym]

/-- Load settings and scan all source bits, leaving the two CHECK witness
fields unread. No decision about validity relies on ignored input words. -/
theorem scan_full (s b u h : List Bool) :
    let tail := u.reverse.map bitSym ++ .fence::(h.reverse.map bitSym ++ [.fence])
    let st := FixStream.run (FixStream.initial b) s
    Steps (Turing.TM2.step program) (b.length+s.length+4)
      (loading .start (TM2Bridge.emptyIO (fixEncoding s b u h)))
      (loading (.clearSettings (accepted st)) (preMem st tail)) := by
  dsimp
  let tail := u.reverse.map bitSym ++ .fence::(h.reverse.map bitSym ++ [.fence])
  let st := FixStream.run (FixStream.initial b) s
  have p := load_settings b.reverse [] (s.map bitSym ++ .fence::tail)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at p
  have q := scan_run (FixStream.initial b) s (.fence::tail)
  have tailPath := Steps.cons (scan_end st tail) (Steps.cons (scan_end_accepted st tail) (.nil _))
  have all := Steps.cons (start_correct (fixEncoding s b u h)) ((p.thenDo q).thenDo tailPath)
  simpa [fixEncoding,tail,st,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using all

theorem clear_settings (p : FixStream.Phase) (k : Nat) (bs out : List Bool)
    (tail : List Sym) (ok : Bool) :
    Steps (Turing.TM2.step program) (bs.length+1)
      (loading (.clearSettings ok) (preMem ⟨p,k,bs,out⟩ tail))
      (loading (.clearCounter ok) (preMem ⟨p,k,[],out⟩ tail)) := by
  induction bs with
  | nil =>
    have e : Turing.TM2.step program (loading (.clearSettings ok) (preMem ⟨p,k,[],out⟩ tail)) =
        some (loading (.clearCounter ok) (preMem ⟨p,k,[],out⟩ tail)) := by
      simp [program,loading,preMem,settingsStack,settingsEmpty,setHead,jump]
    exact .cons e (.nil _)
  | cons x bs ih =>
    have e : Turing.TM2.step program (loading (.clearSettings ok) (preMem ⟨p,k,x::bs,out⟩ tail)) =
        some (loading (.clearSettings ok) (preMem ⟨p,k,bs,out⟩ tail)) := by
      cases x <;> simp [program,loading,preMem,settingsStack,settingsEmpty,setHead,jump,bitSym]
      all_goals funext i
      all_goals cases i with
      | io => rfl
      | tape j side => cases j <;> cases side <;> simp [preMem]
    exact .cons e ih

theorem clear_counter (p : FixStream.Phase) (k : Nat) (out : List Bool)
    (tail : List Sym) (ok : Bool) :
    Steps (Turing.TM2.step program) (k+1)
      (loading (.clearCounter ok) (preMem ⟨p,k,[],out⟩ tail))
      (loading (.transfer ok) (preMem ⟨p,0,[],out⟩ tail)) := by
  induction k with
  | zero =>
    have e : Turing.TM2.step program (loading (.clearCounter ok) (preMem ⟨p,0,[],out⟩ tail)) =
        some (loading (.transfer ok) (preMem ⟨p,0,[],out⟩ tail)) := by
      simp [program,loading,preMem,counterStack,countEmpty,setHead,jump]
    exact .cons e (.nil _)
  | succ k ih =>
    have e : Turing.TM2.step program (loading (.clearCounter ok) (preMem ⟨p,k+1,[],out⟩ tail)) =
        some (loading (.clearCounter ok) (preMem ⟨p,k,[],out⟩ tail)) := by
      simp [program,loading,preMem,counterStack,countEmpty,setHead,jump,List.replicate_succ]
      funext i
      cases i with
      | io => rfl
      | tape j side => cases j <;> cases side <;> simp [preMem]
    exact .cons e ih

def transferMem (xs acc : List Bool) (tail : List Sym) : Stacks
  | .io => tail
  | .tape .a true => xs.map bitSym
  | .tape .input true => acc.map bitSym
  | _ => []

theorem transfer_begin (p : FixStream.Phase) (out : List Bool) (tail : List Sym) :
    preMem ⟨p,0,[],out⟩ tail = transferMem out.reverse [] tail := by
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem transfer_bit (ok x : Bool) (xs acc : List Bool) (tail : List Sym) :
    Turing.TM2.step program (loading (.transfer ok) (transferMem (x::xs) acc tail)) =
      some (loading (.transfer ok) (transferMem xs (if ok then x::acc else acc) tail)) := by
  cases ok <;> cases x <;> simp [program,loading,transferMem,outputStack,sourceStack,setTemp,jump,bitSym]
  all_goals funext i
  all_goals cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> simp [transferMem,bitSym]

theorem transfer_empty (ok : Bool) (acc : List Bool) (tail : List Sym) :
    Turing.TM2.step program (loading (.transfer ok) (transferMem [] acc tail)) =
      some (loading .launch (transferMem [] acc tail)) := by
  simp [program,loading,transferMem,outputStack,setTemp,jump]

theorem transfer_run (ok : Bool) (xs acc : List Bool) (tail : List Sym) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (loading (.transfer ok) (transferMem xs acc tail))
      (loading .launch (transferMem [] (if ok then xs.reverse++acc else acc) tail)) := by
  induction xs generalizing acc with
  | nil => cases ok <;> exact .cons (transfer_empty _ acc tail) (.nil _)
  | cons x xs ih =>
    cases ok
    · simpa using Steps.cons (transfer_bit false x xs acc tail) (ih acc)
    · simpa [List.reverse_cons,List.append_assoc] using
        Steps.cons (transfer_bit true x xs acc tail) (ih (x::acc))

theorem accepted_output (s : FixStream.State) :
    (if accepted s then s.out else []) = (FixStream.final s).getD [] := by
  by_cases h : s.phase = .rowStart ∧ s.settings = [] <;> simp [accepted,FixStream.final,h]

/-- End-of-stream cleanup and transfer: only the rewritten instance and
the two original witness fields survive, all temporary stacks empty. -/
theorem finish_scan (s : FixStream.State) (tail : List Sym) :
    Steps (Turing.TM2.step program) (s.settings.length+s.count+s.out.length+3)
      (loading (.clearSettings (accepted s)) (preMem s tail))
      (loading .launch (transferMem [] ((FixStream.final s).getD []) tail)) := by
  rcases s with ⟨p,k,bs,out⟩
  let ok := accepted ⟨p,k,bs,out⟩
  have a := clear_settings p k bs out tail ok
  have z := clear_counter p k out tail ok
  rw [transfer_begin] at z
  have tr := transfer_run ok out.reverse [] tail
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at tr
  rw [show (if ok then out else []) = (FixStream.final ⟨p,k,bs,out⟩).getD [] from accepted_output _] at tr
  simpa [ok,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (a.thenDo z).thenDo tr

def sourceMem (s : List Bool) (tail : List Sym) : Stacks :=
    Function.update (TM2Bridge.fencedIO tail) sourceStack (s.map bitSym)

theorem launch_correct (s : List Bool) (tail : List Sym) :
    Turing.TM2.step program (loading .launch (transferMem [] s tail)) =
      some (embedCfg (TM2Bridge.loading (.filling .first) (sourceMem s tail))) := by
  change some (Turing.TM2.stepAux (liftStmt (TM2Bridge.layFences TM2Bridge.allSlots
    (.goto (fun _ => .filling .first)))) blankVars (transferMem [] s tail)) = _
  rw [lift_correct,TM2Bridge.layFences_correct]
  have e : TM2Bridge.layMem TM2Bridge.allSlots (transferMem [] s tail) = sourceMem s tail := by
    funext i
    cases i with
    | io => simp [TM2Bridge.layMem_io,sourceMem,sourceStack,transferMem,TM2Bridge.fencedIO]
    | tape j side =>
      cases side
      · rw [TM2Bridge.layMem_left _ _ _ TM2Bridge.allSlots_nodup]
        simp [TM2Bridge.allSlots_complete,sourceMem,sourceStack,TM2Bridge.fencedIO]
        cases j <;> rfl
      · rw [TM2Bridge.layMem_right]
        cases j <;> simp [sourceMem,sourceStack,TM2Bridge.fencedIO,transferMem]
  rw [e]
  rfl

theorem load_witnesses (s u h : List Bool) :
    Steps (Turing.TM2.step TM2Bridge.program) (u.length+h.length+2)
      (TM2Bridge.loading (.filling .first)
        (sourceMem s (u.reverse.map bitSym ++ .fence::(h.reverse.map bitSym ++ [.fence]))))
      (TM2Bridge.encodeCfg (CheckMachine.start s u h).phase (CheckMachine.start s u h).mem) := by
  let a := u.reverse.map bitSym
  let b := h.reverse.map bitSym
  let S := sourceMem s (a ++ .fence::(b ++ [.fence]))
  let A := TM2Bridge.updateLoad .first S (b ++ [.fence]) (u.map bitSym)
  let B := TM2Bridge.updateLoad .second A [] (h.map bitSym)
  have e1 := TM2Bridge.fill .first S u.reverse (b ++ [.fence]) []
  have e2 := TM2Bridge.fill .second A h.reverse [] []
  have h1 : TM2Bridge.updateLoad .first S (a ++ .fence::(b ++ [.fence])) [] = S := by
    funext k
    cases k with
    | io => rfl
    | tape i side => cases i <;> cases side <;> rfl
  have h2 : TM2Bridge.updateLoad .second A (b ++ [.fence]) [] = A := by
    funext k
    cases k with
    | io => rfl
    | tape i side => cases i <;> cases side <;> rfl
  have p1 : Steps (Turing.TM2.step TM2Bridge.program) (u.length+1)
      (TM2Bridge.loading (.filling .first) S) (TM2Bridge.loading (.filling .second) A) := by
    rw [show u.reverse.map bitSym = a by rfl,h1] at e1
    simpa [A,a,TM2Bridge.loadNext,← List.map_reverse] using e1
  have p2 : Steps (Turing.TM2.step TM2Bridge.program) (h.length+1)
      (TM2Bridge.loading (.filling .second) A)
      (TM2Bridge.loading (.read (CheckMachine.start s u h).phase) B) := by
    rw [show h.reverse.map bitSym = b by rfl,h2] at e2
    simpa [B,b,TM2Bridge.loadNext,← List.map_reverse,CheckMachine.start,CheckMachine.headCfg,
      Header.headCfg,Header.state] using e2
  have e : B = TM2Bridge.stackMem (CheckMachine.start s u h).mem := by
    funext k
    cases k with
    | io => rfl
    | tape i side => cases i <;> cases side <;> rfl
  rw [e] at p2
  simpa [S,a,b,TM2Bridge.encodeCfg,TM2Bridge.loading,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    using p1.thenDo p2

theorem invert_correct (b : Bool) :
    Turing.TM2.step program
      (embedCfg (⟨none,blankVars,TM2Bridge.outputStacks b⟩ : TM2Bridge.Cfg)) =
      some (⟨none,blankVars,TM2Bridge.outputStacks (!b)⟩ : Cfg) := by
  cases b <;> simp [embedCfg,program,TM2Bridge.outputStacks,TM2Bridge.emptyIO,
    bitSym,isOne,setTemp]
  all_goals funext i
  all_goals cases i <;> rfl

theorem fullFixRun (s b u h : List Bool) :
    ∃ t, Steps (Turing.TM2.step program) t
      (loading .start (TM2Bridge.emptyIO (fixEncoding s b u h)))
      (⟨none,blankVars,TM2Bridge.outputStacks (Certificates.fixTest s b u h)⟩ : Cfg) ∧
      t ≤ 20000*(fixEncoding s b u h).length+5000 := by
  let tail := u.reverse.map bitSym ++ .fence::(h.reverse.map bitSym ++ [.fence])
  let st := FixStream.run (FixStream.initial b) s
  let src := FixRewrite.rewrite s b
  have E : (FixStream.final st).getD [] = src := FixStream.transform_eq s b
  have scan := scan_full s b u h
  have clean := finish_scan st tail
  rw [E] at clean
  have launch := launch_correct src tail
  have witnesses := lift_trace (load_witnesses src u h)
  obtain ⟨t,G,p,ht,hG⟩ := TM2Bridge.preloaded_check_bounded src u h
  obtain ⟨j,q,hj⟩ := TM2Bridge.cleanup G (Certificates.checkReject src u h)
    (src.length+u.length+h.length+1+t) hG
  have invert := invert_correct (Certificates.checkReject src u h)
  have ep : (! Certificates.checkReject src u h) = Certificates.fixTest s b u h :=
    FixRewrite.rewrite_fix s b u h
  rw [ep] at invert
  have path := (((((scan.thenDo clean).thenDo (Steps.cons launch (.nil _))).thenDo witnesses).thenDo
    (lift_trace p)).thenDo (lift_trace q)).thenDo (Steps.cons invert (.nil _))
  refine ⟨_,path,?_⟩
  have bs := FixStream.settings_run (FixStream.initial b) s
  have ks := FixStream.count_run (FixStream.initial b) s
  have os := FixStream.output_run (FixStream.initial b) s
  have ss := FixStream.rewrite_size s b
  simp only [FixStream.initial,Nat.zero_add,List.length_nil] at ks os
  change st.settings.length ≤ b.length at bs
  change st.count ≤ s.length at ks
  change st.out.length ≤ 2*s.length at os
  change src.length ≤ 2*s.length at ss
  rw [fixEncoding_length]
  omega

noncomputable abbrev fixMachine : Turing.FinTM2 where
  K := Idx
  k₀ := .io
  k₁ := .io
  Γ := fun _ => Sym
  Λ := Label
  main := .start
  σ := Vars
  initialState := blankVars
  m := program

theorem standard_init (s : List Sym) :
    Turing.initList fixMachine s = loading .start (TM2Bridge.emptyIO s) := by
  change (⟨some .start,blankVars,_⟩ : Cfg) = loading .start (TM2Bridge.emptyIO s)
  congr 1
  funext k
  cases k <;> rfl

theorem standard_halt (b : Bool) :
    Turing.haltList fixMachine [bitSym b] =
      (⟨none,blankVars,TM2Bridge.outputStacks b⟩ : Cfg) := by
  change (⟨none,blankVars,_⟩ : Cfg) = _
  congr 1
  funext k
  cases k <;> rfl

theorem standard_outputs (s b u h : List Bool) :
    Nonempty (Turing.TM2OutputsInTime fixMachine (fixEncoding s b u h)
      (some [bitSym (Certificates.fixTest s b u h)])
      (20000*(fixEncoding s b u h).length+5000)) := by
  obtain ⟨t,tr,cost⟩ := fullFixRun s b u h
  have e := TM2Bridge.steps_iter tr
  constructor
  refine ⟨⟨t,?_⟩,cost⟩
  change (flip bind (Turing.TM2.step program))^[t] (some (Turing.initList fixMachine _)) =
    some (Turing.haltList fixMachine _)
  rw [standard_init,standard_halt]
  exact e

def fixInput (x : List Bool × List Bool × List Bool × List Bool) : List Sym :=
  fixEncoding x.1 x.2.1 x.2.2.1 x.2.2.2
def fixFn (x : List Bool × List Bool × List Bool × List Bool) : Bool :=
  Certificates.fixTest x.1 x.2.1 x.2.2.1 x.2.2.2

noncomputable def fixPoly : Turing.TM2ComputableInPolyTime fixInput TM2Bridge.checkOutput fixFn where
  tm := fixMachine
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := Polynomial.C 20000 * Polynomial.X + Polynomial.C 5000
  outputsFun x := by
    rcases x with ⟨s,b,u,h⟩
    have H := standard_outputs s b u h
    change Turing.TM2OutputsInTime fixMachine (List.map (id : Sym → Sym) (fixEncoding s b u h))
      (some (List.map (id : Sym → Sym) [bitSym (Certificates.fixTest s b u h)]))
      ((Polynomial.C 20000 * Polynomial.X + Polynomial.C 5000 : Polynomial Nat).eval (fixEncoding s b u h).length)
    rw [List.map_id,List.map_id]
    simpa using Classical.choice H

def decodeFour (xs : List Sym) : Option (List Bool × List Bool × List Bool × List Bool) :=
  (TM2Bridge.decodeField xs).bind fun (b,rest) =>
  (TM2Bridge.decodeField rest).bind fun (s,rest) =>
  (TM2Bridge.decodeField rest).bind fun (u,rest) =>
  (TM2Bridge.decodeField rest).bind fun (h,rest) =>
  if rest.isEmpty then some (s,b.reverse,u.reverse,h.reverse) else none

theorem decode_fixInput (x : List Bool × List Bool × List Bool × List Bool) :
    decodeFour (fixInput x) = some x := by
  rcases x with ⟨s,b,u,h⟩
  simp only [decodeFour,fixInput,fixEncoding,TM2Bridge.decodeField_encode,
    Option.bind_some,List.reverse_reverse,List.isEmpty_nil,ite_true]

theorem fixInput_injective : Function.Injective fixInput := by
  intro x y e
  have H := congrArg decodeFour e
  simpa only [decode_fixInput,Option.some.injEq] using H

/-- Sigma_2^P polynomial verifier definition, one existential word and
two universal words combined with fixed delimiters. -/
def Sigma2PViaThreeWords (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool × List Bool × List Bool → Bool) (boundEx boundAll : Polynomial Nat),
    Nonempty (Turing.TM2ComputableInPolyTime fixInput TM2Bridge.checkOutput V) ∧
    ∀ s, L s ↔ ∃ b : List Bool, b.length ≤ boundEx.eval s.length ∧
      ∀ u h : List Bool, u.length+h.length ≤ boundAll.eval s.length → V (s,b,u,h) = true

theorem fix_sigma2P_threeWords : Sigma2PViaThreeWords BitLanguage.FixLanguage := by
  refine ⟨fixFn,Polynomial.X,Polynomial.C 2 * Polynomial.X,⟨fixPoly⟩,?_⟩
  intro s
  simpa [fixFn] using Certificates.fix_test_iff s

#print axioms fixInput_injective
#print axioms fullFixRun
#print axioms standard_outputs
#print axioms fixPoly
#print axioms fix_sigma2P_threeWords
#print axioms finish_scan
#print axioms load_witnesses
#print axioms scan_full
#print axioms lift_trace
#print axioms scan_run
end ViramelisII.FixTM2
