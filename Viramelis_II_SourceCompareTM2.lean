module
public import Viramelis_II_SourceValidate
public import Viramelis_II_TM2Bridge

@[expose] public section
namespace ViramelisII.SourceCompareTM2
open FieldMachine (Sym)
open TM2Bridge (Idx Vars blankVars Stacks setTemp setHead bitSym)
open Controller (Slot Steps)
open Turing.TM2.Stmt

inductive Label
  | compare
  | skip
  | restore (ok : Bool)
  | done (ok : Bool)

noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def liveStack : Idx := .tape .vertices true
def scratchStack : Idx := .tape .a true

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))

def one (v : Vars) : Bool := decide (v.temp = Sym.one)
def zero (v : Vars) : Bool := decide (v.temp = Sym.zero)
def liveEmpty (v : Vars) : Bool := decide (v.read .vertices = Sym.blank)
def scratchEmpty (v : Vars) : Bool := decide (v.read .a = Sym.blank)

/-- Compare the current unary-delimited reference with a stack containing
one mark per live source wire. Restore the entire counter on both
success and failure. Invalid/truncated input is rejected without using
unbounded list operations in the statements. -/
def program : Label → Stmt
  | .compare =>
    pop .io setTemp
      (branch one
        (peek liveStack (fun v x => setHead v .vertices x)
          (branch liveEmpty (jump .skip)
            (pop liveStack (fun v _ => v)
              (push scratchStack (fun _ => .one) (jump .compare)))))
        (branch zero
          (peek liveStack (fun v x => setHead v .vertices x)
            (branch liveEmpty (jump (.restore false)) (jump (.restore true))))
          (jump (.restore false))))
  | .skip =>
    pop .io setTemp (branch one (jump .skip) (jump (.restore false)))
  | .restore ok =>
    peek scratchStack (fun v x => setHead v .a x)
      (branch scratchEmpty (jump (.done ok))
        (pop scratchStack (fun v _ => v) (push liveStack (fun _ => .one) (jump (.restore ok)))))
  | .done _ => .halt

def mem (tail : List Sym) (live scratch : Nat) : Stacks
  | .io => tail
  | .tape .vertices true => List.replicate live .one
  | .tape .a true => List.replicate scratch .one
  | _ => []

def cfg (q : Label) (tail : List Sym) (live scratch : Nat) : Cfg :=
    ⟨some q,blankVars,mem tail live scratch⟩

theorem compare_one (tail : List Sym) (live scratch : Nat) :
    Turing.TM2.step program (cfg .compare (.one::tail) (live+1) scratch) =
      some (cfg .compare tail live (scratch+1)) := by
  simp [program,cfg,mem,one,zero,liveEmpty,setTemp,setHead,jump,liveStack,scratchStack,List.replicate_succ]
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> simp [mem,List.replicate_succ]

theorem compare_exhaust (tail : List Sym) (scratch : Nat) :
    Turing.TM2.step program (cfg .compare (.one::tail) 0 scratch) =
      some (cfg .skip tail 0 scratch) := by
  simp [program,cfg,mem,one,liveEmpty,setTemp,setHead,jump,liveStack]
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem compare_zero (tail : List Sym) (live scratch : Nat) :
    Turing.TM2.step program (cfg .compare (.zero::tail) live scratch) =
      some (cfg (.restore (decide (0 < live))) tail live scratch) := by
  cases live <;> simp [program,cfg,mem,one,zero,liveEmpty,setTemp,setHead,jump,liveStack,List.replicate_succ]
  all_goals funext i
  all_goals cases i with
    | io => rfl
    | tape j side => cases j <;> cases side <;> rfl

theorem skip_one (tail : List Sym) (scratch : Nat) :
    Turing.TM2.step program (cfg .skip (.one::tail) 0 scratch) =
      some (cfg .skip tail 0 scratch) := by
  simp [program,cfg,mem,one,setTemp,jump]
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem skip_zero (tail : List Sym) (scratch : Nat) :
    Turing.TM2.step program (cfg .skip (.zero::tail) 0 scratch) =
      some (cfg (.restore false) tail 0 scratch) := by
  simp [program,cfg,mem,one,setTemp,jump]
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem restore_one (ok : Bool) (tail : List Sym) (live scratch : Nat) :
    Turing.TM2.step program (cfg (.restore ok) tail live (scratch+1)) =
      some (cfg (.restore ok) tail (live+1) scratch) := by
  simp [program,cfg,mem,scratchEmpty,setHead,jump,liveStack,scratchStack,List.replicate_succ]
  funext i
  cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> simp [mem,List.replicate_succ]

theorem restore_empty (ok : Bool) (tail : List Sym) (live : Nat) :
    Turing.TM2.step program (cfg (.restore ok) tail live 0) =
      some (cfg (.done ok) tail live 0) := by
  simp [program,cfg,mem,scratchEmpty,setHead,jump,scratchStack]

theorem skip_run (q : Nat) (tail : List Sym) (scratch : Nat) :
    Steps (Turing.TM2.step program) (q+1)
      (cfg .skip (List.replicate q .one ++ .zero::tail) 0 scratch)
      (cfg (.restore false) tail 0 scratch) := by
  induction q with
  | zero => exact .cons (skip_zero tail scratch) (.nil _)
  | succ q ih => exact .cons (skip_one _ _) ih

theorem scan_run (q live scratch : Nat) (tail : List Sym) :
    Steps (Turing.TM2.step program) (q+1)
      (cfg .compare (List.replicate q .one ++ .zero::tail) live scratch)
      (cfg (.restore (decide (q < live))) tail (live-q) (scratch+min q live)) := by
  induction q generalizing live scratch with
  | zero => simpa using Steps.cons (compare_zero tail live scratch) (.nil _)
  | succ q ih =>
    cases live with
    | zero =>
      have path := Steps.cons (compare_exhaust (List.replicate q .one ++ .zero::tail) scratch)
        (skip_run q tail scratch)
      simpa [List.replicate_succ] using path
    | succ live =>
      have path := Steps.cons (compare_one (List.replicate q .one ++ .zero::tail) live scratch)
        (ih live (scratch+1))
      have em : min (q+1) (live+1) = min q live + 1 := by omega
      simpa [List.replicate_succ,em,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using path

theorem restore_run (ok : Bool) (tail : List Sym) (live scratch : Nat) :
    Steps (Turing.TM2.step program) (scratch+1)
      (cfg (.restore ok) tail live scratch) (cfg (.done ok) tail (live+scratch) 0) := by
  induction scratch generalizing live with
  | zero => exact .cons (restore_empty ok tail live) (.nil _)
  | succ scratch ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Steps.cons (restore_one ok tail live scratch) (ih (live+1))

/-- The input field is read exactly once, and the unary live-wire counter
is restored without alteration. The number of standard TM2 transitions is
exactly q+min(q,live)+2, at most 2q+2. -/
theorem compareField (q live : Nat) (tail : List Sym) :
    Steps (Turing.TM2.step program) (q+min q live+2)
      (cfg .compare (List.replicate q .one ++ .zero::tail) live 0)
      (cfg (.done (decide (q < live))) tail live 0) := by
  have a := scan_run q live 0 tail
  simp only [Nat.zero_add] at a
  have b := restore_run (decide (q < live)) tail (live-q) (min q live)
  have e : live-q+min q live = live := by omega
  rw [e] at b
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using a.thenDo b

theorem compare_eof (live scratch : Nat) :
    Turing.TM2.step program (cfg .compare [] live scratch) =
      some (cfg (.restore false) [] live scratch) := by
  simp [program,cfg,mem,one,zero,setTemp,jump]

theorem skip_eof (scratch : Nat) :
    Turing.TM2.step program (cfg .skip [] 0 scratch) =
      some (cfg (.restore false) [] 0 scratch) := by
  simp [program,cfg,mem,one,setTemp,jump]

theorem skip_partial (q scratch : Nat) :
    Steps (Turing.TM2.step program) (q+1) (cfg .skip (List.replicate q .one) 0 scratch)
      (cfg (.restore false) [] 0 scratch) := by
  induction q with
  | zero => exact .cons (skip_eof scratch) (.nil _)
  | succ q ih => exact .cons (skip_one _ _) ih

theorem scan_partial (q live scratch : Nat) :
    Steps (Turing.TM2.step program) (q+1)
      (cfg .compare (List.replicate q .one) live scratch)
      (cfg (.restore false) [] (live-q) (scratch+min q live)) := by
  induction q generalizing live scratch with
  | zero => simpa using Steps.cons (compare_eof live scratch) (.nil _)
  | succ q ih =>
    cases live with
    | zero =>
      have path := Steps.cons (compare_exhaust (List.replicate q .one) scratch) (skip_partial q scratch)
      simpa [List.replicate_succ] using path
    | succ live =>
      have path := Steps.cons (compare_one (List.replicate q .one) live scratch) (ih live (scratch+1))
      have em : min (q+1) (live+1) = min q live + 1 := by omega
      simpa [List.replicate_succ,em,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using path

theorem compareTruncated (q live : Nat) :
    Steps (Turing.TM2.step program) (q+min q live+2)
      (cfg .compare (List.replicate q .one) live 0)
      (cfg (.done false) [] live 0) := by
  have a := scan_partial q live 0
  simp only [Nat.zero_add] at a
  have b := restore_run false [] (live-q) (min q live)
  have e : live-q+min q live = live := by omega
  rw [e] at b
  simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using a.thenDo b

/-- The subroutine touches only its three designated stacks. A caller may
keep other words on untouched stacks without re-proving the algorithm. -/
def allowed (i : Idx) : Prop := i = Idx.io ∨ i = liveStack ∨ i = scratchStack

instance (i : Idx) : Decidable (allowed i) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

def overlay (s frame : Stacks) : Stacks := fun i => if allowed i then s i else frame i

def usesOnly : Stmt → Prop
  | .push k _ t => allowed k ∧ usesOnly t
  | .peek k _ t => allowed k ∧ usesOnly t
  | .pop k _ t => allowed k ∧ usesOnly t
  | .load _ t => usesOnly t
  | .branch _ t u => usesOnly t ∧ usesOnly u
  | .goto _ | .halt => True

theorem program_only (q : Label) : usesOnly (program q) := by
  cases q <;> simp [usesOnly,program,jump,allowed]

def framed (c : Cfg) (f : Stacks) : Cfg :=
    ⟨c.l,c.var,overlay c.stk f⟩

theorem overlay_get (s f : Stacks) (i : Idx) (h : allowed i) :
    overlay s f i = s i := by simp [overlay,h]

theorem overlay_update (s f : Stacks) (i : Idx) (x : List Sym) (h : allowed i) :
    Function.update (overlay s f) i x = overlay (Function.update s i x) f := by
  funext k
  by_cases e : k = i
  · subst k; simp [overlay,h]
  · simp [overlay,e]

theorem framed_aux (t : Stmt) (s f : Stacks) (v : Vars) (h : usesOnly t) :
    Turing.TM2.stepAux t v (overlay s f) = framed (Turing.TM2.stepAux t v s) f := by
  induction t generalizing s v with
  | push k a t ih =>
    obtain ⟨ha,ht⟩ := h
    simp [Turing.TM2.stepAux,overlay_get _ _ k ha,overlay_update _ _ k _ ha,ih _ _ ht]
  | peek k a t ih =>
    obtain ⟨ha,ht⟩ := h
    simp [Turing.TM2.stepAux,overlay_get _ _ k ha,ih _ _ ht]
  | pop k a t ih =>
    obtain ⟨ha,ht⟩ := h
    simp [Turing.TM2.stepAux,overlay_get _ _ k ha,overlay_update _ _ k _ ha,ih _ _ ht]
  | load a t ih =>
    exact ih s (a v) h
  | branch f' t u ih1 ih2 =>
    obtain ⟨ht,hu⟩ := h
    cases e : f' v <;> simp [Turing.TM2.stepAux,e,ih1 _ _ ht,ih2 _ _ hu]
  | goto a => rfl
  | halt => rfl

theorem framed_step {a b : Cfg} (e : Turing.TM2.step program a = some b) (f : Stacks) :
    Turing.TM2.step program (framed a f) = some (framed b f) := by
  rcases a with ⟨l,v,S⟩
  cases l with
  | none => simp at e
  | some l =>
    have h : b = Turing.TM2.stepAux (program l) v S := (Option.some.inj e).symm
    subst b
    change some (Turing.TM2.stepAux (program l) v (overlay S f)) =
      some (framed (Turing.TM2.stepAux (program l) v S) f)
    rw [framed_aux _ _ _ _ (program_only l)]

theorem framed_trace {a b : Cfg} {t : Nat} (p : Steps (Turing.TM2.step program) t a b)
    (f : Stacks) :
    Steps (Turing.TM2.step program) t (framed a f) (framed b f) :=
  p.map (fun x => framed x f) (fun _ _ e => framed_step e f)

theorem framed_compareField (q live : Nat) (tail : List Sym) (f : Stacks) :
    Steps (Turing.TM2.step program) (q+min q live+2)
      (framed (cfg .compare (List.replicate q .one ++ .zero::tail) live 0) f)
      (framed (cfg (.done (decide (q < live))) tail live 0) f) :=
  framed_trace (compareField q live tail) f

theorem framed_compareTruncated (q live : Nat) (f : Stacks) :
    Steps (Turing.TM2.step program) (q+min q live+2)
      (framed (cfg .compare (List.replicate q .one) live 0) f)
      (framed (cfg (.done false) [] live 0) f) :=
  framed_trace (compareTruncated q live) f

#print axioms framed_compareField
#print axioms framed_compareTruncated
#print axioms compareTruncated
#print axioms compareField
end ViramelisII.SourceCompareTM2
