module
public import Viramelis_II_RebasedRefTM2

@[expose] public section
namespace ViramelisII.GateEmitTM2
open FieldMachine (Sym)
open Controller (Steps Slot)
open TM2Bridge (Idx Vars blankVars Stacks setTemp)
open RebasedRefTM2 (baseStack kStack scratchStack outStack offsetStack setOffset)
open Turing.TM2.Stmt
open SourceWireRanks (NumericGate)
open RebasedRef (reference gates)
open SourceBits (Gate)

theorem output_id_run (base k : Nat) (tail acc : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step RebasedRefTM2.program) (2*k+2*base+5)
      (RebasedRefTM2.cfg .emitRest tail base k 0 acc frame)
      (RebasedRefTM2.cfg .done tail base k 0 (.zero::List.replicate (base+k) .one++acc) frame) := by
  have A := RebasedRefTM2.rest_run k base 0 tail acc frame
  simp only [Nat.zero_add] at A
  have B := RebasedRefTM2.restoreK_run true false k base 0 tail (List.replicate k .one++acc) frame
  simp only [ite_true,Nat.zero_add] at B
  have C := RebasedRefTM2.emitBase_run base k 0 tail (List.replicate k .one++acc) frame
  simp only [Nat.zero_add] at C
  have D := RebasedRefTM2.restoreBase_run base 0 k tail
    (List.replicate base .one++(List.replicate k .one++acc)) frame
  simp only [Nat.zero_add] at D
  have E := Steps.cons (RebasedRefTM2.emitZero_step tail base k (List.replicate base .one++(List.replicate k .one++acc)) frame) (Steps.nil _)
  have F := (((A.thenDo B).thenDo C).thenDo D).thenDo E
  have h : List.replicate base Sym.one++(List.replicate k .one++acc) =
      List.replicate (base+k) .one++acc := by rw [← List.append_assoc,← List.replicate_add]
  rw [h] at F
  convert F using 1 <;> first | rfl | omega

inductive Phase | output | cond | yes | no
noncomputable instance : Fintype Phase := derive_fintype% Phase
inductive Label
  | next | run (p : Phase) (q : RebasedRefTM2.Label) | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))

def liftStmt (p : Phase) : RebasedRefTM2.Stmt → Stmt
  | .push k f t => .push k f (liftStmt p t)
  | .peek k f t => .peek k f (liftStmt p t)
  | .pop k f t => .pop k f (liftStmt p t)
  | .load f t => .load f (liftStmt p t)
  | .branch f t u => .branch f (liftStmt p t) (liftStmt p u)
  | .goto f => .goto fun v => .run p (f v)
  | .halt => .halt
def program : Label → Stmt
  | .next => peek .io setTemp (branch RebasedRefTM2.blank (jump .done) (jump (.run .output .emitRest)))
  | .run .output .done => jump (.run .cond .scan)
  | .run .cond .done => jump (.run .yes .scan)
  | .run .yes .done => jump (.run .no .scan)
  | .run .no .done => push outStack (fun _ => .fence) (push kStack (fun _ => .one) (jump .next))
  | .run _ .bad => jump .bad
  | .run p q => liftStmt p (RebasedRefTM2.program q)
  | .done | .bad => .halt

def embed (p : Phase) (c : RebasedRefTM2.Cfg) : Cfg := ⟨c.l.map (Label.run p),c.var,c.stk⟩
def cfg (q : Label) (tail : List Sym) (base k : Nat) (acc : List Sym) (frame : Stacks) : Cfg :=
    ⟨some q,blankVars,RebasedRefTM2.mem tail base k 0 acc frame⟩

theorem lift_aux (p : Phase) (t : RebasedRefTM2.Stmt) (v : Vars) (S : Stacks) :
    Turing.TM2.stepAux (liftStmt p t) v S = embed p (Turing.TM2.stepAux t v S) := by
  induction t generalizing v S with
  | push k f t ih => simp [liftStmt,ih]
  | peek k f t ih => simp [liftStmt,ih]
  | pop k f t ih => simp [liftStmt,ih]
  | load f t ih => simp [liftStmt,ih]
  | branch f t u ih1 ih2 => cases e : f v <;> simp [liftStmt,e,ih1,ih2]
  | goto f => rfl
  | halt => rfl

theorem halt_preserved {a b : RebasedRefTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RebasedRefTM2.program) t a b) (h : a.l = none) : b.l = none := by
  cases tr with
  | nil => exact h
  | cons e _ =>
    rcases a with ⟨l,v,S⟩
    simp at h
    subst l
    simp at e

theorem phase_prog (p : Phase) (q : RebasedRefTM2.Label) :
    program (.run p q) = liftStmt p (RebasedRefTM2.program q) ∨ RebasedRefTM2.program q = .halt := by
  cases p <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem lift_trace (p : Phase) {a b : RebasedRefTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RebasedRefTM2.program) t a b) (endLabel : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed p a) (embed p b) := by
  induction tr with
  | nil => exact .nil _
  | @cons n a b c e tail ih =>
    refine .cons ?_ (ih endLabel)
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp at e
    | some q =>
      have hb : b = Turing.TM2.stepAux (RebasedRefTM2.program q) v S := (Option.some.inj e).symm
      rcases phase_prog p q with h|h
      · subst b; simp [embed,h,lift_aux]
      · rw [h] at hb
        have hc := halt_preserved tail (show b.l = none by rw [hb]; rfl)
        simp [hc] at endLabel

def field (q : Nat) (tail : List Sym) : List Sym := List.replicate q .one ++ .zero::tail
def rfield (q : Nat) (out : List Sym) : List Sym := .zero::List.replicate q .one++out
def gateInput (g : Gate) (tail : List Sym) : List Sym := field g.cond (field g.yes (field g.no tail))
def gateAcc (g : NumericGate) (out : List Sym) : List Sym :=
  .fence::rfield g.no (rfield g.yes (rfield g.cond (rfield g.output out)))

theorem next_gate (g : Gate) (tail : List Sym) (base k : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .next (gateInput g tail) base k acc frame) =
      some (cfg (.run .output .emitRest) (gateInput g tail) base k acc frame) := by
  cases h : g.cond with
  | zero => simp [program,cfg,jump,gateInput,field,h,RebasedRefTM2.blank,setTemp,RebasedRefTM2.mem_io]
  | succ n => simp [program,cfg,jump,gateInput,field,h,List.replicate_succ,RebasedRefTM2.blank,setTemp,RebasedRefTM2.mem_io]

theorem next_done (base k : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .next [] base k acc frame) =
      some (cfg .done [] base k acc frame) := by
  simp [program,cfg,jump,RebasedRefTM2.blank,setTemp,RebasedRefTM2.mem_io]

theorem output_done (tail : List Sym) (base k : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg (.run .output .done) tail base k acc frame) =
      some (cfg (.run .cond .scan) tail base k acc frame) := rfl
theorem cond_done (tail : List Sym) (base k : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg (.run .cond .done) tail base k acc frame) =
      some (cfg (.run .yes .scan) tail base k acc frame) := rfl
theorem yes_done (tail : List Sym) (base k : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg (.run .yes .done) tail base k acc frame) =
      some (cfg (.run .no .scan) tail base k acc frame) := rfl
theorem no_done (tail : List Sym) (base k : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg (.run .no .done) tail base k acc frame) =
      some (cfg .next tail base (k+1) (.fence::acc) frame) := by
  simp [program,cfg,jump,RebasedRefTM2.mem_out,RebasedRefTM2.mem_upd_out,RebasedRefTM2.mem_k,
    RebasedRefTM2.mem_upd_k,← List.replicate_succ]

def remap (offset x : Nat) : Nat := if x < 2 then x else x+offset
def refs (base k offset : Nat) (g : Gate) : NumericGate :=
  ⟨base+k,reference base k (remap offset) g.cond,
    reference base k (remap offset) g.yes,reference base k (remap offset) g.no⟩

theorem field_run (p : Phase) (q base k offset : Nat) (tail acc : List Sym) (frame : Stacks) :
    ∃ t ≤ 2*(q+k+base+offset)+10,
      Steps (Turing.TM2.step program) t
        (cfg (.run p .scan) (field q tail) base k acc (setOffset frame offset))
        (cfg (.run p .done) tail base k (rfield (reference base k (remap offset) q) acc) (setOffset frame offset)) := by
  obtain ⟨t,H,ht⟩ := RebasedRefTM2.rebased_ref_run q base k offset tail acc frame
  exact ⟨t,ht,lift_trace p H rfl⟩

theorem one_gate (g : Gate) (base k offset : Nat) (tail acc : List Sym) (frame : Stacks) :
    ∃ t ≤ 2*(g.cond+g.yes+g.no)+8*(base+k)+6*offset+40,
      Steps (Turing.TM2.step program) t
        (cfg .next (gateInput g tail) base k acc (setOffset frame offset))
        (cfg .next tail base (k+1) (gateAcc (refs base k offset g) acc) (setOffset frame offset)) := by
  let F := setOffset frame offset
  let a := rfield (base+k) acc
  let b := rfield (reference base k (remap offset) g.cond) a
  let c := rfield (reference base k (remap offset) g.yes) b
  let d := rfield (reference base k (remap offset) g.no) c
  have A := Steps.cons (next_gate g tail base k acc F)
    (lift_trace .output (output_id_run base k (gateInput g tail) acc F) rfl)
  obtain ⟨t₁,ht₁,B⟩ := field_run .cond g.cond base k offset (field g.yes (field g.no tail)) a frame
  obtain ⟨t₂,ht₂,C⟩ := field_run .yes g.yes base k offset (field g.no tail) b frame
  obtain ⟨t₃,ht₃,D⟩ := field_run .no g.no base k offset tail c frame
  have H := (((A.thenDo (Steps.cons (output_done (gateInput g tail) base k a F) B)).thenDo
    (Steps.cons (cond_done (field g.yes (field g.no tail)) base k b F) C)).thenDo
    (Steps.cons (yes_done (field g.no tail) base k c F) D)).thenDo
    (Steps.cons (no_done tail base k d F) (Steps.nil _))
  exact ⟨_,by omega,H⟩

def gateInputs : List Gate → List Sym
  | [] => []
  | g::gs => gateInput g (gateInputs gs)

def accumulation : List NumericGate → List Sym → List Sym
  | [],acc => acc
  | g::gs,acc => accumulation gs (gateAcc g acc)

def refSize (gs : List Gate) : Nat := gs.foldr (fun g n => g.cond+g.yes+g.no+n) 0

/-- All chronological source gates from the raw triple stream, with exact
stable rebased fields. The counter increases once per emitted gate. -/
theorem gate_loop (gs : List Gate) (base k offset : Nat) (acc : List Sym) (frame : Stacks) :
    ∃ t ≤ 2*refSize gs+gs.length*(8*(base+k+gs.length)+6*offset+40)+1,
      Steps (Turing.TM2.step program) t
        (cfg .next (gateInputs gs) base k acc (setOffset frame offset))
        (cfg .done [] base (k+gs.length) (accumulation (gates base k (remap offset) gs) acc) (setOffset frame offset)) := by
  induction gs generalizing k acc with
  | nil =>
    refine ⟨1,by simp [refSize],?_⟩
    simpa [gateInputs,gates,accumulation] using Steps.cons (next_done base k acc (setOffset frame offset)) (Steps.nil _)
  | cons g gs ih =>
    obtain ⟨a,ha,A⟩ := one_gate g base k offset (gateInputs gs) acc frame
    obtain ⟨b,hb,B⟩ := ih (k+1) (gateAcc (refs base k offset g) acc)
    have C := A.thenDo B
    refine ⟨a+b,?_,?_⟩
    · simp only [refSize,List.foldr_cons,List.length_cons]
      have h : base+(k+1)+gs.length = base+k+(gs.length+1) := by omega
      rw [h] at hb
      unfold refSize at hb
      rw [Nat.add_mul,Nat.one_mul]
      omega
    · simpa [gateInputs,gates,refs,accumulation,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using C

#print axioms gate_loop
#print axioms one_gate
end ViramelisII.GateEmitTM2
