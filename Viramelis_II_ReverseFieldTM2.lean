module
public import Viramelis_II_AllMarksRun
public import Viramelis_II_FieldExtractTM2

@[expose] public section
namespace ViramelisII.ReverseFieldTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA)
open FieldExtractTM2 (oneA zeroA)
open GateEmitTM2 (rfield)

inductive Idx (R : Type)
 | input | reg (r : R)
 deriving DecidableEq
noncomputable instance {R : Type} [Fintype R] : Fintype (Idx R) := derive_fintype% (Idx R)
inductive Label (R : Type)
 | start (r : R) | clear (r : R) | scan (r : R) | done (r : R) | bad
noncomputable instance {R : Type} [Fintype R] : Fintype (Label R) := derive_fintype% (Label R)

variable {R : Type}
abbrev Stmt (R : Type) := Turing.TM2.Stmt (fun _ : Idx R => Sym) (Label R) Vars
abbrev Cfg (R : Type) := Turing.TM2.Cfg (fun _ : Idx R => Sym) (Label R) Vars
def jump (l : Label R) : Stmt R := .load (fun _ => blankVars) (.goto (fun _ => l))

/-- Read a field written backwards, 0 followed by unary ones, into a
chosen register. The boundary of the next field/record remains unread. -/
def program : Label R → Stmt R
 | .start r => .pop .input setA (.branch zeroA (jump (.clear r)) (jump .bad))
 | .clear r => .peek (.reg r) setA (.branch emptyA (jump (.scan r))
      (.pop (.reg r) setA (jump (.clear r))))
 | .scan r => .peek .input setA (.branch oneA
      (.pop .input setA (.push (.reg r) (fun _ => .one) (jump (.scan r))))
      (jump (.done r)))
 | .done _ | .bad => .halt

def mem (inp : List Sym) (S : R → Nat) : Idx R → List Sym
 | .input => inp
 | .reg r => List.replicate (S r) .one
def cfg (q : Label R) (inp : List Sym) (S : R → Nat) : Cfg R := ⟨some q,blankVars,mem inp S⟩
@[simp] theorem mem_input (inp : List Sym) (S : R → Nat) : mem inp S .input = inp := rfl
@[simp] theorem mem_reg (inp : List Sym) (S : R → Nat) (r : R) : mem inp S (.reg r) = List.replicate (S r) .one := rfl
variable [DecidableEq R]
@[simp] theorem upd_in (inp w : List Sym) (S : R → Nat) :
    Function.update (mem inp S) .input w = mem w S := by funext k; cases k <;> rfl
@[simp] theorem upd_reg (inp : List Sym) (S : R → Nat) (r : R) (x : Nat) :
    Function.update (mem inp S) (.reg r) (List.replicate x .one) = mem inp (Function.update S r x) := by
  funext k
  cases k with
  | input => rfl
  | reg k => by_cases h : k=r <;> simp [mem,Function.update,h]

abbrev TR (t : Nat) (a b : Cfg R) := Steps (Turing.TM2.step program) t a b

theorem clear_run (r : R) (inp : List Sym) (S : R → Nat) (x : Nat) (h : S r=x) :
    TR (x+1) (cfg (.clear r) inp S) (cfg (.scan r) inp (Function.update S r 0)) := by
  induction x generalizing S with
  | zero =>
    have E : Function.update S r 0 = S := by rw [← h,Function.update_eq_self]
    rw [E]
    exact Steps.cons (by simp [program,cfg,jump,setA,emptyA,blankVars,mem,h]) (Steps.nil _)
  | succ x ih =>
    have E : Turing.TM2.step program (cfg (.clear r) inp S) =
      some (cfg (.clear r) inp (Function.update S r x)) := by
      simp [program,cfg,jump,setA,emptyA,blankVars,mem,h]
    have H := Steps.cons E (ih (Function.update S r x) (by simp))
    simpa [Function.update_idem] using H

def boundary (s : List Sym) : Prop := s.head?.getD .blank ≠ .one
theorem scan_run (r : R) (tail : List Sym) (S : R → Nat) (x : Nat) (h : boundary tail) :
    TR (x+1) (cfg (.scan r) (List.replicate x .one++tail) S)
      (cfg (.done r) tail (Function.update S r (S r+x))) := by
  induction x generalizing S with
  | zero =>
    simp only [Nat.add_zero,Function.update_eq_self,List.replicate_zero,List.nil_append]
    exact Steps.cons (by simp [program,cfg,jump,setA,oneA,blankVars,mem,boundary] at h ⊢; exact h) (Steps.nil _)
  | succ x ih =>
    have E : Turing.TM2.step program (cfg (.scan r) (List.replicate (x+1) .one++tail) S) =
      some (cfg (.scan r) (List.replicate x .one++tail) (Function.update S r (S r+1))) := by
      rw [show List.replicate (x+1) Sym.one++tail = .one::(List.replicate x .one++tail) by rfl]
      simp [program,cfg,jump,setA,oneA,blankVars,← List.replicate_succ]
    have H := Steps.cons E (ih (Function.update S r (S r+1)))
    simpa [Function.update_idem,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem field_run (r : R) (tail : List Sym) (S : R → Nat) (x : Nat) (h : boundary tail) :
    TR (S r+x+3) (cfg (.start r) (rfield x tail) S)
      (cfg (.done r) tail (Function.update S r x)) := by
  have E : Turing.TM2.step program (cfg (.start r) (rfield x tail) S) =
      some (cfg (.clear r) (List.replicate x .one++tail) S) := by
    simp [program,cfg,rfield,jump,setA,zeroA,blankVars]
  have A := clear_run r (List.replicate x .one++tail) S (S r) rfl
  have B := scan_run r tail (Function.update S r 0) x h
  simp only [Function.update_self,Nat.zero_add,Function.update_idem] at B
  have H := (Steps.cons E A).thenDo B
  convert H using 1
  omega

#print axioms field_run
end ViramelisII.ReverseFieldTM2
