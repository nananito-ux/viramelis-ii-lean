module
public import Viramelis_II_RegistryRowEmitTM2

@[expose] public section
namespace ViramelisII.ForwardFieldTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA)
open FieldExtractTM2 (oneA zeroA field)
open ReverseFieldTM2 (mem)
variable {R : Type}

abbrev Idx := ReverseFieldTM2.Idx R
inductive Label (R : Type) | clear (r : R) | scan (r : R) | done (r : R) | bad
noncomputable instance [Fintype R] : Fintype (Label R) := derive_fintype% (Label R)
abbrev Stmt (R : Type) := Turing.TM2.Stmt (fun _ : ReverseFieldTM2.Idx R => Sym) (Label R) Vars
abbrev Cfg (R : Type) := Turing.TM2.Cfg (fun _ : ReverseFieldTM2.Idx R => Sym) (Label R) Vars
def jump (l : Label R) : Stmt R := .load (fun _ => blankVars) (.goto (fun _ => l))
def program : Label R → Stmt R
 | .clear r => .peek (.reg r) setA (.branch emptyA (jump (.scan r)) (.pop (.reg r) setA (jump (.clear r))))
 | .scan r => .pop .input setA (.branch oneA (.push (.reg r) (fun _ => .one) (jump (.scan r)))
      (.branch zeroA (jump (.done r)) (jump .bad)))
 | .done _ | .bad => .halt
def cfg (q : Label R) (inp : List Sym) (S : R → Nat) : Cfg R := ⟨some q,blankVars,mem inp S⟩
variable [DecidableEq R]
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

theorem scan_run (r : R) (tail : List Sym) (S : R → Nat) (x : Nat) :
    TR (x+1) (cfg (.scan r) (field x tail) S)
      (cfg (.done r) tail (Function.update S r (S r+x))) := by
  induction x generalizing S with
  | zero =>
    simp only [Nat.add_zero,Function.update_eq_self]
    exact Steps.cons (by simp [field,program,cfg,jump,setA,oneA,zeroA,blankVars]) (Steps.nil _)
  | succ x ih =>
    have E : Turing.TM2.step program (cfg (.scan r) (field (x+1) tail) S) =
      some (cfg (.scan r) (field x tail) (Function.update S r (S r+1))) := by
      rw [show field (x+1) tail = .one::field x tail by rfl]
      simp [program,cfg,jump,setA,oneA,blankVars,← List.replicate_succ]
    have H := Steps.cons E (ih (Function.update S r (S r+1)))
    simpa [Function.update_idem,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem field_run (r : R) (tail : List Sym) (S : R → Nat) (x : Nat) :
    TR (S r+x+2) (cfg (.clear r) (field x tail) S)
      (cfg (.done r) tail (Function.update S r x)) := by
  have A := clear_run r (field x tail) S (S r) rfl
  have B := scan_run r tail (Function.update S r 0) x
  simp only [Function.update_self,Nat.zero_add,Function.update_idem] at B
  have H := A.thenDo B
  convert H using 1
  omega

#print axioms field_run
end ViramelisII.ForwardFieldTM2
