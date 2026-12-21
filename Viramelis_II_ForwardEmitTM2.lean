module
public import Viramelis_II_UnaryProgramTM2
public import Viramelis_II_FieldExtractTM2

@[expose] public section
namespace ViramelisII.ForwardEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA)
open UnaryProgramTM2 (Idx mem)
open FieldExtractTM2 (field)
variable {R : Type}

inductive Label (R : Type) | start (r : R) | drain (r : R) | restore (r : R) | done (r : R)
noncomputable instance [Fintype R] : Fintype (Label R) := derive_fintype% (Label R)
abbrev Stmt (R : Type) := Turing.TM2.Stmt (fun _ : Idx R => Sym) (Label R) Vars
abbrev Cfg (R : Type) := Turing.TM2.Cfg (fun _ : Idx R => Sym) (Label R) Vars
def jump (l : Label R) : Stmt R := .load (fun _ => blankVars) (.goto (fun _ => l))
def program : Label R → Stmt R
 | .start r => .push .output (fun _ => .zero) (jump (.drain r))
 | .drain r => .peek (.reg r) setA (.branch emptyA (jump (.restore r))
    (.pop (.reg r) setA (.push .scratch Vars.a (.push .output Vars.a (jump (.drain r))))))
 | .restore r => .peek .scratch setA (.branch emptyA (jump (.done r))
    (.pop .scratch setA (.push (.reg r) Vars.a (jump (.restore r)))))
 | .done _ => .halt
def cfg (q : Label R) (S : R→Nat) (scratch : Nat) (out : List Sym) : Cfg R :=
 ⟨some q,blankVars,mem S scratch out⟩
variable [DecidableEq R]
abbrev TR (t : Nat) (a b : Cfg R) := Steps (Turing.TM2.step program) t a b

theorem drain_run (r : R) (S : R→Nat) (x s : Nat) (out : List Sym) (h : S r=x) :
    TR (x+1) (cfg (.drain r) S s out)
      (cfg (.restore r) (Function.update S r 0) (s+x) (List.replicate x .one++out)) := by
  induction x generalizing S s out with
  | zero =>
    have e : Function.update S r 0=S := by rw [← h,Function.update_eq_self]
    rw [e]
    exact Steps.cons (by simp [program,cfg,jump,setA,emptyA,blankVars,h]) (Steps.nil _)
  | succ x ih =>
    have E : Turing.TM2.step program (cfg (.drain r) S s out) =
        some (cfg (.drain r) (Function.update S r x) (s+1) (.one::out)) := by simp [program,cfg,jump,setA,emptyA,blankVars,h,← List.replicate_succ]
    have H := Steps.cons E (ih (Function.update S r x) (s+1) (.one::out) (by simp))
    simpa [Function.update_idem,List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem restore_run (r : R) (S : R→Nat) (s : Nat) (out : List Sym) :
    TR (s+1) (cfg (.restore r) S s out)
      (cfg (.done r) (Function.update S r (S r+s)) 0 out) := by
  induction s generalizing S with
  | zero =>
    simpa [Function.update_eq_self] using Steps.cons
      (show Turing.TM2.step program (cfg (.restore r) S 0 out)=some (cfg (.done r) S 0 out) by simp [program,cfg,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | succ s ih =>
    have E : Turing.TM2.step program (cfg (.restore r) S (s+1) out) =
        some (cfg (.restore r) (Function.update S r (S r+1)) s out) := by simp [program,cfg,jump,setA,emptyA,blankVars,← List.replicate_succ]
    have H := Steps.cons E (ih (Function.update S r (S r+1)))
    simpa [Function.update_idem,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem field_run (r : R) (S : R→Nat) (out : List Sym) :
    TR (2*S r+3) (cfg (.start r) S 0 out) (cfg (.done r) S 0 (field (S r) out)) := by
  have E : Turing.TM2.step program (cfg (.start r) S 0 out) =
    some (cfg (.drain r) S 0 (.zero::out)) := by simp [program,cfg,jump]
  have A := Steps.cons E (drain_run r S (S r) 0 (.zero::out) rfl)
  simp only [Nat.zero_add] at A
  have B := restore_run r (Function.update S r 0) (S r) (List.replicate (S r) .one++ .zero::out)
  simp only [Function.update_self,Nat.zero_add,Function.update_idem,Function.update_eq_self] at B
  have H := A.thenDo B
  convert H using 1 <;> first | rfl | omega

#print axioms field_run
end ViramelisII.ForwardEmitTM2
