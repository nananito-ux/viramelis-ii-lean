module
public import Viramelis_II_VariableFrameTM2

@[expose] public section
namespace ViramelisII.TM2StackBound
open Controller (Steps)
open Turing.TM2
open FieldMachine (Sym)

variable {K Q V : Type} [DecidableEq K]
abbrev Stmt (K Q V : Type) := Turing.TM2.Stmt (fun _ : K=>Sym) Q V
abbrev Cfg (K Q V : Type) := Turing.TM2.Cfg (fun _ : K=>Sym) Q V

def pushBound : Stmt K Q V→Nat
 | .push _ _ q => pushBound q+1
 | .peek _ _ q => pushBound q
 | .pop _ _ q => pushBound q
 | .load _ q => pushBound q
 | .branch _ q r => max (pushBound q) (pushBound r)
 | .goto _ | .halt => 0

theorem aux_bound (q : Stmt K Q V) (v : V) (S : K→List Sym) (i : K) :
    ((stepAux q v S).stk i).length≤(S i).length+pushBound q := by
  induction q generalizing v S with
  | push k f q ih =>
    have H := ih v (Function.update S k (f v::S k))
    simp only [stepAux,pushBound]
    by_cases h : i=k
    · subst i; simp at H; omega
    · simp [Function.update,h] at H; omega
  | peek k f q ih =>
    simpa [stepAux,pushBound] using ih (f v (S k).head?) S
  | pop k f q ih =>
    have H := ih (f v (S k).head?) (Function.update S k (S k).tail)
    simp only [stepAux,pushBound]
    by_cases h : i=k
    · subst i; simp at H
      have ht : (S k).tail.length≤(S k).length := by simp
      omega
    · simpa [Function.update,h] using H
  | load f q ih =>
    simpa [stepAux,pushBound] using ih (f v) S
  | branch f q r ihQ ihR =>
    cases h:f v
    · have H := ihR v S
      simp only [stepAux,h,Bool.cond_false,pushBound]
      have hmax := Nat.le_max_right (pushBound q) (pushBound r)
      omega
    · have H := ihQ v S
      simp only [stepAux,h,Bool.cond_true,pushBound]
      have hmax := Nat.le_max_left (pushBound q) (pushBound r)
      omega
  | goto f => simp [stepAux,pushBound]
  | halt => simp [stepAux,pushBound]

variable [Fintype Q]
noncomputable def maxPush (M : Q→Stmt K Q V) : Nat := Finset.univ.sup (fun q=>pushBound (M q))
omit [DecidableEq K] in
theorem push_le (M : Q→Stmt K Q V) (q : Q) : pushBound (M q)≤maxPush M :=
  Finset.le_sup (f:=fun q=>pushBound (M q)) (Finset.mem_univ q)
theorem step_bound (M : Q→Stmt K Q V) (a b : Cfg K Q V) (h : step M a=some b) (i : K) :
    (b.stk i).length≤(a.stk i).length+maxPush M := by
  rcases a with ⟨l,v,S⟩
  cases l with
  | none => simp [step] at h
  | some q =>
    have E : b=stepAux (M q) v S := (Option.some.inj h).symm
    subst b
    have H := aux_bound (M q) v S i
    have I := push_le M q
    exact Nat.le_trans H (Nat.add_le_add_left I _)
theorem trace_bound (M : Q→Stmt K Q V) {a b : Cfg K Q V} {t : Nat} (H : Steps (step M) t a b)
    (i : K) : (b.stk i).length≤(a.stk i).length+maxPush M*t := by
  induction H with
  | nil => simp
  | @cons n a c b h _ ih =>
    have E := step_bound M a c h i
    rw [Nat.mul_succ]
    omega
#print axioms trace_bound
end ViramelisII.TM2StackBound
