module
public import Viramelis_II_StraightLineTM2

@[expose] public section
namespace ViramelisII.StraightLineTM2
open FieldMachine (Sym)
variable {R : Type} [DecidableEq R]

def bound : Nat → Nat → Nat
 | 0,_ => 0
 | k+1,B => 2*B+3+bound k (2*B+1)

omit [DecidableEq R] in theorem bound_formula (k B : Nat) :
    bound k B + 2*(B+1) = 2^(k+1)*(B+1)+k := by
  induction k generalizing B with
  | zero => simp [bound]
  | succ k ih =>
    have H := ih (2*B+1)
    rw [bound,Nat.pow_succ]
    have E : 2^(k+1)*(2*B+1+1) = 2^(k+1)*2*(B+1) := by rw [Nat.mul_assoc]; congr 1
    rw [E] at H
    omega

theorem op_bound (op : Op R) (S : R → Nat) (out : List Sym) (B : Nat)
    (h : ∀ r,S r ≤ B) :
    (∀ r,(op.exec S out).1 r ≤ 2*B+1) ∧ (op.exec S out).2.2 ≤ 2*B+3 := by
  constructor
  · intro r
    cases op with
    | inc a => by_cases hr:r=a <;> simp [Op.exec,Function.update,hr] <;> have H := h r <;> have HA := h a <;> omega
    | clear a => by_cases hr:r=a <;> simp [Op.exec,Function.update,hr]; have H := h r; omega
    | copy a b => by_cases hr:r=b <;> simp [Op.exec,Function.update,hr] <;> have H := h r <;> have HA := h a <;> have HB := h b <;> omega
    | emit a => exact Nat.le_trans (h r) (by omega)
    | fence => exact Nat.le_trans (h r) (by omega)
  · cases op with
    | inc a => simp [Op.exec]
    | clear a => simp [Op.exec]; have H := h a; omega
    | copy a b => simp [Op.exec]; have H := h a; omega
    | emit a => simp [Op.exec]; have H := h a; omega
    | fence => simp [Op.exec]

theorem execute_bound (ops : List (Op R)) (S : R → Nat) (out : List Sym) (B : Nat) (h : ∀ r,S r ≤ B) :
    (execute ops S out).2.2 ≤ bound ops.length B := by
  induction ops generalizing S out B with
  | nil => simp [execute,bound]
  | cons op ops ih =>
    obtain ⟨A,C⟩ := op_bound op S out B h
    have H := ih (op.exec S out).1 (op.exec S out).2.1 (2*B+1) A
    simp only [execute,List.length_cons,bound]
    omega

#print axioms execute_bound
end ViramelisII.StraightLineTM2
