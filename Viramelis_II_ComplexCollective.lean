module
public import Viramelis_II_CollectiveReadout
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
namespace ViramelisII.ComplexCollective
open QubitEffects Collective CollectiveReadout

instance coordFintype (n : ℕ) : Fintype (Coord n) := by
  induction n with
  | zero => change Fintype Unit; infer_instance
  | succ n ih => change Fintype (Bool × Coord n); infer_instance

instance coordDecEq (n : ℕ) : DecidableEq (Coord n) := by
  induction n with
  | zero => change DecidableEq Unit; infer_instance
  | succ n ih => change DecidableEq (Bool × Coord n); infer_instance

theorem inner_eq_sum (n : ℕ) (u v : Vec ℝ n) :
    inner n u v = ∑ i, u i * v i := by
  induction n with
  | zero =>
    change u () * v () = ∑ i : Unit, u i * v i
    simp
  | succ n ih =>
    rw [inner, ih, ih]
    change _ = ∑ i : Bool × Coord n, u i * v i
    rw [Fintype.sum_prod_type]
    simp [Fintype.univ_bool, add_comm]

noncomputable def quad {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (u v : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, u i * (A i j).re * v j

noncomputable def symQuad {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (u v : ι → ℝ) : ℝ :=
  (quad A u v + quad A v u) / 2

theorem born_agrees {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (u : ι → ℝ) :
    symQuad A u u =
      ((star fun i => (u i : ℂ)) ⬝ᵥ (A *ᵥ fun i => (u i : ℂ))).re := by
  have hstar : (star (fun i => (u i : ℂ))) = (fun i => (u i : ℂ)) := by
    funext i
    change star (u i : ℂ) = _
    simp
  rw [hstar]
  simp only [symQuad, add_self_div_two, quad, dotProduct, Matrix.mulVec, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul,
    sub_zero, Finset.mul_sum, mul_assoc]

theorem symQuad_nonneg {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (hA : A.PosSemidef)
    (u : ι → ℝ) : 0 ≤ symQuad A u u := by
  rw [born_agrees]
  exact (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg fun i => (u i : ℂ))).1

theorem symQuad_expand {n : ℕ} (A : Matrix (Coord n) (Coord n) ℂ)
    (u v : Vec ℝ n) (x y : ℝ) :
    symQuad A (combo u v x y) (combo u v x y) =
      symQuad A u u*x*x+2*symQuad A u v*x*y+symQuad A v v*y*y := by
  unfold symQuad quad combo
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem symQuad_add {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) (u v : ι → ℝ) :
    symQuad (A + B) u v = symQuad A u v + symQuad B u v := by
  simp only [symQuad, quad, Matrix.add_apply, Complex.add_re, mul_add, add_mul,
    Finset.sum_add_distrib]
  ring

theorem symQuad_zero {ι : Type} [Fintype ι] (u v : ι → ℝ) :
    symQuad (0 : Matrix ι ι ℂ) u v = 0 := by
  simp [symQuad, quad]

theorem symQuad_one {n : ℕ} (u : Vec ℝ n) :
    symQuad (1 : Matrix (Coord n) (Coord n) ℂ) u u = inner n u u := by
  rw [born_agrees, inner_eq_sum, Matrix.one_mulVec]
  simp [dotProduct, Complex.re_sum, Complex.mul_re]

theorem symQuad_sumOf {ι M : Type} [Fintype ι] (ms : List M)
    (A : M → Matrix ι ι ℂ) (u v : ι → ℝ) :
    symQuad ((ms.map A).sum) u v = sumOf ms (fun m => symQuad (A m) u v) := by
  induction ms with
  | nil => exact symQuad_zero u v
  | cons m ms ih =>
    change symQuad (A m + (ms.map A).sum) u v = symQuad (A m) u v + sumOf ms (fun k => symQuad (A k) u v)
    rw [symQuad_add, ih]

/-- Group the outcomes of a finite complex joint POVM by decoded message,
with one unused residual effect. Restricting it to the real states
retains positivity, total probability, and every exact decoding equation. -/
noncomputable def realJointOfComplex {M : Type} {n : ℕ}
    (ms : List M) (ψ : M → Vec ℝ n)
    (A : M → Matrix (Coord n) (Coord n) ℂ) (B : Matrix (Coord n) (Coord n) ℂ)
    (cover : ∀ m, m ∈ ms) (hA : ∀ m, (A m).PosSemidef) (hB : B.PosSemidef)
    (htotal : (ms.map A).sum + B = 1)
    (hexact : ∀ m, ((star fun i => (ψ m i : ℂ)) ⬝ᵥ (A m *ᵥ fun i => (ψ m i : ℂ))).re = 1)
    (hoff : ∀ m k, m ≠ k →
      ((star fun i => (ψ k i : ℂ)) ⬝ᵥ (A m *ᵥ fun i => (ψ k i : ℂ))).re = 0) :
    Joint ms ψ where
  E m := symQuad (A m)
  rest u := symQuad B u u
  positive m := symQuad_nonneg _ (hA m)
  contains := cover
  rest_pos := symQuad_nonneg _ hB
  total u := by rw [← symQuad_sumOf, ← symQuad_add, htotal, symQuad_one]
  expand m := symQuad_expand (A m)
  exact m := (born_agrees _ _).trans (hexact m)
  off m k hne := (born_agrees _ _).trans (hoff m k hne)

/-- In particular, a finite joint complex POVM that exactly identifies
the unit real vectors can only exist when they are pairwise orthogonal. -/
theorem complex_joint_orthogonal {M : Type} {n : ℕ}
    (ms : List M) (ψ : M → Vec ℝ n)
    (A : M → Matrix (Coord n) (Coord n) ℂ) (B : Matrix (Coord n) (Coord n) ℂ)
    (cover : ∀ m, m ∈ ms) (hA : ∀ m, (A m).PosSemidef) (hB : B.PosSemidef)
    (htotal : (ms.map A).sum + B = 1)
    (hexact : ∀ m, ((star fun i => (ψ m i : ℂ)) ⬝ᵥ (A m *ᵥ fun i => (ψ m i : ℂ))).re = 1)
    (hoff : ∀ m k, m ≠ k →
      ((star fun i => (ψ k i : ℂ)) ⬝ᵥ (A m *ᵥ fun i => (ψ k i : ℂ))).re = 0)
    (unit : ∀ m, inner n (ψ m) (ψ m) = 1) :
    ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0 :=
  joint_orthogonal (realJointOfComplex ms ψ A B cover hA hB htotal hexact hoff) unit

#print axioms born_agrees
#print axioms realJointOfComplex

#print axioms complex_joint_orthogonal

end ViramelisII.ComplexCollective
