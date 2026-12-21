module
public import Viramelis_II_ComplexCollective
public import Mathlib.Tactic.Abel

@[expose] public section

open scoped BigOperators ComplexOrder
open Matrix
namespace ViramelisII.ComplexCollective
open QubitEffects Collective CollectiveReadout

noncomputable def rankC {n : ℕ} (u : Vec ℝ n) : Matrix (Coord n) (Coord n) ℂ :=
  fun i j => (u i : ℂ) * (u j : ℂ)

theorem rankC_hermitian {n : ℕ} (u : Vec ℝ n) : (rankC u).IsHermitian := by
  change (rankC u)ᴴ = rankC u
  ext i j
  simp [rankC, Matrix.conjTranspose_apply, mul_comm]

theorem rankC_mul_entry {n : ℕ} (u v : Vec ℝ n) (i j : Coord n) :
    (rankC u * rankC v) i j =
      (u i : ℂ) * (v j : ℂ) * Complex.ofReal (inner n u v) := by
  simp only [Matrix.mul_apply, rankC, inner_eq_sum, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem rankC_mul_self {n : ℕ} (u : Vec ℝ n) (h : inner n u u = 1) :
    rankC u * rankC u = rankC u := by
  ext i j
  simp [rankC_mul_entry, h, rankC]

theorem rankC_mul_zero {n : ℕ} (u v : Vec ℝ n) (h : inner n u v = 0) :
    rankC u * rankC v = 0 := by
  ext i j
  simp [rankC_mul_entry, h]

theorem hermitian_idempotent_psd {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ)
    (hH : A.IsHermitian) (hP : A * A = A) : A.PosSemidef := by
  have hh : Aᴴ * A = A := by rw [hH.eq, hP]
  rw [← hh]
  exact Matrix.posSemidef_conjTranspose_mul_self A

noncomputable def projSum {M : Type} {n : ℕ} (ms : List M) (ψ : M → Vec ℝ n) :
    Matrix (Coord n) (Coord n) ℂ :=
  (ms.map (fun m => rankC (ψ m))).sum

theorem projSum_hermitian {M : Type} {n : ℕ} (ms : List M) (ψ : M → Vec ℝ n) :
    (projSum ms ψ).IsHermitian := by
  induction ms with
  | nil => exact Matrix.isHermitian_zero
  | cons m ms ih =>
    change (rankC (ψ m) + projSum ms ψ).IsHermitian
    exact (rankC_hermitian (ψ m)).add ih

theorem rankC_mul_projSum {M : Type} {n : ℕ} (ms : List M) (ψ : M → Vec ℝ n)
    (u : Vec ℝ n) (h : ∀ m ∈ ms, inner n u (ψ m) = 0) :
    rankC u * projSum ms ψ = 0 := by
  induction ms with
  | nil => change rankC u * 0 = 0; simp
  | cons m ms ih =>
    change rankC u * (rankC (ψ m) + projSum ms ψ) = 0
    rw [mul_add, rankC_mul_zero _ _ (h m (by simp)), ih (fun k hk => h k (by simp [hk])), add_zero]

theorem projSum_mul_rankC {M : Type} {n : ℕ} (ms : List M) (ψ : M → Vec ℝ n)
    (u : Vec ℝ n) (h : ∀ m ∈ ms, inner n (ψ m) u = 0) :
    projSum ms ψ * rankC u = 0 := by
  induction ms with
  | nil => change 0 * rankC u = 0; simp
  | cons m ms ih =>
    change (rankC (ψ m) + projSum ms ψ) * rankC u = 0
    rw [add_mul, rankC_mul_zero _ _ (h m (by simp)), ih (fun k hk => h k (by simp [hk])), add_zero]

theorem projSum_mul_self {M : Type} {n : ℕ} (ms : List M) (ψ : M → Vec ℝ n)
    (hn : ms.Nodup) (unit : ∀ m, inner n (ψ m) (ψ m) = 1)
    (orth : ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0) :
    projSum ms ψ * projSum ms ψ = projSum ms ψ := by
  induction ms with
  | nil => change (0 : Matrix (Coord n) (Coord n) ℂ) * 0 = 0; simp
  | cons m ms ih =>
    obtain ⟨hm, ht⟩ := List.nodup_cons.mp hn
    change (rankC (ψ m) + projSum ms ψ) * (rankC (ψ m) + projSum ms ψ) =
      rankC (ψ m) + projSum ms ψ
    rw [add_mul, mul_add, mul_add, rankC_mul_self _ (unit m),
      rankC_mul_projSum _ _ _ (fun k hk => orth m k (fun e => hm (e.symm ▸ hk))),
      projSum_mul_rankC _ _ _ (fun k hk => orth k m (fun e => hm (e ▸ hk))), ih ht]
    simp

theorem residual_psd {M : Type} {n : ℕ} (ms : List M) (ψ : M → Vec ℝ n)
    (hn : ms.Nodup) (unit : ∀ m, inner n (ψ m) (ψ m) = 1)
    (orth : ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0) :
    (1 - projSum ms ψ).PosSemidef := by
  apply hermitian_idempotent_psd
  · exact Matrix.isHermitian_one.sub (projSum_hermitian ms ψ)
  · rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, projSum_mul_self ms ψ hn unit orth, sub_self, sub_zero, one_mul]

theorem rankC_born {n : ℕ} (u v : Vec ℝ n) :
    ((star fun i => (v i : ℂ)) ⬝ᵥ (rankC u *ᵥ fun i => (v i : ℂ))).re =
      inner n v u * inner n v u := by
  rw [← born_agrees, inner_eq_sum]
  simp only [symQuad, add_self_div_two, quad, rankC, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

structure FiniteComplexJoint {M : Type} {n : ℕ} (ms : List M) (ψ : M → Vec ℝ n) where
  A : M → Matrix (Coord n) (Coord n) ℂ
  B : Matrix (Coord n) (Coord n) ℂ
  positive : ∀ m, (A m).PosSemidef
  rest_pos : B.PosSemidef
  complete : (ms.map A).sum + B = 1
  exact : ∀ m, ((star fun i => (ψ m i : ℂ)) ⬝ᵥ (A m *ᵥ fun i => (ψ m i : ℂ))).re = 1
  off : ∀ m k, m ≠ k →
    ((star fun i => (ψ k i : ℂ)) ⬝ᵥ (A m *ᵥ fun i => (ψ k i : ℂ))).re = 0

noncomputable def joint_of_orthogonal_complex {M : Type} {n : ℕ}
    (ms : List M) (ψ : M → Vec ℝ n) (hn : ms.Nodup)
    (unit : ∀ m, inner n (ψ m) (ψ m) = 1)
    (orth : ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0) :
    FiniteComplexJoint ms ψ where
  A m := rankC (ψ m)
  B := 1 - projSum ms ψ
  positive m := hermitian_idempotent_psd _ (rankC_hermitian _) (rankC_mul_self _ (unit m))
  rest_pos := residual_psd ms ψ hn unit orth
  complete := by change projSum ms ψ + (1 - projSum ms ψ) = 1; abel
  exact m := by simp only [rankC_born, unit, mul_one]
  off m k hne := by simp only [rankC_born, orth k m (Ne.symm hne), zero_mul]

theorem joint_iff_complex {M : Type} {n : ℕ} (ms : List M) (ψ : M → Vec ℝ n)
    (hn : ms.Nodup) (cover : ∀ m, m ∈ ms) (unit : ∀ m, inner n (ψ m) (ψ m) = 1) :
    Nonempty (FiniteComplexJoint ms ψ) ↔ ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0 :=
  ⟨fun ⟨j⟩ => complex_joint_orthogonal ms ψ j.A j.B cover j.positive j.rest_pos
    j.complete j.exact j.off unit,
   fun orth => ⟨joint_of_orthogonal_complex ms ψ hn unit orth⟩⟩

theorem graph_col_iff_complex {V J : Type} (H : HasNormalization ℝ) (q : ℝ)
    (root : V) (flags : List (V × V)) (js : List J) (left right : J → V × V)
    (ms : List (Message root flags)) (hn : ms.Nodup) (cover : ∀ m, m ∈ ms) :
    Nonempty (FiniteComplexJoint ms (fun m => normalizedGraphState H q js left right m.val)) ↔
      ∀ h, inKernel root flags h → h ≠ (fun _ => false) → doubleFlip left right js h := by
  rw [joint_iff_complex ms _ hn cover (fun m => normalized_unit H q js left right m.val)]
  rw [← joint_iff ms _ hn cover (fun m => normalized_unit H q js left right m.val)]
  exact graph_col_iff H q root flags js left right ms hn cover

#print axioms joint_of_orthogonal_complex
#print axioms joint_iff_complex
#print axioms graph_col_iff_complex

end ViramelisII.ComplexCollective
