module
public import Viramelis_II_ProductReadout
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Set MeasureTheory Matrix
open scoped ComplexOrder ENNReal

namespace ViramelisII.BornMeasure

open EventPartition PhysicalAlphabet ProductReadout QubitEffects

abbrev QubitOperator := Matrix (Fin 2) (Fin 2) ℂ

/-- A countably additive positive operator-valued measure on a qubit. -/
structure QubitPOVM (Ω : Type) [MeasurableSpace Ω] where
  operator : VectorMeasure Ω QubitOperator
  positive : ∀ s, (operator s).PosSemidef
  univ_eq_one : operator univ = 1

noncomputable def parameter : ℝ := Real.sqrt 2 - 1

private theorem parameter_spec : 0 < parameter ∧ parameter * parameter + 2 * parameter = 1 :=
  sqrt_parameter (Real.sqrt 2) (Real.sqrt_pos.mpr (by norm_num))
    (Real.mul_self_sqrt (by norm_num))

private theorem denominator_pos : 0 < 2 * (parameter + 1) := by
  have h := parameter_spec.1
  positivity

theorem real_quadratic_nonneg (A : QubitOperator) (hA : A.PosSemidef) (x y : ℝ) :
    0 ≤ (A 0 0).re * x * x + 2 * (A 0 1).re * x * y + (A 1 1).re * y * y := by
  let v : Fin 2 → ℂ := ![(x : ℂ), (y : ℂ)]
  have h := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg v)).1
  have hsym : (A 1 0).re = (A 0 1).re := by
    simpa using congrArg Complex.re (hA.isHermitian.apply 0 1)
  simp [dotProduct, mulVec, Fin.sum_univ_two, v, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, hsym] at h
  convert h using 1
  ring

/-- The imaginary off-diagonal entry cancels on the article's real states. -/
noncomputable def QubitPOVM.effect {Ω : Type} [MeasurableSpace Ω]
    (P : QubitPOVM Ω) (s : MeasurableEvent Ω) : Effect ℝ :=
  ofQuadraticNonnegative ((P.operator s.val) 0 0).re ((P.operator s.val) 0 1).re
    ((P.operator s.val) 1 1).re (real_quadratic_nonneg _ (P.positive s.val))

namespace QubitPOVM

variable {Ω : Type} [MeasurableSpace Ω] (P : QubitPOVM Ω)

private theorem split (s t : MeasurableEvent Ω) :
    P.operator (s.val ∩ t.val) + P.operator (s.val ∩ t.valᶜ) = P.operator s.val := by
  have hs : s.val \ (s.val ∩ t.val) = s.val ∩ t.valᶜ := by
    ext z
    simp
  rw [← hs]
  exact P.operator.of_add_of_sdiff (s.property.inter t.property) s.property inter_subset_left

/-- Normalization and splitting follow from the operator measure. -/
theorem effectEvents : EffectEvents (measurableEvents Ω) P.effect where
  topA := by simp [effect, ofQuadraticNonnegative, measurableEvents, P.univ_eq_one]
  topB := by simp [effect, ofQuadraticNonnegative, measurableEvents, P.univ_eq_one]
  topD := by simp [effect, ofQuadraticNonnegative, measurableEvents, P.univ_eq_one]
  addA s t := congrArg (fun A : QubitOperator => (A 0 0).re) (P.split s t)
  addB s t := congrArg (fun A : QubitOperator => (A 0 1).re) (P.split s t)
  addD s t := congrArg (fun A : QubitOperator => (A 1 1).re) (P.split s t)

end QubitPOVM

/-- `Tr(ρE)` for the four states of Eq. (1), written as a real-linear
combination of the three contributing entries of the Hermitian effect. -/
noncomputable def bornFunctional (a c : Bool) : QubitOperator →+ ℝ where
  toFun A := ((A 0 0).re * ((parameter + 1) + signed ℝ c) +
    2 * (A 0 1).re * signed ℝ a + (A 1 1).re * ((parameter + 1) - signed ℝ c)) /
    (2 * (parameter + 1))
  map_zero' := by simp
  map_add' A B := by
    simp only [Matrix.add_apply, Complex.add_re, div_eq_mul_inv]
    ring

/-- Eq. (1) in the computational basis. -/
noncomputable def encodedDensity (a c : Bool) : QubitOperator :=
  let r := Real.sqrt 2
  let upper := (r + signed ℝ c) / (2 * r)
  let off := signed ℝ a / (2 * r)
  let lower := (r - signed ℝ c) / (2 * r)
  !![(upper : ℂ), (off : ℂ); (off : ℂ), (lower : ℂ)]

theorem bornFunctional_eq_trace (a c : Bool) (A : QubitOperator) (hA : A.IsHermitian) :
    bornFunctional a c A = (Matrix.trace (encodedDensity a c * A)).re := by
  let r := Real.sqrt 2
  let upper := (r + signed ℝ c) / (2 * r)
  let off := signed ℝ a / (2 * r)
  let lower := (r - signed ℝ c) / (2 * r)
  have htrace : (Matrix.trace (encodedDensity a c * A)).re =
      (upper * (A 0 0).re + off * (A 1 0).re) + (off * (A 0 1).re + lower * (A 1 1).re) := by
    change (Matrix.trace (!![(upper : ℂ), (off : ℂ); (off : ℂ), (lower : ℂ)] * A)).re = _
    simp [Matrix.trace, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Complex.add_re, Complex.mul_re]
  have hsym : (A 1 0).re = (A 0 1).re := by
    simpa using congrArg Complex.re (hA.apply 0 1)
  rw [htrace, hsym]
  simp [bornFunctional, parameter, r, upper, off, lower]
  ring

theorem continuous_bornFunctional (a c : Bool) : Continuous (bornFunctional a c) := by
  have hre (i j : Fin 2) : Continuous (fun A : QubitOperator => (A i j).re) :=
    Complex.continuous_re.comp (continuous_apply_apply i j)
  unfold bornFunctional
  change Continuous (fun A : QubitOperator => _ / (2 * (parameter + 1)))
  exact ((((hre 0 0).mul continuous_const).add
    ((continuous_const.mul (hre 0 1)).mul continuous_const)).add
    ((hre 1 1).mul continuous_const)).div_const _

namespace QubitPOVM

variable {Ω : Type} [MeasurableSpace Ω] (P : QubitPOVM Ω)

theorem bornFunctional_eq (s : MeasurableEvent Ω) (a c : Bool) :
    bornFunctional a c (P.operator s.val) =
      bornNumerator parameter (P.effect s) a c / (2 * (parameter + 1)) := rfl

theorem born_nonneg (s : MeasurableEvent Ω) (a c : Bool) :
    0 ≤ bornFunctional a c (P.operator s.val) := by
  rw [P.bornFunctional_eq]
  exact div_nonneg (EventPartition.born_nonnegative parameter parameter_spec.2 parameter_spec.1
    (P.effect s) a c) denominator_pos.le

/-- The scalar Born law is a Mathlib measure on the original outcome space. -/
noncomputable def bornMeasure (a c : Bool) : Measure Ω := by
  refine Measure.ofMeasurable (fun s _ => ENNReal.ofReal (bornFunctional a c (P.operator s))) ?_ ?_
  · simp
  · intro f hf hd
    have h := (P.operator.m_iUnion hf hd).map (bornFunctional a c) (continuous_bornFunctional a c)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => P.born_nonneg ⟨f i, hf i⟩ a c) h.summable]
    exact congrArg ENNReal.ofReal h.tsum_eq.symm

theorem bornMeasure_apply (a c : Bool) (s : MeasurableEvent Ω) :
    P.bornMeasure a c s.val =
      ENNReal.ofReal (bornNumerator parameter (P.effect s) a c / (2 * (parameter + 1))) := by
  rw [bornMeasure, Measure.ofMeasurable_apply _ s.property, P.bornFunctional_eq s a c]

theorem bornMeasure_real_eq_trace (a c : Bool) (s : MeasurableEvent Ω) :
    (P.bornMeasure a c).real s.val = (Matrix.trace (encodedDensity a c * P.operator s.val)).re := by
  rw [Measure.real_def, P.bornMeasure_apply, ← P.bornFunctional_eq,
    ENNReal.toReal_ofReal (P.born_nonneg s a c),
    bornFunctional_eq_trace a c _ (P.positive s.val).isHermitian]

instance (a c : Bool) : IsProbabilityMeasure (P.bornMeasure a c) := by
  constructor
  change P.bornMeasure a c (⟨univ, MeasurableSet.univ⟩ : MeasurableEvent Ω).val = 1
  rw [P.bornMeasure_apply]
  have h : bornNumerator parameter (P.effect ⟨univ, MeasurableSet.univ⟩) a c =
      2 * (parameter + 1) := by
    simp [bornNumerator, effect, ofQuadraticNonnegative, P.univ_eq_one]
    ring
  rw [h, div_self (ne_of_gt denominator_pos), ENNReal.ofReal_one]

/-- The zero-event compatibility used in Stage 21 is now a theorem. -/
theorem bornMeasure_null_iff (s : MeasurableEvent Ω) (a c : Bool) :
    P.bornMeasure a c s.val = 0 ↔ bornNumerator parameter (P.effect s) a c = 0 := by
  rw [P.bornMeasure_apply, ENNReal.ofReal_eq_zero, div_le_iff₀ denominator_pos, zero_mul]
  exact ⟨fun h => le_antisymm h (EventPartition.born_nonnegative parameter parameter_spec.2
    parameter_spec.1 (P.effect s) a c), fun h => h.le⟩

end QubitPOVM

variable {I : Type} [Fintype I] {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]

noncomputable def productBornMeasure (P : ∀ i, QubitPOVM (Ω i))
    (a c : I → Bool) : Measure (∀ i, Ω i) :=
  Measure.pi (fun i => (P i).bornMeasure (a i) (c i))

/-- Fixed sharp local bases preserve every perfect separation made by the
given family of local POVMs. The probabilities are constructed above. -/
theorem sharp_bases_preserve (P : ∀ i, QubitPOVM (Ω i)) :
    ∃ b : I → Bool, ∀ a c a' c' : I → Bool,
      (productBornMeasure P a c ⟂ₘ productBornMeasure P a' c') →
      ¬ ∃ o, allows b a c o ∧ allows b a' c' o :=
  product_effects_replace parameter parameter_spec.2 parameter_spec.1
    (fun i => (P i).effect) (fun i => (P i).effectEvents)
    (fun i => (P i).bornMeasure) (fun i => (P i).bornMeasure_null_iff)

/-- A probability-one decoder for the original local POVMs implies an
exact decoder with fixed sharp bases for the same encoded messages. -/
theorem sharp_decoder_of_perfect_decoder {M : Type} [Nonempty M] [MeasurableSpace M]
    [MeasurableSingletonClass M] (P : ∀ i, QubitPOVM (Ω i)) (a c : M → I → Bool)
    (d : (∀ i, Ω i) → M) (hd : Measurable d)
    (hperfect : ∀ m, productBornMeasure P (a m) (c m) (d ⁻¹' {m})ᶜ = 0) :
    ∃ (b : I → Bool) (decode : (I → Bool) → M),
      ∀ m o, allows b (a m) (c m) o → decode o = m := by
  obtain ⟨b, hb⟩ := sharp_bases_preserve P
  refine ⟨b, (decoder_iff (fun m o => allows b (a m) (c m) o)).mpr ?_⟩
  intro m m' hne
  apply hb
  refine ⟨d ⁻¹' {m'}, hd (measurableSet_singleton m'), ?_, hperfect m'⟩
  apply measure_mono_null _ (hperfect m)
  intro o ho hm
  exact hne ((Set.mem_singleton_iff.mp hm).symm.trans (Set.mem_singleton_iff.mp ho))

end ViramelisII.BornMeasure
