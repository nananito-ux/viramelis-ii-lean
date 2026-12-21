module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Viramelis_II_ProductSingular

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

universe u
namespace ViramelisII

theorem finite_product_singular_factor (n : ℕ)
    {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (μ ν : (i : Fin n) → Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (h : Measure.pi μ ⟂ₘ Measure.pi ν) :
    ∃ i, μ i ⟂ₘ ν i := by
  induction n with
  | zero =>
    have e : μ = ν := funext fun i => Fin.elim0 i
    rw [e, Measure.MutuallySingular.self_iff] at h
    have hz : Measure.pi ν Set.univ = 0 := by simp [h]
    rw [Measure.pi_empty_univ] at hz
    exact (one_ne_zero hz).elim
  | succ n ih =>
    let i : Fin (n + 1) := 0
    let e := MeasurableEquiv.piFinSuccAbove X i
    have hm := (measurePreserving_piFinSuccAbove μ i).map_eq
    have hn := (measurePreserving_piFinSuccAbove ν i).map_eq
    have he := e.measurableEmbedding.mutuallySingular_map h
    change (Measure.pi μ).map e ⟂ₘ (Measure.pi ν).map e at he
    rw [hm, hn] at he
    rcases singular_factor_of_prod_singular _ _ _ _ he with h₀ | htail
    · exact ⟨i, h₀⟩
    · obtain ⟨j, hj⟩ := ih (fun j => μ (i.succAbove j))
        (fun j => ν (i.succAbove j)) htail
      exact ⟨i.succAbove j, hj⟩

theorem finite_product_singular_iff (n : ℕ)
    {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (μ ν : (i : Fin n) → Measure (X i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] :
    Measure.pi μ ⟂ₘ Measure.pi ν ↔ ∃ i, μ i ⟂ₘ ν i := by
  refine ⟨finite_product_singular_factor n μ ν, ?_⟩
  rintro ⟨i, ⟨s, hs, hμ, hν⟩⟩
  refine ⟨Function.eval i ⁻¹' s, (measurable_pi_apply i) hs, ?_, ?_⟩
  · exact Measure.pi_eval_preimage_null μ hμ
  · rw [← Set.preimage_compl]
    exact Measure.pi_eval_preimage_null ν hν

#print axioms finite_product_singular_factor
#print axioms finite_product_singular_iff

end ViramelisII
