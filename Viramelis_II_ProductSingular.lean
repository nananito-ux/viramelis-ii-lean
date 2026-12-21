module
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.MutuallySingular

public section
open Set MeasureTheory
namespace ViramelisII

/-- If two laws for a pair of independent observations are perfectly
distinguishable, then one coordinate already has singular laws. -/
theorem singular_factor_of_prod_singular {A B : Type*}
    [MeasurableSpace A] [MeasurableSpace B]
    (μ μ' : Measure A) (ν ν' : Measure B) [SFinite ν] [SFinite ν']
    (h : μ.prod ν ⟂ₘ μ'.prod ν') : μ ⟂ₘ μ' ∨ ν ⟂ₘ ν' := by
  obtain ⟨s, hs, h₁, h₂⟩ := h
  let L : Set A := {x | ν (Prod.mk x ⁻¹' s) = 0}
  let R : Set A := {x | ν' (Prod.mk x ⁻¹' sᶜ) = 0}
  have hL : μ Lᶜ = 0 := (Measure.measure_prod_null hs).mp h₁
  have hR : μ' Rᶜ = 0 := (Measure.measure_prod_null hs.compl).mp h₂
  classical
  by_cases hx : (L ∩ R).Nonempty
  · obtain ⟨x, ⟨hl, hr⟩⟩ := hx
    exact Or.inr ⟨Prod.mk x ⁻¹' s, measurable_prodMk_left hs, hl, hr⟩
  · left
    apply Measure.MutuallySingular.mk hL hR
    intro x _
    by_cases hl : x ∈ L
    · exact Or.inr (fun hr => hx ⟨x, hl, hr⟩)
    · exact Or.inl hl

#print axioms singular_factor_of_prod_singular
end ViramelisII
