module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.MutuallySingular

@[expose] public section

open Set MeasureTheory

namespace ViramelisII.ProductSeparation

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A measurable separator for two product laws separates either the first
coordinate or, on a suitable section, the second coordinate. -/
theorem singular_prod_elim
    {μ ν : Measure X} {ρ σ : Measure Y} [SFinite ρ] [SFinite σ]
    (h : μ.prod ρ ⟂ₘ ν.prod σ) : μ ⟂ₘ ν ∨ ρ ⟂ₘ σ := by
  classical
  obtain ⟨s, hs, hμ, hν⟩ := h
  rw [Measure.prod_apply hs, lintegral_eq_zero_iff (measurable_measure_prodMk_left hs)] at hμ
  rw [Measure.prod_apply hs.compl,
    lintegral_eq_zero_iff (measurable_measure_prodMk_left hs.compl)] at hν
  let A : Set X := {x | ρ (Prod.mk x ⁻¹' s) = 0}
  have hA : MeasurableSet A :=
    measurable_measure_prodMk_left (ν := ρ) hs (measurableSet_singleton 0)
  have hμA : μ Aᶜ = 0 := ae_iff.mp hμ
  by_cases hsection : ∃ x ∈ A, σ (Prod.mk x ⁻¹' sᶜ) = 0
  · obtain ⟨x, hx, hx'⟩ := hsection
    exact Or.inr ⟨Prod.mk x ⁻¹' s, measurable_prodMk_left hs, hx, hx'⟩
  · have hνA : ν A = 0 := by
      have hnot : ∀ᵐ x ∂ν, x ∉ A := by
        filter_upwards [hν] with x hx hxA
        exact hsection ⟨x, hxA, hx⟩
      simpa only [ae_iff, not_not, Set.ofPred_mem_eq] using hnot
    exact Or.inl ⟨Aᶜ, hA.compl, hμA, by simpa only [compl_compl] using hνA⟩

/-- For finitely many, possibly different, measurable outcome spaces,
mutual singularity of the product probability laws occurs in a coordinate. -/
theorem singular_pi_fin_elim {n : ℕ} {Ω : Fin n → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (h : Measure.pi μ ⟂ₘ Measure.pi ν) : ∃ i, μ i ⟂ₘ ν i := by
  induction n with
  | zero =>
      have hμν : Measure.pi μ = Measure.pi ν := by
        apply Measure.pi_eq
        intro s _
        simp
      rw [← hμν, Measure.MutuallySingular.self_iff] at h
      have huniv : Measure.pi μ univ = 1 := measure_univ
      rw [h] at huniv
      simp at huniv
  | succ n ih =>
      let head : Fin (n + 1) := 0
      let e := MeasurableEquiv.piFinSuccAbove Ω head
      have hm := (measurePreserving_piFinSuccAbove μ head).map_eq
      have hn := (measurePreserving_piFinSuccAbove ν head).map_eq
      have hp := e.measurableEmbedding.mutuallySingular_map h
      change (Measure.pi μ).map e = _ at hm
      change (Measure.pi ν).map e = _ at hn
      rw [hm, hn] at hp
      rcases singular_prod_elim hp with hhead | htail
      · exact ⟨head, hhead⟩
      · obtain ⟨i, hi⟩ := ih (fun i => μ (head.succAbove i))
          (fun i => ν (head.succAbove i)) htail
        exact ⟨head.succAbove i, hi⟩

/-- A local separator extends to a cylinder in the entire outcome space. -/
theorem singular_pi_iff {I : Type*} [Fintype I] {Ω : I → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    Measure.pi μ ⟂ₘ Measure.pi ν ↔ ∃ i, μ i ⟂ₘ ν i := by
  classical
  constructor
  · intro h
    let e := (Fintype.equivFin I).symm
    let reindex := MeasurableEquiv.piCongrLeft Ω e
    have hm := (MeasurePreserving.symm reindex (measurePreserving_piCongrLeft μ e)).map_eq
    have hn := (MeasurePreserving.symm reindex (measurePreserving_piCongrLeft ν e)).map_eq
    have hp := reindex.symm.measurableEmbedding.mutuallySingular_map h
    rw [hm, hn] at hp
    obtain ⟨i, hi⟩ := singular_pi_fin_elim (fun i => μ (e i)) (fun i => ν (e i)) hp
    exact ⟨e i, hi⟩
  · rintro ⟨i, s, hs, hμ, hν⟩
    have hm := measurePreserving_eval μ i
    have hn := measurePreserving_eval ν i
    refine ⟨Function.eval i ⁻¹' s, hm.measurable hs, ?_, ?_⟩
    · rwa [← Measure.map_apply hm.measurable hs, hm.map_eq]
    · rw [← Set.preimage_compl, ← Measure.map_apply hn.measurable hs.compl, hn.map_eq]
      exact hν

end ViramelisII.ProductSeparation
