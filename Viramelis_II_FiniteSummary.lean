module
public import Mathlib.MeasureTheory.Constructions.Pi
public import Viramelis_II_FiniteProductSingular

@[expose] public section

open MeasureTheory Set

namespace ViramelisII

/-- A common finite outcome alphabet simultaneously preserves the given
separations; one bit is enough for each listed pair. -/
theorem finite_summary_of_separators {X J : Type*} [MeasurableSpace X] [Fintype J]
    (S : J → Set X) (hS : ∀ j, MeasurableSet (S j)) :
    ∃ f : X → (J → Bool), Measurable f ∧
      ∀ (j : J) (μ ν : Measure X), μ (S j) = 0 → ν (S j)ᶜ = 0 →
        μ.map f ⟂ₘ ν.map f := by
  classical
  let f : X → (J → Bool) := fun x j => if x ∈ S j then true else false
  have hf : Measurable f := measurable_pi_iff.mpr fun j => by
    change Measurable ((S j).piecewise (fun _ => true) (fun _ => false))
    exact Measurable.piecewise (hS j) measurable_const measurable_const
  refine ⟨f, hf, ?_⟩
  intro j μ ν hμ hν
  let T : Set (J → Bool) := (fun z => z j) ⁻¹' ({true} : Set Bool)
  have hT : MeasurableSet T := (measurable_pi_apply j) (measurableSet_singleton true)
  have he : f ⁻¹' T = S j := by
    ext x
    by_cases h : x ∈ S j <;> simp [f, T, h]
  refine ⟨T, hT, ?_, ?_⟩
  · rw [Measure.map_apply hf hT, he]
    exact hμ
  · rw [Measure.map_apply hf hT.compl, Set.preimage_compl, he]
    exact hν

/-- There are six unordered pairs of different local labels. -/
abbrev Pair4 := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- A site with four local laws needs at most 64 possible outcome codes,
regardless of how many original outcomes it had. -/
theorem four_law_summary {X : Type*} [MeasurableSpace X] (μ : Fin 4 → Measure X) :
    ∃ f : X → (Pair4 → Bool), Measurable f ∧
      Fintype.card (Pair4 → Bool) = 64 ∧
      ∀ a b, a ≠ b → μ a ⟂ₘ μ b → (μ a).map f ⟂ₘ (μ b).map f := by
  classical
  have H (j : Pair4) : ∃ S : Set X, MeasurableSet S ∧
      (μ j.val.1 ⟂ₘ μ j.val.2 → μ j.val.1 S = 0 ∧ μ j.val.2 Sᶜ = 0) := by
    by_cases h : μ j.val.1 ⟂ₘ μ j.val.2
    · obtain ⟨S, hS, h1, h2⟩ := h
      exact ⟨S, hS, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, MeasurableSet.empty, fun e => (h e).elim⟩
  choose S hs hsep using H
  obtain ⟨f, hf, hkeep⟩ := finite_summary_of_separators S hs
  have cardPairs : Fintype.card Pair4 = 6 := by decide
  refine ⟨f, hf, ?_, ?_⟩
  · rw [Fintype.card_fun, cardPairs]
    decide
  · intro a b hab h
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · let j : Pair4 := ⟨(a,b),hlt⟩
      exact hkeep j _ _ (hsep j h).1 (hsep j h).2
    · let j : Pair4 := ⟨(b,a),hgt⟩
      exact (hkeep j _ _ (hsep j h.symm).1 (hsep j h.symm).2).symm

/-- For four local labels per coordinate, one common 64-code local
summary per site preserves every perfectly separated pair of words. -/
theorem four_law_product_summary (n : ℕ)
    {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : (i : Fin n) → Fin 4 → Measure (X i))
    [∀ i a, IsProbabilityMeasure (μ i a)] :
    ∃ (f : (i : Fin n) → X i → (Pair4 → Bool)), (∀ i, Measurable (f i)) ∧
      ∀ a b : Fin n → Fin 4,
        Measure.pi (fun i => μ i (a i)) ⟂ₘ Measure.pi (fun i => μ i (b i)) →
        Measure.pi (fun i => (μ i (a i)).map (f i)) ⟂ₘ
          Measure.pi (fun i => (μ i (b i)).map (f i)) := by
  classical
  choose f hf hcard hkeep using fun i => four_law_summary (μ i)
  refine ⟨f, hf, ?_⟩
  intro a b h
  obtain ⟨i, hi⟩ := finite_product_singular_factor n
    (fun i => μ i (a i)) (fun i => μ i (b i)) h
  have hn : a i ≠ b i := by
    intro e
    rw [e, Measure.MutuallySingular.self_iff] at hi
    have hz : μ i (b i) Set.univ = 0 := by simp [hi]
    exact one_ne_zero ((measure_univ (μ := μ i (b i))).symm.trans hz)
  let (i : Fin n) : IsProbabilityMeasure ((μ i (a i)).map (f i)) :=
    inferInstance
  let (i : Fin n) : IsProbabilityMeasure ((μ i (b i)).map (f i)) :=
    inferInstance
  exact (finite_product_singular_iff n _ _).mpr ⟨i, hkeep i (a i) (b i) hn hi⟩

#print axioms finite_summary_of_separators

#print axioms four_law_summary

#print axioms four_law_product_summary

end ViramelisII
