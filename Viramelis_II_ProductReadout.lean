module
public import Viramelis_II_EventPartition
public import Viramelis_II_ProductSeparation

@[expose] public section

open Set MeasureTheory

namespace ViramelisII.ProductReadout

open EventPartition PhysicalAlphabet QubitEffects

abbrev MeasurableEvent (Ω : Type*) [MeasurableSpace Ω] :=
  {s : Set Ω // MeasurableSet s}

/-- The measurable sets of an outcome space supply the operations used by
the finite partition of Stage 20. -/
def measurableEvents (Ω : Type) [MeasurableSpace Ω] : Events (MeasurableEvent Ω) where
  top := ⟨univ, MeasurableSet.univ⟩
  meet s t := ⟨s.val ∩ t.val, s.property.inter t.property⟩
  compl s := ⟨s.valᶜ, s.property.compl⟩
  sub s t := s.val ⊆ t.val
  trans h₁ h₂ := h₁.trans h₂
  refl _ := Subset.rfl
  left _ _ := inter_subset_left
  right _ _ := inter_subset_right

variable {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [Lean.Grind.OrderedRing R]

/-- For each local state, the associated probability law must agree with
its Born numerator on which events have probability zero. The same sharp
basis at each site then preserves all perfectly distinguished pairs. -/
theorem product_effects_replace (q : R) (hq : q * q + 2 * q = 1) (hp : 0 < q)
    {I : Type} [Fintype I] {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
    (E : ∀ i, MeasurableEvent (Ω i) → Effect R)
    (p : ∀ i, EffectEvents (measurableEvents (Ω i)) (E i))
    (μ : ∀ i, Bool → Bool → Measure (Ω i))
    [∀ i a c, IsProbabilityMeasure (μ i a c)]
    (null_iff : ∀ i (s : MeasurableEvent (Ω i)) a c,
      μ i a c s.val = 0 ↔ bornNumerator q (E i s) a c = 0) :
    ∃ b : I → Bool, ∀ a c a' c' : I → Bool,
      (Measure.pi (fun i => μ i (a i) (c i)) ⟂ₘ
        Measure.pi (fun i => μ i (a' i) (c' i))) →
      ¬ ∃ o, allows b a c o ∧ allows b a' c' o := by
  obtain ⟨b, hb⟩ := event_effects_replace q hq hp (fun i => measurableEvents (Ω i)) E p
    (fun _ {_ _} h => Subtype.ext (Set.inter_eq_right.mpr h))
  refine ⟨b, fun a c a' c' h => hb a c a' c' ?_⟩
  obtain ⟨i, s, hs, h₁, h₂⟩ := (ProductSeparation.singular_pi_iff _ _).mp h
  exact ⟨i, ⟨s, hs⟩, (null_iff i ⟨s, hs⟩ (a i) (c i)).mp h₁,
    (null_iff i ⟨sᶜ, hs.compl⟩ (a' i) (c' i)).mp h₂⟩

end ViramelisII.ProductReadout
