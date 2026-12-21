module
public import Viramelis_II_ComplexConverse
public import Mathlib.MeasureTheory.VectorMeasure.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

open Set MeasureTheory Matrix
open scoped ComplexOrder
namespace ViramelisII.ComplexCollective
open QubitEffects Collective CollectiveReadout

/-- Countably additive complex matrix effects for joint measurement outcomes. -/
structure JointEventPOVM (Ω : Type) [MeasurableSpace Ω] (n : ℕ) where
  operator : VectorMeasure Ω (Matrix (Coord n) (Coord n) ℂ)
  positive : ∀ s, (operator s).PosSemidef
  univ_eq_one : operator univ = 1

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M] [MeasurableSingletonClass M]
variable {n : ℕ}

theorem sum_decoder_effects (P : JointEventPOVM Ω n)
    (d : Ω → M) (hd : Measurable d) (ms : List M) (hn : ms.Nodup) :
    (ms.map (fun m => P.operator (d ⁻¹' {m}))).sum =
      P.operator (d ⁻¹' {x | x ∈ ms}) := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.nodup_cons] at hn
    have hm : MeasurableSet (d ⁻¹' ({m} : Set M)) := hd (measurableSet_singleton m)
    have hms : MeasurableSet (d ⁻¹' {x | x ∈ ms}) := by
      exact hd ((ms.finite_toSet).measurableSet)
    have hdis : Disjoint (d ⁻¹' ({m} : Set M)) (d ⁻¹' {x | x ∈ ms}) := by
      refine Set.disjoint_left.mpr ?_
      intro x hx hy
      have he : d x = m := hx
      exact hn.1 (he ▸ hy)
    have hset : d ⁻¹' {x | x ∈ m :: ms} =
        (d ⁻¹' ({m} : Set M)) ∪ (d ⁻¹' {x | x ∈ ms}) := by
      ext x
      simp
    rw [hset, P.operator.of_union hdis hm hms, List.map_cons, List.sum_cons, ih hn.2]

theorem decoder_off (P : JointEventPOVM Ω n) (d : Ω → M) (hd : Measurable d)
    (u : Vec ℝ n) (hu : inner n u u = 1) {m k : M} (hmk : m ≠ k)
    (hk : symQuad (P.operator (d ⁻¹' {k})) u u = 1) :
    symQuad (P.operator (d ⁻¹' {m})) u u = 0 := by
  let A := d ⁻¹' ({m} : Set M)
  let B := d ⁻¹' ({k} : Set M)
  have hA : MeasurableSet A := hd (measurableSet_singleton m)
  have hB : MeasurableSet B := hd (measurableSet_singleton k)
  have hAB : Disjoint A B := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hy
    exact hmk ((show d x = m from hx).symm.trans (show d x = k from hy))
  have htotal := P.operator.of_add_of_sdiff (hA.union hB) MeasurableSet.univ
    (Set.subset_univ (A ∪ B))
  rw [P.operator.of_union hAB hA hB, P.univ_eq_one] at htotal
  have hq := congrArg (fun Q => symQuad Q u u) htotal
  change symQuad (P.operator A + P.operator B + P.operator (univ \ (A ∪ B))) u u =
    symQuad 1 u u at hq
  rw [symQuad_add, symQuad_add, symQuad_one, hu] at hq
  change symQuad (P.operator B) u u = 1 at hk
  rw [hk] at hq
  have hnon := symQuad_nonneg (P.operator A) (P.positive A) u
  have hrest := symQuad_nonneg _ (P.positive (univ \ (A ∪ B))) u
  have hz : symQuad (P.operator A) u u + symQuad (P.operator (univ \ (A ∪ B))) u u = 0 := by
    exact add_right_cancel (show _ + (1 : ℝ) = 0 + 1 by
      rw [add_assoc, add_comm _ (1 : ℝ), ← add_assoc, zero_add]
      exact hq)
  exact le_antisymm ((le_add_of_nonneg_right hrest).trans_eq hz) hnon

/-- Group arbitrary measurable outcomes by decoded message. The decoder
is total, so there is no leftover effect. -/
noncomputable def groupJoint (P : JointEventPOVM Ω n) (d : Ω → M)
    (hd : Measurable d) (ms : List M) (hn : ms.Nodup) (cover : ∀ m, m ∈ ms)
    (ψ : M → Vec ℝ n) (unit : ∀ m, inner n (ψ m) (ψ m) = 1)
    (exactDecode : ∀ m, symQuad (P.operator (d ⁻¹' {m})) (ψ m) (ψ m) = 1) :
    FiniteComplexJoint ms ψ where
  A m := P.operator (d ⁻¹' {m})
  B := 0
  positive m := P.positive _
  rest_pos := Matrix.PosSemidef.zero
  complete := by
    rw [add_zero, sum_decoder_effects P d hd ms hn]
    have h : d ⁻¹' {x | x ∈ ms} = univ := Set.eq_univ_of_forall (fun x => cover (d x))
    rw [h, P.univ_eq_one]
  exact m := (born_agrees _ _).symm.trans (exactDecode m)
  off m k hne := (born_agrees _ _).symm.trans (decoder_off P d hd (ψ k) (unit k) hne (exactDecode k))

theorem event_graph_col_necessary {V J : Type} (H : HasNormalization ℝ) (q : ℝ)
    (root : V) (flags : List (V × V)) (js : List J) (left right : J → V × V)
    [MeasurableSpace (Message root flags)] [MeasurableSingletonClass (Message root flags)]
    (ms : List (Message root flags)) (hn : ms.Nodup) (cover : ∀ m, m ∈ ms)
    (P : JointEventPOVM Ω js.length) (d : Ω → Message root flags) (hd : Measurable d)
    (hexact : ∀ m, symQuad (P.operator (d ⁻¹' {m}))
      (normalizedGraphState H q js left right m.val)
      (normalizedGraphState H q js left right m.val) = 1) :
    ∀ h, inKernel root flags h → h ≠ (fun _ => false) → doubleFlip left right js h := by
  apply (graph_col_iff_complex H q root flags js left right ms hn cover).mp
  exact ⟨groupJoint P d hd ms hn cover _ (fun m => normalized_unit H q js left right m.val) hexact⟩

#print axioms groupJoint
#print axioms event_graph_col_necessary

end ViramelisII.ComplexCollective
