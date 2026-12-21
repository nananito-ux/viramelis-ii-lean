module
public import Std

@[expose] public section

/-!
VIRAMELIS II, Viktor Diakin, Hexagon 2611.01068v1, Lemma 2.
This file formalizes the two-outcome support model *after* reduction to the
two sharp bases. It does not formalize POVMs, the reduction from quantum
instruments, or the complexity-completeness claims of Theorem 1.
-/
namespace ViramelisII

/-- Abstract support rule: in the matching basis the result equals the
first encoded bit; in the other basis either result is possible. -/
def siteAllows (basis a c out : Bool) : Prop :=
  basis = Bool.xor a c → out = a

theorem site_no_common_iff (b a c a' c' : Bool) :
    (¬ ∃ o : Bool, siteAllows b a c o ∧ siteAllows b a' c' o) ↔
      a ≠ a' ∧ c ≠ c' ∧ b = Bool.xor a c := by
  cases b <;> cases a <;> cases c <;> cases a' <;> cases c' <;>
    simp [siteAllows, Bool.xor]

/-- Joint support for a fixed setting, with no restriction on the index type. -/
def allows {ι : Type} (b a c o : ι → Bool) : Prop :=
  ∀ j, siteAllows (b j) (a j) (c j) (o j)

/-- Disjoint joint supports are equivalent to separation at some site. -/
theorem product_no_common_iff {ι : Type} (b a c a' c' : ι → Bool) :
    (¬ ∃ o, allows b a c o ∧ allows b a' c' o) ↔
      ∃ j, a j ≠ a' j ∧ c j ≠ c' j ∧ b j = Bool.xor (a j) (c j) := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro hnone
    have common (j : ι) : ∃ o : Bool,
        siteAllows (b j) (a j) (c j) o ∧ siteAllows (b j) (a' j) (c' j) o := by
      apply Classical.byContradiction
      intro h
      exact hnone ⟨j, (site_no_common_iff (b j) (a j) (c j) (a' j) (c' j)).mp h⟩
    exact hn ⟨fun j => Classical.choose (common j),
      fun j => (Classical.choose_spec (common j)).1,
      fun j => (Classical.choose_spec (common j)).2⟩
  · rintro ⟨j, hj⟩ ⟨o, ho, ho'⟩
    exact (site_no_common_iff (b j) (a j) (c j) (a' j) (c' j)).mpr hj
      ⟨o j, ho j, ho' j⟩

theorem xor_changes_iff (a h : Bool) : (a ≠ Bool.xor a h) ↔ h = true := by
  cases a <;> cases h <;> decide

/-- Finite-basis part of Eq. (2), given the encoded difference at each site.
For the article's edge-parity forms this difference is the encoding of h. -/
theorem difference_form {ι : Type} (b a c h₁ h₂ : ι → Bool) :
    (¬ ∃ o, allows b a c o ∧
      allows b (fun j => Bool.xor (a j) (h₁ j)) (fun j => Bool.xor (c j) (h₂ j)) o) ↔
      ∃ j, h₁ j = true ∧ h₂ j = true ∧ b j = Bool.xor (a j) (c j) := by
  rw [product_no_common_iff]
  simp only [xor_changes_iff]

/-- Parity carried by an edge in the paper's rooted-bit representation. -/
def edgeParity {V : Type} (x : V → Bool) (e : V × V) : Bool :=
  Bool.xor (x e.1) (x e.2)

theorem edgeParity_add {V : Type} (u h : V → Bool) (e : V × V) :
    edgeParity (fun v => Bool.xor (u v) (h v)) e =
    Bool.xor (edgeParity u e) (edgeParity h e) := by
  change Bool.xor (Bool.xor (u e.1) (h e.1)) (Bool.xor (u e.2) (h e.2)) =
    Bool.xor (Bool.xor (u e.1) (u e.2)) (Bool.xor (h e.1) (h e.2))
  generalize u e.1 = a
  generalize u e.2 = b
  generalize h e.1 = c
  generalize h e.2 = d
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Eq. (2) at a given pair u, u XOR h, with the bits obtained from actual
edge pairs. Repeated edges and loops are allowed by the theorem. Flags and
the gauge restrict which u and h are admissible, not this equivalence. -/
theorem graph_pair_separation {V ι : Type} (left right : ι → V × V)
    (b : ι → Bool) (u h : V → Bool) :
    (¬ ∃ o, allows b (fun j => edgeParity u (left j)) (fun j => edgeParity u (right j)) o ∧
      allows b (fun j => edgeParity (fun v => Bool.xor (u v) (h v)) (left j))
        (fun j => edgeParity (fun v => Bool.xor (u v) (h v)) (right j)) o) ↔
    (∃ j, edgeParity h (left j) = true ∧ edgeParity h (right j) = true ∧
      b j = Bool.xor (edgeParity u (left j)) (edgeParity u (right j))) := by
  simp only [edgeParity_add]
  exact difference_form b _ _ _ _

/-- Given the two measurement supports, a deterministic decoder exists
exactly when no observation is possible for two distinct messages. -/
theorem decoder_iff {M O : Type} [Nonempty M] (possible : M → O → Prop) :
    (∃ d : O → M, ∀ m o, possible m o → d o = m) ↔
    (∀ m m' : M, m ≠ m' → ¬ ∃ o, possible m o ∧ possible m' o) := by
  classical
  constructor
  · rintro ⟨d, hd⟩ m m' hne ⟨o, hm, hm'⟩
    exact hne ((hd m o hm).symm.trans (hd m' o hm'))
  · intro separate
    let d (o : O) : M :=
      if h : ∃ m, possible m o then Classical.choose h
      else Classical.choice inferInstance
    refine ⟨d, ?_⟩
    intro m o hm
    have h : ∃ m, possible m o := ⟨m, hm⟩
    change (if h : ∃ m, possible m o then Classical.choose h
      else Classical.choice inferInstance) = m
    rw [dite_eq_left h]
    apply Classical.byContradiction
    intro hne
    exact separate (Classical.choose h) m hne ⟨o, Classical.choose_spec h, hm⟩

/-- The colour of a member of a two-element label pair can be matched to
the star colour when its two labels have distinct colours. -/
theorem choose_star_colour (a b star : Bool) (hne : a ≠ b) :
    (if a = star then a else b) = star := by
  cases a <;> cases b <;> cases star <;> simp_all

/-- Section 3.1 only: the succinct hyperedge splitting instance is feasible
iff the original existential-universal predicate is true. This does not
assert that the subsequent graph construction or its size has been verified. -/
theorem generated_colouring_iff {I Y : Type}
    (φ : (I → Bool) → Y → Prop) :
    (∃ χ : Option (I × Bool) → Bool,
      (∀ i, χ (some (i, false)) ≠ χ (some (i, true))) ∧
      (∀ x y, ¬ φ x y → ∃ i, χ (some (i, x i)) ≠ χ none)) ↔
    (∃ x, ∀ y, φ x y) := by
  classical
  constructor
  · rintro ⟨χ, pairs, split⟩
    let x (i : I) := if χ (some (i, false)) = χ none then false else true
    have same (i : I) : χ (some (i, x i)) = χ none := by
      by_cases h : χ (some (i, false)) = χ none
      · simp [x, h]
      · have := choose_star_colour (χ (some (i, false))) (χ (some (i, true)))
          (χ none) (pairs i)
        simpa [x, h] using this
    refine ⟨x, fun y => ?_⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨i, hi⟩ := split x y bad
    exact hi (same i)
  · rintro ⟨x, hx⟩
    let χ : Option (I × Bool) → Bool
      | none => false
      | some (i, v) => Bool.xor (x i) v
    refine ⟨χ, ?_, ?_⟩
    · intro i
      change Bool.xor (x i) false ≠ Bool.xor (x i) true
      cases x i <;> decide
    · intro z y bad
      apply Classical.byContradiction
      intro hnone
      have eq : z = x := by
        funext i
        have hno : ¬ χ (some (i, z i)) ≠ χ none := fun h => hnone ⟨i, h⟩
        have hzero : Bool.xor (x i) (z i) = false := by
          exact Classical.byContradiction hno
        revert hzero
        cases x i <;> cases z i <;> decide
      exact bad (eq.symm ▸ hx y)


end ViramelisII
