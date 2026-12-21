module
public import Viramelis_II_PairSeparation

@[expose] public section
namespace ViramelisII
namespace LocalEffects

/-!
Use coordinates in the first alphabet basis (the paper's rays after a
global local rotation), with the second basis the sum/difference rays.
Positive effects are given at the support level by the rows of a Gram
factor. The algebra below needs only properties of scalar negation;
no real or complex analytic machinery is assumed as an axiom.
-/
structure ScalarSigns (C : Type) where
  zero : C
  neg : C → C
  neg_zero : neg zero = zero
  neg_involutive : ∀ a, neg (neg a) = a
  eq_neg_self : ∀ a, a = neg a → a = zero

namespace ScalarSigns
variable {C : Type} (sc : ScalarSigns C)

/-- A row annihilates a coordinate ray or a sum/difference ray. Normalization
has no effect on a vanishing amplitude. -/
def vanishes (r : C × C) (b a : Bool) : Prop :=
  match b,a with
  | false,false => r.1 = sc.zero
  | false,true => r.2 = sc.zero
  | true,false => r.1 = sc.neg r.2
  | true,true => r.1 = r.2

theorem zeroRow_vanishes {r : C × C} (h₁ : r.1 = sc.zero) (h₂ : r.2 = sc.zero)
    (b a : Bool) : sc.vanishes r b a := by
  cases b <;> cases a <;> simp [vanishes,h₁,h₂,sc.neg_zero]

theorem two_rays_force_zero {r : C × C} {b a d c : Bool}
    (hne : (b,a) ≠ (d,c)) (h : sc.vanishes r b a) (k : sc.vanishes r d c) :
    r.1 = sc.zero ∧ r.2 = sc.zero := by
  have inv : ∀ u, sc.neg u = sc.zero → u = sc.zero := by
    intro u hu
    have hh := congrArg sc.neg hu
    rwa [sc.neg_involutive, sc.neg_zero] at hh
  have self : ∀ u, sc.neg u = u → u = sc.zero := fun u hu => sc.eq_neg_self u hu.symm
  cases b <;> cases a <;> cases d <;> cases c <;>
    simp only [vanishes] at * <;> grind [sc.neg_zero]

variable {O I : Type} (row : O → I → C × C)

/-- Positive support: some Gram-factor row acts nontrivially on the ray. -/
def active (o : O) (b a : Bool) : Prop := ∃ i, ¬ sc.vanishes (row o i) b a

theorem active_on_other_rays {o : O} {b a d c : Bool}
    (halive : sc.active row o b a) (hdead : ¬ sc.active row o d c)
    {f e : Bool} (hne : (d,c) ≠ (f,e)) : sc.active row o f e := by
  classical
  obtain ⟨i,hi⟩ := halive
  refine ⟨i,?_⟩
  intro hf
  have hd : sc.vanishes (row o i) d c := Classical.byContradiction (fun hh => hdead ⟨i,hh⟩)
  obtain ⟨h0,h1⟩ := sc.two_rays_force_zero hne hd hf
  exact hi (sc.zeroRow_vanishes h0 h1 b a)

def separates (b a d c : Bool) : Prop :=
  ¬ ∃ o, sc.active row o b a ∧ sc.active row o d c


/-- Per-site measurement facts at the interface with the analytic model.
Orthogonality of distinct separated rays is a consequence of completeness of
the positive effects, not a consequence of support nonemptiness alone. -/
structure CompleteSupport : Prop where
  total : ∀ b a, ∃ o, sc.active row o b a
  orthogonal : ∀ b a d c, sc.separates row b a d c → b = d ∧ a ≠ c

/-- The overlap of the two unnormalized alphabet rays is zero precisely for
opposite letters in the same basis (coordinate versus sum/difference basis). -/
def orthogonalLetters (b a d c : Bool) : Prop := b = d ∧ a ≠ c

/-- Finite frame interface for Gram factors of a complete measurement.
The identity is stated on the four alphabet rays. Their amplitudes and
products can be complex; only absorbing zero and additive zero are used
in the following cancellation argument. -/
structure FiniteFrame where
  indices : List (O × I)
  add : C → C → C
  mulConj : C → C → C
  amplitude : C × C → Bool → Bool → C
  inner : Bool → Bool → Bool → Bool → C
  add_zero_zero : add sc.zero sc.zero = sc.zero
  mul_zero_left : ∀ t, mulConj sc.zero t = sc.zero
  mul_zero_right : ∀ t, mulConj t sc.zero = sc.zero
  amplitude_zero : ∀ r b a, amplitude r b a = sc.zero ↔ sc.vanishes r b a
  inner_zero : ∀ b a d c, inner b a d c = sc.zero ↔ orthogonalLetters b a d c
  preserves_inner : ∀ b a d c,
    (indices.map (fun oi => mulConj (amplitude (row oi.1 oi.2) b a)
      (amplitude (row oi.1 oi.2) d c))).foldr add sc.zero = inner b a d c

theorem fold_zero {X : Type} (xs : List X) (f : X → C) (add : C → C → C)
    (h : add sc.zero sc.zero = sc.zero) (hz : ∀ x, f x = sc.zero) :
    (xs.map f).foldr add sc.zero = sc.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldr_cons, hz x, ih, h]

theorem finite_frame_orthogonal (frame : sc.FiniteFrame row)
    {b a d c : Bool} (h : sc.separates row b a d c) : orthogonalLetters b a d c := by
  classical
  apply (frame.inner_zero b a d c).mp
  rw [← frame.preserves_inner]
  apply sc.fold_zero _ _ _ frame.add_zero_zero
  intro oi
  by_cases h₁ : sc.vanishes (row oi.1 oi.2) b a
  · rw [(frame.amplitude_zero _ _ _).mpr h₁, frame.mul_zero_left]
  · have h₂ : sc.vanishes (row oi.1 oi.2) d c := by
      apply Classical.byContradiction
      intro hh
      exact h ⟨oi.1, ⟨oi.2,h₁⟩, ⟨oi.2,hh⟩⟩
    rw [(frame.amplitude_zero _ _ _).mpr h₂, frame.mul_zero_right]

theorem complete_of_finite_frame (frame : sc.FiniteFrame row) :
    sc.CompleteSupport row := by
  constructor
  · intro b a
    apply Classical.byContradiction
    intro ht
    have hs : sc.separates row b a b a := fun ⟨o,ho,_⟩ => ht ⟨o,ho⟩
    exact (sc.finite_frame_orthogonal row frame hs).2 rfl
  · intro b a d c h
    exact sc.finite_frame_orthogonal row frame h

/-- At most one basis can be separated; all separations are preserved by
its sharp readout. -/
theorem sharp_replacement (h : sc.CompleteSupport row) :
    ∃ basis, ∀ b a d c, sc.separates row b a d c → b = basis ∧ d = basis ∧ a ≠ c := by
  classical
  by_cases h0 : sc.separates row false false false true
  · have hn : ¬ sc.separates row true false true true := by
      obtain ⟨o,ho⟩ := h.total false false
      have dead : ¬ sc.active row o false true := fun hh => h0 ⟨o,ho,hh⟩
      intro hh
      exact hh ⟨o,sc.active_on_other_rays row ho dead (by decide),
        sc.active_on_other_rays row ho dead (by decide)⟩
    refine ⟨false,?_⟩
    intro b a d c hs
    obtain ⟨he,hac⟩ := h.orthogonal b a d c hs
    subst d
    cases b
    · exact ⟨rfl,rfl,hac⟩
    · exfalso
      apply hn
      intro hc
      obtain ⟨o,hl,hr⟩ := hc
      cases a <;> cases c
      · exact hac rfl
      · exact hs ⟨o,hl,hr⟩
      · exact hs ⟨o,hr,hl⟩
      · exact hac rfl
  · refine ⟨true,?_⟩
    intro b a d c hs
    obtain ⟨he,hac⟩ := h.orthogonal b a d c hs
    subst d
    cases b
    · exfalso
      apply h0
      intro hc
      obtain ⟨o,hl,hr⟩ := hc
      cases a <;> cases c
      · exact hac rfl
      · exact hs ⟨o,hl,hr⟩
      · exact hs ⟨o,hr,hl⟩
      · exact hac rfl
    · exact ⟨rfl,rfl,hac⟩

/-- Cartesian product support, valid for dependent local outcome types.
No countability, finiteness, or common outcome type is needed at this level. -/
theorem product_separates {J : Type} {Y : J → Type} (P Q : ∀ j, Y j → Prop) :
    (¬ ∃ o : ∀ j, Y j, (∀ j, P j (o j)) ∧ (∀ j, Q j (o j))) ↔
      ∃ j, ¬ ∃ y : Y j, P j y ∧ Q j y := by
  classical
  constructor
  · intro hn
    apply Classical.byContradiction
    intro ht
    have common (j : J) : ∃ o, P j o ∧ Q j o := by
      apply Classical.byContradiction
      intro h
      exact ht ⟨j,h⟩
    exact hn ⟨fun j => Classical.choose (common j),
      fun j => (Classical.choose_spec (common j)).1,
      fun j => (Classical.choose_spec (common j)).2⟩
  · rintro ⟨j,h⟩ ⟨o,hp,hq⟩
    exact h ⟨o j,hp j,hq j⟩

theorem fixed_product_sharp_replacement {J : Type} {O I : J → Type}
    (rows : ∀ j, O j → I j → C × C)
    (complete : ∀ j, sc.CompleteSupport (rows j)) :
    ∃ b : J → Bool, ∀ a c a' c' : J → Bool,
      (¬ ∃ o : ∀ j, O j,
        (∀ j, sc.active (rows j) (o j) (Bool.xor (a j) (c j)) (a j)) ∧
        (∀ j, sc.active (rows j) (o j) (Bool.xor (a' j) (c' j)) (a' j))) →
      ¬ ∃ o, allows b a c o ∧ allows b a' c' o := by
  classical
  let choices (j : J) := sc.sharp_replacement (rows j) (complete j)
  let b (j : J) := Classical.choose (choices j)
  refine ⟨b,?_⟩
  intro a c a' c' h
  obtain ⟨j,hj⟩ := (product_separates (Y := O) (fun j o => sc.active (rows j) o (Bool.xor (a j) (c j)) (a j)) (fun j o => sc.active (rows j) o (Bool.xor (a' j) (c' j)) (a' j))).mp h
  obtain ⟨eq₁,eq₂,neq⟩ := (Classical.choose_spec (choices j)) _ _ _ _ hj
  rintro ⟨o,ho,ho'⟩
  exact neq ((ho j eq₁.symm).symm.trans (ho' j eq₂.symm))

theorem finite_frames_sharp_replacement {J : Type} {O I : J → Type}
    (rows : ∀ j, O j → I j → C × C)
    (frames : ∀ j, sc.FiniteFrame (rows j)) :
    ∃ b : J → Bool, ∀ a c a' c' : J → Bool,
      (¬ ∃ o : ∀ j, O j,
        (∀ j, sc.active (rows j) (o j) (Bool.xor (a j) (c j)) (a j)) ∧
        (∀ j, sc.active (rows j) (o j) (Bool.xor (a' j) (c' j)) (a' j))) →
      ¬ ∃ o, allows b a c o ∧ allows b a' c' o :=
  sc.fixed_product_sharp_replacement rows (fun j => sc.complete_of_finite_frame (rows j) (frames j))

end ScalarSigns
end LocalEffects
end ViramelisII
