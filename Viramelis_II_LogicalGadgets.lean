module
public import Viramelis_II_PairSeparation

@[expose] public section

/-!
Logical gadgets of VIRAMELIS II, Sections 3.2–3.3.
This development does not claim that a particular circuit's generated
label family or the physical realization of Section 4 has been verified.
-/

namespace ViramelisII

abbrev Bits (V : Type) := V → Bool
abbrev EdgePair (V : Type) := (V × V) × (V × V)

def relationHolds {V : Type} (r : EdgePair V) (h : Bits V) : Prop :=
  edgeParity h r.1 = false ∨ edgeParity h r.2 = false

def separates {V : Type} (r : EdgePair V) (b : Bool) (u h : Bits V) : Prop :=
  edgeParity h r.1 = true ∧ edgeParity h r.2 = true ∧
  b = Bool.xor (edgeParity u r.1) (edgeParity u r.2)

private theorem eq_false_of_not_true {b : Bool} (h : b ≠ true) : b = false := by
  cases b <;> simp_all

private theorem eq_true_of_not_false {b : Bool} (h : b ≠ false) : b = true := by
  cases b <;> simp_all

private theorem xor_zero_left (x : Bool) : Bool.xor false x = x := by
  cases x <;> decide

private theorem xor_self_zero (x : Bool) : Bool.xor x x = false := by
  cases x <;> decide

private theorem xor_cancel_right (a b x : Bool) :
    Bool.xor (Bool.xor a x) (Bool.xor b x) = Bool.xor a b := by
  cases a <;> cases b <;> cases x <;> decide

private theorem xor_zero_iff_eq (a b : Bool) : Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-- R(i,j;k,l) is precisely the disjunction of the two bit equalities. -/
theorem relationHolds_iff {V : Type} (h : Bits V) (i j k l : V) :
    relationHolds ((i,j),(k,l)) h ↔ h i = h j ∨ h k = h l := by
  unfold relationHolds edgeParity
  rw [xor_zero_iff_eq, xor_zero_iff_eq]

theorem guard_characterization {V : Type} (h : Bits V) (A S z : V)
    (hA : h A = false) :
    relationHolds ((z,A),(z,S)) h ↔ h S = true ∨ h z = false := by
  rw [relationHolds_iff, hA]
  cases h S <;> cases h z <;> decide

/-- The gate constraints implement a MUX, including aliased operands. -/
theorem mux_constraints {V : Type} (h : Bits V) (A S w z a b : V)
    (hA : h A = false) (hS : h S = true) :
    (relationHolds ((w,A),(z,a)) h ∧ relationHolds ((w,S),(z,b)) h) ↔
      h z = (if h w then h a else h b) := by
  rw [relationHolds_iff, relationHolds_iff, hA, hS]
  cases h w <;> simp

theorem held_relation_never_separates {V : Type} (r : EdgePair V) (b : Bool)
    (u h : Bits V) (hr : relationHolds r h) : ¬ separates r b u h := by
  rintro ⟨hl, hh, _⟩
  rcases hr with h₀ | h₀
  · rw [hl] at h₀
    contradiction
  · rw [hh] at h₀
    contradiction

theorem violated_relation_doubled {V : Type} (r : EdgePair V) (u h : Bits V)
    (hr : ¬ relationHolds r h) :
    separates r false u h ∨ separates r true u h := by
  have ha := eq_true_of_not_false (fun h₀ => hr (Or.inl h₀))
  have hb := eq_true_of_not_false (fun h₀ => hr (Or.inr h₀))
  cases hpar : Bool.xor (edgeParity u r.1) (edgeParity u r.2) with
  | false => exact Or.inl ⟨ha, hb, hpar.symm⟩
  | true => exact Or.inr ⟨ha, hb, hpar.symm⟩

def control {V : Type} (A B : V) : EdgePair V := ((A,B),(A,B))

def labelReg {V : Type} (A B v : V) : EdgePair V := ((A,v),(B,v))

theorem control_separates {V : Type} (A B : V) (u h : Bits V)
    (hA : h A = false) (hB : h B = true) : separates (control A B) false u h := by
  simp [separates, control, edgeParity, hA, hB]

theorem control_inactive {V : Type} (A B : V) (b : Bool) (u h : Bits V)
    (hA : h A = false) (hB : h B = false) : ¬ separates (control A B) b u h := by
  simp [separates, control, edgeParity, hA, hB]

theorem label_separates_iff {V : Type} (A B v : V) (b : Bool) (u h : Bits V)
    (hA : h A = false) (hB : h B = false) :
    separates (labelReg A B v) b u h ↔ h v = true ∧ b = Bool.xor (u A) (u B) := by
  simp only [separates, labelReg, edgeParity, hA, hB, xor_zero_left, xor_cancel_right]
  exact ⟨fun ⟨hv, _, hs⟩ => ⟨hv,hs⟩, fun ⟨hv,hs⟩ => ⟨hv,hv,hs⟩⟩

/-- Every rooted nonzero difference which reaches the label registers. -/
def Residual {V R : Type} (A B : V) (rel : R → EdgePair V) (h : Bits V) : Prop :=
  h A = false ∧ (∃ v, h v = true) ∧ h B = false ∧ ∀ r, relationHolds (rel r) h

/-- Fixed choices for control, both copies of each relation, and labels. -/
def Accepted {V R L : Type} (A B : V) (rel : R → EdgePair V) (mark : L → V)
    (controlBasis : Bool) (rel₀ rel₁ : R → Bool) (colour : L → Bool) : Prop :=
  ∀ h : Bits V, h A = false → (∃ v, h v = true) →
    ∀ u : Bits V, u A = false →
      separates (control A B) controlBasis u h ∨
      (∃ r, separates (rel r) (rel₀ r) u h ∨ separates (rel r) (rel₁ r) u h) ∨
      (∃ l, separates (labelReg A B (mark l)) (colour l) u h)

def SplitsResidual {V R L : Type} (A B : V) (rel : R → EdgePair V) (mark : L → V)
    (colour : L → Bool) : Prop :=
  ∀ h : Bits V, Residual A B rel h → ∀ s : Bool, ∃ l, h (mark l) = true ∧ colour l = s

/-- Section 3.3: arbitrary auxiliary settings cannot repair a monochromatic
residual label set; canonical auxiliary settings suffice if all sets split. -/
theorem accepted_iff_splits_residual {V R L : Type} (A B : V) (hAB : A ≠ B)
    (rel : R → EdgePair V) (mark : L → V) (colour : L → Bool) :
    (∃ b r₀ r₁, Accepted A B rel mark b r₀ r₁ colour) ↔
      SplitsResidual A B rel mark colour := by
  classical
  constructor
  · rintro ⟨bc, r₀, r₁, hacc⟩ h ⟨ha, hne, hb, hr⟩ s
    let u : Bits V := fun v => if v = B then s else false
    have huA : u A = false := by simp [u, hAB]
    have huB : u B = s := by simp [u]
    rcases hacc h ha hne u huA with hc | hrel | hl
    · exact False.elim (control_inactive A B bc u h ha hb hc)
    · obtain ⟨r, hr₀ | hr₁⟩ := hrel
      · exact False.elim (held_relation_never_separates (rel r) (r₀ r) u h (hr r) hr₀)
      · exact False.elim (held_relation_never_separates (rel r) (r₁ r) u h (hr r) hr₁)
    · obtain ⟨l, hl⟩ := hl
      have hh := (label_separates_iff A B (mark l) (colour l) u h ha hb).mp hl
      refine ⟨l, hh.1, ?_⟩
      simpa [huA, huB, xor_zero_left] using hh.2
  · intro hs
    refine ⟨false, fun _ => false, fun _ => true, ?_⟩
    intro h ha hne u _
    by_cases hbt : h B = true
    · exact Or.inl (control_separates A B u h ha hbt)
    · have hb := eq_false_of_not_true hbt
      by_cases good : ∀ r, relationHolds (rel r) h
      · obtain ⟨l, hm, hc⟩ := hs h ⟨ha,hne,hb,good⟩ (Bool.xor (u A) (u B))
        exact Or.inr (Or.inr ⟨l, (label_separates_iff A B (mark l) (colour l) u h ha hb).mpr ⟨hm,hc⟩⟩)
      · have bad : ∃ r, ¬ relationHolds (rel r) h := by
          apply Classical.byContradiction
          intro hnone
          exact good (fun r => Classical.byContradiction (fun hbad => hnone ⟨r,hbad⟩))
        obtain ⟨r, hr⟩ := bad
        exact Or.inr (Or.inl ⟨r, violated_relation_doubled (rel r) u h hr⟩)

/-- The basis-zero control outcome is always the AB parity. -/
theorem control_outcome {V : Type} (A B : V) (u : Bits V) (o : Bool) :
    siteAllows false (edgeParity u (A,B)) (edgeParity u (A,B)) o ↔
      o = edgeParity u (A,B) := by
  simp [siteAllows]

/-- The logical adaptive branch with one broadcast bit (Section 4).
Its premise is that every residual difference marks at least one label.
The same globally broadcast AB parity is used on every label. -/
theorem one_broadcast_bit {V R L : Type} (A B : V) (rel : R → EdgePair V)
    (mark : L → V)
    (hnonempty : ∀ h, Residual A B rel h → ∃ l, h (mark l) = true) :
    ∀ h : Bits V, h A = false → (∃ v, h v = true) → ∀ u : Bits V,
      separates (control A B) false u h ∨
      (∃ r, separates (rel r) false u h ∨ separates (rel r) true u h) ∨
      (∃ l, separates (labelReg A B (mark l)) (edgeParity u (A,B)) u h) := by
  classical
  intro h ha hn u
  by_cases hbt : h B = true
  · exact Or.inl (control_separates A B u h ha hbt)
  · have hb := eq_false_of_not_true hbt
    by_cases good : ∀ r, relationHolds (rel r) h
    · obtain ⟨l, hl⟩ := hnonempty h ⟨ha, hn, hb, good⟩
      exact Or.inr (Or.inr ⟨l,
        (label_separates_iff A B (mark l) (edgeParity u (A,B)) u h ha hb).mpr
          ⟨hl, rfl⟩⟩)
    · have bad : ∃ r, ¬ relationHolds (rel r) h := by
        apply Classical.byContradiction
        intro hnone
        exact good (fun r => Classical.byContradiction (fun hbad => hnone ⟨r,hbad⟩))
      obtain ⟨r, hr⟩ := bad
      exact Or.inr (Or.inl ⟨r, violated_relation_doubled (rel r) u h hr⟩)

/-- Generic lifting of the splitting property through equality of the
marked families, in both directions. The paper's circuit-to-family
correspondence remains a separate obligation. -/
theorem splits_iff_realized_family {V R L F : Type}
    (A B : V) (rel : R → EdgePair V) (mark : L → V) (colour : L → Bool)
    (family : F → L → Prop)
    (sound : ∀ h, Residual A B rel h → ∃ f, ∀ l, family f l ↔ h (mark l) = true)
    (complete : ∀ f, ∃ h, Residual A B rel h ∧ ∀ l, family f l ↔ h (mark l) = true) :
    SplitsResidual A B rel mark colour ↔
      ∀ f s, ∃ l, family f l ∧ colour l = s := by
  constructor
  · intro hs f s
    obtain ⟨h, hr, hm⟩ := complete f
    obtain ⟨l, hl, hs₀⟩ := hs h hr s
    exact ⟨l, (hm l).mpr hl, hs₀⟩
  · intro hs h hr s
    obtain ⟨f, hf⟩ := sound h hr
    obtain ⟨l, hl, hs₀⟩ := hs f s
    exact ⟨l, (hf l).mp hl, hs₀⟩

end ViramelisII
