module
public import Viramelis_II_GraphBounds

@[expose] public section
namespace ViramelisII

def shiftWord {P : Type} (x u : Bits P) : Bits P := fun v => Bool.xor (x v) (u v)

private theorem xor_zero (a : Bool) : Bool.xor a false = a := by cases a <;> decide
private theorem xor_left_zero (a : Bool) : Bool.xor false a = a := by cases a <;> decide
private theorem xor_same (a : Bool) : Bool.xor a a = false := by cases a <;> decide
private theorem xor_undo (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> decide
private theorem xor_mix (a b c d : Bool) :
    Bool.xor (Bool.xor a b) (Bool.xor c d) = Bool.xor (Bool.xor a c) (Bool.xor b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem shift_twice {P : Type} (x u : Bits P) : shiftWord x (shiftWord x u) = u := by
  funext v
  exact xor_undo (x v) (u v)

theorem shift_root {P : Type} (x u : Bits P) (root : P) (hx : x root = false) :
    shiftWord x u root = u root := by
  simp only [shiftWord, hx, xor_left_zero]

theorem parity_shift {P : Type} (x u : Bits P) (e : P × P) :
    edgeParity (shiftWord x u) e = Bool.xor (edgeParity x e) (edgeParity u e) := by
  exact xor_mix (x e.1) (u e.1) (x e.2) (u e.2)

def SameFlags {P F : Type} (flag : F → P × P) (x u : Bits P) : Prop :=
  ∀ e, edgeParity u (flag e) = edgeParity x (flag e)

theorem sameFlags_shift_iff {P F : Type} (flag : F → P × P) (x u : Bits P) :
    SameFlags flag x (shiftWord x u) ↔ ZeroFlags flag u := by
  simp only [SameFlags, ZeroFlags, parity_shift]
  have h (a b : Bool) : Bool.xor a b = a ↔ b = false := by cases a <;> cases b <;> decide
  simp only [h]

theorem zeroFlags_shift_iff {P F : Type} (flag : F → P × P) (x u : Bits P) :
    ZeroFlags flag (shiftWord x u) ↔ SameFlags flag x u := by
  rw [← sameFlags_shift_iff, shift_twice]

def toggleBasis {P : Type} (x : Bits P) (r : EdgePair P) (b : Bool) : Bool :=
  Bool.xor (Bool.xor (edgeParity x r.1) (edgeParity x r.2)) b

theorem toggle_twice {P : Type} (x : Bits P) (r : EdgePair P) (b : Bool) :
    toggleBasis x r (toggleBasis x r b) = b := xor_undo _ _

theorem separation_shift {P : Type} (x u h : Bits P) (r : EdgePair P) (b : Bool) :
    separates r (toggleBasis x r b) (shiftWord x u) h ↔ separates r b u h := by
  simp only [separates, parity_shift, toggleBasis, xor_mix]
  have rc (a c d : Bool) : Bool.xor a c = Bool.xor a d ↔ c = d := by
    cases a <;> cases c <;> cases d <;> decide
  rw [rc]

/-- At the support level, the offset on the first parity also relabels
the outcome, so transportation is not only pairwise. -/
theorem site_shift (x y b a c o : Bool) :
    siteAllows (Bool.xor (Bool.xor x y) b) (Bool.xor x a) (Bool.xor y c) (Bool.xor x o)
       ↔ siteAllows b a c o := by
  cases x <;> cases y <;> cases b <;> cases a <;> cases c <;> cases o <;> simp [siteAllows, Bool.xor]

namespace FlagCover

/-- All flags in the reference layer match x₀. Differences keep all flag
parities zero. The change of basis is per register and invertible. -/
theorem transcript_settings_iff {P F R : Type} (flag : F → P × P)
    (root : P) (pair : R → EdgePair P) (x₀ : Bits P) (hx : x₀ root = false)
    (b : R → Bool) :
    (∀ u h : Bits P, u root = false → h root = false →
      SameFlags flag x₀ u → ZeroFlags flag h → (∃ v, h v = true) →
      ∃ r, separates (pair r) (toggleBasis x₀ (pair r) (b r)) u h) ↔
    SettingsAccepted root pair b (ZeroFlags flag) := by
  constructor
  · intro step u h hu hh hz hzh hn
    obtain ⟨r,hr⟩ := step (shiftWord x₀ u) h ((shift_root x₀ u root hx).trans hu) hh
      ((sameFlags_shift_iff flag x₀ u).mpr hz) hzh hn
    exact ⟨r,(separation_shift x₀ u h (pair r) (b r)).mp hr⟩
  · intro step u h hu hh hc hzh hn
    obtain ⟨r,hr⟩ := step (shiftWord x₀ u) h ((shift_root x₀ u root hx).trans hu) hh
      ((zeroFlags_shift_iff flag x₀ u).mpr hc) hzh hn
    have hh := (separation_shift x₀ (shiftWord x₀ u) h (pair r) (b r)).mpr hr
    rw [shift_twice] at hh
    exact ⟨r,hh⟩

end FlagCover
end ViramelisII
