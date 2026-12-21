module
public import Viramelis_II_QubitEffects

@[expose] public section
namespace ViramelisII
namespace PhysicalAlphabet
open Lean.Grind QubitEffects
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
  [OrderedRing R]

def coordinates (q : R) (u : R × R) : R × R :=
  (u.1-q*u.2,q*u.1+u.2)

def signed (R : Type) [Field R] (b : Bool) : R := if b then -1 else 1

def physicalRay (q : R) (a c : Bool) := coordinates q (ray R (Bool.xor a c) a)

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem coordinates_dot (q : R) (u v : R × R) :
    dot (coordinates q u) (coordinates q v) = (1+q*q)*dot u v := by
  simp only [dot,coordinates]
  grind

theorem scalar_pos (q : R) : 0 < 1+q*q := by
  have hh := square_nonneg q
  grind

/- After clearing the positive denominators, the normalized outer product
of the transformed real ray has exactly the three independent entries of Eq. (1). -/
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem eq1_entries (q : R) (hq : q*q+2*q=1) (a c : Bool) :
    let v := physicalRay q a c
    let n := dot v v
    2*(q+1)*v.1*v.1 = n*((q+1)+signed R c) ∧
    2*(q+1)*v.1*v.2 = n*signed R a ∧
    2*(q+1)*v.2*v.2 = n*((q+1)-signed R c) := by
  have h2 : q*q = 1-2*q := by grind
  have h3 : q*q*q = 5*q-2 := by grind
  cases a <;> cases c <;>
    simp only [physicalRay,coordinates,ray,dot,signed,Bool.xor,ite_true] <;> grind

theorem physicalRay_norm_pos (q : R) (a c : Bool) :
    0 < dot (physicalRay q a c) (physicalRay q a c) := by
  unfold physicalRay
  rw [coordinates_dot]
  have hp := scalar_pos q
  have h : 0 < dot (ray R (Bool.xor a c) a) (ray R (Bool.xor a c) a) := by
    cases Bool.xor a c <;> cases a <;> simp only [ray,dot] <;> grind
  have hh := OrderedRing.mul_lt_mul_of_pos_left h hp
  grind

/-- Trace of an effect against Eq. (1), with the common positive
denominator `2*(q+1)` cleared. -/
def bornNumerator (q : R) (E : Effect R) (a c : Bool) : R :=
  E.a*((q+1)+signed R c)+2*E.b*signed R a+E.d*((q+1)-signed R c)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem born_cleared (q : R) (hq : q*q+2*q=1) (E : Effect R) (a c : Bool) :
    let v := physicalRay q a c
    2*(q+1)*dot v (applyEffect E v) = dot v v * bornNumerator q E a c := by
  obtain ⟨h0,h1,h2⟩ := eq1_entries q hq a c
  simp only [bornNumerator,dot,applyEffect] at h0 h1 h2 ⊢
  grind

theorem positive_mul_iff {x y : R} (hx : 0 < x) : 0 < x*y ↔ 0 < y := by
  constructor
  · intro hp
    by_cases h : 0 < y
    · exact h
    · have hle : y ≤ 0 := by grind
      have hh := OrderedRing.mul_le_mul_of_nonneg_left hle (show 0 ≤ x by grind)
      grind
  · intro hy
    have hh := OrderedRing.mul_lt_mul_of_pos_left hy hx
    grind

theorem born_support (q : R) (hq : q*q+2*q=1) (hpos : 0 < q)
    (E : Effect R) (a c : Bool) :
    0 < bornNumerator q E a c ↔
      0 < dot (physicalRay q a c) (applyEffect E (physicalRay q a c)) := by
  have hd : 0 < 2*(q+1) := by grind
  rw [← positive_mul_iff (physicalRay_norm_pos q a c),← born_cleared q hq E a c,
    positive_mul_iff hd]

theorem quadratic_nonnegative (E : Effect R) (u : R × R) :
    0 ≤ dot u (applyEffect E u) := by
  obtain ⟨x,y⟩ := u
  obtain ⟨a,b,d,ha,hd,hdet⟩ := E
  change 0 ≤ x*(a*x+b*y)+y*(b*x+d*y)
  have hx := square_nonneg (a*x+b*y)
  have hy := square_nonneg y
  by_cases h : a = 0
  · rw [h] at hdet
    have hb : b = 0 := by
      have hs := square_nonneg b
      have hz : b*b=0 := by grind
      grind
    rw [h,hb]
    have hh := OrderedRing.mul_nonneg hd hy
    grind
  · have hp : 0 < a := by grind
    have hh := OrderedRing.mul_nonneg (show 0 ≤ a*d-b*b by grind) hy
    by_cases hz : 0 ≤ x*(a*x+b*y)+y*(b*x+d*y)
    · exact hz
    · have hlt : x*(a*x+b*y)+y*(b*x+d*y) < 0 := by grind
      have hk := OrderedRing.mul_lt_mul_of_pos_left hlt hp
      have hid : a*(x*(a*x+b*y)+y*(b*x+d*y)) =
          (a*x+b*y)*(a*x+b*y)+(a*d-b*b)*(y*y) := by grind
      rw [hid] at hk
      grind

def basisX (q : R) : R × R := (1,q)
def basisY (q : R) : R × R := (-q,1)

/-- Congruence by the two coordinate columns, with a positive common
normalization to ensure the rotated effects sum to identity. -/
def rotate (q : R) (E : Effect R) : Effect R := by
  let den := (1+q*q)⁻¹
  let u := basisX q
  let v := basisY q
  refine ofQuadraticNonnegative (den * dot u (applyEffect E u))
    (den * dot u (applyEffect E v)) (den * dot v (applyEffect E v)) ?_
  intro x y
  have hp := scalar_pos q
  have hi : 0 < den := by
    have he : den * (1+q*q) = 1 := by dsimp [den]; grind
    apply Classical.byContradiction
    intro hn
    have h := OrderedRing.mul_le_mul_of_nonneg_right (show den ≤ 0 by grind)
      (show 0 ≤ 1+q*q by grind)
    grind
  have lhs := quadratic_nonnegative E (coordinates q (x,y))
  have hm := OrderedRing.mul_nonneg (show 0 ≤ den by grind) lhs
  have heq : den * dot (coordinates q (x,y)) (applyEffect E (coordinates q (x,y))) =
      den * dot u (applyEffect E u) * x * x + 2 * (den * dot u (applyEffect E v)) * x * y +
      den * dot v (applyEffect E v) * y * y := by
    simp only [u,v,basisX,basisY,dot,applyEffect,coordinates]
    grind
  rwa [heq] at hm

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem sumOf_mul_left {O : Type} (xs : List O) (f : O → R) (x : R) :
    sumOf xs (fun o => x*f o) = x*sumOf xs f := by
  induction xs with
  | nil => simp only [sumOf,List.map_nil,List.foldr_nil]; grind
  | cons a xs ih =>
    change x*f a + sumOf xs _ = x*(f a+sumOf xs f)
    rw [ih]
    grind

def rotate_complete (q : R) {O : Type} (E : O → Effect R) (p : CompleteEffects E) :
    CompleteEffects (fun o => rotate q (E o)) := by
  refine ⟨p.outcomes,?_,?_,?_⟩
  all_goals
    change sumOf p.outcomes (fun o => (1+q*q)⁻¹ * dot _ (applyEffect (E o) _)) = _
    rw [sumOf_mul_left,complete_sum E p]
    simp only [basisX,basisY,dot]
    have hn : 1+q*q ≠ 0 := by have hp := scalar_pos q; grind
    grind

theorem rotate_energy (q : R) (E : Effect R) (s t : Bool) :
    let v := coordinates q (ray R s t)
    energy (rotate q E) s t = (1+q*q)⁻¹ * dot v (applyEffect E v) := by
  unfold energy
  simp only [rotate,ofQuadraticNonnegative,basisX,basisY,dot,applyEffect,coordinates]
  grind

theorem rotate_support (q : R) (hq : q*q+2*q=1) (hpos : 0 < q)
    (E : Effect R) (a c : Bool) :
    0 < energy (rotate q E) (Bool.xor a c) a ↔ 0 < bornNumerator q E a c := by
  rw [born_support q hq hpos E a c,rotate_energy]
  apply positive_mul_iff
  have hp := scalar_pos q
  have he : (1+q*q)⁻¹ * (1+q*q) = 1 := by grind
  by_cases hn : 0 < (1+q*q)⁻¹
  · exact hn
  · have h := OrderedRing.mul_le_mul_of_nonneg_right
      (show (1+q*q)⁻¹ ≤ 0 by grind) (show 0 ≤ 1+q*q by grind)
    grind

theorem physical_finite_effects_replace (q : R) (hq : q*q+2*q=1) (hpos : 0 < q)
    {J : Type} {O : J → Type} (E : ∀ j, O j → Effect R)
    (p : ∀ j, CompleteEffects (E j)) :
    ∃ b : J → Bool, ∀ a c a' c' : J → Bool,
      (¬ ∃ o : ∀ j, O j,
        (∀ j, 0 < bornNumerator q (E j (o j)) (a j) (c j)) ∧
        (∀ j, 0 < bornNumerator q (E j (o j)) (a' j) (c' j))) →
      ¬ ∃ o, allows b a c o ∧ allows b a' c' o := by
  obtain ⟨b,hb⟩ := finite_effects_replace (fun j o => rotate q (E j o))
    (fun j => rotate_complete q (E j) (p j))
  exact ⟨b,fun a c a' c' h => hb a c a' c' (by simpa only [rotate_support q hq hpos] using h)⟩

/- Positivity of the selected square root fixes the symbolic parameter. -/
theorem sqrt_parameter (r : R) (hr : 0 < r) (hs : r*r = 2) :
    0 < r-1 ∧ (r-1)*(r-1)+2*(r-1)=1 := by
  refine ⟨?_,by grind⟩
  apply Classical.byContradiction
  intro hn
  have hh := OrderedRing.mul_le_mul_of_nonneg_right (show r ≤ 1 by grind)
    (show 0 ≤ r by grind)
  grind

/-
A Hermitian qubit effect has real diagonal entries and conjugate off-diagonal
entries b ± i z. On a real state vector the imaginary contribution is zero.
The real quadratic form is the one used by the finite-effects theorem.
-/
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem hermitian_on_real_ray (a b d z x y : R) :
    (x*(a*x+b*y)+y*(b*x+d*y), x*(z*y)+y*((-z)*x)) =
      (a*x*x+2*b*x*y+d*y*y, 0) := by
  congr 1 <;> grind

end PhysicalAlphabet
end ViramelisII
