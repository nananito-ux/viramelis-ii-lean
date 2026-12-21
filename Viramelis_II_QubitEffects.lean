module
public import Viramelis_II_LocalEffects

@[expose] public section
namespace ViramelisII
namespace QubitEffects
open Lean.Grind

/- The alphabet basis is (e₀,e₁) and (e₀+e₁,e₀−e₁). Ray normalization
does not change zero outcomes. For these real coordinates, only the real
part of a Hermitian effect contributes to the Born quadratic form. -/
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
  [OrderedRing R]

structure Effect (R : Type) [Field R] [LE R] where
  a : R
  b : R
  d : R
  ha : 0 ≤ a
  hd : 0 ≤ d
  det : b*b ≤ a*d

def ray (R : Type) [Field R] (s t : Bool) : R × R :=
  match s,t with
  | false,false => (1,0)
  | false,true => (0,1)
  | true,false => (1,1)
  | true,true => (1,-1)

def applyEffect (E : Effect R) (u : R × R) :=
  (E.a*u.1+E.b*u.2,E.b*u.1+E.d*u.2)

def dot (u v : R × R) : R := u.1*v.1+u.2*v.2
def energy (E : Effect R) (s t : Bool) := dot (ray R s t) (applyEffect E (ray R s t))

theorem square_nonneg (x : R) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact OrderedRing.mul_nonneg h h
  · have hn : 0 ≤ -x := by grind
    have hh := OrderedRing.mul_nonneg hn hn
    grind

theorem extreme_null {a b d : R} (h : b*b ≤ a*d) (hz : a+2*b+d=0) :
    a = d ∧ a+b=0 := by
  have sq := square_nonneg (a-d)
  have he : (a-d)*(a-d) + 4*(a*d-b*b) = 0 := by
    have hh : (a+d-2*b)*(a+d+2*b)=0 := by grind
    grind
  have hnon : 0 ≤ a*d-b*b := by grind
  have eq : (a-d)*(a-d)=0 := by grind
  grind

/-- A zero Born quadratic form forces the ray into the kernel. -/
theorem annihilates (E : Effect R) (s t : Bool) (hz : energy E s t = 0) :
    applyEffect E (ray R s t) = (0,0) := by
  obtain ⟨a,b,d,ha,hd,hdet⟩ := E
  cases s <;> cases t
  · simp only [energy,ray,dot,applyEffect] at hz ⊢
    have hh : a = 0 := by grind
    have sq := square_nonneg b
    have hle : b*b ≤ 0 := by calc
      b*b ≤ a*d := hdet
      _ = 0 := by grind
    have hzero : b*b=0 := by grind
    congr 1 <;> grind
  · simp only [energy,ray,dot,applyEffect] at hz ⊢
    have hh : d = 0 := by grind
    have sq := square_nonneg b
    have hle : b*b ≤ 0 := by calc
      b*b ≤ a*d := hdet
      _ = 0 := by grind
    have hzero : b*b=0 := by grind
    congr 1 <;> grind
  · simp only [energy,ray,dot,applyEffect] at hz ⊢
    obtain ⟨he,hb⟩ := extreme_null hdet (by grind)
    congr 1 <;> grind
  · simp only [energy,ray,dot,applyEffect] at hz ⊢
    have hdet' : (-b)*(-b) ≤ a*d := by grind
    obtain ⟨he,hb⟩ := extreme_null hdet' (by grind)
    congr 1 <;> grind

/-- The nonzero support test used by the verifier is strictly positive,
not an artefact of working with signed expressions. -/
theorem energy_nonneg (E : Effect R) (s t : Bool) : 0 ≤ energy E s t := by
  obtain ⟨a,b,d,ha,hd,hdet⟩ := E
  have sq := square_nonneg (a-d)
  have hp : 0 ≤ a+d := by grind
  have hprod : 0 ≤ (a+d-2*b)*(a+d+2*b) := by grind
  cases s <;> cases t
  · simp only [energy,ray,dot,applyEffect]; grind
  · simp only [energy,ray,dot,applyEffect]; grind
  · simp only [energy,ray,dot,applyEffect]
    by_cases hz : 0 ≤ a+d+2*b
    · grind
    · have h₁ : 0 < a+d-2*b := by grind
      have hh := OrderedRing.mul_lt_mul_of_pos_left (show a+d+2*b < 0 by grind) h₁
      grind
  · simp only [energy,ray,dot,applyEffect]
    by_cases hz : 0 ≤ a+d-2*b
    · grind
    · have h₁ : 0 < a+d+2*b := by grind
      have hh := OrderedRing.mul_lt_mul_of_pos_right (show a+d-2*b < 0 by grind) h₁
      grind


def signs (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R]
    [OrderedRing R] : LocalEffects.ScalarSigns R :=
  ⟨0,fun r => -r,by grind,fun r => by grind,fun r h => by grind⟩

def Effect.row (E : Effect R) (i : Bool) : R × R := if i then (E.b,E.d) else (E.a,E.b)

theorem row_vanishes_iff (E : Effect R) (i s t : Bool) :
    (signs R).vanishes (E.row i) s t ↔
      (if i then (applyEffect E (ray R s t)).2 else (applyEffect E (ray R s t)).1) = 0 := by
  cases i <;> cases s <;> cases t <;>
    simp only [LocalEffects.ScalarSigns.vanishes,signs,Effect.row,applyEffect,ray,
      Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem active_iff (E : Effect R) (s t : Bool) :
    (signs R).active (fun (_ : Unit) i => E.row i) () s t ↔ 0 < energy E s t := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := h
    have nonneg := energy_nonneg E s t
    have ne : energy E s t ≠ 0 := by
      intro hz
      have hh := annihilates E s t hz
      exact hi ((row_vanishes_iff E i s t).mpr (by rw [hh]; cases i <;> rfl))
    grind
  · intro hp
    apply Classical.byContradiction
    intro hn
    have h0 := (row_vanishes_iff E false s t).mp
      (Classical.byContradiction (fun h => hn ⟨false,h⟩))
    have h1 := (row_vanishes_iff E true s t).mp
      (Classical.byContradiction (fun h => hn ⟨true,h⟩))
    simp only [Bool.false_eq_true, ite_false, ite_true] at h0 h1
    unfold energy dot at hp
    rw [h0,h1] at hp
    grind

variable {O : Type}

def sumOf (xs : List O) (f : O → R) : R := (xs.map f).foldr (·+·) 0

def linearEntry (u v : R × R) (a b d : R) :=
  u.1*(a*v.1+b*v.2)+u.2*(b*v.1+d*v.2)

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem sum_linearEntry (xs : List O) (E : O → Effect R) (u v : R × R) :
    sumOf xs (fun i => dot u (applyEffect (E i) v)) =
      linearEntry u v (sumOf xs (fun i => (E i).a)) (sumOf xs (fun i => (E i).b))
        (sumOf xs (fun i => (E i).d)) := by
  induction xs with
  | nil => simp only [sumOf,List.map_nil,List.foldr_nil,linearEntry]; grind
  | cons i xs ih =>
    simp only [sumOf,List.map_cons,List.foldr_cons]
    change dot u (applyEffect (E i) v) + sumOf xs _ = linearEntry u v
      ((E i).a + sumOf xs _) ((E i).b + sumOf xs _) ((E i).d + sumOf xs _)
    rw [ih]
    simp only [linearEntry,dot,applyEffect]
    grind

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem effect_symmetric (E : Effect R) (u v : R × R) :
    dot u (applyEffect E v) = dot v (applyEffect E u) := by
  simp only [dot,applyEffect]
  grind

theorem dot_ray_zero (a b c d : Bool) :
    dot (ray R a b) (ray R c d) = 0 ↔ a = c ∧ b ≠ d := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp only [dot,ray] <;> grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem sumOf_zero (xs : List O) (f : O → R) (h : ∀ o ∈ xs, f o = 0) : sumOf xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + sumOf xs f = 0
    rw [h x List.mem_cons_self,ih (fun i hi => h i (List.mem_cons_of_mem _ hi))]
    grind

/-- Finite completeness for the real restriction of a qubit POVM. -/
structure CompleteEffects (E : O → Effect R) where
  outcomes : List O
  sumA : sumOf outcomes (fun o => (E o).a) = 1
  sumB : sumOf outcomes (fun o => (E o).b) = 0
  sumD : sumOf outcomes (fun o => (E o).d) = 1

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem complete_sum (E : O → Effect R) (p : CompleteEffects E) (u v : R × R) :
    sumOf p.outcomes (fun o => dot u (applyEffect (E o) v)) = dot u v := by
  rw [sum_linearEntry,p.sumA,p.sumB,p.sumD]
  simp only [linearEntry,dot]
  grind

theorem active_rows_spec (E : O → Effect R) (o a b) :
    (signs R).active (fun i => (E i).row) o a b ↔ 0 < energy (E o) a b :=
  active_iff (E o) a b

theorem complete_support (E : O → Effect R) (p : CompleteEffects E) :
    (signs R).CompleteSupport (fun i => (E i).row) := by
  classical
  have orth (a b c d : Bool) :
      (signs R).separates (fun i => (E i).row) a b c d → a = c ∧ b ≠ d := by
    intro separate
    apply (dot_ray_zero (R := R) a b c d).mp
    rw [← complete_sum E p]
    apply sumOf_zero
    intro o _
    by_cases h : energy (E o) c d = 0
    · rw [annihilates _ _ _ h]
      simp only [dot]
      grind
    · have hp : 0 < energy (E o) c d := by have hh := energy_nonneg (E o) c d; grind
      have h' : energy (E o) a b = 0 := by
        apply Classical.byContradiction
        intro hn
        have hpp : 0 < energy (E o) a b := by have hh := energy_nonneg (E o) a b; grind
        exact separate ⟨o,(active_rows_spec E o a b).mpr hpp,(active_rows_spec E o c d).mpr hp⟩
      rw [effect_symmetric, annihilates _ _ _ h']
      simp only [dot]
      grind
  exact ⟨fun a b => Classical.byContradiction (fun h =>
    (orth a b a b (fun ⟨o,ho,_⟩ => h ⟨o,ho⟩)).2 rfl),orth⟩


/-- For any finite family of complete qubit effects, one sharp setting
per site preserves every pair separated by the original measurements. -/
theorem finite_effects_replace {J : Type} {O : J → Type}
    (E : ∀ j, O j → Effect R) (p : ∀ j, CompleteEffects (E j)) :
    ∃ b : J → Bool, ∀ a c a' c' : J → Bool,
      (¬ ∃ o : ∀ j, O j,
        (∀ j, 0 < energy (E j (o j)) (Bool.xor (a j) (c j)) (a j)) ∧
        (∀ j, 0 < energy (E j (o j)) (Bool.xor (a' j) (c' j)) (a' j))) →
      ¬ ∃ o, allows b a c o ∧ allows b a' c' o := by
  obtain ⟨b,hb⟩ := (signs R).fixed_product_sharp_replacement
    (fun j i => (E j i).row) (fun j => complete_support (E j) (p j))
  exact ⟨b,fun a c a' c' h => hb a c a' c' (by simpa only [active_rows_spec] using h)⟩


/-- The determinant condition follows from positivity on all real vectors;
no matrix square root or spectral theorem is needed in dimension two. -/
def ofQuadraticNonnegative (a b d : R)
    (h : ∀ x y : R, 0 ≤ a*x*x + 2*b*x*y+d*y*y) : Effect R := by
  have ha : 0 ≤ a := by have hx := h 1 0; grind
  have hd : 0 ≤ d := by have hx := h 0 1; grind
  refine ⟨a,b,d,ha,hd,?_⟩
  apply Classical.byContradiction
  intro hn
  have bad : a*d < b*b := by grind
  by_cases az : a = 0
  · have hb : 0 < b*b := by rw [az] at bad; grind
    have hh := h (-b*(d+1)) (b*b)
    have hpos : 0 < (b*b)*(b*b) := by
      have hh' := OrderedRing.mul_lt_mul_of_pos_left hb hb
      grind
    have hk : 0 < d+2 := by grind
    have hp : 0 < ((b*b)*(b*b))*(d+2) := by
      have hh' := OrderedRing.mul_lt_mul_of_pos_right hpos hk
      grind
    have hid : a*(-b*(d+1))*(-b*(d+1)) + 2*b*(-b*(d+1))*(b*b)+d*(b*b)*(b*b)
        = -(((b*b)*(b*b))*(d+2)) := by rw [az]; grind
    rw [hid] at hh
    grind
  · have hpos : 0 < a := by grind
    have hh := h (-b) a
    have hk := OrderedRing.mul_lt_mul_of_pos_left bad hpos
    have hid : a*(-b)*(-b)+2*b*(-b)*a+d*a*a = a*(a*d)-a*(b*b) := by grind
    rw [hid] at hh
    grind

end QubitEffects
end ViramelisII
