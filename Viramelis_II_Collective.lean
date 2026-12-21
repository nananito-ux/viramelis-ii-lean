module
public import Viramelis_II_PhysicalAlphabet

@[expose] public section
namespace ViramelisII
namespace Collective
open Lean.Grind QubitEffects PhysicalAlphabet

variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem local_orthogonal (q : R) (a c a' c' : Bool) :
    dot (physicalRay q a c) (physicalRay q a' c') = 0 ↔ a ≠ a' ∧ c ≠ c' := by
  unfold physicalRay
  rw [coordinates_dot]
  have hn : (1+q*q) ≠ 0 := by have hp := scalar_pos q; grind
  have he : (1+q*q)*dot (ray R (a.xor c) a) (ray R (a'.xor c') a') = 0 ↔
      dot (ray R (a.xor c) a) (ray R (a'.xor c') a') = 0 := by grind
  rw [he,dot_ray_zero]
  cases a <;> cases c <;> cases a' <;> cases c' <;> decide

def tensorOverlap {J : Type} (q : R) (js : List J) (a c a' c' : J → Bool) : R :=
  (js.map fun j => dot (physicalRay q (a j) (c j))
    (physicalRay q (a' j) (c' j))).foldr (·*·) 1

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem fold_zero_iff {J : Type} (js : List J) (f : J → R) :
    (js.map f).foldr (·*·) 1 = 0 ↔ ∃ j ∈ js, f j = 0 := by
  induction js with
  | nil =>
    constructor
    · intro h; change (1 : R) = 0 at h; grind
    · rintro ⟨j,h,_⟩; simp at h
  | cons j js ih =>
    simp only [List.map_cons,List.foldr_cons]
    have hm : f j * (js.map f).foldr (·*·) 1 = 0 ↔
        f j = 0 ∨ (js.map f).foldr (·*·) 1 = 0 := by grind
    rw [hm,ih]
    simp only [List.mem_cons]
    grind

theorem tensor_orthogonal {J : Type} (q : R) (js : List J) (a c a' c' : J → Bool) :
    tensorOverlap q js a c a' c' = 0 ↔ ∃ j ∈ js, a j ≠ a' j ∧ c j ≠ c' j := by
  unfold tensorOverlap
  rw [fold_zero_iff]
  simp only [local_orthogonal]

def vxor {V : Type} (u v : V → Bool) : V → Bool := fun i => (u i).xor (v i)

def inKernel {V : Type} (root : V) (flags : List (V × V)) (u : V → Bool) : Prop :=
  u root = false ∧ ∀ e ∈ flags, edgeParity u e = false

theorem kernel_zero {V : Type} (root : V) (flags : List (V × V)) :
    inKernel root flags (fun _ => false) := by
  exact ⟨rfl,fun _ _ => rfl⟩

theorem kernel_xor {V : Type} (root : V) (flags : List (V × V)) (u v : V → Bool)
    (hu : inKernel root flags u) (hv : inKernel root flags v) :
    inKernel root flags (vxor u v) := by
  refine ⟨?_,fun e he => ?_⟩
  · simp [vxor,hu.1,hv.1]
  · change edgeParity (fun i => (u i).xor (v i)) e = false
    rw [edgeParity_add,hu.2 e he,hv.2 e he]
    rfl

theorem parity_difference {V : Type} (u v : V → Bool) (e : V × V) :
    edgeParity u e ≠ edgeParity v e ↔ edgeParity (vxor u v) e = true := by
  change _ ↔ edgeParity (fun i => Bool.xor (u i) (v i)) e = true
  rw [edgeParity_add]
  cases edgeParity u e <;> cases edgeParity v e <;> decide

theorem vxor_nonzero {V : Type} (u v : V → Bool) :
    vxor u v ≠ (fun _ => false) ↔ u ≠ v := by
  have h : vxor u v = (fun _ => false) ↔ u = v := by
    constructor
    · intro he
      funext i
      have hh := congrFun he i
      change Bool.xor (u i) (v i) = false at hh
      exact (show ∀ a b : Bool, Bool.xor a b = false → a = b by decide) _ _ hh
    · rintro rfl
      funext i
      change Bool.xor (u i) (u i) = false
      cases u i <;> rfl
  exact not_congr h

def doubleFlip {V J : Type} (left right : J → V × V) (js : List J)
    (h : V → Bool) : Prop :=
  ∃ j ∈ js, edgeParity h (left j) = true ∧ edgeParity h (right j) = true

def graphOverlap {V J : Type} (q : R) (left right : J → V × V) (js : List J)
    (u v : V → Bool) : R :=
  tensorOverlap q js (fun j => edgeParity u (left j)) (fun j => edgeParity u (right j))
    (fun j => edgeParity v (left j)) (fun j => edgeParity v (right j))

theorem graphOverlap_zero_iff {V J : Type} (q : R) (left right : J → V × V)
    (js : List J) (u v : V → Bool) :
    graphOverlap q left right js u v = 0 ↔ doubleFlip left right js (vxor u v) := by
  unfold graphOverlap doubleFlip
  rw [tensor_orthogonal]
  simp only [parity_difference]

theorem pairwise_orthogonal_iff {V J : Type} (q : R) (root : V)
    (flags : List (V × V)) (left right : J → V × V) (js : List J) :
    (∀ u v, inKernel root flags u → inKernel root flags v → u ≠ v →
      graphOverlap q left right js u v = 0) ↔
    (∀ h, inKernel root flags h → h ≠ (fun _ => false) → doubleFlip left right js h) := by
  constructor
  · intro hp h hh hn
    have hz : (fun _ : V => false) ≠ h := Ne.symm hn
    have he := hp _ _ (kernel_zero root flags) hh hz
    have he' := (graphOverlap_zero_iff q left right js _ _).mp he
    have hh' : vxor (fun _ => false) h = h := by
      funext i
      change Bool.xor false (h i) = h i
      cases h i <;> rfl
    rwa [hh'] at he'
  · intro hp u v hu hv hne
    exact (graphOverlap_zero_iff q left right js u v).mpr
      (hp _ (kernel_xor root flags u v hu hv) ((vxor_nonzero u v).mpr hne))

/-- The restriction of one outcome effect and its complement to the real
two-state span. Their diagonal entries come from exact identification;
their off-diagonal entries add to the (normalized) state overlap. -/
theorem sharp_outcome_forces_zero_overlap (overlap z : R)
    (positive : ∀ x y : R, 0 ≤ 1*x*x+2*z*x*y+0*y*y)
    (complement : ∀ x y : R, 0 ≤ 0*x*x+2*(overlap-z)*x*y+1*y*y) :
    overlap = 0 := by
  have p := (ofQuadraticNonnegative 1 z 0 positive).det
  have c := (ofQuadraticNonnegative 0 (overlap-z) 1 complement).det
  change z*z ≤ 1*0 at p
  change (overlap-z)*(overlap-z) ≤ 0*1 at c
  have hp := square_nonneg z
  have hc := square_nonneg (overlap-z)
  have hz : z*z = 0 := by grind
  have hz' : (overlap-z)*(overlap-z) = 0 := by grind
  grind

/-- The real inner-product identities needed for the orthogonal
projection decoder; only removal of the projection of a vector on a
unit vector is needed. Normalization is expressed on the diagonal. -/
structure ProjectionSpace (S R : Type) [Field R] [LE R] where
  ip : S → S → R
  remove : S → S → S
  nonnegative : ∀ x, 0 ≤ ip x x
  symmetric : ∀ x y, ip x y = ip y x
  remove_cross : ∀ x y z, ip (remove x y) z = ip x z - ip x y * ip y z
  remove_norm : ∀ x y, ip y y = 1 →
    ip (remove x y) (remove x y) = ip x x - ip x y * ip x y

def score {S : Type} (P : ProjectionSpace S R) (u v : S) : R :=
  P.ip u v * P.ip u v

def Orthonormal {S : Type} (P : ProjectionSpace S R) (l : List S) : Prop :=
  (∀ x ∈ l, P.ip x x = 1) ∧ List.Pairwise (fun x y => P.ip x y = 0) l

theorem bessel {S : Type} (P : ProjectionSpace S R) (l : List S)
    (h : Orthonormal P l) (v : S) :
    sumOf l (score P v) ≤ P.ip v v := by
  induction l generalizing v with
  | nil => exact P.nonnegative v
  | cons x l ih =>
    obtain ⟨hn,hp⟩ := h
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hp
    have hu := hn x List.mem_cons_self
    have htail : Orthonormal P l := ⟨fun y hy => hn y (List.mem_cons_of_mem _ hy),ht⟩
    have heq : sumOf l (score P (P.remove v x)) = sumOf l (score P v) := by
      unfold sumOf
      congr 1
      apply List.map_congr_left
      intro y hy
      unfold score
      rw [P.remove_cross,hx y hy]
      grind
    have hh := ih htail (P.remove v x)
    rw [heq,P.remove_norm _ _ hu] at hh
    change score P v x + sumOf l (score P v) ≤ _
    change P.ip v x * P.ip v x + sumOf l (score P v) ≤ P.ip v v
    grind

/-- An outcome family specified by its real quadratic forms. This captures
positivity, completeness, and exact Born probabilities relevant here. -/
structure ProjectionDecoder {S : Type} (P : ProjectionSpace S R) (l : List S) where
  residual : S → R
  residual_pos : ∀ v, 0 ≤ residual v
  complete : ∀ v, sumOf l (score P v) + residual v = P.ip v v
  hit : ∀ x ∈ l, score P x x = 1
  miss : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → score P x y = 0

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem pairwise_ip_zero {S : Type} (P : ProjectionSpace S R) (l : List S)
    (h : List.Pairwise (fun x y => P.ip x y = 0) l)
    {x y : S} (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) : P.ip x y = 0 := by
  induction l with
  | nil => simp at hx
  | cons z zs ih =>
    obtain ⟨hz,ht⟩ := List.pairwise_cons.mp h
    rw [List.mem_cons] at hx hy
    rcases hx with rfl|hx
    · rcases hy with rfl|hy
      · exact False.elim (hne rfl)
      · exact hz _ hy
    · rcases hy with rfl|hy
      · rw [P.symmetric]; exact hz _ hx
      · exact ih ht hx hy

/-- Squared projection on each announced ray, with the remaining weight
assigned to the orthogonal complement. Bessel proves positivity of the
complement on every ambient vector, not only on the announced rays. -/
def projectionDecoder {S : Type} (P : ProjectionSpace S R) (l : List S)
    (h : Orthonormal P l) : ProjectionDecoder P l where
  residual v := P.ip v v - sumOf l (score P v)
  residual_pos v := by have hh := bessel P l h v; grind
  complete v := by grind
  hit x hx := by unfold score; rw [h.1 x hx]; grind
  miss x hx y hy hne := by unfold score; rw [pairwise_ip_zero P l h.2 hx hy hne]; grind

def Coord : Nat → Type
  | 0 => Unit
  | n+1 => Bool × Coord n

def inner {R : Type} [Field R] : (n : Nat) → (Coord n → R) → (Coord n → R) → R
  | 0, u, v => u () * v ()
  | n+1, u, v =>
    inner n (fun i => u (false,i)) (fun i => v (false,i)) +
    inner n (fun i => u (true,i)) (fun i => v (true,i))

def tensorVector {R : Type} [Field R] : (rs : List (R × R)) → Coord rs.length → R
  | [], _ => 1
  | r :: rs, i => (if i.1 then r.2 else r.1) * tensorVector rs i.2

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem inner_scale (n : Nat) (u v : Coord n → R) (a b : R) :
    inner n (fun i => a*u i) (fun i => b*v i) = a*b*inner n u v := by
  induction n with
  | zero => simp only [inner]; grind
  | succ n ih =>
    simp only [inner]
    rw [ih,ih]
    grind

def pairedVector {R : Type} [Field R] (side : Bool) :
    (rs : List ((R × R) × (R × R))) → Coord rs.length → R
  | [], _ => 1
  | r :: rs, i =>
    let v := if side then r.2 else r.1
    (if i.1 then v.2 else v.1) * pairedVector side rs i.2

/- Coordinate expansion of the tensor inner product. -/
omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem inner_tensor (rs : List ((R × R) × (R × R))) :
    inner rs.length (pairedVector false rs) (pairedVector true rs) =
      (rs.map fun r => dot r.1 r.2).foldr (·*·) 1 := by
  induction rs with
  | nil => simp [inner,pairedVector]; grind
  | cons r rs ih =>
    simp only [List.length_cons,inner,pairedVector,List.map_cons,List.foldr_cons]
    change inner rs.length (fun i => r.1.1 * pairedVector false rs i)
      (fun i => r.2.1 * pairedVector true rs i) +
      inner rs.length (fun i => r.1.2 * pairedVector false rs i)
      (fun i => r.2.2 * pairedVector true rs i) = _
    rw [inner_scale,inner_scale,ih]
    simp only [dot]
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem physical_tensor_coordinates {J : Type} (q : R) (js : List J)
    (a c a' c' : J → Bool) :
    let rs := js.map (fun j => (physicalRay q (a j) (c j), physicalRay q (a' j) (c' j)))
    inner rs.length (pairedVector false rs) (pairedVector true rs) =
      tensorOverlap q js a c a' c' := by
  dsimp only
  rw [inner_tensor]
  simp only [tensorOverlap,List.map_map,Function.comp_def]

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem inner_symm (n : Nat) (u v : Coord n → R) :
    inner n u v = inner n v u := by
  induction n with
  | zero => simp only [inner]; grind
  | succ n ih =>
    simp only [inner]
    rw [ih (fun i => u (false,i)),ih (fun i => u (true,i))]

theorem inner_nonnegative (n : Nat) (u : Coord n → R) : 0 ≤ inner n u u := by
  induction n with
  | zero => exact square_nonneg (u ())
  | succ n ih =>
    simp only [inner]
    have h₀ := ih (fun i => u (false,i))
    have h₁ := ih (fun i => u (true,i))
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem inner_subscale (n : Nat) (u v w : Coord n → R) (a : R) :
    inner n (fun i => u i-a*v i) w = inner n u w - a*inner n v w := by
  induction n with
  | zero => simp only [inner]; grind
  | succ n ih =>
    simp only [inner]
    rw [ih,ih]
    grind

def coordinateSpace (R : Type) [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
    [Std.LawfulOrderLT R] [OrderedRing R] (n : Nat) : ProjectionSpace (Coord n → R) R where
  ip := inner n
  remove u v := fun i => u i - inner n u v * v i
  nonnegative := inner_nonnegative n
  symmetric := inner_symm n
  remove_cross u v w := inner_subscale n u v w _
  remove_norm u v hn := by
    let x := fun i => u i - inner n u v*v i
    change inner n x x = inner n u u - inner n u v * inner n u v
    have h₀ : inner n x x = inner n u x - inner n u v*inner n v x :=
      inner_subscale n u v x _
    have h₁ : inner n u x = inner n u u - inner n u v*inner n v u := by
      rw [inner_symm n u x]
      exact inner_subscale n u v u _
    have h₂ : inner n v x = inner n u v - inner n u v*inner n v v := by
      rw [inner_symm n v x]
      exact inner_subscale n u v v _
    rw [h₀,h₁,h₂,hn,← inner_symm n u v]
    grind

def registerState {J : Type} (q : R) (a c : J → Bool) :
    (js : List J) → Coord js.length → R
  | [], _ => 1
  | j :: js, i =>
    let v := physicalRay q (a j) (c j)
    (if i.1 then v.2 else v.1) * registerState q a c js i.2

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem inner_registerState {J : Type} (q : R) (js : List J) (a c a' c' : J → Bool) :
    inner js.length (registerState q a c js) (registerState q a' c' js) =
      tensorOverlap q js a c a' c' := by
  induction js with
  | nil => simp [inner,registerState,tensorOverlap]; grind
  | cons j js ih =>
    simp only [List.length_cons,inner,registerState]
    change inner js.length (fun i => (physicalRay q (a j) (c j)).1 * registerState q a c js i)
      (fun i => (physicalRay q (a' j) (c' j)).1 * registerState q a' c' js i) +
      inner js.length (fun i => (physicalRay q (a j) (c j)).2 * registerState q a c js i)
      (fun i => (physicalRay q (a' j) (c' j)).2 * registerState q a' c' js i) = _
    rw [inner_scale,inner_scale,ih]
    simp only [tensorOverlap,List.map_cons,List.foldr_cons,dot]
    grind

theorem register_norm_pos {J : Type} (q : R) (js : List J) (a c : J → Bool) :
    0 < inner js.length (registerState q a c js) (registerState q a c js) := by
  rw [inner_registerState]
  induction js with
  | nil => change 0 < (1 : R); grind
  | cons j js ih =>
    have hp := physicalRay_norm_pos q (a j) (c j)
    change 0 < dot (physicalRay q (a j) (c j)) (physicalRay q (a j) (c j)) *
      tensorOverlap q js a c a c
    exact (positive_mul_iff hp).mpr ih

end Collective
end ViramelisII
