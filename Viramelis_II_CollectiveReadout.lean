module
public import Viramelis_II_Collective

@[expose] public section
namespace ViramelisII
namespace CollectiveReadout
open Lean.Grind QubitEffects Collective
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

abbrev Vec (R : Type) (n : Nat) := Coord n → R

def combo {R : Type} [Field R] {n : Nat} (u v : Vec R n) (x y : R) : Vec R n :=
  fun i => x*u i+y*v i

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem inner_combo {n : Nat} (u v w : Vec R n) (x y : R) :
    inner n (combo u v x y) w = x*inner n u w+y*inner n v w := by
  induction n with
  | zero => simp only [inner,combo]; grind
  | succ n ih =>
    simp only [inner]
    change inner n (combo (fun i => u (false,i)) (fun i => v (false,i)) x y) (fun i => w (false,i)) +
      inner n (combo (fun i => u (true,i)) (fun i => v (true,i)) x y) (fun i => w (true,i)) = _
    rw [ih,ih]
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem combo_norm {n : Nat} (u v : Vec R n) (x y : R) :
    inner n (combo u v x y) (combo u v x y) =
      inner n u u*x*x+2*inner n u v*x*y+inner n v v*y*y := by
  rw [inner_combo,inner_symm n u (combo u v x y),inner_symm n v (combo u v x y),
    inner_combo,inner_combo,inner_symm n v u]
  grind

/-- Finite real POVM model: a symmetric quadratic outcome for every
message, one residual outcome, positivity and a complete sum. The combo
law is the two-dimensional restriction of a symmetric bilinear effect.
A complete enumeration makes the complement inequality a consequence. -/
structure Joint {M : Type} {n : Nat} (messages : List M) (ψ : M → Vec R n) where
  E : M → Vec R n → Vec R n → R
  rest : Vec R n → R
  positive : ∀ m u, 0 ≤ E m u u
  contains : ∀ m, m ∈ messages
  rest_pos : ∀ u, 0 ≤ rest u
  total : ∀ u, sumOf messages (fun m => E m u u) + rest u = inner n u u
  expand : ∀ m u v x y, E m (combo u v x y) (combo u v x y) =
    E m u u*x*x+2*E m u v*x*y+E m v v*y*y
  exact : ∀ m, E m (ψ m) (ψ m) = 1
  off : ∀ m k, m ≠ k → E m (ψ k) (ψ k) = 0

theorem sum_nonneg {M : Type} (l : List M) (f : M → R) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumOf l f := by
  induction l with
  | nil => change 0 ≤ (0 : R); grind
  | cons j l ih =>
    change 0 ≤ f j + sumOf l f
    have hj := h j
    grind

theorem member_le_sum {M : Type} (l : List M) (f : M → R) (h : ∀ i, 0 ≤ f i)
    {i : M} (hi : i ∈ l) : f i ≤ sumOf l f := by
  induction l with
  | nil => simp at hi
  | cons j l ih =>
    change f i ≤ f j + sumOf l f
    rcases List.mem_cons.mp hi with rfl|hm
    · have hp := sum_nonneg l f h
      grind
    · have hp := h j
      have hh := ih hm
      grind

theorem below_identity {M : Type} {n : Nat} {ms : List M} {ψ : M → Vec R n}
    (J : Joint ms ψ) (m : M) (u : Vec R n) : J.E m u u ≤ inner n u u := by
  have hm := member_le_sum ms (fun k => J.E k u u) (fun k => J.positive k u) (J.contains m)
  have hr := J.rest_pos u
  have ht := J.total u
  grind

theorem joint_orthogonal {M : Type} {n : Nat} {ms : List M} {ψ : M → Vec R n}
    (J : Joint ms ψ) (unit : ∀ m, inner n (ψ m) (ψ m) = 1) :
    ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0 := by
  intro m k hne
  let u := ψ m
  let v := ψ k
  have hm := J.exact m
  have hk := J.off m k hne
  apply sharp_outcome_forces_zero_overlap (inner n u v) (J.E m u v)
  · intro x y
    have hh := J.positive m (combo u v x y)
    rw [J.expand, hm,hk] at hh
    exact hh
  · intro x y
    have hh := below_identity J m (combo u v x y)
    rw [J.expand,combo_norm,hm,hk,unit m,unit k] at hh
    grind

theorem orthonormal_map {M : Type} {n : Nat} (ms : List M) (ψ : M → Vec R n)
    (hn : ms.Nodup) (unit : ∀ m, inner n (ψ m) (ψ m) = 1)
    (orth : ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0) :
    Orthonormal (coordinateSpace R n) (ms.map ψ) := by
  constructor
  · intro x hx
    obtain ⟨m,_,rfl⟩ := List.mem_map.mp hx
    exact unit m
  · rw [List.pairwise_map]
    exact hn.imp (fun h => orth _ _ h)

def rank {M : Type} {n : Nat} (ψ : M → Vec R n) (m : M) (u v : Vec R n) : R :=
  inner n u (ψ m) * inner n v (ψ m)

def joint_of_orthogonal {M : Type} {n : Nat} (ms : List M) (ψ : M → Vec R n)
    (hn : ms.Nodup) (cover : ∀ m, m ∈ ms) (unit : ∀ m, inner n (ψ m) (ψ m) = 1)
    (orth : ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0) : Joint ms ψ where
  E := rank ψ
  rest := (projectionDecoder (coordinateSpace R n) (ms.map ψ)
    (orthonormal_map ms ψ hn unit orth)).residual
  positive m u := square_nonneg (inner n u (ψ m))
  contains := cover
  rest_pos := (projectionDecoder _ _ (orthonormal_map ms ψ hn unit orth)).residual_pos
  total u := by
    have h := (projectionDecoder _ _ (orthonormal_map ms ψ hn unit orth)).complete u
    simpa only [sumOf,List.map_map,Function.comp_def,score,coordinateSpace,rank] using h
  expand m u v x y := by unfold rank; rw [inner_combo]; grind
  exact m := by unfold rank; rw [unit]; grind
  off m k hne := by
    unfold rank
    rw [orth k m (Ne.symm hne)]
    grind

theorem joint_iff {M : Type} {n : Nat} (ms : List M) (ψ : M → Vec R n)
    (hn : ms.Nodup) (cover : ∀ m, m ∈ ms) (unit : ∀ m, inner n (ψ m) (ψ m) = 1) :
    Nonempty (Joint ms ψ) ↔ ∀ m k, m ≠ k → inner n (ψ m) (ψ k) = 0 := by
  exact ⟨fun ⟨J⟩ => joint_orthogonal J unit, fun h => ⟨joint_of_orthogonal ms ψ hn cover unit h⟩⟩

abbrev Message {V : Type} (root : V) (flags : List (V × V)) :=
  {u : V → Bool // inKernel root flags u}

def graphState {V J : Type} (q : R) (js : List J) (left right : J → V × V)
    (u : V → Bool) : Vec R js.length :=
  registerState q (fun j => edgeParity u (left j)) (fun j => edgeParity u (right j)) js

/-- The only field assumption beyond ordinary order is existence of a
normalizing scalar for a positive squared norm (automatic over the reals). -/
def HasNormalization (R : Type) [Field R] [LT R] : Prop :=
  ∀ t : R, 0 < t → ∃ d : R, d*d*t = 1

noncomputable def normalizer {n : Nat} (H : HasNormalization R) (u : Vec R n)
    (hu : 0 < inner n u u) : R := Classical.choose (H (inner n u u) hu)

omit [LE R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem normalizer_eq {n : Nat} (H : HasNormalization R) (u : Vec R n)
    (hu : 0 < inner n u u) :
    (normalizer H u hu)*(normalizer H u hu)*inner n u u=1 :=
  Classical.choose_spec (H (inner n u u) hu)

noncomputable def normalizedGraphState {V J : Type} (H : HasNormalization R)
    (q : R) (js : List J) (left right : J → V × V) (u : V → Bool) : Vec R js.length :=
  fun i => normalizer H (graphState q js left right u) (register_norm_pos q js _ _) *
    graphState q js left right u i

theorem normalized_unit {V J : Type} (H : HasNormalization R)
    (q : R) (js : List J) (left right : J → V × V) (u : V → Bool) :
    inner js.length (normalizedGraphState H q js left right u)
      (normalizedGraphState H q js left right u) = 1 := by
  unfold normalizedGraphState
  rw [inner_scale]
  exact normalizer_eq _ _ _

theorem normalized_zero {V J : Type} (H : HasNormalization R)
    (q : R) (js : List J) (left right : J → V × V) (u v : V → Bool) :
    inner js.length (normalizedGraphState H q js left right u)
      (normalizedGraphState H q js left right v) = 0 ↔ graphOverlap q left right js u v = 0 := by
  unfold normalizedGraphState
  rw [inner_scale]
  have h₁ := normalizer_eq H (graphState q js left right u) (register_norm_pos q js _ _)
  have h₂ := normalizer_eq H (graphState q js left right v) (register_norm_pos q js _ _)
  have he : inner js.length (graphState q js left right u) (graphState q js left right v) =
      graphOverlap q left right js u v := inner_registerState q js _ _ _ _
  rw [he]
  grind

/-- COL on the rooted zero-flag layer, for normalized product states and
finite real-outcome quadratic POVMs (one outcome per message plus residual).
The list is a duplicate-free enumeration of all allowed messages. -/
theorem graph_col_iff {V J : Type} (H : HasNormalization R) (q : R)
    (root : V) (flags : List (V × V)) (js : List J) (left right : J → V × V)
    (ms : List (Message root flags)) (hn : ms.Nodup) (cover : ∀ m, m ∈ ms) :
    Nonempty (Joint ms (fun m => normalizedGraphState H q js left right m.val)) ↔
      ∀ h, inKernel root flags h → h ≠ (fun _ => false) → doubleFlip left right js h := by
  rw [joint_iff ms _ hn cover (fun m => normalized_unit H q js left right m.val)]
  rw [← pairwise_orthogonal_iff q root flags left right js]
  constructor
  · intro hp u v hu hv hneq
    exact (normalized_zero H q js left right u v).mp
      (hp ⟨u,hu⟩ ⟨v,hv⟩ (fun h => hneq (congrArg Subtype.val h)))
  · intro hp m k hneq
    exact (normalized_zero H q js left right m.val k.val).mpr
      (hp m.val k.val m.property k.property (fun h => hneq (Subtype.ext h)))

end CollectiveReadout
end ViramelisII
