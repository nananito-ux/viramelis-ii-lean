module
public import Viramelis_II_PhysicalAlphabet
@[expose] public section
namespace ViramelisII
namespace EventPartition
open Lean.Grind QubitEffects PhysicalAlphabet

/-- Only binary intersections, complements, and inclusion are used. -/
structure Events (X : Type) where
  top : X
  meet : X → X → X
  compl : X → X
  sub : X → X → Prop
  trans : ∀ {x y z}, sub x y → sub y z → sub x z
  refl : ∀ x, sub x x
  left : ∀ x y, sub (meet x y) x
  right : ∀ x y, sub (meet x y) y

def cells {X : Type} (P : Events X) : List X → X → List X
  | [], t => [t]
  | e :: es, t => cells P es (P.meet t e) ++ cells P es (P.meet t (P.compl e))

theorem cell_sub {X : Type} (P : Events X) (es : List X) {t x : X}
    (hx : x ∈ cells P es t) : P.sub x t := by
  induction es generalizing t with
  | nil =>
    simp [cells] at hx
    subst x
    exact P.refl _
  | cons e es ih =>
    rw [cells,List.mem_append] at hx
    rcases hx with h|h
    · exact P.trans (ih h) (P.left _ _)
    · exact P.trans (ih h) (P.left _ _)

theorem each_side {X : Type} (P : Events X) {es : List X} {t x e : X}
    (hx : x ∈ cells P es t) (he : e ∈ es) :
    P.sub x e ∨ P.sub x (P.compl e) := by
  induction es generalizing t with
  | nil => simp at he
  | cons f fs ih =>
    rw [List.mem_cons] at he
    rw [cells,List.mem_append] at hx
    rcases he with rfl|he
    · rcases hx with h|h
      · exact Or.inl (P.trans (cell_sub P fs h) (P.right _ _))
      · exact Or.inr (P.trans (cell_sub P fs h) (P.right _ _))
    · exact hx.elim (fun h => ih h he) (fun h => ih h he)

variable {R : Type} [Field R] [LE R]

omit [LE R] in theorem sum_append {X : Type} (l m : List X) (f : X → R) :
    sumOf (l++m) f = sumOf l f + sumOf m f := by
  induction l with
  | nil => simp only [List.nil_append,sumOf,List.map_nil,List.foldr_nil]; grind
  | cons x l ih =>
    simp only [List.cons_append]
    change f x + sumOf (l++m) f = (f x + sumOf l f) + sumOf m f
    rw [ih]
    grind

omit [LE R] in theorem sum_cells {X : Type} (P : Events X) (f : X → R)
    (hs : ∀ x y, f (P.meet x y) + f (P.meet x (P.compl y)) = f x)
    (l : List X) (t : X) : sumOf (cells P l t) f = f t := by
  induction l generalizing t with
  | nil => simp only [cells,sumOf,List.map_cons,List.foldr_cons,List.map_nil,List.foldr_nil]; grind
  | cons x xs ih => rw [cells,sum_append,ih,ih,hs]

variable {X : Type}

structure EffectEvents (P : Events X) (E : X → Effect R) where
  topA : (E P.top).a = 1
  topB : (E P.top).b = 0
  topD : (E P.top).d = 1
  addA : ∀ x y, (E (P.meet x y)).a + (E (P.meet x (P.compl y))).a = (E x).a
  addB : ∀ x y, (E (P.meet x y)).b + (E (P.meet x (P.compl y))).b = (E x).b
  addD : ∀ x y, (E (P.meet x y)).d + (E (P.meet x (P.compl y))).d = (E x).d

/-- Use a subtype of list membership to exclude events outside the partition
from later support tests, while retaining the list (including empty cells). -/
def leafList (P : Events X) (l : List X) : List {x // x ∈ cells P l P.top} :=
  (cells P l P.top).attach

omit [LE R] in theorem sum_attach (l : List X) (f : X → R) :
    sumOf l.attach (fun x => f x.val) = sumOf l f := by
  unfold sumOf
  rw [List.attach_map_val]

def coarseComplete (P : Events X) (E : X → Effect R) (p : EffectEvents P E)
    (l : List X) : CompleteEffects (fun x : {x // x ∈ cells P l P.top} => E x.val) where
  outcomes := leafList P l
  sumA := by rw [leafList,sum_attach _ (fun x => (E x).a),sum_cells P _ p.addA,p.topA]
  sumB := by rw [leafList,sum_attach _ (fun x => (E x).b),sum_cells P _ p.addB,p.topB]
  sumD := by rw [leafList,sum_attach _ (fun x => (E x).d),sum_cells P _ p.addD,p.topD]

variable [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

def LocalSeparator (P : Events X) (E : X → Effect R) (q : R)
    (a c a' c' : Bool) (e : X) : Prop :=
  bornNumerator q (E e) a c = 0 ∧ bornNumerator q (E (P.compl e)) a' c' = 0

def BornMonotone (P : Events X) (E : X → Effect R) (q : R) : Prop :=
  ∀ {x y}, P.sub x y → ∀ a c, bornNumerator q (E x) a c ≤ bornNumerator q (E y) a c

theorem born_nonnegative (q : R) (hq : q*q+2*q=1) (hp : 0 < q)
    (E : Effect R) (a c : Bool) : 0 ≤ bornNumerator q E a c := by
  have hn := quadratic_nonnegative E (physicalRay q a c)
  by_cases hz : 0 < dot (physicalRay q a c) (applyEffect E (physicalRay q a c))
  · have hh := (born_support q hq hp E a c).mpr hz
    grind
  · have hh : dot (physicalRay q a c) (applyEffect E (physicalRay q a c)) = 0 := by grind
    have hc := born_cleared q hq E a c
    dsimp only at hc
    rw [hh] at hc
    have hn0 : dot (physicalRay q a c) (physicalRay q a c) ≠ 0 := by
      have hnpos := physicalRay_norm_pos q a c
      grind
    have he : dot (physicalRay q a c) (physicalRay q a c) * bornNumerator q E a c = 0 := by grind
    grind

theorem monotone_of_split (P : Events X) (E : X → Effect R) (p : EffectEvents P E)
    (q : R) (hq : q*q+2*q=1) (hp : 0 < q)
    (inter : ∀ {x y}, P.sub x y → P.meet y x = x) : BornMonotone P E q := by
  intro x y h a c
  have ha := p.addA y x
  have hb := p.addB y x
  have hd := p.addD y x
  rw [inter h] at ha hb hd
  have hh : bornNumerator q (E x) a c +
      bornNumerator q (E (P.meet y (P.compl x))) a c = bornNumerator q (E y) a c := by
    unfold bornNumerator
    grind
  have hn := born_nonnegative q hq hp (E (P.meet y (P.compl x))) a c
  grind

theorem coarse_separates (P : Events X) (E : X → Effect R) (q : R)
    (hm : BornMonotone P E q) (l : List X) {e : X} (he : e ∈ l)
    {a c a' c' : Bool} (hs : LocalSeparator P E q a c a' c' e) :
    ¬ ∃ x : {x // x ∈ cells P l P.top},
      0 < bornNumerator q (E x.val) a c ∧ 0 < bornNumerator q (E x.val) a' c' := by
  rintro ⟨x,hx,hy⟩
  rcases each_side P x.property he with h|h
  · have hh := hm h a c
    rw [hs.1] at hh
    grind
  · have hh := hm h a' c'
    rw [hs.2] at hh
    grind

def labels : List Bool := [false,true]

noncomputable def witnesses (P : Events X) (E : X → Effect R) (q : R) : List X := by
  classical
  exact labels.flatMap fun a => labels.flatMap fun c => labels.flatMap fun a' =>
    labels.filterMap fun c' => if h : ∃ e, LocalSeparator P E q a c a' c' e then
      some (Classical.choose h) else none

omit [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in theorem witnesses_cover (P : Events X) (E : X → Effect R) (q : R)
    {a c a' c' : Bool} (h : ∃ e, LocalSeparator P E q a c a' c' e) :
    ∃ e ∈ witnesses P E q, LocalSeparator P E q a c a' c' e := by
  classical
  refine ⟨Classical.choose h,?_,Classical.choose_spec h⟩
  unfold witnesses
  rw [List.mem_flatMap]
  refine ⟨a,by cases a <;> simp [labels],?_⟩
  rw [List.mem_flatMap]
  refine ⟨c,by cases c <;> simp [labels],?_⟩
  rw [List.mem_flatMap]
  refine ⟨a',by cases a' <;> simp [labels],?_⟩
  rw [List.mem_filterMap]
  exact ⟨c',by cases c' <;> simp [labels],by simp [h]⟩

/-- Sharp replacement for event-valued local measurements once each
globally separated pair has a local separating event. Product-law
localization is deliberately outside this lemma. -/
theorem event_effects_replace (q : R) (hq : q*q+2*q=1) (hp : 0 < q)
    {J : Type} {X : J → Type} (P : ∀ j, Events (X j))
    (E : ∀ j, X j → Effect R) (p : ∀ j, EffectEvents (P j) (E j))
    (inter : ∀ j {x y}, (P j).sub x y → (P j).meet y x = x) :
    ∃ b : J → Bool, ∀ a c a' c' : J → Bool,
      (∃ j e, LocalSeparator (P j) (E j) q (a j) (c j) (a' j) (c' j) e) →
      ¬ ∃ o, allows b a c o ∧ allows b a' c' o := by
  let l := fun j => witnesses (P j) (E j) q
  obtain ⟨b,hb⟩ := physical_finite_effects_replace q hq hp
    (fun j (x : {x // x ∈ cells (P j) (l j) (P j).top}) => E j x.val)
    (fun j => coarseComplete (P j) (E j) (p j) (l j))
  refine ⟨b,fun a c a' c' ⟨j,e,h⟩ => hb a c a' c' ?_⟩
  obtain ⟨f,hf,hfs⟩ := witnesses_cover (P j) (E j) q ⟨e,h⟩
  rintro ⟨o,ho,ho'⟩
  exact coarse_separates (P j) (E j) q (monotone_of_split (P j) (E j) (p j) q hq hp (inter j)) (l j) hf hfs ⟨o j,ho j,ho' j⟩

end EventPartition
end ViramelisII
