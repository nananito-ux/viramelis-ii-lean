module
public import Viramelis_II_NumericTotal

@[expose] public section
namespace ViramelisII.PathShade
open NumericPhysical DataRealization

/-- One pass over adjacent terminal shades; true means the direct edge,
false means the longer path through an extra vertex. -/
def adjacent : List Bool → List Bool
  | [] => []
  | [_] => []
  | a::b::xs => (a == b)::adjacent (b::xs)

theorem adjacent_length (xs : List Bool) : (adjacent xs).length = xs.length-1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b xs => simp only [adjacent,List.length_cons] at *; omega

theorem adjacent_get (xs : List Bool) (i : Nat) (h : i+1 < xs.length) :
    (adjacent xs)[i]? = some (((xs[i]?).getD false) == ((xs[i+1]?).getD false)) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons a xs ih =>
    cases xs with
    | nil => simp at h
    | cons b xs =>
      cases i with
      | zero => rfl
      | succ i =>
        have H := ih i (by simp at h ⊢; omega)
        simpa [adjacent] using H

def shades {R : Type} (q : R → EdgePair Nat) (all : List (Endpoint R)) (v : Nat) : List Bool :=
    (terminals q all v).map Prod.snd

theorem shades_length {R : Type} (q : R → EdgePair Nat) (all : List (Endpoint R)) (v : Nat) :
    (shades q all v).length-1 = chainLength q all v := by simp [shades,chainLength]

theorem shade_get {R : Type} (q : R → EdgePair Nat) (all : List (Endpoint R)) (v i : Nat) :
    ((shades q all v)[i]?).getD false = numericColour q all v i := by
  simp only [shades,numericColour,List.getElem?_map]
  cases (terminals q all v)[i]? <;> rfl

theorem adjacent_colour {R : Type} (q : R → EdgePair Nat) (all : List (Endpoint R)) (v i : Nat)
    (h : i < chainLength q all v) :
    (adjacent (shades q all v))[i]? =
      some (numericColour q all v i == numericColour q all v (i+1)) := by
  have H := adjacent_get (shades q all v) i (by rw [← shades_length] at h; omega)
  rwa [shade_get,shade_get] at H

/-- Use a single adjacency pass rather than repeatedly retrieving pairs of
terminal colours. Output order is the original local vertex/flag order. -/
def vertices (v : Nat) (a : List Bool) : List VertexCode :=
  ((List.range (a.length+1)).map fun i => ⟨v,.terminal,i⟩) ++
  ((List.range a.length).map fun i => ⟨v,.middle,i⟩) ++
  ((List.range a.length).filterMap fun i => if a[i]?.getD true then none else some ⟨v,.extra,i⟩)

def flags (v : Nat) (a : List Bool) : List FlagCode :=
  ((List.range a.length).map fun i => ⟨v,.left,i⟩) ++
  ((List.range a.length).filterMap fun i => if a[i]?.getD true then some ⟨v,.direct,i⟩ else none) ++
  ((List.range a.length).filterMap fun i => if a[i]?.getD true then none else some ⟨v,.cross,i⟩) ++
  ((List.range a.length).filterMap fun i => if a[i]?.getD true then none else some ⟨v,.right,i⟩)

theorem filterMap_agree {A B : Type} (xs : List A) (f g : A → Option B) (h : ∀ a ∈ xs, f a = g a) :
    xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.filterMap_cons,List.filterMap_cons,h a List.mem_cons_self,ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem vertex_codes_agree {R : Type} (q : R → EdgePair Nat) (all : List (Endpoint R)) (v : Nat) :
    vertices v (adjacent (shades q all v)) =
      localVertexCodes v (chainLength q all v) (numericColour q all v) := by
  unfold vertices localVertexCodes
  rw [adjacent_length,shades_length]
  congr 1
  apply filterMap_agree
  intro i hi
  rw [adjacent_colour q all v i (List.mem_range.mp hi)]
  simp

theorem flag_codes_agree {R : Type} (q : R → EdgePair Nat) (all : List (Endpoint R)) (v : Nat) :
    flags v (adjacent (shades q all v)) =
      localFlagCodes v (chainLength q all v) (numericColour q all v) := by
  unfold flags localFlagCodes
  rw [adjacent_length,shades_length]
  congr 1
  · congr 1
    · congr 1
      apply filterMap_agree
      intro i hi
      rw [adjacent_colour q all v i (List.mem_range.mp hi)]
      simp
    · apply filterMap_agree
      intro i hi
      rw [adjacent_colour q all v i (List.mem_range.mp hi)]
      simp
  · apply filterMap_agree
    intro i hi
    rw [adjacent_colour q all v i (List.mem_range.mp hi)]
    simp

#print axioms vertex_codes_agree
#print axioms flag_codes_agree
end ViramelisII.PathShade
