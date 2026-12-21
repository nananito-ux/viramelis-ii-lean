module
public import Viramelis_II_TapeParser

@[expose] public section
namespace ViramelisII.TapeGraphShape
open BitLanguage TapeParser

abbrev Unary := List Unit

/-- Synchronized comparison uses one cell from each unary tape per tick.
A blank on the first tape with a marker on the second means less-than. -/
def less : Unary → Unary → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | _ :: x, _ :: y => less x y

theorem less_correct (x y : Unary) :
    less x y = decide (x.length < y.length) := by
  induction x generalizing y with
  | nil => cases y <;> simp [less]
  | cons a x ih => cases y <;> simp [less, ih]

def compareCost : Unary → Unary → Nat
  | _ :: x, _ :: y => compareCost x y + 1
  | _, _ => 1

theorem compareCost_le (x y : Unary) :
    compareCost x y ≤ x.length + 1 ∧ compareCost x y ≤ y.length + 1 := by
  induction x generalizing y with
  | nil => cases y <;> simp [compareCost]
  | cons a x ih =>
    cases y with
    | nil => simp [compareCost]
    | cons b y =>
      have ⟨hl,hr⟩ := ih y
      simp only [compareCost, List.length_cons]
      omega

def basis (b : Unary) : Bool :=
  match b with | [] | [_] => true | _ => false

theorem basis_correct (b : Unary) :
    basis b = (bit b.length).isSome := by
  match b with
  | [] | [_] | _ :: _ :: _ => rfl

/-- Skip exactly two fields for each flag countdown marker, requiring
valid endpoints. No natural-number subtraction or comparison is used. -/
def flags (n : Unary) : Unary → List Unary → Option (List Unary)
  | [], xs => some xs
  | _ :: k, a :: b :: xs =>
    if less a n && less b n then flags n k xs else none
  | _, _ => none

theorem flags_correct (n k : Unary) (xs : List Unary) :
    (flags n k xs).map (List.map List.length) =
      (readFlags n.length k.length (xs.map List.length)).map Prod.snd := by
  induction k generalizing xs with
  | nil => rfl
  | cons tick k ih =>
    match xs with
    | [] | [_] => rfl
    | a :: b :: xs =>
      by_cases ha : a.length < n.length <;> by_cases hb : b.length < n.length
      all_goals simp [flags, readFlags, less_correct, vertex, ha, hb]
      rw [ih]
      cases readFlags n.length k.length (xs.map List.length) with
      | none => rfl
      | some p => obtain ⟨es,tail⟩ := p; rfl

/-- Paired registers occupy fixed groups of five fields: four in-range
endpoints, followed by a basis bit (zero or one). -/
def rows (n : Unary) : List Unary → Bool
  | [] => true
  | a :: b :: c :: d :: q :: xs =>
    less a n && less b n && less c n && less d n && basis q && rows n xs
  | _ => false

theorem rows_correct (n : Unary) (xs : List Unary) :
    rows n xs = (readRows n.length (xs.map List.length)).isSome := by
  induction xs using rows.induct with
  | case1 => rfl
  | case2 a b c d q xs ih =>
    rw [rows, ih, basis_correct]
    by_cases ha : a.length < n.length <;> by_cases hb : b.length < n.length <;>
      by_cases hc : c.length < n.length <;> by_cases hd : d.length < n.length
    all_goals simp [readRows, less_correct, vertex, ha, hb, hc, hd]
    cases bit q.length <;> cases readRows n.length (xs.map List.length) <;> rfl
  | case3 s he hs =>
    match s with
    | [] => exact False.elim (he rfl)
    | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
    | a :: b :: c :: d :: q :: xs => exact False.elim (hs a b c d q xs rfl)

def graph : List Unary → Bool
  | n :: root :: k :: xs =>
    if less root n then
      match flags n k xs with
      | none => false
      | some tail => rows n tail
    else false
  | _ => false

theorem graph_correct (xs : List Unary) :
    graph xs = (readGraph (xs.map List.length)).isSome := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | n :: root :: k :: xs =>
    by_cases hr : root.length < n.length
    · have hflags := flags_correct n k xs
      cases hf : flags n k xs <;> cases hg : readFlags n.length k.length (xs.map List.length)
      all_goals simp [hf,hg] at hflags
      · simp [graph,readGraph,less_correct,vertex,hr,hf,hg]
      · rename_i tail p
        obtain ⟨es,rest⟩ := p
        simp [graph,readGraph,less_correct,vertex,hr,hf,hg,rows_correct,hflags]
        cases readRows n.length rest <;> rfl
    · simp [graph,readGraph,less_correct,vertex,hr]

def validate (s : List Bool) : Bool :=
  match lex (s.length+1) s [] [] with
  | none => false
  | some out => graph out.reverse

theorem validate_correct (s : List Bool) : validate s = (decode s).isSome := by
  have h := lex_decode_equivalent s
  cases hs : lex (s.length+1) s [] [] with
  | none =>
    simp [hs] at h
    simp [validate,hs,← h]
  | some fields =>
    simp [hs] at h
    simp [validate,hs,graph_correct,← h]

#print axioms validate_correct
#print axioms compareCost_le

end ViramelisII.TapeGraphShape
