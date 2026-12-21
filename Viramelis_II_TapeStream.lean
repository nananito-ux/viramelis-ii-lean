module
public import Viramelis_II_TapeMoves

@[expose] public section
namespace ViramelisII.TapeStream
open TapeDirect (U)

/-- Read exactly one delimited field from the current input head, with no
initial traversal of the rest of the input. -/
def field : List Bool → U → Option (U × List Bool)
  | [], _ => none
  | false :: tail, acc => some (acc,tail)
  | true :: tail, acc => field tail (()::acc)

theorem field_sim (s : List Bool) (a : U) (f : Nat) (hf : s.length+1 ≤ f) :
    field s a = TapeParser.readField f s a := by
  induction s generalizing a f with
  | nil => cases f <;> simp_all [field,TapeParser.readField]
  | cons b s ih =>
    cases f with
    | zero => omega
    | succ f =>
      cases b
      · rfl
      · exact ih (()::a) f (by simpa using hf)

/-- Specification only: encode one unary field in the source alphabet. -/
def bits (a : U) (rest : List Bool) : List Bool :=
  match a with
  | [] => false :: rest
  | _::a => true :: bits a rest

private theorem unit_commute (a acc : U) : a ++ (()::acc) = ()::(a ++ acc) := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x; simp [ih]

theorem field_bits (a acc : U) (rest : List Bool) :
    field (bits a rest) acc = some (a ++ acc,rest) := by
  induction a generalizing acc with
  | nil => rfl
  | cons x a ih =>
    cases x
    simp [bits,field,ih,unit_commute]

def flags (n : U) (u h : List Bool) :
    U → List Bool → Bool → Option (Bool × List Bool)
  | [], s, acc => some (acc,s)
  | _::k, s, acc => do
    let (a,t) ← field s []
    let (b,r) ← field t []
    if TapeGraphShape.less a n && TapeGraphShape.less b n then
      flags n u h k r (acc && TapeMoves.flag u h a b)
    else none

/-- Encode a finite field prefix and append the unread input verbatim. -/
def encodePrefix (xs : List U) (tail : List Bool) := xs.foldr bits tail

theorem flags_prefix (n : U) (u h : List Bool) (k : U) (xs : List U)
    (tail : List Bool) (acc : Bool) (enough : 2*k.length ≤ xs.length) :
    flags n u h k (encodePrefix xs tail) acc =
      (TapeMoves.flagAcc n u h k xs acc).map (fun p => (p.1,encodePrefix p.2 tail)) := by
  induction k generalizing xs acc with
  | nil => rfl
  | cons x k ih =>
    cases xs with
    | nil => simp at enough
    | cons a xs =>
      cases xs with
      | nil => simp at enough; omega
      | cons b xs =>
        have rem : 2*k.length ≤ xs.length := by simp at enough; omega
        by_cases valid : TapeGraphShape.less a n = true ∧ TapeGraphShape.less b n = true
        · simpa [flags,encodePrefix,field_bits,TapeMoves.flagAcc,valid] using
            ih xs (acc && TapeMoves.flag u h a b) rem
        · simp [flags,encodePrefix,field_bits,TapeMoves.flagAcc,valid]

theorem flags_closed (n : U) (u h : List Bool) (k : U) (xs : List U) (acc : Bool) :
    flags n u h k (encodePrefix xs []) acc =
      (TapeMoves.flagAcc n u h k xs acc).map (fun p => (p.1,encodePrefix p.2 [])) := by
  induction k generalizing xs acc with
  | nil => rfl
  | cons x k ih =>
    cases xs with
    | nil => rfl
    | cons a xs =>
      cases xs with
      | nil => simp [flags,encodePrefix,field_bits,field,TapeMoves.flagAcc]
      | cons b xs =>
        by_cases valid : TapeGraphShape.less a n = true ∧ TapeGraphShape.less b n = true
        · simpa [flags,encodePrefix,field_bits,TapeMoves.flagAcc,valid] using
            ih xs (acc && TapeMoves.flag u h a b)
        · simp [flags,encodePrefix,field_bits,TapeMoves.flagAcc,valid]

def header (u h s : List Bool) : Option (U × U × Bool × List Bool) := do
  let (n,s) ← field s []
  let (r,s) ← field s []
  let (k,s) ← field s []
  if TapeGraphShape.less r n then
    let (f, tail) ← flags n u h k s true
    pure (n,r,f,tail)
  else none

theorem header_prefix (u h : List Bool) (n r k : U) (xs : List U)
    (tail : List Bool) (enough : 2*k.length ≤ xs.length) :
    header u h (encodePrefix (n::r::k::xs) tail) =
      if TapeGraphShape.less r n then
        (TapeMoves.flagAcc n u h k xs true).map (fun p => (n,r,p.1,encodePrefix p.2 tail))
      else none := by
  simp [header, encodePrefix, field_bits]
  change (if TapeGraphShape.less r n then _ else none) = _
  split
  · rw [show List.foldr bits tail xs = encodePrefix xs tail from rfl, flags_prefix _ _ _ _ _ _ _ enough]
    cases TapeMoves.flagAcc n u h k xs true <;> rfl
  · rfl

theorem header_closed (u h : List Bool) (n r k : U) (xs : List U) :
    header u h (encodePrefix (n::r::k::xs) []) =
      if TapeGraphShape.less r n then
        (TapeMoves.flagAcc n u h k xs true).map (fun p => (n,r,p.1,encodePrefix p.2 []))
      else none := by
  simp [header, encodePrefix, field_bits]
  change (if TapeGraphShape.less r n then _ else none) = _
  split
  · rw [show List.foldr bits [] xs = encodePrefix xs [] from rfl, flags_closed]
    cases TapeMoves.flagAcc n u h k xs true <;> rfl
  · rfl

#print axioms flags_closed
#print axioms header_closed
#print axioms field_sim
#print axioms flags_prefix
#print axioms header_prefix
end ViramelisII.TapeStream
