module
public import Viramelis_II_TapeStream

@[expose] public section
namespace ViramelisII.TapeStream
open TapeDirect (U)

theorem field_decreases {s : List Bool} {a b : U} {r : List Bool}
    (eq : field s a = some (b,r)) : r.length < s.length := by
  induction s generalizing a with
  | nil => simp [field] at eq
  | cons x s ih =>
    cases x
    · simp [field] at eq
      obtain ⟨_,rfl⟩ := eq
      simp
    · have h := ih eq
      simp
      omega

def read (s : List Bool) : Option (U × {r : List Bool // r.length < s.length}) :=
  match _eq : field s [] with
  | none => none
  | some (a,r) => some (a,⟨r,field_decreases _eq⟩)

theorem read_none (s : List Bool) (h : field s [] = none) : read s = none := by
  unfold read
  split <;> simp_all

theorem read_bits (a : U) (s : List Bool) :
    read (bits a s) = some (a,⟨s,field_decreases (a := []) (b := a) (by simp [field_bits])⟩) := by
  unfold read
  split <;> rename_i eq <;> simp [field_bits] at eq
  obtain ⟨rfl,rfl⟩ := eq; rfl

/-- Only one row's five fields are materialized. Blank between rows
is success, whereas blank during a row is a malformed input. -/
def rows (n : U) (u h : List Bool) (s : List Bool) (acc : Bool) : Option Bool :=
  if s.isEmpty then some acc else
  match read s with
  | none => none
  | some (a,s1) =>
    match read s1 with
    | none => none
    | some (b,s2) =>
      match read s2 with
      | none => none
      | some (c,s3) =>
        match read s3 with
        | none => none
        | some (d,s4) =>
          match read s4 with
          | none => none
          | some (q,s5) =>
            if TapeGraphShape.less a n && TapeGraphShape.less b n &&
                TapeGraphShape.less c n && TapeGraphShape.less d n then
              match TapeDirect.basisValue q with
              | none => none
              | some bit => rows n u h s5 (acc || TapeMoves.separation u h a b c d bit)
            else none
termination_by s.length
decreasing_by
  exact Nat.lt_trans s5.property (Nat.lt_trans s4.property
    (Nat.lt_trans s3.property (Nat.lt_trans s2.property s1.property)))

@[simp] theorem bits_not_empty (a : U) (s : List Bool) : (bits a s).isEmpty = false := by
  cases a <;> rfl

theorem rows_closed (n : U) (u h : List Bool) (xs : List U) (acc : Bool) :
    rows n u h (encodePrefix xs []) acc = TapeMoves.rowAcc n u h xs acc := by
  match xs with
  | [] => rw [rows]; rfl
  | [a] | [a,b] | [a,b,c] | [a,b,c,d] =>
    rw [rows]
    simp [encodePrefix,read_bits,read_none [] rfl,TapeMoves.rowAcc]
  | a::b::c::d::q::xs =>
    rw [rows]
    simp [encodePrefix,read_bits,TapeMoves.rowAcc]
    split
    · split
      · rename_i eq
        simp [eq]
      · rename_i bit eq
        simpa [eq,encodePrefix] using rows_closed n u h xs
          (acc || TapeMoves.separation u h a b c d bit)
    · rfl
termination_by xs.length

def evalStream (s u h : List Bool) : Bool :=
  (do
    let (n,r,f,tail) ← header u h s
    let b ← rows n u h tail false
    pure (if TapeMoves.answer .sameLength n u && TapeMoves.answer .sameLength n h then
      !TapeMoves.answer .fetch r u && !TapeMoves.answer .fetch r h && f && h.any id && !b
    else false) : Option Bool).getD true

theorem eval_closed (xs : List U) (u h : List Bool) :
    evalStream (encodePrefix xs []) u h = (TapeMoves.evalBlocks u h xs).getD true := by
  match xs with
  | [] | [_] | [_,_] =>
    simp [evalStream,header,encodePrefix,field_bits,field,TapeMoves.evalBlocks]
  | n::r::k::xs =>
    unfold evalStream
    rw [header_closed]
    by_cases good : TapeGraphShape.less r n = true
    · cases e : TapeMoves.flagAcc n u h k xs true with
      | none => simp [TapeMoves.evalBlocks,good,e]
      | some p =>
        obtain ⟨f,tail⟩ := p
        simp [TapeMoves.evalBlocks,good,e,rows_closed]
    · simp [TapeMoves.evalBlocks,good]

#print axioms field_decreases
#print axioms rows_closed
#print axioms eval_closed
theorem field_partial (j : Nat) (a : U) : field (List.replicate j true) a = none := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => simpa [List.replicate_succ,field] using ih (()::a)

theorem flags_partial (n : U) (u h : List Bool) (k : U) (xs : List U) (j : Nat) (acc : Bool) :
    flags n u h k (encodePrefix xs (List.replicate j true)) acc =
      (TapeMoves.flagAcc n u h k xs acc).map
        (fun p => (p.1,encodePrefix p.2 (List.replicate j true))) := by
  induction k generalizing xs acc with
  | nil => rfl
  | cons x k ih =>
    match xs with
    | [] | [a] => simp [flags, encodePrefix, field_bits, field_partial, TapeMoves.flagAcc]
    | a::b::xs =>
      by_cases good : TapeGraphShape.less a n = true ∧ TapeGraphShape.less b n = true
      · simpa [flags,encodePrefix,field_bits,TapeMoves.flagAcc,good] using
          ih xs (acc && TapeMoves.flag u h a b)
      · simp [flags,encodePrefix,field_bits,TapeMoves.flagAcc,good]

theorem read_partial (j : Nat) : read (List.replicate j true) = none :=
  read_none _ (field_partial j [])

theorem partial_not_empty (j : Nat) : (List.replicate (j+1) true).isEmpty = false := by
  rw [List.replicate_succ]
  rfl

theorem rows_partial (n : U) (u h : List Bool) (xs : List U) (j : Nat) (acc : Bool) :
    rows n u h (encodePrefix xs (List.replicate (j+1) true)) acc = none := by
  match xs with
  | [] => rw [rows]; simp [encodePrefix, read_partial]
  | [a] | [a,b] | [a,b,c] | [a,b,c,d] =>
    rw [rows]
    simp [encodePrefix,read_bits,read_partial]
  | a::b::c::d::q::xs =>
    rw [rows]
    simp [encodePrefix,read_bits]
    cases eq : TapeDirect.basisValue q with
    | none => simp
    | some bit =>
      intro _ _ _ _
      exact rows_partial n u h xs j (acc || TapeMoves.separation u h a b c d bit)
termination_by xs.length

theorem eval_partial (xs : List U) (j : Nat) (u h : List Bool) :
    evalStream (encodePrefix xs (List.replicate (j+1) true)) u h = true := by
  match xs with
  | [] | [_] | [_,_] =>
    simp [evalStream,header,encodePrefix,field_bits,field_partial]
  | n::r::k::xs =>
    unfold evalStream
    simp [header,encodePrefix,field_bits]
    split
    · rw [show List.foldr bits (List.replicate (j+1) true) xs =
        encodePrefix xs (List.replicate (j+1) true) from rfl, flags_partial]
      cases TapeMoves.flagAcc n u h k xs true with
      | none => rfl
      | some p =>
        obtain ⟨f,tail⟩ := p
        simp [rows_partial]
    · rfl

theorem raw_form (s : List Bool) :
    ∃ (xs : List U) (j : Nat), s = encodePrefix xs (List.replicate j true) := by
  induction s with
  | nil => exact ⟨[],0,rfl⟩
  | cons b s ih =>
    obtain ⟨xs,j,rfl⟩ := ih
    cases b
    · exact ⟨[]::xs,j,rfl⟩
    · cases xs with
      | nil => exact ⟨[],j+1,rfl⟩
      | cons a xs => exact ⟨(()::a)::xs,j,rfl⟩

private theorem unit_shift (a cur : U) : a ++ (()::cur) = () :: (a ++ cur) := by
  induction a with
  | nil => rfl
  | cons x a ih => cases x; simp [ih]

private theorem bits_length (a : U) (s : List Bool) :
    (bits a s).length = a.length+1+s.length := by
  induction a with
  | nil => simp [bits]; omega
  | cons x a ih => simp [bits, ih]; omega

private theorem lex_bits (a cur : U) (s : List Bool) (out : List U) (f : Nat)
    (enough : (bits a s).length+1 ≤ f) :
    TapeParser.lex f (bits a s) cur out =
      TapeParser.lex (f-(a.length+1)) s [] ((a++cur)::out) := by
  induction a generalizing cur f with
  | nil =>
    cases f with
    | zero => simp [bits] at enough
    | succ f => rfl
  | cons x a ih =>
    cases x
    cases f with
    | zero => simp [bits] at enough
    | succ f =>
      have e : (bits a s).length+1 ≤ f := by simp [bits] at enough; omega
      rw [show TapeParser.lex (f+1) (bits (()::a) s) cur out =
        TapeParser.lex f (bits a s) (()::cur) out from rfl, ih _ _ e]
      simp only [List.length_cons, List.cons_append, unit_shift]
      congr 1
      omega

private theorem lex_partial (f j : Nat) (cur : U) (out : List U)
    (nonempty : 0 < j + cur.length) :
    TapeParser.lex f (List.replicate j true) cur out = none := by
  induction f generalizing j cur with
  | zero => rfl
  | succ f ih =>
    cases j with
    | zero =>
      cases cur with
      | nil => simp at nonempty
      | cons x a => rfl
    | succ j =>
      simp only [List.replicate_succ, TapeParser.lex]
      exact ih j (()::cur) (by simp; omega)

theorem lex_encoded (xs : List U) (j f : Nat) (out : List U)
    (enough : (encodePrefix xs (List.replicate j true)).length+1 ≤ f) :
    TapeParser.lex f (encodePrefix xs (List.replicate j true)) [] out =
      if j = 0 then some (xs.reverse ++ out) else none := by
  induction xs generalizing f out with
  | nil =>
    cases j with
    | zero =>
      cases f with
      | zero => simp [encodePrefix] at enough
      | succ f => rfl
    | succ j => simp [encodePrefix, lex_partial f (j+1) [] out (by simp)]
  | cons a xs ih =>
    change (bits a (encodePrefix xs (List.replicate j true))).length+1 ≤ f at enough
    change TapeParser.lex f (bits a (encodePrefix xs (List.replicate j true))) [] out = _
    rw [lex_bits _ _ _ _ _ enough, List.append_nil, ih]
    · simp [List.reverse_cons,List.append_assoc]
    · rw [bits_length] at enough
      omega

theorem eval_eq (s u h : List Bool) : evalStream s u h = Certificates.checkReject s u h := by
  rw [← TapeMoves.evaluate_eq]
  obtain ⟨xs,j,rfl⟩ := raw_form s
  unfold TapeMoves.evaluate
  rw [lex_encoded _ _ _ _ (Nat.le_refl _)]
  cases j with
  | zero => simpa using eval_closed xs u h
  | succ j => simpa using eval_partial xs j u h

#print axioms eval_eq
end ViramelisII.TapeStream
