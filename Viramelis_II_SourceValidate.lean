module
public import Viramelis_II_TotalSource
public import Viramelis_II_TapeRows
public import Viramelis_II_FixStream

@[expose] public section
namespace ViramelisII.SourceValidate
open BitLanguage SourceBits TotalSource
open TapeStream (field)
open TapeGraphShape (less)
abbrev U := List Unit

/-- Gate references are newest-first indices in the current live-wire
table. No circuit is materialized to validate the references. -/
def validTokens : Nat → Nat → List Nat → Bool
  | live,out,[] => decide (out < live)
  | live,out,a::b::c::xs =>
      decide (a < live ∧ b < live ∧ c < live) && validTokens (live+1) out xs
  | _,_,_ => false

theorem validTokens_spec (live out : Nat) (xs : List Nat) :
    validTokens live out xs = true ↔ ∃ gs, readGates xs = some gs ∧ valid gs live out := by
  induction xs using readGates.induct generalizing live with
  | case1 => simp [validTokens,readGates,valid]
  | case2 a b c xs ih =>
    cases hg : readGates xs with
    | none =>
      have he : validTokens (live+1) out xs ≠ true := by
        intro h
        obtain ⟨gs,e,_⟩ := (ih (live+1)).mp h
        simp [hg] at e
      simp [validTokens,readGates,hg,he]
    | some gs =>
      have e : validTokens (live+1) out xs = true ↔ valid gs (live+1) out := by
        simpa [hg] using (ih (live+1))
      simp [validTokens,readGates,valid,hg,e,and_assoc]
  | case3 ys h0 h1 =>
    have e : readGates ys = none := by
      unfold readGates
      split
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 _ _ _ _ rfl)
      · rfl
    have ep : validTokens live out ys = false := by
      unfold validTokens
      split
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 _ _ _ _ rfl)
      · rfl
    simp [e,ep]

def liveCount (check : Bool) (n j : Nat) : Nat := if check then 2+j else 3+n+j

def validSourceTokens (check : Bool) : List Nat → Bool
  | n::j::out::xs =>
      (if check then decide (n = 0) else true) &&
      validTokens (liveCount check n j) out xs
  | _ => false

theorem validSourceTokens_spec (check : Bool) (xs : List Nat) :
    validSourceTokens check xs = true ↔
      ∃ c, readCode xs = some c ∧
        (if check then c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output
          else valid c.gates (fixRefsCount c) c.output) := by
  match xs with
  | [] | [_] | [_,_] => simp [validSourceTokens,readCode]
  | n::j::out::xs =>
    cases hg : readGates xs with
    | none =>
      have e := validTokens_spec (liveCount check n j) out xs
      simp [hg] at e
      simp [validSourceTokens,readCode,hg,e]
    | some gs =>
      have e := validTokens_spec (liveCount check n j) out xs
      simp [hg] at e
      cases check <;>
        simp [validSourceTokens,readCode,hg,liveCount,fixRefsCount,checkRefsCount,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] at *
      · exact e
      · intro _; exact e

def units (n : Nat) : U := List.replicate n ()

@[simp] theorem units_length (n : Nat) : (units n).length = n := by simp [units]

theorem bits_units (n : Nat) (tail : List Bool) :
    TapeStream.bits (units n) tail = token n ++ tail := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change true :: TapeStream.bits (units n) tail = _
    rw [ih]
    rfl

theorem field_tokens (x : Nat) (xs : List Nat) (tail : List Bool) :
    field (toBits (x::xs)++tail) [] = some (units x,toBits xs++tail) := by
  rw [FixStream.toBits_cons,List.append_assoc,← bits_units, TapeStream.field_bits]
  simp

/-- Raw source parser: use the same unary field reader and the previously
proved synchronized comparison. Its fuel is a proof-level bound on
the number of gates, not a purported machine instruction count. -/
def gateScan : Nat → U → U → List Bool → Bool
  | 0,_,_,_ => false
  | _f+1,live,out,[] => less out live
  | f+1,live,out,s =>
      match field s [] with
      | none => false
      | some (a,s) =>
        match field s [] with
        | none => false
        | some (b,s) =>
          match field s [] with
          | none => false
          | some (c,s) =>
            if less a live && less b live && less c live then
              gateScan f (()::live) out s
            else false

theorem gateScan_nonempty (f : Nat) (live out : U) (s : List Bool) (h : s ≠ []) :
    gateScan (f+1) live out s =
      match field s [] with
      | none => false
      | some (a,s) =>
        match field s [] with
        | none => false
        | some (b,s) =>
          match field s [] with
          | none => false
          | some (c,s) =>
            if less a live && less b live && less c live then
              gateScan f (()::live) out s
            else false := by cases s <;> simp_all [gateScan]

theorem source_bits_nonempty (x : Nat) (xs tail : List Bool) :
    token x ++ xs ++ tail ≠ [] := by simp [token]

theorem toBits_nonempty (x : Nat) (xs : List Nat) (tail : List Bool) :
    toBits (x::xs)++tail ≠ [] := by rw [FixStream.toBits_cons]; exact source_bits_nonempty x _ _

theorem gateScan_encoded (xs : List Nat) (live out : U) (j f : Nat)
    (enough : xs.length+1 ≤ f) :
    gateScan f live out (toBits xs ++ List.replicate j true) =
      if j = 0 then validTokens live.length out.length xs else false := by
  induction xs using readGates.induct generalizing live f with
  | case1 =>
    cases f with
    | zero => omega
    | succ f =>
      cases j with
      | zero => simp [toBits,gateScan,validTokens,TapeGraphShape.less_correct]
      | succ j =>
        change gateScan (f+1) live out (List.replicate (j+1) true) = _
        rw [gateScan_nonempty _ _ _ _ (by simp)]
        simp [TapeStream.field_partial]
  | case2 a b c xs ih =>
    cases f with
    | zero => omega
    | succ f =>
      rw [gateScan_nonempty _ _ _ _ (toBits_nonempty a _ _)]
      simp only [field_tokens]
      have h := ih (()::live) f (by simp at enough; omega)
      rw [h]
      simp only [TapeGraphShape.less_correct,units_length, List.length_cons,validTokens]
      by_cases z : j = 0
      · simp only [z,ite_true]
        by_cases ha : a < live.length <;> by_cases hb : b < live.length <;>
          by_cases hc : c < live.length <;> simp [ha,hb,hc]
      · simp [z]
  | case3 ys h0 h1 =>
    match ys with
    | [] => exact False.elim (h0 rfl)
    | [a] =>
      cases f with
      | zero => omega
      | succ f =>
        rw [gateScan_nonempty _ _ _ _ (toBits_nonempty a _ _)]
        simp only [field_tokens]
        simp [toBits,TapeStream.field_partial,validTokens]
    | [a,b] =>
      cases f with
      | zero => omega
      | succ f =>
        rw [gateScan_nonempty _ _ _ _ (toBits_nonempty a _ _)]
        simp only [field_tokens]
        simp [toBits,TapeStream.field_partial,validTokens]
    | a::b::c::xs => exact False.elim (h1 a b c xs rfl)

def liveUnary (check : Bool) (n j : U) : U :=
  if check then ()::()::j else ()::()::()::n++j

theorem liveUnary_len (check : Bool) (n j : U) :
    (liveUnary check n j).length = liveCount check n.length j.length := by
  cases check <;> simp [liveUnary,liveCount] <;> omega

def validateRaw (check : Bool) (s : List Bool) : Bool :=
  match field s [] with
  | none => false
  | some (n,s) =>
    match field s [] with
    | none => false
    | some (j,s) =>
      match field s [] with
      | none => false
      | some (out,s) =>
        if check && !n.isEmpty then false
        else gateScan (s.length+1) (liveUnary check n j) out s

theorem validateRaw_encoded (check : Bool) (xs : List Nat) (j : Nat) :
    validateRaw check (toBits xs ++ List.replicate j true) =
      if j = 0 then validSourceTokens check xs else false := by
  match xs with
  | [] => simp [validateRaw,toBits,TapeStream.field_partial,validSourceTokens]
  | [n] =>
    rw [validateRaw]
    simp only [field_tokens]
    simp [toBits,TapeStream.field_partial,validSourceTokens]
  | [n,m] =>
    rw [validateRaw]
    simp only [field_tokens]
    simp [toBits,TapeStream.field_partial,validSourceTokens]
  | n::m::out::xs =>
    rw [validateRaw]
    simp only [field_tokens]
    have h : xs.length+1 ≤ (toBits xs++List.replicate j true).length+1 := by
      have z := code_tokens_lower xs
      simp; omega
    rw [gateScan_encoded xs _ _ j _ h,liveUnary_len]
    cases check <;> by_cases nz : n=0 <;> by_cases z : j=0 <;>
      simp [validSourceTokens,units,nz,z,liveCount]

theorem validateRaw_spec (check : Bool) (s : List Bool) :
    validateRaw check s = true ↔
      ∃ c, decodeSource s = some c ∧
        (if check then c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output
          else valid c.gates (fixRefsCount c) c.output) := by
  obtain ⟨xs,j,rfl⟩ := FixStream.raw_form s
  rw [validateRaw_encoded]
  cases j with
  | zero =>
    simp only [ite_true,List.replicate_zero,List.append_nil]
    rw [validSourceTokens_spec]
    simp [decodeSource,scan_encode]
  | succ j =>
    have e : scanTokens (toBits xs ++ List.replicate (j+1) true) 0 = none := by
      rw [FixStream.scan_suffix,FixStream.scan_partial]
      simp
    simp [e,decodeSource]

#print axioms validateRaw_spec
end ViramelisII.SourceValidate
