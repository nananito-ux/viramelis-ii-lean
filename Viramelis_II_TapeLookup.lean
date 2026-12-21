module
public import Viramelis_II_LinkedVerifier

@[expose] public section
namespace ViramelisII.TapeLookup

/-- Finite control for reading a bit at a unary address, and for checking
an exact length. There are two read-only tapes with separate heads.
A blank follows the last occupied cell of each tape. -/
inductive Mode where
  | fetch
  | sameLength
deriving DecidableEq

inductive State where
  | next
  | halt (answer : Bool)
deriving DecidableEq

/-- Each tick reads at most two symbols and either halts (with stationary
heads) or advances both heads one cell. The transition table is finite. -/
def transition (m : Mode) (marker : Bool) (cell : Option Bool) : State :=
  match marker, cell with
  | true, some _ => .next
  | true, none => .halt false
  | false, some b => .halt (match m with | .fetch => b | .sameLength => false)
  | false, none => .halt (match m with | .fetch => false | .sameLength => true)

/-- The lists are unread tape suffixes. The interpreter reports failure
on exhausted fuel; the transition budget includes the final halt tick. -/
def run (m : Mode) : Nat → List Unit → List Bool → Option Bool
  | 0, _, _ => none
  | fuel+1, addr, word =>
    match transition m (!addr.isEmpty) word.head? with
    | .halt b => some b
    | .next => run m fuel addr.tail word.tail

theorem fetch_sufficient (addr : List Unit) (word : List Bool) (fuel : Nat)
    (hf : (LinkedVerifier.lookup addr word).2 ≤ fuel) :
    run .fetch fuel addr word = some (LinkedVerifier.lookup addr word).1 := by
  induction addr generalizing word fuel with
  | nil =>
    cases fuel with
    | zero => cases word <;> simp [LinkedVerifier.lookup] at hf
    | succ k => cases word <;> rfl
  | cons a addr ih =>
    cases word with
    | nil =>
      cases fuel with
      | zero => simp [LinkedVerifier.lookup] at hf
      | succ k => rfl
    | cons b word =>
      cases fuel with
      | zero => simp [LinkedVerifier.lookup] at hf
      | succ k =>
        simp only [LinkedVerifier.lookup] at hf
        exact ih word k (by omega)

theorem fetch_insufficient (addr : List Unit) (word : List Bool) (fuel : Nat)
    (hf : fuel < (LinkedVerifier.lookup addr word).2) :
    run .fetch fuel addr word = none := by
  induction addr generalizing word fuel with
  | nil =>
    cases fuel with
    | zero => rfl
    | succ k => cases word <;> simp [LinkedVerifier.lookup] at hf
  | cons a addr ih =>
    cases word with
    | nil =>
      cases fuel with
      | zero => rfl
      | succ k => simp [LinkedVerifier.lookup] at hf
    | cons b word =>
      cases fuel with
      | zero => rfl
      | succ k =>
        simp only [LinkedVerifier.lookup] at hf
        exact ih word k (by omega)

theorem length_sufficient (addr : List Unit) (word : List Bool) (fuel : Nat)
    (hf : min addr.length word.length + 1 ≤ fuel) :
    run .sameLength fuel addr word = some (addr.length == word.length) := by
  induction addr generalizing word fuel with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ k => cases word <;> rfl
  | cons a addr ih =>
    cases word with
    | nil =>
      cases fuel with
      | zero => simp at hf
      | succ k => rfl
    | cons b word =>
      cases fuel with
      | zero => omega
      | succ k =>
        change run .sameLength k addr word =
          some ((addr.length + 1) == (word.length + 1))
        simpa using ih word k (by simp only [List.length_cons] at hf; omega)

theorem fetch_bit (bs : List Bool) (i : Fin bs.length) :
    run .fetch (i.val+1) (LinkedVerifier.address i.val) bs = some (bs.get i) := by
  rw [fetch_sufficient, LinkedVerifier.lookup_get i]
  simpa [LinkedVerifier.address] using
    (LinkedVerifier.lookup_cost (LinkedVerifier.address i.val) bs).2

theorem length_bit (n : Nat) (bs : List Bool) :
    run .sameLength (n+1) (LinkedVerifier.address n) bs = some (n == bs.length) := by
  rw [length_sufficient]
  · simp [LinkedVerifier.address]
  · simpa [LinkedVerifier.address] using Nat.min_le_left n bs.length

#print axioms fetch_bit
#print axioms fetch_insufficient
#print axioms length_bit

end ViramelisII.TapeLookup
