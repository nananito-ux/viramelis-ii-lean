module
public import Viramelis_II_TapeLookup

@[expose] public section
namespace ViramelisII.TapeCycle

open TapeLookup

/-- Left symbols are stored nearest first. Slow reconstruction occurs
only in the specification, never in the tape interpreter. -/
structure Head (α : Type) where
  left : List α
  right : List α

def Head.contents {α : Type} (t : Head α) : List α := t.left.reverse ++ t.right

/-- Backward-phase transition: two simultaneous left moves, or halt if
both heads have returned to the left boundary. Answer is carried in finite
control, independently of tape lengths. A desynchronized state rejects. -/
def rewind : Nat → Bool → Head Unit → Head Bool →
    Option (Bool × List Unit × List Bool)
  | 0, _, _, _ => none
  | _fuel+1, answer, ⟨[], as⟩, ⟨[], bs⟩ => some (answer, as, bs)
  | fuel+1, answer, ⟨a :: al, ar⟩, ⟨b :: bl, br⟩ =>
      rewind fuel answer ⟨al, a :: ar⟩ ⟨bl, b :: br⟩
  | _, _, _, _ => none

theorem rewind_spec (a : Head Unit) (b : Head Bool) (answer : Bool)
    (fuel : Nat) (he : a.left.length = b.left.length)
    (hf : a.left.length + 1 ≤ fuel) :
    rewind fuel answer a b = some (answer, a.contents, b.contents) := by
  obtain ⟨al, ar⟩ := a
  obtain ⟨bl, br⟩ := b
  induction al generalizing bl ar br fuel with
  | nil =>
    cases bl with
    | nil =>
      cases fuel with
      | zero => simp at hf
      | succ f => rfl
    | cons b bl => simp at he
  | cons a al ih =>
    cases bl with
    | nil => simp at he
    | cons b bl =>
      cases fuel with
      | zero => omega
      | succ f =>
        change rewind f answer ⟨al, a :: ar⟩ ⟨bl, b :: br⟩ = _
        rw [ih (fuel := f) (ar := a :: ar) (bl := bl) (br := b :: br) (by change al.length + 1 ≤ f; simp at hf; omega) (by simpa using he)]
        simp [Head.contents, List.reverse_cons, List.append_assoc]

/-- At each forward tick read two symbols, move both heads right or
switch to the backward phase, carrying just the Boolean answer. Fuel is
a bound for the interpreter, not a component of the finite control. -/
def cycle (m : Mode) : Nat → Nat → Head Unit → Head Bool →
    Option (Bool × List Unit × List Bool)
  | 0, _, _, _ => none
  | _fuel+1, back, ⟨al, []⟩, ⟨bl, []⟩ =>
      rewind back (match m with | .fetch => false | .sameLength => true) ⟨al, []⟩ ⟨bl, []⟩
  | _fuel+1, back, ⟨al, []⟩, ⟨bl, b :: br⟩ =>
      rewind back (match m with | .fetch => b | .sameLength => false) ⟨al, []⟩ ⟨bl, b :: br⟩
  | _fuel+1, back, ⟨al, a :: ar⟩, ⟨bl, []⟩ =>
      rewind back false ⟨al, a :: ar⟩ ⟨bl, []⟩
  | fuel+1, back, ⟨al, a :: ar⟩, ⟨bl, b :: br⟩ =>
      cycle m fuel back ⟨a :: al, ar⟩ ⟨b :: bl, br⟩

theorem cycle_agrees (m : Mode) (f back : Nat) (a : Head Unit) (b : Head Bool)
    (he : a.left.length = b.left.length)
    (hb : a.left.length + f ≤ back) :
    cycle m f back a b =
      (run m f a.right b.right).map (fun ans => (ans, a.contents, b.contents)) := by
  induction f generalizing a b with
  | zero => rfl
  | succ f ih =>
    obtain ⟨al, ar⟩ := a
    obtain ⟨bl, br⟩ := b
    change al.length + (f+1) ≤ back at hb
    cases ar with
    | nil =>
      cases br with
      | nil =>
        change rewind back _ _ _ = _
        rw [rewind_spec ⟨al, []⟩ ⟨bl, []⟩ _ back he (by change al.length + 1 ≤ back; omega)]
        rfl
      | cons b br =>
        change rewind back _ _ _ = _
        rw [rewind_spec ⟨al, []⟩ ⟨bl, b :: br⟩ _ back he (by change al.length + 1 ≤ back; omega)]
        rfl
    | cons a ar =>
      cases br with
      | nil =>
        change rewind back _ _ _ = _
        rw [rewind_spec ⟨al, a :: ar⟩ ⟨bl, []⟩ _ back he (by change al.length + 1 ≤ back; omega)]
        rfl
      | cons b br =>
        change cycle m f back ⟨a :: al, ar⟩ ⟨b :: bl, br⟩ = _
        rw [ih ⟨a :: al, ar⟩ ⟨b :: bl, br⟩ (by simpa using he) (by simp; omega)]
        simp only [Head.contents, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        rfl

theorem fetch_restores (bs : List Bool) (i : Fin bs.length) :
    cycle .fetch (i.val+1) (i.val+1) ⟨[], LinkedVerifier.address i.val⟩ ⟨[], bs⟩ =
      some (bs.get i, LinkedVerifier.address i.val, bs) := by
  rw [cycle_agrees _ _ _ _ _ rfl (by simp)]
  simp [fetch_bit, Head.contents]

theorem length_restores (n : Nat) (bs : List Bool) :
    cycle .sameLength (n+1) (n+1) ⟨[], LinkedVerifier.address n⟩ ⟨[], bs⟩ =
      some (n == bs.length, LinkedVerifier.address n, bs) := by
  rw [cycle_agrees _ _ _ _ _ rfl (by simp)]
  simp [length_bit, Head.contents]

#print axioms fetch_restores
#print axioms length_restores

end ViramelisII.TapeCycle
