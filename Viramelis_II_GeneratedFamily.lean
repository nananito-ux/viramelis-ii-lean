module
public import Viramelis_II_LogicalGadgets

@[expose] public section

namespace ViramelisII

/-- Zero-based first true bit, with the last index as the default. -/
def firstSelector : (n : Nat) → (Fin n → Bool) → Fin (n+1)
  | 0, _ => 0
  | n+1, bits =>
    if bits 0 then 0 else (firstSelector n (fun j => bits j.succ)).succ

theorem firstSelector_surjective (n : Nat) :
    ∀ i : Fin (n+1), ∃ bits, firstSelector n bits = i := by
  induction n with
  | zero =>
    intro i
    exact ⟨fun _ => false, by apply Fin.ext; have h := i.isLt; change 0 = i.val; omega⟩
  | succ n ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨fun _ => true, by simp [firstSelector]⟩
    · obtain ⟨tail, ht⟩ := ih j
      exact ⟨Fin.cases false tail, by simp [firstSelector, ht]⟩

abbrev MarkLabel (n : Nat) := Option (Fin (n+1) × Bool)

inductive MarkCase (n : Nat) (Y : Type) (phi : (Fin (n+1) → Bool) → Y → Bool)
  | pair (i : Fin (n+1))
  | violation (x : Fin (n+1) → Bool) (y : Y) (fails : phi x y = false)

def MarkCase.contains {n : Nat} {Y : Type} {phi : (Fin (n+1) → Bool) → Y → Bool}
    (c : MarkCase n Y phi) (l : MarkLabel n) : Prop :=
  match c, l with
  | .pair _, none => False
  | .pair i, some (j, _) => i = j
  | .violation .., none => True
  | .violation x _ _, some (j,b) => x j = b

theorem MarkCase.nonempty {n : Nat} {Y : Type} {phi : (Fin (n+1) → Bool) → Y → Bool}
    (c : MarkCase n Y phi) : ∃ l, c.contains l := by
  cases c with
  | pair i => exact ⟨some (i,false), rfl⟩
  | violation => exact ⟨none, trivial⟩

/-- Equation (5), using the memoizable one-hot selector. -/
def generatedMark {n : Nat} (mode : Bool) (bits : Fin n → Bool) (x : Fin (n+1) → Bool) :
    MarkLabel n → Bool
  | none => mode
  | some (i,b) => if mode then decide (x i = b) else decide (firstSelector n bits = i)

theorem evaluated_marks_sound {n : Nat} {Y : Type} (phi : (Fin (n+1) → Bool) → Y → Bool)
    (mode : Bool) (bits : Fin n → Bool) (x : Fin (n+1) → Bool) (y : Y)
    (valid : mode = false ∨ phi x y = false) :
    ∃ c : MarkCase n Y phi, ∀ l, c.contains l ↔ generatedMark mode bits x l = true := by
  cases mode with
  | false =>
    refine ⟨.pair (firstSelector n bits), ?_⟩
    intro l
    cases l with
    | none => simp [MarkCase.contains, generatedMark]
    | some p => obtain ⟨i,b⟩ := p; simp [MarkCase.contains, generatedMark]
  | true =>
    have hv : phi x y = false := by simpa using valid
    refine ⟨.violation x y hv, ?_⟩
    intro l
    cases l with
    | none => simp [MarkCase.contains, generatedMark]
    | some p => obtain ⟨i,b⟩ := p; simp [MarkCase.contains, generatedMark]

theorem evaluated_marks_complete {n : Nat} {Y : Type} (y₀ : Y)
    {phi : (Fin (n+1) → Bool) → Y → Bool} (c : MarkCase n Y phi) :
    ∃ mode bits x y, (mode = false ∨ phi x y = false) ∧
      ∀ l, c.contains l ↔ generatedMark mode bits x l = true := by
  cases c with
  | pair i =>
    obtain ⟨bits, hi⟩ := firstSelector_surjective n i
    refine ⟨false, bits, fun _ => false, y₀, Or.inl rfl, ?_⟩
    intro l
    cases l with
    | none => simp [MarkCase.contains, generatedMark]
    | some p => obtain ⟨j,b⟩ := p; simp [MarkCase.contains, generatedMark, hi]
  | violation x y hv =>
    refine ⟨true, fun _ => false, x, y, Or.inr hv, ?_⟩
    intro l
    cases l with
    | none => simp [MarkCase.contains, generatedMark]
    | some p => obtain ⟨j,b⟩ := p; simp [MarkCase.contains, generatedMark]

/-- Every nonzero guarded assignment has the enable bit set. -/
theorem guarded_nonzero_enabled {V : Type} (A S : V) (h : Bits V)
    (ha : h A = false) (hne : ∃ v, h v = true)
    (guards : ∀ z, z ≠ A → z ≠ S → relationHolds ((z,A),(z,S)) h) :
    h S = true := by
  obtain ⟨v,hv⟩ := hne
  by_cases hs : v = S
  · simpa [hs] using hv
  · have hna : v ≠ A := by intro he; simp [he, ha] at hv
    have hg := (guard_characterization h A S v ha).mp (guards v hna hs)
    simpa [hv] using hg

end ViramelisII
