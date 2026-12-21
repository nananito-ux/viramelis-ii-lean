module
public import Viramelis_II_SourceCompiler

@[expose] public section
namespace ViramelisII
namespace SourceCompiler

def wireBudget (n j s : Nat) := 5+2*n+j+s+2*((n+1)*(n+2))
def termBudget (n j s : Nat) := 64+24*n+8*j+24*(s+2*((n+1)*(n+2)))

/-- All three returned table lengths, expressed only in source sizes. -/
def TableBounds (g : NumberedGraph) (n j s : Nat) : Prop :=
  g.count ≤ wireBudget n j s * (3*termBudget n j s+1) ∧
  g.flags.length ≤ wireBudget n j s * (4*termBudget n j s) ∧
  4*g.data.length ≤ termBudget n j s

theorem markTableBounds {n : Nat} {J W : Type} [DecidableEq J] [DecidableEq W]
    {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J W phi) (js : List J) (hj : ∀ j, j ∈ js) (b : p.Registry → Bool) (s : Nat)
    (hs : p.circuit.gateCount ≤ s+2*((n+1)*(n+2))) :
    TableBounds (p.numberedGraph js hj b) n js.length s := by
  have hw : 5+2*n+js.length+p.circuit.gateCount ≤ wireBudget n js.length s := by
    unfold wireBudget
    omega
  have he : p.endpointBudget js ≤ termBudget n js.length s := by
    unfold MarkProgram.endpointBudget termBudget
    omega
  exact ⟨Nat.le_trans (p.numberedGraph_vertices_bound js hj b)
    (Nat.mul_le_mul hw (by omega)),
    Nat.le_trans (p.numbered_flag_count_le js hj b) (Nat.mul_le_mul hw (by omega)),
    Nat.le_trans (p.numbered_pair_count_le js hj b) he⟩

theorem compileFix_tableBounds {n : Nat} {J V : Type} [DecidableEq J]
    (p : MuxCircuit (Sum (Fin (n+1)) J ⊕ Bool) V) (out : V)
    (js : List J) (hj : ∀ j, j ∈ js) :
    TableBounds (compileFix p out js hj).graph n js.length p.gateCount := by
  let r := p.rebase embedSourceInput
  have hc : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out)
      = p.extend (sourceBits x y) out := by
    intro m sel x y
    rw [r.correct, assignment_restrict]
  let hi : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out)
      = phiFrom r.circuit (r.wire out) x y := fun m sel x y =>
    (hc m sel x y).trans (hc false (fun _ => false) x y).symm
  let q := buildMarkProgram r.circuit (r.wire out) hi
  letI : DecidableEq q.1 := q.2.circuit.wireDecEq
  change TableBounds (q.2.numberedGraph js hj (fun _ => false)) n js.length p.gateCount
  apply markTableBounds
  have hp := buildMarkProgram_gateCount_le r.circuit (r.wire out) hi
  have hr : r.circuit.gateCount = p.gateCount := p.rebase_gateCount embedSourceInput
  exact hr ▸ hp

theorem circuitCount_cast {n : Nat} {J W : Type}
    {f g : (Fin (n+1) → Bool) → (J → Bool) → Bool} (e : f = g)
    (p : MarkProgram n J W f) : (e ▸ p : MarkProgram n J W g).circuit.gateCount =
      p.circuit.gateCount := by cases e; rfl

theorem buildCheck_gateCount_le {J V : Type} (p : MuxCircuit (J ⊕ Bool) V) (out : V) :
    (buildCheckProgram p out).2.circuit.gateCount ≤ p.gateCount + 4 := by
  unfold buildCheckProgram
  dsimp only
  rw [circuitCount_cast]
  have hb := buildMarkProgram_gateCount_le (p.rebase checkEmbed).circuit
    ((p.rebase checkEmbed).wire out) (by
      intro m sel x y
      simp only [phiFrom]
      rw [(p.rebase checkEmbed).correct, (p.rebase checkEmbed).correct,
        check_assignment_restrict, check_assignment_restrict])
  rw [MuxCircuit.rebase_gateCount] at hb
  exact hb

theorem compileCheck_tableBounds {J V : Type} [DecidableEq J]
    (p : MuxCircuit (J ⊕ Bool) V) (out : V) (js : List J) (hj : ∀ j, j ∈ js) :
    TableBounds (compileCheck p out js hj).graph 0 js.length p.gateCount := by
  let q := buildCheckProgram p out
  letI : DecidableEq q.1 := q.2.circuit.wireDecEq
  change TableBounds (q.2.numberedGraph js hj q.2.checkBasis) 0 js.length p.gateCount
  exact markTableBounds _ _ _ _ _ (buildCheck_gateCount_le p out)

end SourceCompiler

namespace CountedList
variable {A : Type} [DecidableEq A]

/-- Result of membership plus number of equality tests performed. -/
def contains (a : A) : List A → Bool × Nat
  | [] => (false,0)
  | x :: xs => if x = a then (true,1)
    else let tail := contains a xs; (tail.1,tail.2+1)

theorem contains_spec (a : A) (xs : List A) : (contains a xs).1 = true ↔ a ∈ xs := by
  induction xs with
  | nil => simp [contains]
  | cons x xs ih =>
    by_cases h : x = a
    · simp [contains,h]
    · simp [contains,h,Ne.symm h,ih]

theorem contains_tests_le (a : A) (xs : List A) :
    (contains a xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    unfold contains
    split <;> simp only [List.length_cons] <;> omega

/-- Counted version of the numberer's deduplication (equality tests only). -/
def unique : List A → List A × Nat
  | [] => ([],0)
  | x :: xs =>
    let tail := unique xs
    let has := contains x xs
    (if has.1 then tail.1 else x :: tail.1, has.2 + tail.2)

theorem unique_spec (xs : List A) : (unique xs).1 = Indexed.unique xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := contains_spec x xs
    simp only [unique, Indexed.unique]
    split <;> split <;> simp_all

theorem unique_tests_le (xs : List A) : (unique xs).2 ≤ xs.length*xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change (contains x xs).2 + (unique xs).2 ≤ (xs.length+1)*(xs.length+1)
    have h := contains_tests_le x xs
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

/-- Number of comparisons in a first-position search (exactly the scan
used by idxOf, including the successful comparison). -/
def firstIndex (a : A) : List A → Nat × Nat
  | [] => (0,0)
  | x :: xs => if x = a then (0,1)
    else let tail := firstIndex a xs; (tail.1+1,tail.2+1)

theorem firstIndex_spec (a : A) (xs : List A) :
    (firstIndex a xs).1 = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · simp [firstIndex,h]
    · have he : (x == a) = false := by cases hh : (x == a) <;> simp_all
      simp [firstIndex,List.idxOf_cons,h,he,ih]

theorem firstIndex_tests_le (a : A) (xs : List A) :
    (firstIndex a xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    unfold firstIndex
    split <;> simp only [List.length_cons] <;> omega

/-- Exact number of tests in the full terminal filtering traversal. -/
def filter (test : A → Bool) : List A → List A × Nat
  | [] => ([],0)
  | x :: xs =>
    let tail := filter test xs
    (if test x then x :: tail.1 else tail.1, tail.2+1)

omit [DecidableEq A] in
theorem filter_spec (test : A → Bool) (xs : List A) :
    filter test xs = (xs.filter test,xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filter, ih, List.filter_cons, List.length_cons]

end CountedList

namespace MuxCircuit
/-- Each recursive gate maps over the earlier constraints exactly once.
Count that mapping work in units of earlier relation rows. -/
def relationMapVisits {I V : Type} : MuxCircuit I V → Nat
  | .inputs => 0
  | .gate q _ _ _ => q.relationMapVisits + 2*q.gateCount

theorem relationMapVisits_le {I V : Type} (p : MuxCircuit I V) :
    p.relationMapVisits ≤ p.gateCount * p.gateCount := by
  induction p with
  | inputs => exact Nat.zero_le _
  | gate q w a b ih =>
    change q.relationMapVisits + 2*q.gateCount ≤ (q.gateCount+1)*(q.gateCount+1)
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega

end MuxCircuit

namespace SourceCompiler
/-- Worst input-row budget for the Boolean verifier after either compiler.
The links model counts one pass over flags and at most p*p data-list cells. -/
def verifierBudget (n j s : Nat) :=
  let w := wireBudget n j s
  let e := termBudget n j s
  2+w*(4*e)+w*(3*e+1)+e+e*e

theorem verifierBudget_le {g : NumberedGraph} {n j s : Nat}
    (h : TableBounds g n j s) : g.linkedCellBudget ≤ verifierBudget n j s := by
  obtain ⟨hv,hf,hd⟩ := h
  have he : g.data.length ≤ termBudget n j s := by omega
  have hh := Nat.mul_le_mul he he
  unfold NumberedGraph.linkedCellBudget NumberedGraph.scanBudget verifierBudget
  dsimp only
  omega
end SourceCompiler

end ViramelisII
