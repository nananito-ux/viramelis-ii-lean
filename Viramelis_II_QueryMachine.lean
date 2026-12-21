module
public import Viramelis_II_FieldMachine

@[expose] public section
namespace ViramelisII.QueryMachine
open FieldMachine (Sym Dir Tape marks front syms)

inductive Mode where
  | fetch | sameLength | less
  deriving DecidableEq, Repr

inductive State where
  | scan (mode : Mode) | back (result : Bool) | stop (result : Bool)
  deriving DecidableEq, Repr

def bitSym (b : Bool) : Sym := if b then .one else .zero
def stopValue (m : Mode) (x y : Sym) : Bool :=
  if x = .blank then
    match m with
    | .fetch => decide (y = .one)
    | .sameLength => decide (y = .blank)
    | .less => decide (y = .one ∨ y = .zero)
  else false

/-- Synchronous moves, no writes. Modes and the saved answer are finite
control, and only the two currently scanned symbols are inspected. -/
def transition : State → Sym → Sym → Option (State × Dir)
  | .scan m, x, y =>
    if x = .one ∧ (y = .one ∨ y = .zero) then some (.scan m,.right)
    else some (.back (stopValue m x y),.left)
  | .back v, .one, _ => some (.back v,.left)
  | .back v, .fence, .fence => some (.stop v,.right)
  | .back _, _, _ => some (.stop false,.stay)
  | .stop _, _, _ => none

structure Config where
  state : State
  address : Tape
  data : Tape
  deriving DecidableEq, Repr

def step (c : Config) : Option Config :=
  (transition c.state c.address.head c.data.head).map
    fun (q,d) => ⟨q,c.address.move d,c.data.move d⟩

def run : Nat → Config → Option (Nat × Config)
  | 0,c => if (step c).isNone then some (0,c) else none
  | f+1,c =>
    match step c with
    | none => some (0,c)
    | some c' => (run f c').map fun p => (p.1+1,p.2)

private theorem next (f : Nat) (c c' : Config) (e : step c = some c') :
    run (f+1) c = (run f c').map (fun p => (p.1+1,p.2)) := by simp [run,e]

def pair (q : State) (seen : List Bool) (a b : List Sym) : Config :=
  ⟨q,⟨marks seen.length ++ [Sym.fence],a⟩,⟨syms seen ++ [Sym.fence],b⟩⟩

def leftPair (q : State) (seen : List Bool) (a b : List Sym) : Config :=
  let c := pair q seen a b
  ⟨q,c.address.move .left,c.data.move .left⟩

def done (v : Bool) (seen : List Bool) (a b : List Sym) : Config :=
  ⟨.stop v,front (marks seen.length ++ a),front ((syms seen).reverse ++ b)⟩

theorem restore (v : Bool) (seen : List Bool) (a b : List Sym) (f : Nat) :
    run (seen.length+1+f) (leftPair (.back v) seen a b) =
      some (seen.length+1,done v seen a b) := by
  induction seen generalizing a b with
  | nil =>
    have e : step (leftPair (.back v) [] a b) = some (done v [] a b) := rfl
    have h : run f (done v [] a b) = some (0,done v [] a b) := by cases f <;> rfl
    rw [show ([] : List Bool).length+1+f = f+1 by simp <;> omega, next _ _ _ e, h]
    rfl
  | cons x seen ih =>
    have e : step (leftPair (.back v) (x::seen) a b) =
        some (leftPair (.back v) seen (.one::a) (bitSym x::b)) := rfl
    rw [show (x::seen).length+1+f = (seen.length+1+f)+1 by simp; omega,
      next _ _ _ e, ih]
    simp [done,marks,syms,bitSym,List.replicate_succ',List.append_assoc]

def expected (m : Mode) (k : Nat) (w : List Bool) : Bool :=
  match m with
  | .fetch => (w[k]?).getD false
  | .sameLength => decide (k = w.length)
  | .less => decide (k < w.length)

private theorem expected_succ (m : Mode) (k : Nat) (b : Bool) (w : List Bool) :
    expected m (k+1) (b::w) = expected m k w := by cases m <;> simp [expected]

private theorem scan_stop (m : Mode) (seen : List Bool) (a b : List Sym) (v : Bool)
    (e : step (pair (.scan m) seen a b) = some (leftPair (.back v) seen a b)) (f : Nat) :
    run (seen.length+2+f) (pair (.scan m) seen a b) =
      some (seen.length+2,done v seen a b) := by
  rw [show seen.length+2+f = (seen.length+1+f)+1 by omega, next _ _ _ e, restore]
  rfl

def pad (p : Nat) : List Sym := List.replicate p .blank

theorem scan_padded (m : Mode) (k : Nat) (w seen : List Bool) (pa pb f : Nat) :
    run (2*min k w.length+seen.length+2+f) (pair (.scan m) seen (marks k ++ pad pa) (syms w ++ pad pb)) =
      some (2*min k w.length+seen.length+2,done (expected m k w) seen (marks k ++ pad pa) (syms w ++ pad pb)) := by
  induction k generalizing w seen with
  | zero =>
    simp only [Nat.zero_min, Nat.mul_zero, Nat.zero_add]
    apply scan_stop
    cases m <;> cases w with
    | nil => cases pa <;> cases pb <;> rfl
    | cons x w => cases pa <;> cases x <;> rfl
  | succ k ih =>
    cases w with
    | nil =>
      simp only [List.length_nil,Nat.min_zero,Nat.mul_zero,Nat.zero_add]
      apply scan_stop
      cases m <;> cases pb <;> rfl
    | cons b w =>
      have e : step (pair (.scan m) seen (marks (k+1) ++ pad pa) (syms (b::w) ++ pad pb)) =
          some (pair (.scan m) (b::seen) (marks k ++ pad pa) (syms w ++ pad pb)) := by
        cases b <;> rfl
      have hm : min (k+1) (b::w).length = min k w.length+1 := by simp
      rw [hm, show 2*(min k w.length+1)+seen.length+2+f =
        (2*min k w.length+(b::seen).length+2+f)+1 by simp; omega, next _ _ _ e, ih]
      rw [expected_succ]
      simp only [Option.map_some, List.length_cons, Prod.mk.injEq, Option.some.injEq]
      constructor
      · omega
      · simp [done,marks,syms,← List.append_assoc,show seen.length+1+k = seen.length+(k+1) by omega]
        simp [List.append_assoc]

theorem query_padded (m : Mode) (k : Nat) (w : List Bool) (pa pb f : Nat) :
    let start := (⟨.scan m,front (marks k ++ pad pa),front (syms w ++ pad pb)⟩ : Config)
    let stop := (⟨.stop (expected m k w),start.address,start.data⟩ : Config)
    run (2*min k w.length+2+f) start = some (2*min k w.length+2,stop) := by
  simpa [pair,done,marks,syms,front] using scan_padded m k w [] pa pb f

theorem query (m : Mode) (k : Nat) (w : List Bool) (f : Nat) :
    let start := (⟨.scan m,front (marks k),front (syms w)⟩ : Config)
    let stop := (⟨.stop (expected m k w),start.address,start.data⟩ : Config)
    run (2*min k w.length+2+f) start = some (2*min k w.length+2,stop) := by
  simpa [pad] using query_padded m k w 0 0 f

private theorem lookup_spec (a : List Unit) (w : List Bool) :
    (LinkedVerifier.lookup a w).1 = expected .fetch a.length w := by
  induction a generalizing w with
  | nil => cases w <;> rfl
  | cons x a ih => cases w with
    | nil => rfl
    | cons b w => exact ih w

theorem fetch_agrees (a : List Unit) (w : List Bool) :
    expected .fetch a.length w = TapeMoves.answer .fetch a w := by
  rw [TapeMoves.access_sim]
  unfold TapeDirect.access
  rw [TapeCycle.cycle_agrees _ _ _ _ _ rfl (by simp)]
  have h := (LinkedVerifier.lookup_cost a w).2
  rw [TapeLookup.fetch_sufficient _ _ _ h, ← lookup_spec]
  rfl

theorem length_agrees (a : List Unit) (w : List Bool) :
    expected .sameLength a.length w = TapeMoves.answer .sameLength a w := by
  rw [TapeMoves.sameLen_sim, TapeDirect.sameLen_eq, TapeCheck.lengthOK_eq]
  by_cases h : a.length = w.length <;> simp [expected,h]

theorem less_agrees (a b : List Unit) :
    expected .less a.length (List.replicate b.length true) = TapeGraphShape.less a b := by
  simp [expected,TapeGraphShape.less_correct]

#print axioms fetch_agrees
#print axioms length_agrees
#print axioms less_agrees
#print axioms query
#print axioms query_padded
end ViramelisII.QueryMachine
