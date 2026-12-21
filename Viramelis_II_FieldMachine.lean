module
public import Viramelis_II_TapeRows

@[expose] public section
namespace ViramelisII.FieldMachine

inductive Sym where
  | blank | zero | one | fence
  deriving DecidableEq, Repr

inductive State where
  | load | rewindOK | rewindBad | yes | no
  deriving DecidableEq, Repr

inductive Dir where
  | left | stay | right
  deriving DecidableEq, Repr

structure Tape where
  left : List Sym
  right : List Sym
  deriving DecidableEq, Repr

def Tape.head (t : Tape) : Sym := t.right.headD .blank

def Tape.move (t : Tape) : Dir → Tape
  | .stay => t
  | .left => ⟨t.left.tail, t.left.headD .blank :: t.right⟩
  | .right => ⟨t.head :: t.left, t.right.tail⟩

def Tape.write (t : Tape) (a : Sym) : Tape := ⟨t.left, a :: t.right.tail⟩

structure Instr where
  next : State
  inputMove : Dir
  writeWork : Option Sym
  workMove : Dir
  deriving DecidableEq, Repr

/-- Finite transition table: only the current state and the two scanned
symbols are accessible. No list, address, length or fuel is an input. -/
def transition : State → Sym → Sym → Option Instr
  | .load, .one, _ => some ⟨.load,.right,some .one,.right⟩
  | .load, .zero, _ => some ⟨.rewindOK,.right,none,.left⟩
  | .load, _, _ => some ⟨.rewindBad,.stay,none,.left⟩
  | .rewindOK, _, .one => some ⟨.rewindOK,.stay,none,.left⟩
  | .rewindOK, _, .fence => some ⟨.yes,.stay,none,.right⟩
  | .rewindOK, _, _ => some ⟨.no,.stay,none,.stay⟩
  | .rewindBad, _, .one => some ⟨.rewindBad,.stay,none,.left⟩
  | .rewindBad, _, .fence => some ⟨.no,.stay,none,.right⟩
  | .rewindBad, _, _ => some ⟨.no,.stay,none,.stay⟩
  | .yes, _, _ | .no, _, _ => none

structure Config where
  state : State
  input : Tape
  work : Tape
  deriving DecidableEq, Repr

def step (c : Config) : Option Config :=
  (transition c.state c.input.head c.work.head).map fun i =>
    ⟨i.next, c.input.move i.inputMove,
      (match i.writeWork with | none => c.work | some a => c.work.write a).move i.workMove⟩

/-- Bounded proof interpreter. Its Nat is not part of the controller. -/
def run : Nat → Config → Option (Nat × Config)
  | 0, c => if (step c).isNone then some (0,c) else none
  | f+1, c =>
    match step c with
    | none => some (0,c)
    | some c' => (run f c').map fun p => (p.1+1,p.2)

theorem run_next (f : Nat) (c c' : Config) (eq : step c = some c') :
    run (f+1) c = (run f c').map (fun p => (p.1+1,p.2)) := by
  simp [run,eq]

def marks (k : Nat) : List Sym := List.replicate k .one
def build (k : Nat) : Tape := ⟨marks k ++ [Sym.fence], []⟩
def atBack (k : Nat) (right : List Sym) : Tape :=
  ⟨(marks k ++ [Sym.fence]).tail, (marks k ++ [Sym.fence]).headD .blank :: right⟩
def front (right : List Sym) : Tape := ⟨[Sym.fence],right⟩
def rewindState (b : Bool) : State := if b then .rewindOK else .rewindBad
def endState (b : Bool) : State := if b then .yes else .no

theorem back_step (b : Bool) (x : Tape) (k : Nat) (r : List Sym) :
    step ⟨rewindState b,x,atBack (k+1) r⟩ =
      some ⟨rewindState b,x,atBack k (.one::r)⟩ := by
  cases b <;> rfl

theorem fence_step (b : Bool) (x : Tape) (r : List Sym) :
    step ⟨rewindState b,x,atBack 0 r⟩ = some ⟨endState b,x,front r⟩ := by
  cases b <;> rfl

theorem halt_run (b : Bool) (x w : Tape) (f : Nat) :
    run f ⟨endState b,x,w⟩ = some (0,⟨endState b,x,w⟩) := by
  cases f <;> cases b <;> rfl

theorem rewind_exact (b : Bool) (x : Tape) (k : Nat) (r : List Sym) (f : Nat) :
    run (k+1+f) ⟨rewindState b,x,atBack k r⟩ =
      some (k+1,⟨endState b,x,front (marks k ++ r)⟩) := by
  induction k generalizing r with
  | zero =>
    rw [show 0+1+f = f+1 by omega, run_next _ _ _ (fence_step _ _ _), halt_run]
    rfl
  | succ k ih =>
    rw [show k+1+1+f = (k+1+f)+1 by omega, run_next _ _ _ (back_step _ _ _ _), ih]
    simp [marks,List.replicate_succ']

theorem load_one (l r : List Sym) (m : Nat) :
    step ⟨.load,⟨l,.one::r⟩,build m⟩ =
      some ⟨.load,⟨.one::l,r⟩,build (m+1)⟩ := rfl

theorem load_zero (l r : List Sym) (m : Nat) :
    step ⟨.load,⟨l,.zero::r⟩,build m⟩ =
      some ⟨.rewindOK,⟨.zero::l,r⟩,atBack m []⟩ := rfl

theorem load_blank (l : List Sym) (m : Nat) :
    step ⟨.load,⟨l,[]⟩,build m⟩ =
      some ⟨.rewindBad,⟨l,[]⟩,atBack m []⟩ := rfl

theorem good_exact (k m : Nat) (l r : List Sym) (f : Nat) :
    run (2*k+m+2+f) ⟨.load,⟨l,marks k ++ .zero::r⟩,build m⟩ =
      some (2*k+m+2,⟨.yes,⟨.zero::(marks k ++ l),r⟩,front (marks (k+m))⟩) := by
  induction k generalizing m l with
  | zero =>
    change run (2*0+m+2+f) ⟨.load,⟨l,.zero::r⟩,build m⟩ = _
    rw [show 2*0+m+2+f = (m+1+f)+1 by omega, run_next _ _ _ (load_zero _ _ _)]
    rw [show run (m+1+f) ⟨.rewindOK,⟨.zero::l,r⟩,atBack m []⟩ = _ from rewind_exact true _ _ _ _]
    simp [endState, marks]
  | succ k ih =>
    change run (2*(k+1)+m+2+f) ⟨.load,⟨l,.one::(marks k ++ .zero::r)⟩,build m⟩ = _
    rw [show 2*(k+1)+m+2+f = (2*k+(m+1)+2+f)+1 by omega, run_next _ _ _ (load_one _ _ _), ih]
    simp [marks,List.replicate_succ',show k+(m+1) = k+1+m by omega]
    omega

theorem bad_exact (k m : Nat) (l : List Sym) (f : Nat) :
    run (2*k+m+2+f) ⟨.load,⟨l,marks k⟩,build m⟩ =
      some (2*k+m+2,⟨.no,⟨marks k ++ l,[]⟩,front (marks (k+m))⟩) := by
  induction k generalizing m l with
  | zero =>
    change run (2*0+m+2+f) ⟨.load,⟨l,[]⟩,build m⟩ = _
    rw [show 2*0+m+2+f = (m+1+f)+1 by omega, run_next _ _ _ (load_blank _ _)]
    rw [show run (m+1+f) ⟨.rewindBad,⟨l,[]⟩,atBack m []⟩ = _ from rewind_exact false _ _ _ _]
    simp [endState, marks]
  | succ k ih =>
    change run (2*(k+1)+m+2+f) ⟨.load,⟨l,.one::marks k⟩,build m⟩ = _
    rw [show 2*(k+1)+m+2+f = (2*k+(m+1)+2+f)+1 by omega, run_next _ _ _ (load_one _ _ _), ih]
    simp [marks,List.replicate_succ',show k+(m+1) = k+1+m by omega]
    omega

def syms (s : List Bool) : List Sym := s.map fun b => if b then .one else .zero
def init (l : List Sym) (s : List Bool) : Config := ⟨.load,⟨l,syms s⟩,build 0⟩

private theorem syms_bits (a : List Unit) (r : List Bool) :
    syms (TapeStream.bits a r) = marks a.length ++ .zero :: syms r := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change Sym.one :: syms (TapeStream.bits a r) = _
    rw [ih]
    rfl

private theorem syms_partial (k : Nat) :
    syms (List.replicate k true) = marks k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change Sym.one :: syms (List.replicate k true) = _
    rw [ih]
    rfl

theorem field_machine (s : List Bool) (l : List Sym) :
    ∃ k, k ≤ s.length ∧ ∀ f,
      run (2*k+2+f) (init l s) =
        some (2*k+2,
          match TapeStream.field s [] with
          | none => ⟨.no,⟨marks k ++ l,[]⟩,front (marks k)⟩
          | some (a,r) => ⟨.yes,⟨.zero::(marks a.length ++ l),syms r⟩,front (marks a.length)⟩) := by
  obtain ⟨xs,j,rfl⟩ := TapeStream.raw_form s
  cases xs with
  | nil =>
    change ∃ k, k ≤ (List.replicate j true).length ∧ _
    refine ⟨j, by simp, ?_⟩
    intro f
    change run (2*j+2+f) (init l (List.replicate j true)) = _
    simp [init,syms_partial,TapeStream.encodePrefix,TapeStream.field_partial]
    simpa using bad_exact j 0 l f
  | cons a xs =>
    let r := TapeStream.encodePrefix xs (List.replicate j true)
    change ∃ k, k ≤ (TapeStream.bits a r).length ∧ _
    have bound : a.length ≤ (TapeStream.bits a r).length := by
      induction a with
      | nil => simp
      | cons x a ih =>
        change a.length+1 ≤ (TapeStream.bits a r).length+1
        omega
    refine ⟨a.length,bound,?_⟩
    intro f
    change run (2*a.length+2+f) (init l (TapeStream.bits a r)) = _
    simp [init,syms_bits,TapeStream.encodePrefix,TapeStream.field_bits]
    simpa [r, TapeStream.encodePrefix] using good_exact a.length 0 l (syms r) f

theorem field_machine_time (s : List Bool) (l : List Sym) :
    ∃ t c, run (2*s.length+2) (init l s) = some (t,c) ∧ t ≤ 2*s.length+2 := by
  obtain ⟨k,le,h⟩ := field_machine s l
  have e : 2*s.length+2 = 2*k+2+(2*s.length-2*k) := by omega
  have runOK := h (2*s.length-2*k)
  rw [← e] at runOK
  exact ⟨2*k+2, _, runOK, by omega⟩

#print axioms field_machine_time
#print axioms field_machine
#print axioms good_exact
#print axioms bad_exact
end ViramelisII.FieldMachine
