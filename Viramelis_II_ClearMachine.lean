module
public import Viramelis_II_FieldMachine

@[expose] public section
namespace ViramelisII.ClearMachine
open FieldMachine (Sym Dir Tape marks front)

inductive State where
  | erase | back | stop
  deriving DecidableEq, Repr

def table : State → Sym → Option (State × Option Sym × Dir)
  | .erase,.one => some (.erase,some .blank,.right)
  | .erase,_ => some (.back,none,.left)
  | .back,.blank => some (.back,none,.left)
  | .back,.fence => some (.stop,none,.right)
  | .back,_ => some (.stop,none,.stay)
  | .stop,_ => none

def step (c : State × Tape) : Option (State × Tape) :=
  (table c.1 c.2.head).map fun (q,w,d) => (q,((w.map c.2.write).getD c.2).move d)

def run : Nat → State × Tape → Option (Nat × Tape)
  | 0,c => if (step c).isNone then some (0,c.2) else none
  | f+1,c =>
    match step c with
    | none => some (0,c.2)
    | some c' => (run f c').map fun p => (p.1+1,p.2)

private theorem next (f : Nat) (c c' : State × Tape) (eq : step c = some c') :
    run (f+1) c = (run f c').map (fun p => (p.1+1,p.2)) := by simp [run,eq]

def blanks (n : Nat) : List Sym := List.replicate n .blank
def mid (m : Nat) (r : List Sym) : Tape := ⟨blanks m ++ [Sym.fence],r⟩
def back (m : Nat) (r : List Sym) : Tape := (mid m r).move .left

theorem restore (m : Nat) (r : List Sym) (f : Nat) :
    run (m+1+f) (.back,back m r) = some (m+1,front (blanks m ++ r)) := by
  induction m generalizing r with
  | zero =>
    have e : step (.back,back 0 r) = some (.stop,front r) := rfl
    have h : run f (.stop,front r) = some (0,front r) := by cases f <;> rfl
    rw [show 0+1+f = f+1 by omega,next _ _ _ e,h]
    rfl
  | succ m ih =>
    have e : step (.back,back (m+1) r) = some (.back,back m (.blank::r)) := rfl
    rw [show m+1+1+f = (m+1+f)+1 by omega,next _ _ _ e,ih]
    simp [blanks,List.replicate_succ']

theorem erase_all (k m p f : Nat) :
    run (2*k+m+2+f) (.erase,mid m (marks k ++ blanks p)) =
      some (2*k+m+2,front (blanks (m+k+p))) := by
  induction k generalizing m with
  | zero =>
    have e : step (.erase,mid m (blanks p)) = some (.back,back m (blanks p)) := by
      cases p <;> rfl
    change run (2*0+m+2+f) (.erase,mid m (blanks p)) = _
    rw [show 2*0+m+2+f = (m+1+f)+1 by omega,next _ _ _ e,restore]
    simp [blanks]
  | succ k ih =>
    have e : step (.erase,mid m (marks (k+1) ++ blanks p)) =
        some (.erase,mid (m+1) (marks k ++ blanks p)) := rfl
    rw [show 2*(k+1)+m+2+f = (2*k+(m+1)+2+f)+1 by omega,next _ _ _ e,ih]
    simp [show m+1+k+p = m+(k+1)+p by omega]
    omega

theorem clear (k p f : Nat) :
    run (2*k+2+f) (.erase,front (marks k ++ blanks p)) =
      some (2*k+2,front (blanks (k+p))) := by
  simpa [mid,blanks,front] using erase_all k 0 p f

def buildPad (m p : Nat) : Tape := ⟨marks m ++ [Sym.fence],blanks p⟩

/-- Reusing the tape does not require deleting its physically written blank cells. -/
theorem reload (k m p : Nat) (l r : List Sym) (f : Nat) :
    FieldMachine.run (2*k+m+2+f)
      ⟨.load,⟨l,marks k ++ .zero::r⟩,buildPad m p⟩ =
      some (2*k+m+2,⟨.yes,⟨.zero::(marks k ++ l),r⟩,
        front (marks (k+m) ++ blanks (p-k))⟩) := by
  induction k generalizing m p l with
  | zero =>
    have e : FieldMachine.step ⟨.load,⟨l,.zero::r⟩,buildPad m p⟩ =
        some ⟨.rewindOK,⟨.zero::l,r⟩,FieldMachine.atBack m (blanks p)⟩ := rfl
    change FieldMachine.run (2*0+m+2+f) ⟨.load,⟨l,.zero::r⟩,buildPad m p⟩ = _
    rw [show 2*0+m+2+f = (m+1+f)+1 by omega, FieldMachine.run_next _ _ _ e]
    rw [show FieldMachine.run (m+1+f) ⟨.rewindOK,⟨.zero::l,r⟩,
        FieldMachine.atBack m (blanks p)⟩ = _ from FieldMachine.rewind_exact true _ _ _ _]
    simp [FieldMachine.endState,marks]
  | succ k ih =>
    have e : FieldMachine.step ⟨.load,⟨l,.one::(marks k ++ .zero::r)⟩,buildPad m p⟩ =
        some ⟨.load,⟨.one::l,marks k ++ .zero::r⟩,buildPad (m+1) (p-1)⟩ := by cases p <;> rfl
    change FieldMachine.run (2*(k+1)+m+2+f)
      ⟨.load,⟨l,.one::(marks k ++ .zero::r)⟩,buildPad m p⟩ = _
    rw [show 2*(k+1)+m+2+f = (2*k+(m+1)+2+f)+1 by omega, FieldMachine.run_next _ _ _ e, ih]
    simp [marks,List.replicate_succ',show k+(m+1) = k+1+m by omega,
      show p-1-k = p-(k+1) by omega]
    omega

theorem reload_bad (k m p : Nat) (l : List Sym) (f : Nat) :
    FieldMachine.run (2*k+m+2+f)
      ⟨.load,⟨l,marks k⟩,buildPad m p⟩ =
      some (2*k+m+2,⟨.no,⟨marks k ++ l,[]⟩,
        front (marks (k+m) ++ blanks (p-k))⟩) := by
  induction k generalizing m p l with
  | zero =>
    have e : FieldMachine.step ⟨.load,⟨l,[]⟩,buildPad m p⟩ =
        some ⟨.rewindBad,⟨l,[]⟩,FieldMachine.atBack m (blanks p)⟩ := rfl
    change FieldMachine.run (2*0+m+2+f) ⟨.load,⟨l,[]⟩,buildPad m p⟩ = _
    rw [show 2*0+m+2+f = (m+1+f)+1 by omega, FieldMachine.run_next _ _ _ e]
    rw [show FieldMachine.run (m+1+f) ⟨.rewindBad,⟨l,[]⟩,
        FieldMachine.atBack m (blanks p)⟩ = _ from FieldMachine.rewind_exact false _ _ _ _]
    simp [FieldMachine.endState,marks]
  | succ k ih =>
    have e : FieldMachine.step ⟨.load,⟨l,.one::(marks k)⟩,buildPad m p⟩ =
        some ⟨.load,⟨.one::l,marks k⟩,buildPad (m+1) (p-1)⟩ := by cases p <;> rfl
    change FieldMachine.run (2*(k+1)+m+2+f)
      ⟨.load,⟨l,.one::(marks k)⟩,buildPad m p⟩ = _
    rw [show 2*(k+1)+m+2+f = (2*k+(m+1)+2+f)+1 by omega, FieldMachine.run_next _ _ _ e, ih]
    simp [marks,List.replicate_succ',show k+(m+1) = k+1+m by omega,
      show p-1-k = p-(k+1) by omega]
    omega

theorem reuse (old new pad : Nat) (l r : List Sym) :
    run (2*old+2) (.erase,front (marks old ++ blanks pad)) =
      some (2*old+2,front (blanks (old+pad))) ∧
    FieldMachine.run (2*new+2)
      ⟨.load,⟨l,marks new ++ .zero::r⟩,front (blanks (old+pad))⟩ =
      some (2*new+2,⟨.yes,⟨.zero::(marks new ++ l),r⟩,
        front (marks new ++ blanks (old+pad-new))⟩) := by
  exact ⟨clear old pad 0, reload new 0 (old+pad) l r 0⟩

#print axioms reload_bad
#print axioms reuse
#print axioms clear
end ViramelisII.ClearMachine
