module
public import Viramelis_II_PhysicalTablesRun

@[expose] public section
namespace ViramelisII.PreparedLayoutTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | registry (r : RegistryComposeMachineTM2.Idx)
 | physical (r : PhysicalTablesTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def regPlace : RegistryComposeMachineTM2.Idx → Idx
 | .row .registry => .physical .regRaw
 | .row .annotation => .physical .annRaw
 | r => .registry r
def regBack : Idx → Option RegistryComposeMachineTM2.Idx
 | .physical .regRaw => some (.row .registry)
 | .physical .annRaw => some (.row .annotation)
 | .registry (.row .registry) => none
 | .registry (.row .annotation) => none
 | .registry r => some r
 | _ => none
def regMap : StackMap RegistryComposeMachineTM2.Idx Idx :=
 ⟨regPlace,regBack,by intro i; cases i with
    | row r => cases r <;> rfl
    | _ => rfl,
  by intro g i h; cases g with
     | physical r => cases r <;> simp [regBack] at h <;> subst i <;> rfl
     | registry r =>
       cases r with
       | row r => cases r <;> simp [regBack] at h <;> subst i <;> rfl
       | _ => simp [regBack] at h; subst i; rfl⟩
def physMap : StackMap PhysicalTablesTM2.Idx Idx :=
 ⟨Idx.physical,fun | .physical r => some r | _ => none,
 by intro r; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩

inductive Label
 | registry (q : RegistryComposeMachineTM2.Label)
 | physical (q : PhysicalTablesTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def program : Label → Stmt
 | .registry .done => jump (.physical (.reverse .reverse))
 | .registry q => liftStmt regMap Label.registry (RegistryComposeMachineTM2.program q)
 | .physical .done => jump .done
 | .physical q => liftStmt physMap Label.physical (PhysicalTablesTM2.program q)
 | .done => .halt
def mem (rf : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) : Idx → List Sym
 | .registry r => RegistryComposeMachineTM2.mem rf r
 | .physical r => PhysicalTablesTM2.mem pf r
def state (q : Label) (rf : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) : Cfg :=
 ⟨some q,blankVars,mem rf pf⟩

/-- The two source registry accumulator slots are unused aliases: all
actual registry transitions use the shared physical raw slots. They are
held at their original value in the outer frame. -/
def regFrame (rf : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) : Idx → List Sym := mem rf pf
def regResult (rf rf' : RegistryComposeMachineTM2.Frame) : RegistryComposeMachineTM2.Frame :=
 {rf' with rs:=rf.rs,es:=rf.es}
def shared (rf : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) : PhysicalTablesTM2.Frame :=
 {pf with regRaw:=rf.rs,annRaw:=rf.es}

theorem reg_embed (q : RegistryComposeMachineTM2.Label) (rf rf' : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) :
    embed regMap Label.registry (regFrame rf pf) (RegistryComposeMachineTM2.state q rf') =
      state (.registry q) (regResult rf rf') (shared rf' pf) := by
  unfold embed state mem regFrame regResult shared RegistryComposeMachineTM2.state
  congr 1
  funext k
  cases k with
  | physical r => cases r with
    | physical r => cases r with
      | pending => rfl
      | core r => cases r <;> rfl
    | _ => rfl
  | registry r => cases r with
    | row r => cases r <;> rfl
    | _ => rfl
theorem phys_embed (q : PhysicalTablesTM2.Label) (rf : RegistryComposeMachineTM2.Frame) (pf pf' : PhysicalTablesTM2.Frame) :
    embed physMap Label.physical (mem rf pf) (PhysicalTablesTM2.state q pf') =
      state (.physical q) rf pf' := by
  unfold embed state mem PhysicalTablesTM2.state
  congr 1
  funext k; cases k <;> rfl
theorem reg_prog (q : RegistryComposeMachineTM2.Label) :
    program (.registry q)=liftStmt regMap Label.registry (RegistryComposeMachineTM2.program q) ∨ RegistryComposeMachineTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem phys_prog (q : PhysicalTablesTM2.Label) :
    program (.physical q)=liftStmt physMap Label.physical (PhysicalTablesTM2.program q) ∨ PhysicalTablesTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem registry_stage (rf rf' : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) (t : Nat)
    (H : Steps (Turing.TM2.step RegistryComposeMachineTM2.program) t
      (RegistryComposeMachineTM2.state (RegistryComposeMachineTM2.rowStart .control) rf)
      (RegistryComposeMachineTM2.state .done rf')) :
    Steps (Turing.TM2.step program) (t+1)
      (state (.registry (RegistryComposeMachineTM2.rowStart .control)) rf (shared rf pf))
      (state (.physical (.reverse .reverse)) (regResult rf rf') (shared rf' pf)) := by
  have E := lift_trace regMap Label.registry (regFrame rf pf)
     RegistryComposeMachineTM2.program program reg_prog H rfl
  rw [reg_embed,reg_embed] at E
  have J : Turing.TM2.step program (state (.registry .done) (regResult rf rf') (shared rf' pf)) =
       some (state (.physical (.reverse .reverse)) (regResult rf rf') (shared rf' pf)) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))
theorem physical_stage (rf : RegistryComposeMachineTM2.Frame) (pf pf' : PhysicalTablesTM2.Frame) (t : Nat)
    (H : Steps (Turing.TM2.step PhysicalTablesTM2.program) t
      (PhysicalTablesTM2.state (.reverse .reverse) pf) (PhysicalTablesTM2.state .done pf')) :
    Steps (Turing.TM2.step program) (t+1) (state (.physical (.reverse .reverse)) rf pf)
      (state .done rf pf') := by
  have E := lift_trace physMap Label.physical (mem rf pf) PhysicalTablesTM2.program program phys_prog H rfl
  rw [phys_embed,phys_embed] at E
  have J : Turing.TM2.step program (state (.physical .done) rf pf')=some (state .done rf pf') := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))

#print axioms registry_stage
#print axioms physical_stage
end ViramelisII.PreparedLayoutTM2
