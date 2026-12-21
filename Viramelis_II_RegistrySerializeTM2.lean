module
public import Viramelis_II_PreparedSerializePoly
public import Viramelis_II_RegistryComposeRun

@[expose] public section
namespace ViramelisII.RegistrySerializeTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars word)
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩
inductive Idx
 | registry (r : RegistryComposeMachineTM2.Idx)
 | ps (r : PhysicalSerializeTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def regPlace : RegistryComposeMachineTM2.Idx→Idx
 | .row .registry => .ps (.physical .regRaw)
 | .row .annotation => .ps (.physical .annRaw)
 | r => .registry r
def regBack : Idx→Option RegistryComposeMachineTM2.Idx
 | .ps (.physical .regRaw) => some (.row .registry)
 | .ps (.physical .annRaw) => some (.row .annotation)
 | .registry (.row .registry) | .registry (.row .annotation) => none
 | .registry r => some r
 | _ => none
def regMap : StackMap RegistryComposeMachineTM2.Idx Idx :=
 ⟨regPlace,regBack,by intro i; cases i with | row r => cases r <;> rfl | _ => rfl,
  by intro g i h; cases g with
     | ps r => cases r with
        | physical r => cases r <;> simp [regBack] at h <;> subst i <;> rfl
        | serial r => simp [regBack] at h
     | registry r => cases r with
        | row r => cases r <;> simp [regBack] at h <;> subst i <;> rfl
        | _ => simp [regBack] at h; subst i; rfl⟩
def psMap : StackMap PhysicalSerializeTM2.Idx Idx :=
 ⟨Idx.ps,fun | .ps r=>some r | _=>none,by intro r; rfl,
  by intro g i h; cases g <;> simp at h; subst i; rfl⟩
inductive Label
 | registry (q : RegistryComposeMachineTM2.Label)
 | ps (q : PhysicalSerializeTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program (check : Bool) : Label→Stmt
 | .registry .done => jump (.ps (.physical (.reverse .reverse)))
 | .registry q => liftStmt regMap Label.registry (RegistryComposeMachineTM2.program q)
 | .ps .done => jump .done
 | .ps q => liftStmt psMap Label.ps (PhysicalSerializeTM2.program check q)
 | .done => .halt
def mem (rf : RegistryComposeMachineTM2.Frame) (p : PhysicalSerializeTM2.Idx→List Sym) : Idx→List Sym
 | .registry r => RegistryComposeMachineTM2.mem rf r
 | .ps r => p r
def state (q : Label) (rf : RegistryComposeMachineTM2.Frame) (p : PhysicalSerializeTM2.Idx→List Sym) : Cfg :=
 ⟨some q,blankVars,mem rf p⟩
def physMem (pf : PhysicalTablesTM2.Frame) : PhysicalSerializeTM2.Idx→List Sym :=
 overlay PhysicalSerializeTM2.physicalMap PhysicalSerializeTM2.emptyFrame (PhysicalTablesTM2.mem pf)
def shared (rf : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) : PhysicalTablesTM2.Frame :=
 {pf with regRaw:=rf.rs,annRaw:=rf.es}
def regResult (rf rf' : RegistryComposeMachineTM2.Frame) : RegistryComposeMachineTM2.Frame :=
 {rf' with rs:=rf.rs,es:=rf.es}
def regFrame (rf : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) : Idx→List Sym := mem rf (physMem pf)

theorem reg_embed (q : RegistryComposeMachineTM2.Label) (rf rf' : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) :
    embed regMap Label.registry (regFrame rf pf) (RegistryComposeMachineTM2.state q rf')=
      state (.registry q) (regResult rf rf') (physMem (shared rf' pf)) := by
  unfold embed state mem regFrame regResult shared RegistryComposeMachineTM2.state
  congr 1; funext k
  cases k with
  | ps r => cases r with
    | physical r => cases r with
      | physical r => cases r with
        | pending => rfl
        | core r => cases r <;> rfl
      | _ => rfl
    | serial r => rfl
  | registry r => cases r with
    | row r => cases r <;> rfl
    | _ => rfl

theorem reg_prog (check : Bool) (q : RegistryComposeMachineTM2.Label) :
    program check (.registry q)=liftStmt regMap Label.registry (RegistryComposeMachineTM2.program q) ∨ RegistryComposeMachineTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem ps_prog (check : Bool) (q : PhysicalSerializeTM2.Label) :
    program check (.ps q)=liftStmt psMap Label.ps (PhysicalSerializeTM2.program check q) ∨ PhysicalSerializeTM2.program check q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem reg_stage (check : Bool) (rf rf' : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) (t : Nat)
    (H : Steps (Turing.TM2.step RegistryComposeMachineTM2.program) t
      (RegistryComposeMachineTM2.state (RegistryComposeMachineTM2.rowStart .control) rf) (RegistryComposeMachineTM2.state .done rf')) :
    Steps (Turing.TM2.step (program check)) (t+1)
      (state (.registry (RegistryComposeMachineTM2.rowStart .control)) rf (physMem (shared rf pf)))
      (state (.ps (.physical (.reverse .reverse))) (regResult rf rf') (physMem (shared rf' pf))) := by
  have E := lift_trace regMap Label.registry (regFrame rf pf) RegistryComposeMachineTM2.program (program check) (reg_prog check) H rfl
  rw [reg_embed,reg_embed] at E
  have J : Turing.TM2.step (program check) (state (.registry .done) (regResult rf rf') (physMem (shared rf' pf))) =
      some (state (.ps (.physical (.reverse .reverse))) (regResult rf rf') (physMem (shared rf' pf))) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))
def psState (q : PhysicalSerializeTM2.Label) (rf : RegistryComposeMachineTM2.Frame) (p : PhysicalSerializeTM2.Cfg) : Cfg :=
 state (.ps q) rf p.stk
def finalState (rf : RegistryComposeMachineTM2.Frame) (p : PhysicalSerializeTM2.Cfg) : Cfg :=
 state .done rf p.stk
theorem ps_embed (rf : RegistryComposeMachineTM2.Frame) (p : PhysicalSerializeTM2.Cfg)
    (q : PhysicalSerializeTM2.Label) (hq : p.l=some q) (hv : p.var=blankVars)
    (S : PhysicalSerializeTM2.Idx→List Sym) :
    embed psMap Label.ps (mem rf S) p=psState q rf p := by
  unfold embed psState state
  rw [hq,hv]
  congr 1; funext k; cases k <;> rfl
theorem ps_stage (check : Bool) (rf : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame) (f : SerializeAllTM2.Frame) (t : Nat)
    (H : Steps (Turing.TM2.step (PhysicalSerializeTM2.program check)) t
      (PhysicalSerializeTM2.physicalState (.reverse .reverse) pf) (PhysicalSerializeTM2.finalState f)) :
    Steps (Turing.TM2.step (program check)) (t+1)
      (state (.ps (.physical (.reverse .reverse))) rf (physMem pf)) (finalState rf (PhysicalSerializeTM2.finalState f)) := by
  have E := lift_trace psMap Label.ps (mem rf (physMem pf)) (PhysicalSerializeTM2.program check) (program check) (ps_prog check) H rfl
  rw [ps_embed _ _ _ rfl rfl,ps_embed _ _ _ rfl rfl] at E
  have J : Turing.TM2.step (program check) (psState .done rf (PhysicalSerializeTM2.finalState f))=
      some (finalState rf (PhysicalSerializeTM2.finalState f)) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))
def resultStack : Idx := .ps PhysicalSerializeTM2.resultStack

theorem compose_run (check : Bool) (rf rf' : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame)
    (f : SerializeAllTM2.Frame) (a b : Nat)
    (H : Steps (Turing.TM2.step RegistryComposeMachineTM2.program) a
      (RegistryComposeMachineTM2.state (RegistryComposeMachineTM2.rowStart .control) rf) (RegistryComposeMachineTM2.state .done rf'))
    (P : Steps (Turing.TM2.step (PhysicalSerializeTM2.program check)) b
      (PhysicalSerializeTM2.physicalState (.reverse .reverse) (shared rf' pf)) (PhysicalSerializeTM2.finalState f)) :
    Steps (Turing.TM2.step (program check)) (a+b+2)
      (state (.registry (RegistryComposeMachineTM2.rowStart .control)) rf (physMem (shared rf pf)))
      (finalState (regResult rf rf') (PhysicalSerializeTM2.finalState f)) := by
  have A := reg_stage check rf rf' pf a H
  have B := ps_stage check (regResult rf rf') (shared rf' pf) f b P
  have T := A.thenDo B
  convert T using 1
  omega
#print axioms compose_run
end ViramelisII.RegistrySerializeTM2
