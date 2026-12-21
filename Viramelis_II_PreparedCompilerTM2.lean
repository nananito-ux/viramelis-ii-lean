module
public import Viramelis_II_PrepareDataRun

@[expose] public section
namespace ViramelisII.PreparedCompilerTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars word)
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | prep (r : PrepareDataTM2.Idx)
 | registry (r : RegistrySerializeTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def prepMap : StackMap PrepareDataTM2.Idx Idx :=
 ⟨Idx.prep,fun | .prep r=>some r | _=>none,by intro i; rfl,
  by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def regPlace : RegistrySerializeTM2.Idx→Idx
 | .registry .wires => .prep (.wire false)
 | .registry .gates => .prep .gates
 | .registry (.markInput b) => .prep (.ids b)
 | .registry .outID => .prep .outID
 | .ps (.physical (.physical .pending)) => .prep (.wire true)
 | r => .registry r
def regBack : Idx→Option RegistrySerializeTM2.Idx
 | .prep (.wire false) => some (.registry .wires)
 | .prep (.wire true) => some (.ps (.physical (.physical .pending)))
 | .prep .gates => some (.registry .gates)
 | .prep (.ids b) => some (.registry (.markInput b))
 | .prep .outID => some (.registry .outID)
 | .registry (.registry .wires) | .registry (.registry .gates) | .registry (.registry (.markInput _))
 | .registry (.registry .outID) | .registry (.ps (.physical (.physical .pending))) => none
 | .registry r => some r
 | _ => none
def regMap : StackMap RegistrySerializeTM2.Idx Idx :=
 ⟨regPlace,regBack,by intro r; cases r with
    | registry r => cases r <;> rfl
    | ps r => cases r with
      | physical r => cases r with | physical r => cases r <;> rfl | _ => rfl
      | _ => rfl,
  by intro g i h; cases g with
     | prep r => cases r with
       | wire b => cases b <;> simp [regBack] at h <;> subst i <;> rfl
       | gates | ids | outID => simp [regBack] at h; subst i; rfl
       | _ => simp [regBack] at h
     | registry r => cases r with
       | registry r => cases r <;> simp [regBack] at h <;> subst i <;> rfl
       | ps r => cases r with
         | physical r => cases r with
           | physical r => cases r with
             | pending => simp [regBack] at h
             | core => simp [regBack] at h; subst i; rfl
           | _ => simp [regBack] at h; subst i; rfl
         | _ => simp [regBack] at h; subst i; rfl⟩

inductive Label
 | prep (q : PrepareDataTM2.Label)
 | registry (q : RegistrySerializeTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def regConst (r : RegistryRowEmitTM2.R) : Idx := .registry (.registry (.row (.reg r)))
def gateOne : Idx := .registry (.registry (.gateReg .one))
def startRegistry : Label := .registry (.registry (RegistryComposeMachineTM2.rowStart .control))
def initRegistry : Stmt :=
 .push (regConst .one) (fun _=>.one)
 (.push (regConst .two) (fun _=>.one)
 (.push (regConst .two) (fun _=>.one)
 (.push (regConst .three) (fun _=>.one)
 (.push (regConst .three) (fun _=>.one)
 (.push (regConst .three) (fun _=>.one)
 (.push gateOne (fun _=>.one) (jump startRegistry)))))))
def program (check : Bool) : Label→Stmt
 | .prep .done => initRegistry
 | .prep q => liftStmt prepMap Label.prep (PrepareDataTM2.program q)
 | .registry .done => jump .done
 | .registry q => liftStmt regMap Label.registry (RegistrySerializeTM2.program check q)
 | .done => .halt
def emptyFrame : Idx→List Sym := fun _=>[]
def prepFrame (pf : PrepareDataTM2.Frame) : Idx→List Sym
 | .prep r => PrepareDataTM2.mem pf r
 | _ => []
def prepState (q : PrepareDataTM2.Label) (f : PrepareDataTM2.Frame) : Cfg :=
 embed prepMap Label.prep emptyFrame (PrepareDataTM2.state q f)
def regState (pf : PrepareDataTM2.Frame) (p : RegistrySerializeTM2.Cfg) : Cfg :=
 embed regMap Label.registry (prepFrame pf) p
def finalState (pf : PrepareDataTM2.Frame) (p : RegistrySerializeTM2.Cfg) : Cfg :=
 ⟨some .done,blankVars,overlay regMap (prepFrame pf) p.stk⟩
def resultStack : Idx := .registry RegistrySerializeTM2.resultStack

def registrySeed (f : PrepareDataTM2.Frame) : RegistryComposeMachineTM2.Frame :=
 ⟨f.wireZ,f.gates,f.idsZ,f.idsO,[],[],0,0,f.outID,fun _=>0⟩
def physicalSeed (f : PrepareDataTM2.Frame) : PhysicalTablesTM2.Frame :=
 ⟨[],[],f.wireO,[],[],[],[],[],[]⟩
def registryStartState (f : PrepareDataTM2.Frame) : RegistrySerializeTM2.Cfg :=
 RegistrySerializeTM2.state (.registry (RegistryComposeMachineTM2.rowStart .control)) (registrySeed f)
   (RegistrySerializeTM2.physMem (RegistrySerializeTM2.shared (registrySeed f) (physicalSeed f)))

theorem prep_prog (check : Bool) (q : PrepareDataTM2.Label) :
    program check (.prep q)=liftStmt prepMap Label.prep (PrepareDataTM2.program q) ∨ PrepareDataTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem registry_prog (check : Bool) (q : RegistrySerializeTM2.Label) :
    program check (.registry q)=liftStmt regMap Label.registry (RegistrySerializeTM2.program check q) ∨ RegistrySerializeTM2.program check q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem handoff (check : Bool) (f : PrepareDataTM2.Frame) :
    Turing.TM2.step (program check) (prepState .done f)=some (regState f (registryStartState f)) := by
  simp [program,prepState,regState,registryStartState,PrepareDataTM2.state,RegistrySerializeTM2.state,
    embed,initRegistry,jump,startRegistry,blankVars]
  funext k
  cases k with
  | prep r => cases r with
    | wire b | ids b => cases b <;> rfl
    | _ => rfl
  | registry r => cases r with
    | registry r => cases r with
      | row r => cases r with
        | reg r => cases r <;> rfl
        | _ => rfl
      | gateReg r => cases r with
        | gate r => cases r <;> rfl
        | _ => rfl
      | markInput b => cases b <;> rfl
      | _ => rfl
    | ps r => cases r with
      | physical r => cases r with
        | physical r => cases r with
          | pending => rfl
          | core r => cases r <;> rfl
        | table r => cases r <;> rfl
        | _ => rfl
      | serial r => rfl

theorem final_read (pf : PrepareDataTM2.Frame) (p : RegistrySerializeTM2.Cfg) :
    (finalState pf p).stk resultStack=p.stk RegistrySerializeTM2.resultStack := rfl
theorem compose_run (check : Bool) (f f' : PrepareDataTM2.Frame) (p : RegistrySerializeTM2.Cfg)
    (a b : Nat)
    (A : Steps (Turing.TM2.step PrepareDataTM2.program) a
      (PrepareDataTM2.state (.copy false .copy) f) (PrepareDataTM2.state .done f'))
    (P : Steps (Turing.TM2.step (RegistrySerializeTM2.program check)) b (registryStartState f') p)
    (hL : p.l=some .done) (hv : p.var=blankVars) :
    Steps (Turing.TM2.step (program check)) (a+b+2)
      (prepState (.copy false .copy) f) (finalState f' p) := by
  have H := lift_trace prepMap Label.prep emptyFrame PrepareDataTM2.program (program check) (prep_prog check) A rfl
  have E := lift_trace regMap Label.registry (prepFrame f') (RegistrySerializeTM2.program check) (program check) (registry_prog check) P (by rw [hL]; rfl)
  have J := handoff check f'
  have K : Turing.TM2.step (program check) (regState f' p)=some (finalState f' p) := by
    simp [regState,finalState,embed,hL,hv,program,jump]
  have T := H.thenDo (Steps.cons J (E.thenDo (Steps.cons K (Steps.nil _))))
  simpa [prepState,Nat.add_assoc] using T

#print axioms compose_run
end ViramelisII.PreparedCompilerTM2
