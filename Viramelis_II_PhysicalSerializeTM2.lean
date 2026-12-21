module
public import Viramelis_II_PhysicalTablesRun
public import Viramelis_II_SerializeAllRun
public import Viramelis_II_SourceValueBounds

@[expose] public section
namespace ViramelisII.PhysicalSerializeTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars word)
open MachineFrame
open NumericRegistry (Code)
open NumericPhysical (VertexCode FlagCode numericVertices numericFlags serializeTokens flagEnds)
open DataRealization (Endpoint logicalVertex terminals)
open RegSerializeSpec (ep ep_mem)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | physical (k : PhysicalTablesTM2.Idx)
 | serial (k : SerializeAllTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def physicalMap : StackMap PhysicalTablesTM2.Idx Idx :=
 ⟨Idx.physical,fun | .physical k=>some k | _=>none,by intro i; rfl,
  by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def serialPlace : SerializeAllTM2.Idx→Idx
 | .ann => .physical (.physical (.core .ann))
 | .vertices => .physical (.table .vertex)
 | .flags => .physical (.table .flag)
 | .regs => .physical (.table .reg)
 | r => .serial r
def serialBack : Idx→Option SerializeAllTM2.Idx
 | .physical (.physical (.core .ann)) => some .ann
 | .physical (.table .vertex) => some .vertices
 | .physical (.table .flag) => some .flags
 | .physical (.table .reg) => some .regs
 | .serial .ann | .serial .vertices | .serial .flags | .serial .regs => none
 | .serial r => some r
 | _ => none
def serialMap : StackMap SerializeAllTM2.Idx Idx :=
 ⟨serialPlace,serialBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | physical r => cases r with
        | physical r => cases r with
           | pending => simp [serialBack] at h
           | core r => cases r with
             | ann => simp [serialBack] at h; subst i; rfl
             | _ => simp [serialBack] at h
        | table r => cases r <;> simp [serialBack] at h <;> subst i <;> rfl
        | _ => simp [serialBack] at h
     | serial r => cases r <;> simp [serialBack] at h <;> subst i <;> rfl⟩
inductive Label
 | physical (q : PhysicalTablesTM2.Label)
 | serial (q : SerializeAllTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program (check : Bool) : Label→Stmt
 | .physical .done => jump (.serial .init)
 | .physical q => liftStmt physicalMap Label.physical (PhysicalTablesTM2.program q)
 | .serial .done => jump .done
 | .serial q => liftStmt serialMap Label.serial (SerializeAllTM2.program check q)
 | .done => .halt
def emptyFrame : Idx→List Sym := fun _=>[]
def physicalState (q : PhysicalTablesTM2.Label) (f : PhysicalTablesTM2.Frame) : Cfg :=
 embed physicalMap Label.physical emptyFrame (PhysicalTablesTM2.state q f)
def serialState (q : SerializeAllTM2.Label) (f : SerializeAllTM2.Frame) : Cfg :=
 embed serialMap Label.serial emptyFrame (SerializeAllTM2.state q f)
def finalState (f : SerializeAllTM2.Frame) : Cfg :=
 ⟨some .done,blankVars,overlay serialMap emptyFrame (SerializeAllTM2.mem f)⟩

theorem physical_prog (check : Bool) (q : PhysicalTablesTM2.Label) :
    program check (.physical q)=liftStmt physicalMap Label.physical (PhysicalTablesTM2.program q) ∨ PhysicalTablesTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem serial_prog (check : Bool) (q : SerializeAllTM2.Label) :
    program check (.serial q)=liftStmt serialMap Label.serial (SerializeAllTM2.program check q) ∨ SerializeAllTM2.program check q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem handoff_mem (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (rs : List Code) :
    overlay physicalMap emptyFrame (PhysicalTablesTM2.mem (PhysicalTablesTM2.final q all ws rs))=
      overlay serialMap emptyFrame (SerializeAllTM2.rawMem (SerializeAllTM2.initial q all
        (Indexed.unique (numericVertices q all ws)) (Indexed.unique (numericFlags q all ws)) (Indexed.unique rs))) := by
  funext k
  cases k with
  | physical r => cases r with
    | physical r => cases r with
      | pending => rfl
      | core r => cases r <;> rfl
    | table t => cases t <;> rfl
    | _ => rfl
  | serial r => cases r <;> rfl

theorem handoff (check : Bool) (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (rs : List Code) :
    Turing.TM2.step (program check) (physicalState .done (PhysicalTablesTM2.final q all ws rs)) =
    some (embed serialMap Label.serial emptyFrame
      (SerializeAllTM2.initialState (SerializeAllTM2.initial q all
        (Indexed.unique (numericVertices q all ws)) (Indexed.unique (numericFlags q all ws)) (Indexed.unique rs)))) := by
  simp [program,physicalState,PhysicalTablesTM2.state,SerializeAllTM2.initialState,embed,jump]
  exact handoff_mem q all ws rs

def resultStack : Idx := .serial .result
theorem final_read (f : SerializeAllTM2.Frame) : (finalState f).stk resultStack=f.result := by
  rfl

theorem compose_run (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (rs : List Code)
    (check : Bool) (B : Nat)
    (hb : 3≤B) (hw : ∀ w∈ws,w≤B) (ha : all.length≤B)
    (hr : ∀ r∈rs,∀ a∈RecordEncoding.registryFields r,a≤B)
    (he : ∀ r∈rs,∀ b c,ep r b c∈all) (hq : ∀ e∈all,logicalVertex q e≤B) :
    let vs := Indexed.unique (numericVertices q all ws)
    let fs := Indexed.unique (numericFlags q all ws)
    let regs := Indexed.unique rs
    ∃ t f,t≤PhysicalTablesTM2.tableBudget q all ws rs B+SerializeAllTM2.budget q all vs fs regs check B+2 ∧
      (finalState f).stk resultStack=word (BitLanguage.toBits (serializeTokens vs fs regs ⟨0,.terminal,0⟩ flagEnds
           (NumericGraph.physicalRegister q all) (NumericGraph.stored check))) ∧
      Steps (Turing.TM2.step (program check)) t
        (physicalState (.reverse .reverse) (PhysicalTablesTM2.initial q all ws rs)) (finalState f) := by
  let vs := Indexed.unique (numericVertices q all ws)
  let fs := Indexed.unique (numericFlags q all ws)
  let regs := Indexed.unique rs
  obtain ⟨a,ha',A⟩ := PhysicalTablesTM2.tables_run q all ws rs B hw
  have H := lift_trace physicalMap Label.physical emptyFrame PhysicalTablesTM2.program (program check) (physical_prog check) A rfl
  have hf : ∀ f∈fs,f.wire≤B ∧ f.index+1≤B := by
    intro f h
    exact LayoutSizeSpec.flag_values q all ws B hw ha f ((Indexed.mem_unique _ _).mp h)
  have hr' : ∀ r∈regs,∀ a,RegSerializeTM2.values (RegSerializeTM2.raw r) a≤B := by
    intro r h
    exact RegSerializeTM2.row_values_bound r B (by omega) (hr r ((Indexed.mem_unique _ _).mp h))
  have he' : ∀ r∈regs,∀ b c,ep r b c∈all := by
    intro r h
    exact he r ((Indexed.mem_unique _ _).mp h)
  have ht : ∀ e∈all,(terminals q all (logicalVertex q e)).length≤B := fun e _=>
    Nat.le_trans (LayoutSizeSpec.terminal_count q all _) ha
  obtain ⟨b,f,hb',hs,Btr⟩ := SerializeAllTM2.serialize_run q all vs fs regs check B hb hf hr' he' hq ht
  have I := lift_trace serialMap Label.serial emptyFrame (SerializeAllTM2.program check) (program check) (serial_prog check) Btr rfl
  have J := handoff check q all ws rs
  have K : Turing.TM2.step (program check) (serialState .done f)=some (finalState f) := rfl
  refine ⟨a+(b+1)+1,f,?_,?_,?_⟩
  · change _≤PhysicalTablesTM2.tableBudget q all ws rs B+SerializeAllTM2.budget q all vs fs regs check B+2
    omega
  · rw [final_read]; exact hs
  · exact (H.thenDo (Steps.cons J I)).thenDo (Steps.cons K (Steps.nil _))
#print axioms compose_run
end ViramelisII.PhysicalSerializeTM2
