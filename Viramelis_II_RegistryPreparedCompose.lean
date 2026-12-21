module
public import Viramelis_II_RegistryPreparedInput

@[expose] public section
namespace ViramelisII.RegistrySerializeTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceWireRanks
open NumericRegistry NumericPhysical RecordEncoding LayoutSizeSpec RegistryValueBounds MarkValueBounds SourceValueBounds
open NumericMarksDirect NumericRebase NumericCompile
open RecordLookupTM2 (word records)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)

theorem shared_eq (q : Code→EdgePair Nat) (all : List (DataRealization.Endpoint Code))
    (ws : List Nat) (rs : List Code) (w idx out : Nat) (G : GateReadTM2.R→Nat) :
    shared ⟨[],[],[],[],(records (rs.map (key registryFields))).reverse,
      (rows (annotated q all)).reverse,w,idx,out,G⟩ (physicalBlank ws) =
    PhysicalTablesTM2.initial q all ws rs := rfl
set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
theorem full_prepared_run (n j count N : Nat) (table : List NumericGate) (out : Nat) (check : Bool)
    (hn : n≤N) (hj : j≤N) (hk : count≤N) (hcount : table.length=count)
    (hg : ∀ g∈table,gateBound (genBase n j+count) g) (ho : out≤genBase n j+count) :
    let base := genBase n j
    let m := directBanks n (base+count)
    let ws := refRanks base (m.next-base)
    let gs := table++m.gates
    let z := bank n false (n+1) 0 (base+count)
    let o := bank n true (n+1) 0 z.2.2
    let rf := RegistryComposeMachineTM2.initial ws gs z.2.1 o.2.1 out
    ∃ t rf' f,t≤poly N ∧
      (finalState (regResult rf rf') (PhysicalSerializeTM2.finalState f)).stk resultStack=
        word (BitLanguage.toBits (layout n j count table out check)) ∧
      Steps (Turing.TM2.step (program check)) t
        (state (.registry (RegistryComposeMachineTM2.rowStart .control)) rf (physMem (shared rf (physicalBlank ws))))
        (finalState (regResult rf rf') (PhysicalSerializeTM2.finalState f)) := by
  let base := genBase n j
  let m := directBanks n (base+count)
  let ws := refRanks base (m.next-base)
  let gs := table++m.gates
  let z := bank n false (n+1) 0 (base+count)
  let o := bank n true (n+1) 0 z.2.2
  let rf := RegistryComposeMachineTM2.initial ws gs z.2.1 o.2.1 out
  let rs := registry n (rawRelations ws gs 0 1 3 out)
  let all := NumericGraph.endpoints rs
  let q := pair 0 2 (atCode m)
  let B := sourceValueB N
  obtain ⟨a,w,G,ha,A⟩ := prepared_registry n j count N table out hn hj hk hcount hg ho
  let rf' : RegistryComposeMachineTM2.Frame := ⟨[],[],[],[],(records (rs.map (key registryFields))).reverse,
    (rows (annotated q all)).reverse,w,n+1,out,G⟩
  have A' : Steps (Turing.TM2.step RegistryComposeMachineTM2.program) a
    (RegistryComposeMachineTM2.state (RegistryComposeMachineTM2.rowStart .control) rf) (RegistryComposeMachineTM2.state .done rf') := A
  obtain ⟨b,f,hb',hs,P⟩ := PreparedSerializePoly.prepared_run n j count N table out check hn hj hk hcount hg ho
  have hshared : shared rf' (physicalBlank ws)=PhysicalTablesTM2.initial q all ws rs := shared_eq q all ws rs w (n+1) out G
  change Steps (Turing.TM2.step (PhysicalSerializeTM2.program check)) b
      (PhysicalSerializeTM2.physicalState (.reverse .reverse) (PhysicalTablesTM2.initial q all ws rs)) (PhysicalSerializeTM2.finalState f) at P
  rw [← hshared] at P
  have H := compose_run check rf rf' (physicalBlank ws) f a b A' P
  change ∃ t rf' f,t≤poly N ∧ _ ∧ _
  refine ⟨a+b+2,rf',f,?_,?_,H⟩
  · unfold poly; omega
  · exact hs
#print axioms full_prepared_run
end ViramelisII.RegistrySerializeTM2
