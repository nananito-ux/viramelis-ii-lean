module
public import Viramelis_II_PreparedCompilerTM2

@[expose] public section
namespace ViramelisII.PreparedCompilerTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceWireRanks
open NumericMarksDirect (bank directBanks)
open NumericCompile (layout)
open RegistryValueBounds (gateBound)
open GateEmitTM2 (accumulation)
open RecordLookupTM2 (word)

def poly (N : Nat) := PrepareDataTM2.prepBudget N+RegistrySerializeTM2.poly N+2

theorem seed_eq (n b k out : Nat) (table : List NumericGate) (S : MarkSingleTM2.R→Nat) :
    let m := directBanks n (b+k)
    let ws := refRanks b (m.next-b)
    let gs := table++m.gates
    let z := bank n false (n+1) 0 (b+k)
    let o := bank n true (n+1) 0 z.2.2
    let f := PrepareDataTM2.prepared n b k out table S
    registrySeed f=RegistryComposeMachineTM2.initial ws gs z.2.1 o.2.1 out ∧
    physicalSeed f=RegistrySerializeTM2.physicalBlank ws := by
  let f := PrepareDataTM2.prepared n b k out table S
  obtain ⟨hg,ho,hwz,hwo,hiz,hio⟩ := PrepareDataTM2.prepared_out n b k out table S
  constructor
  · unfold registrySeed RegistryComposeMachineTM2.initial
    change (⟨f.wireZ,f.gates,f.idsZ,f.idsO,[],[],0,0,f.outID,fun _=>0⟩ : RegistryComposeMachineTM2.Frame)=_
    rw [hg,ho,hwz,hiz,hio]
  · unfold physicalSeed RegistrySerializeTM2.physicalBlank
    change (⟨[],[],f.wireO,[],[],[],[],[],[]⟩ : PhysicalTablesTM2.Frame)=_
    rw [hwo]

theorem start_eq (f : PrepareDataTM2.Frame) (rf : RegistryComposeMachineTM2.Frame) (pf : PhysicalTablesTM2.Frame)
    (h1 : registrySeed f=rf) (h2 : physicalSeed f=pf) :
    registryStartState f=RegistrySerializeTM2.state
      (.registry (RegistryComposeMachineTM2.rowStart .control)) rf
        (RegistrySerializeTM2.physMem (RegistrySerializeTM2.shared rf pf)) := by
  unfold registryStartState
  rw [h1,h2]

set_option maxHeartbeats 800000 in
theorem full_run (n j count N : Nat) (table : List NumericGate) (out : Nat) (check : Bool)
    (hn : n≤N) (hj : j≤N) (hk : count≤N) (hcount : table.length=count)
    (hg : ∀ g∈table,gateBound (genBase n j+count) g) (ho : out≤genBase n j+count) :
    let base := genBase n j
    ∃ t pf qf,t≤poly N ∧
      (finalState pf qf).stk resultStack=word (BitLanguage.toBits (layout n j count table out check)) ∧
      Steps (Turing.TM2.step (program check)) t
        (prepState (.copy false .copy) (PrepareDataTM2.initial n base count out (accumulation table [])))
        (finalState pf qf) := by
  let base := genBase n j
  let m := directBanks n (base+count)
  let ws := refRanks base (m.next-base)
  let gs := table++m.gates
  let z := bank n false (n+1) 0 (base+count)
  let o := bank n true (n+1) 0 z.2.2
  let rf := RegistryComposeMachineTM2.initial ws gs z.2.1 o.2.1 out
  let pf := RegistrySerializeTM2.physicalBlank ws
  obtain ⟨a,S,ha,_,A⟩ := PrepareDataTM2.prepare_run n j count N table out hn hj hk
  let f := PrepareDataTM2.prepared n base count out table S
  have H := seed_eq n base count out table S
  have sEq : registryStartState f=RegistrySerializeTM2.state
      (.registry (RegistryComposeMachineTM2.rowStart .control)) rf
      (RegistrySerializeTM2.physMem (RegistrySerializeTM2.shared rf pf)) :=
    start_eq f rf pf H.1 H.2
  obtain ⟨b,rf',g,hb,hs,P⟩ := RegistrySerializeTM2.full_prepared_run n j count N table out check hn hj hk hcount hg ho
  let p := RegistrySerializeTM2.finalState (RegistrySerializeTM2.regResult rf rf') (PhysicalSerializeTM2.finalState g)
  change Steps (Turing.TM2.step (RegistrySerializeTM2.program check)) b
      (RegistrySerializeTM2.state (.registry (RegistryComposeMachineTM2.rowStart .control)) rf
       (RegistrySerializeTM2.physMem (RegistrySerializeTM2.shared rf pf))) p at P
  rw [← sEq] at P
  have E := compose_run check _ f p a b A P rfl rfl
  refine ⟨a+b+2,f,p,?_,?_,E⟩
  · unfold poly; omega
  · rw [final_read]; exact hs
#print axioms full_run
end ViramelisII.PreparedCompilerTM2
