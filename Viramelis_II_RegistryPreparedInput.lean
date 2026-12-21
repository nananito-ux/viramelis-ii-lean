module
public import Viramelis_II_RegistrySerializeTM2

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

def physicalBlank (ws : List Nat) : PhysicalTablesTM2.Frame :=
 ⟨[],[],AllPhysicalTM2.wireInputs ws,[],[],[],[],[],[]⟩
def registryPoly (B : Nat) :=
 B*(220*B+450)+B*(500*B+1000)+B*(420*B+850)+1000*B+2000
def poly (N : Nat) := registryPoly (sourceValueB N)+PreparedSerializePoly.poly N+2

set_option maxHeartbeats 600000 in
set_option maxRecDepth 8192 in
theorem prepared_registry (n j count N : Nat) (table : List NumericGate) (out : Nat)
    (hn : n≤N) (hj : j≤N) (hk : count≤N) (hcount : table.length=count)
    (hg : ∀ g∈table,gateBound (genBase n j+count) g) (ho : out≤genBase n j+count) :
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
    ∃ t w G,t≤registryPoly (sourceValueB N) ∧
        Steps (Turing.TM2.step RegistryComposeMachineTM2.program) t
          (RegistryComposeMachineTM2.state (RegistryComposeMachineTM2.rowStart .control) rf)
          (RegistryComposeMachineTM2.state .done ⟨[],[],[],[],
            (records (rs.map (key registryFields))).reverse,
            (rows (annotated q all)).reverse,w,n+1,out,G⟩) := by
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
  obtain ⟨hwl,hgl,_,_,hw,_,_⟩ := prepared_bounds n j count N table out hn hj hk hcount hg ho
  change ws.length≤sourceWireB N at hwl
  change gs.length≤sourceWireB N at hgl
  have hb : 3≤B := by unfold B sourceValueB; omega
  have hB : 5+2*n≤base+count := by unfold base genBase; omega
  obtain ⟨hml,hmnext,hmg,_⟩ := direct_budget n (base+count) hB
  change m.gates.length≤_ at hml
  change m.next=base+count+m.gates.length at hmnext
  have hprod : (n+1)*(n+2)≤(N+1)*(N+2) := Nat.mul_le_mul (by omega) (by omega)
  have hbase : base≤5+3*N := by unfold base genBase; omega
  have hnext : m.next≤B := by unfold B sourceValueB sourceWireB; omega
  have hnext' : base+count≤B := by omega
  have hgs : ∀ g∈gs,∀ r,GateReadTM2.gateRegs g r≤B := by
    intro g h r
    have H : gateBound B g := by
      rcases List.mem_append.mp h with h|h
      · exact gate_mono hnext' g (hg g h)
      · exact gate_mono hnext g (hmg g h)
    cases r
    · exact H.1
    · exact H.2.1
    · exact H.2.2.1
    · exact H.2.2.2
  obtain ⟨_,hz,hz'⟩ := bank_bound n false (n+1) 0 (base+count) (by omega) hB
  have hzB : 5+2*n≤z.2.2 := by change base+count≤z.2.2 at hz'; omega
  obtain ⟨_,hO,ho'⟩ := bank_bound n true (n+1) 0 z.2.2 (by omega) hzB
  have hzLen : z.2.1.length=n+1 := bank_length _ _ _ _ _
  have hoLen : o.2.1.length=n+1 := bank_length _ _ _ _ _
  have hOend : o.2.2=m.next := rfl
  have hzl : ∀ x∈z.2.1,x≤B := fun x h=>Nat.le_trans (hz x h) (Nat.le_trans ho' hnext)
  have hol : ∀ x∈o.2.1,x≤B := fun x h=>Nat.le_trans (hO x h) hnext
  have hmz (k : Nat) (h : k<z.2.1.length) : atCode m (some (k,false))=z.2.1[k] := by
    have H : k<n+1 := by omega
    simp [atCode,H,m,directBanks,z]
  have hmo (k : Nat) (h : k<o.2.1.length) : atCode m (some (k,true))=o.2.1[k] := by
    have H : k<n+1 := by omega
    simp [atCode,H,m,directBanks,o,z]
  have hlen : z.2.1.length≤B := by rw [hzLen]; unfold B sourceValueB sourceWireB; omega
  obtain ⟨a,w,G,ha,A⟩ := RegistryComposeMachineTM2.registry_run n ws gs z.2.1 o.2.1 out B (atCode m)
    (by omega) hb hw hgs (by rw [hzLen,hoLen]) hzLen hlen hzl hol rfl hmz hmo
  have hwc : ws.length≤B := by unfold B sourceValueB; omega
  have hgc : gs.length≤B := by unfold B sourceValueB; omega
  have h1 := Nat.mul_le_mul_right (220*B+450) hwc
  have h2 := Nat.mul_le_mul_right (500*B+1000) hgc
  have h3 := Nat.mul_le_mul_right (420*B+850) hlen
  have hA : a≤registryPoly B := by unfold RegistryComposeMachineTM2.budget at ha; unfold registryPoly; omega
  exact ⟨a,w,G,hA,A⟩
#print axioms prepared_registry
end ViramelisII.RegistrySerializeTM2
