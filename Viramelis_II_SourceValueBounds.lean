module
public import Viramelis_II_MarkValueBounds
public import Viramelis_II_EncodedLayoutBounds
public import Viramelis_II_RebasedRef

@[expose] public section
namespace ViramelisII.SourceValueBounds
open NumericRegistry NumericPhysical RecordEncoding LayoutSizeSpec RegistryValueBounds MarkValueBounds
open SourceWireRanks SourceBits TotalSource
open NumericMarksDirect NumericRebase NumericCompile
open DataRealization (Endpoint logicalVertex terminals)

theorem ref_lt (base old k i : Nat) (remap : Nat→Nat) (h : i<old+k)
    (hr : ∀ a<old,remap a<base) : RebasedRef.reference base k remap i<base+k := by
  unfold RebasedRef.reference
  split
  · omega
  · have H := hr (i-k) (by omega)
    omega
theorem gate_count (base k : Nat) (remap : Nat→Nat) (gs : List Gate) :
    (RebasedRef.gates base k remap gs).length=gs.length := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih => simp [RebasedRef.gates,ih]

theorem gate_values (base old k : Nat) (remap : Nat→Nat) (gs : List Gate) (out : Nat)
    (hr : ∀ a<old,remap a<base) (h : valid gs (old+k) out) :
    ∀ g∈RebasedRef.gates base k remap gs,gateBound (base+k+gs.length) g := by
  induction gs generalizing k with
  | nil => simp [RebasedRef.gates]
  | cons g gs ih =>
    obtain ⟨hc,hy,hn,ht⟩ := h
    intro x hx
    simp only [RebasedRef.gates,List.mem_cons] at hx
    rcases hx with rfl|hx
    · have C := ref_lt base old k g.cond remap hc hr
      have Y := ref_lt base old k g.yes remap hy hr
      have N := ref_lt base old k g.no remap hn hr
      simp only [gateBound,List.length_cons]
      omega
    · have H := ih (k+1) (by simpa [Nat.add_assoc] using ht) x hx
      have e : base+(k+1)+gs.length=base+k+(g::gs).length := by simp; omega
      rwa [e] at H

theorem fix_remap_bound (n j a : Nat) (ha : a<2+(n+1)+j) :
    fixRemap n a<genBase n j := by
  unfold fixRemap genBase
  split <;> omega
theorem check_remap_bound (j a : Nat) (ha : a<2+j) :
    checkRemap a<genBase 0 j := by
  unfold checkRemap genBase
  split <;> omega

/-- All sizes of the raw source-generated tables are bounded by polynomials in
the input length, rather than only the size of the final deduplicated output. -/
def sourceWireB (N : Nat) : Nat := 5+4*N+2*((N+1)*(N+2))
def sourceRegB (N : Nat) : Nat := 6*sourceWireB N+2*N+6
def sourceEndpointB (N : Nat) : Nat := 4*sourceRegB N
def sourceValueB (N : Nat) : Nat := sourceWireB N+sourceEndpointB N+3

theorem prepared_bounds (n j count N : Nat) (table : List NumericGate) (out : Nat)
    (hn : n≤N) (hj : j≤N) (hk : count≤N) (hcount : table.length=count)
    (hg : ∀ g∈table,gateBound (genBase n j+count) g) (ho : out≤genBase n j+count) :
    let m := directBanks n (genBase n j+count)
    let ws := refRanks (genBase n j) (m.next-genBase n j)
    let gs := table++m.gates
    let rs := registry n (rawRelations ws gs 0 1 3 out)
    let all := NumericGraph.endpoints rs
    let q := pair 0 2 (atCode m)
    let B := sourceValueB N
    ws.length≤sourceWireB N ∧ gs.length≤sourceWireB N ∧ rs.length≤sourceRegB N ∧ all.length≤sourceEndpointB N ∧
    (∀ w∈ws,w≤B) ∧ (∀ r∈rs,∀ a∈registryFields r,a≤B) ∧ (∀ e∈all,logicalVertex q e≤B) := by
  let base := genBase n j
  let m := directBanks n (base+count)
  let ws := refRanks base (m.next-base)
  let gs := table++m.gates
  let rels := rawRelations ws gs 0 1 3 out
  let rs := registry n rels
  let all := NumericGraph.endpoints rs
  let q := pair 0 2 (atCode m)
  let B := sourceValueB N
  have hm0 : 5+2*n≤base+count := by unfold base genBase; omega
  obtain ⟨hml,hmnext,hmg,hmm⟩ := direct_budget n (base+count) hm0
  change m.gates.length≤_ at hml
  change m.next=base+count+m.gates.length at hmnext
  have hprod : (n+1)*(n+2)≤(N+1)*(N+2) := Nat.mul_le_mul (by omega) (by omega)
  have hbase : base≤5+3*N := by unfold base genBase; omega
  have hnext : m.next≤sourceWireB N := by unfold sourceWireB; omega
  have hwlen : ws.length=m.next := by unfold ws; rw [refRanks_length]; omega
  have hglen : gs.length=count+m.gates.length := by simp [gs,hcount]
  have hw : ∀ w∈ws,w≤B := by
    intro w h
    have H := ref_rank_bound base (m.next-base) w h
    unfold B sourceValueB
    omega
  have hB : m.next≤B := by unfold B sourceValueB; omega
  have hBg : ∀ g∈gs,gateBound B g := by
    intro g h
    rcases List.mem_append.mp h with h|h
    · exact gate_mono (by omega) g (hg g h)
    · exact gate_mono hB g (hmg g h)
  have hrlen : rs.length≤sourceRegB N := by
    unfold rs
    rw [registry_count]
    have H := rel_count ws gs 0 1 3 out
    unfold sourceRegB
    change rels.length≤ws.length+2*gs.length+1 at H
    omega
  have hall : all.length≤sourceEndpointB N := by
    unfold all sourceEndpointB
    rw [endpoints_count]; omega
  have hrel : ∀ r∈rels,pairBound B r :=
    raw_bound ws gs 0 1 3 out B hw hBg (by unfold B sourceValueB; omega) (by unfold B sourceValueB; omega)
      (by unfold B sourceValueB; omega) (by unfold B sourceValueB; omega)
  have hmark : ∀ l∈labels n,atCode m l≤B := by
    intro l _
    cases l with
    | none => exact Nat.le_trans (hmm none) hB
    | some p =>
      obtain ⟨i,b⟩ := p
      change (if h : i<n+1 then m.marks (some (⟨i,h⟩,b)) else 0)≤B
      split
      · exact Nat.le_trans (hmm _) hB
      · exact Nat.zero_le _
  change ws.length≤sourceWireB N ∧ gs.length≤sourceWireB N ∧ rs.length≤sourceRegB N ∧ all.length≤sourceEndpointB N ∧ (∀ w∈ws,w≤B) ∧ (∀ r∈rs,∀ a∈registryFields r,a≤B) ∧ (∀ e∈all,logicalVertex q e≤B)
  refine ⟨by omega,by omega,hrlen,hall,hw,?_,?_⟩
  · exact registry_field_bound n rels B (by unfold B sourceValueB; omega) (by unfold B sourceValueB sourceWireB; omega) hrel
  · exact endpoint_logical_bound rs q B (registry_pair_bound n rels 0 2 B (atCode m)
      (by unfold B sourceValueB; omega) (by unfold B sourceValueB; omega) hrel hmark)

#print axioms gate_values
#print axioms prepared_bounds
end ViramelisII.SourceValueBounds
