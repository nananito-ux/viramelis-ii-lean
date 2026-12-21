module
public import Viramelis_II_PhysicalSerializeBounds

@[expose] public section
namespace ViramelisII.PreparedSerializePoly
open NumericRegistry NumericPhysical RecordEncoding LayoutSizeSpec RegistryValueBounds MarkValueBounds SourceValueBounds
open SourceWireRanks SourceBits TotalSource
open NumericMarksDirect NumericRebase NumericCompile
open DataRealization (Endpoint logicalVertex)
open RecordLookupTM2 (word)
open Controller (Steps)
open PhysicalSerializeTM2
open PhysicalSerializeBounds

def poly (N : Nat) := physicalB (sourceValueB N)+serialB (sourceValueB N)+2

theorem prepared_run (n j count N : Nat) (table : List NumericGate) (out : Nat) (check : Bool)
    (hn : n≤N) (hj : j≤N) (hk : count≤N) (hcount : table.length=count)
    (hg : ∀ g∈table,gateBound (genBase n j+count) g) (ho : out≤genBase n j+count) :
    let m := directBanks n (genBase n j+count)
    let ws := refRanks (genBase n j) (m.next-genBase n j)
    let gs := table++m.gates
    let rs := registry n (rawRelations ws gs 0 1 3 out)
    let all := NumericGraph.endpoints rs
    let q := pair 0 2 (atCode m)
    ∃ t f,t≤poly N ∧ (finalState f).stk resultStack=word (BitLanguage.toBits (layout n j count table out check)) ∧
      Steps (Turing.TM2.step (program check)) t
        (physicalState (.reverse .reverse) (PhysicalTablesTM2.initial q all ws rs)) (finalState f) := by
  let m := directBanks n (genBase n j+count)
  let ws := refRanks (genBase n j) (m.next-genBase n j)
  let gs := table++m.gates
  let rs := registry n (rawRelations ws gs 0 1 3 out)
  let all := NumericGraph.endpoints rs
  let q := pair 0 2 (atCode m)
  let B := sourceValueB N
  obtain ⟨hl,_,hrlen,halen,hw,hr,hq⟩ := prepared_bounds n j count N table out hn hj hk hcount hg ho
  change ws.length≤sourceWireB N at hl
  change rs.length≤sourceRegB N at hrlen
  change all.length≤sourceEndpointB N at halen
  have hb : 3≤B := by unfold B sourceValueB; omega
  have hwl : ws.length≤B := by unfold B sourceValueB; omega
  have hrl : rs.length≤B := by unfold B sourceValueB sourceEndpointB; omega
  have hal : all.length≤B := by unfold B sourceValueB; omega
  have he : ∀ r∈rs,∀ b c,RegSerializeSpec.ep r b c∈all := fun r h b c=>RegSerializeSpec.ep_mem rs r b c h
  have he' : ∀ e∈all,e.1.1∈rs := endpoint_fields_origin rs
  obtain ⟨t,f,ht,hs,H⟩ := PhysicalSerializeTM2.compose_run q all ws rs check B hb hw hal hr he hq
  have hb' := combined_budget q all ws rs check B hb hwl hrl hal hw hr he' hq
  refine ⟨t,f,?_,?_,H⟩
  · exact Nat.le_trans ht hb'
  · unfold layout
    rw [directBanks_agree]
    exact hs

/-- Valid FIX source decoded from raw bits has the prepared gate and allocator bounds
used by the actual polynomial physical serializer. -/
theorem fix_gate_data (s : List Bool) (c : SourceBits.Code) (hd : decodeSource s=some c)
    (hv : valid c.gates (fixRefsCount c) c.output) :
    let n := c.exMinusOne
    let j := c.universals
    let count := c.gates.length
    let base := genBase n j
    let table := RebasedRef.gates base 0 (fixRemap n) c.gates
    let out := RebasedRef.reference base count (fixRemap n) c.output
    n≤s.length ∧ j≤s.length ∧ count≤s.length ∧ table.length=count ∧
    (∀ g∈table,gateBound (base+count) g) ∧ out≤base+count := by
  have H := source_size c
  rw [encodeSource_decode _ _ hd] at H
  obtain ⟨hn,hj,hk⟩ := H
  let n := c.exMinusOne
  let j := c.universals
  let base := genBase n j
  have hremap : ∀ a<fixRefsCount c,fixRemap n a<base := fix_remap_bound n j
  have hg := gate_values base (fixRefsCount c) 0 (fixRemap n) c.gates c.output hremap (by simpa using hv)
  have ho := ref_lt base (fixRefsCount c) c.gates.length c.output (fixRemap n) (NumericTotal.valid_out _ _ _ hv) hremap
  exact ⟨hn,hj,hk,gate_count _ _ _ _,by simpa using hg,Nat.le_of_lt ho⟩

theorem check_gate_data (s : List Bool) (c : SourceBits.Code) (hd : decodeSource s=some c)
    (hv : valid c.gates (checkRefsCount c) c.output) :
    let n := 0
    let j := c.universals
    let count := c.gates.length
    let base := genBase n j
    let table := RebasedRef.gates base 0 checkRemap c.gates
    let out := RebasedRef.reference base count checkRemap c.output
    n≤s.length ∧ j≤s.length ∧ count≤s.length ∧ table.length=count ∧
    (∀ g∈table,gateBound (base+count) g) ∧ out≤base+count := by
  have H := source_size c
  rw [encodeSource_decode _ _ hd] at H
  obtain ⟨_,hj,hk⟩ := H
  let j := c.universals
  let base := genBase 0 j
  have hremap : ∀ a<checkRefsCount c,checkRemap a<base := check_remap_bound j
  have hg := gate_values base (checkRefsCount c) 0 checkRemap c.gates c.output hremap (by simpa using hv)
  have ho := ref_lt base (checkRefsCount c) c.gates.length c.output checkRemap (NumericTotal.valid_out _ _ _ hv) hremap
  exact ⟨Nat.zero_le _,hj,hk,gate_count _ _ _ _,by simpa using hg,Nat.le_of_lt ho⟩
#print axioms prepared_run
#print axioms fix_gate_data
#print axioms check_gate_data
end ViramelisII.PreparedSerializePoly
