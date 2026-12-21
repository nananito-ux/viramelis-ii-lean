module
public import Viramelis_II_RegSerializeTM2

@[expose] public section
namespace ViramelisII.RegSerializeTM2
open FieldMachine (Sym)
open Controller (Steps)
open NumericRegistry (Code)
open NumericPhysical (VertexCode placeCode)
open RecordEncoding (key vertexFields registryFields endpointFields)
open DataRealization (Endpoint logicalVertex terminals)
open RecordLookupTM2 (records word)
open GateEmitTM2 (rfield)
open RegSerializeSpec

def rowBudget (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode) (B O : Nat) :=
  12*B+31+4*endpointBudget q all vs B O

theorem one_row (check : Bool) (q : Code→EdgePair Nat) (all : List (Endpoint Code))
    (vs : List VertexCode) (r : Code) (x : Row) (tail out : List Sym) (B O : Nat)
    (hx : ∀ a,values x a≤B) (hr : ∀ a,values (raw r) a≤B)
    (he : ∀ b c,ep r b c∈all) (hw : ∀ e∈all,logicalVertex q e≤B)
    (ht : ∀ e∈all,(terminals q all (logicalVertex q e)).length≤B)
    (hc : ClearSlotsTM2.clean out) (ho : out.length+4*(vs.length+1)≤O) :
    ∃ t≤rowBudget q all vs B O, Steps (Turing.TM2.step (program check)) t
      (state .start (word (key registryFields r)++.fence::tail) x (frame q all vs out))
      (state .start tail {(raw r) with tag:=0} (frame q all vs (rowOut q all vs check r out))) := by
  let push (edge last : Bool) (acc : List Sym) := rfield (vs.idxOf (placeCode q (ep r edge last) all)) acc
  let o1 := push false false out
  let o2 := push false true o1
  let o3 := push true false o2
  let o4 := push true true o3
  have Hlen (b c : Bool) (acc : List Sym) : (push b c acc).length≤acc.length+vs.length+1 := by
    have H : vs.idxOf (placeCode q (ep r b c) all)≤vs.length := List.idxOf_le_length
    simp [push,rfield_length]; omega
  have hc' (b c : Bool) (acc : List Sym) (h : ClearSlotsTM2.clean acc) : ClearSlotsTM2.clean (push b c acc) :=
    rfield_clean _ _ h
  have ho1 : o1.length≤out.length+vs.length+1 := Hlen _ _ _
  have ho2 : o2.length≤o1.length+vs.length+1 := Hlen _ _ _
  have ho3 : o3.length≤o2.length+vs.length+1 := Hlen _ _ _
  obtain ⟨a,ha,A⟩ := read_stage check r x B tail (frame q all vs out) hx hr
  obtain ⟨b,hb,F⟩ := lookup_stage check false false q all vs r tail out B O hr (he _ _) (hw _ (he _ _)) (ht _ (he _ _)) hc (by omega)
  have hc1 : ClearSlotsTM2.clean o1 := hc' _ _ _ hc
  obtain ⟨c,hc2,G⟩ := lookup_stage check false true q all vs r tail o1 B O hr (he _ _) (hw _ (he _ _)) (ht _ (he _ _)) hc1 (by omega)
  have hclean2 : ClearSlotsTM2.clean o2 := hc' _ _ _ hc1
  obtain ⟨d,hd,H⟩ := lookup_stage check true false q all vs r tail o2 B O hr (he _ _) (hw _ (he _ _)) (ht _ (he _ _)) hclean2 (by omega)
  have hclean3 : ClearSlotsTM2.clean o3 := hc' _ _ _ hclean2
  obtain ⟨e,he',I⟩ := lookup_stage check true true q all vs r tail o3 B O hr (he _ _) (hw _ (he _ _)) (ht _ (he _ _)) hclean3 (by omega)
  have J := setting_stage check r tail (frame q all vs o4)
  have htag := raw_tag_bound r
  exact ⟨a+b+c+d+e+((raw r).tag+1),by unfold rowBudget; omega,(((((A.thenDo F).thenDo G).thenDo H).thenDo I).thenDo J)⟩

def outAcc (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode) (check : Bool) :
    List Code→List Sym→List Sym
 | [],out => out
 | r::rs,out => outAcc q all vs check rs (rowOut q all vs check r out)
theorem outAcc_eq (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (check : Bool) (rs : List Code) (out : List Sym) :
    outAcc q all vs check rs out=
      WireRanksTM2.accum (rs.flatMap (SerializeTokenSpec.regTokens q all vs check)) out := by
  induction rs generalizing out with
  | nil => rfl
  | cons r rs ih => rw [outAcc,ih,rowOut_eq,List.flatMap_cons,WireRanksTM2.accum_append]

theorem loop (check : Bool) (q : Code→EdgePair Nat) (all : List (Endpoint Code))
    (vs : List VertexCode) (rs : List Code) (x : Row) (out : List Sym) (B O : Nat)
    (hx : ∀ a,values x a≤B) (hr : ∀ r∈rs,∀ a,values (raw r) a≤B)
    (he : ∀ r∈rs,∀ b c,ep r b c∈all)
    (hw : ∀ e∈all,logicalVertex q e≤B)
    (ht : ∀ e∈all,(terminals q all (logicalVertex q e)).length≤B)
    (hc : ClearSlotsTM2.clean out) (ho : out.length+rs.length*(4*(vs.length+1)+2)≤O) :
    ∃ t y,t≤rs.length*rowBudget q all vs B O+1 ∧ (∀ a,values y a≤B) ∧
      Steps (Turing.TM2.step (program check)) t
        (state .start (records (rs.map (key registryFields))) x (frame q all vs out))
        (state .done [] y (frame q all vs (outAcc q all vs check rs out))) := by
  induction rs generalizing x out with
  | nil =>
    exact ⟨1,x,by simp,hx,Steps.cons rfl (Steps.nil _)⟩
  | cons r rs ih =>
    let tail := records (rs.map (key registryFields))
    let next := rowOut q all vs check r out
    have hr' := hr r (by simp)
    have hlen : next.length≤out.length+4*(vs.length+1)+2 := rowOut_length _ _ _ _ _ _
    have ho' : next.length+rs.length*(4*(vs.length+1)+2)≤O := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at ho
      omega
    obtain ⟨a,ha,A⟩ := one_row check q all vs r x tail out B O hx hr' (he r (by simp)) hw ht hc
      (by simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at ho; omega)
    obtain ⟨t,y,ht',hy,H⟩ := ih {(raw r) with tag:=0} next (zeroed_bound _ _ hr')
      (fun r h=>hr r (by simp [h])) (fun r h=>he r (by simp [h]))
      (rowOut_clean _ _ _ _ _ _ hc) ho'
    refine ⟨a+t,y,?_,hy,?_⟩
    · simp [Nat.add_mul]; omega
    · rw [List.map_cons,RecordLookupTM2.records_cons,outAcc]
      exact A.thenDo H

theorem registers_run (check : Bool) (q : Code→EdgePair Nat) (all : List (Endpoint Code))
    (vs : List VertexCode) (rs : List Code) (x : Row) (out : List Sym) (B : Nat)
    (hx : ∀ a,values x a≤B) (hr : ∀ r∈rs,∀ a,values (raw r) a≤B)
    (he : ∀ r∈rs,∀ b c,ep r b c∈all) (hw : ∀ e∈all,logicalVertex q e≤B)
    (ht : ∀ e∈all,(terminals q all (logicalVertex q e)).length≤B)
    (hc : ClearSlotsTM2.clean out) :
    let O := out.length+rs.length*(4*(vs.length+1)+2)
    ∃ t y,t≤rs.length*rowBudget q all vs B O+1 ∧
      Steps (Turing.TM2.step (program check)) t
        (state .start (records (rs.map (key registryFields))) x (frame q all vs out))
        (state .done [] y (frame q all vs (WireRanksTM2.accum (rs.flatMap (SerializeTokenSpec.regTokens q all vs check)) out))) := by
  obtain ⟨t,y,h,_,H⟩ := loop check q all vs rs x out B _ hx hr he hw ht hc (le_refl _)
  rw [outAcc_eq] at H
  exact ⟨t,y,h,H⟩

#print axioms one_row
#print axioms registers_run
end ViramelisII.RegSerializeTM2
