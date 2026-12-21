module
public import Viramelis_II_EndpointKeyEmitTM2
public import Viramelis_II_SerializeTokenSpec

@[expose] public section
namespace ViramelisII.RegSerializeSpec
open FieldMachine (Sym)
open NumericRegistry (Code)
open NumericPhysical (VertexCode placeCode)
open DataRealization (Endpoint logicalVertex terminals)
open RecordEncoding (key vertexFields registryFields endpointFields bitField)
open RecordLookupTM2 (word records)
open RecordFilterTM2 (rows filtered)
open TerminalFilterTM2 (annotated wireKey)
open EndpointResolveSpec (swapped)
open GateEmitTM2 (rfield)
open EndpointResolveTM2 (Frame final mem)

def ep (r : Code) (edge last : Bool) : Endpoint Code := ((r,edge),last)
theorem ep_mem (rs : List Code) (r : Code) (edge last : Bool) (hr : r∈rs) :
    ep r edge last∈NumericGraph.endpoints rs := by
  apply (mem_listProduct _ _ _ _).mpr
  exact ⟨(mem_listProduct _ _ _ _).mpr ⟨hr,mem_boolList edge⟩,mem_boolList last⟩

def rowOut (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (check : Bool) (r : Code) (out : List Sym) : List Sym :=
  let push (edge last : Bool) (acc : List Sym) := rfield (vs.idxOf (placeCode q (ep r edge last) all)) acc
  rfield (BitLanguage.bitToken (NumericGraph.stored check r))
    (push true true (push true false (push false true (push false false out))))
theorem rowOut_eq (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (check : Bool) (r : Code) (out : List Sym) :
    rowOut q all vs check r out=WireRanksTM2.accum (SerializeTokenSpec.regTokens q all vs check r) out := rfl
theorem rfield_length (n : Nat) (out : List Sym) :
    (rfield n out).length=n+out.length+1 := by simp [rfield]
theorem rfield_clean (n : Nat) (out : List Sym) (h : ClearSlotsTM2.clean out) : ClearSlotsTM2.clean (rfield n out) := by
  intro a ha
  simp only [rfield,List.mem_cons,List.mem_append] at ha
  rcases ha with (rfl|ha)|ha
  · decide
  · have E := List.eq_of_mem_replicate ha
    subst a; decide
  · exact h a ha
theorem rowOut_clean (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (check : Bool) (r : Code) (out : List Sym) (h : ClearSlotsTM2.clean out) :
    ClearSlotsTM2.clean (rowOut q all vs check r out) := by
  unfold rowOut
  repeat' apply rfield_clean
  exact h
theorem rowOut_length (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (check : Bool) (r : Code) (out : List Sym) :
    (rowOut q all vs check r out).length≤out.length+4*(vs.length+1)+2 := by
  unfold rowOut
  simp only [rfield_length]
  have h (e l : Bool) : vs.idxOf (placeCode q (ep r e l) all)≤vs.length := List.idxOf_le_length
  have hb : BitLanguage.bitToken (NumericGraph.stored check r)≤1 := by
    cases NumericGraph.stored check r <;> decide
  have h0 := h false false
  have h1 := h false true
  have h2 := h true false
  have h3 := h true true
  omega

/-- All temporary and preserved stacks at return from endpoint lookup are clean. -/
theorem final_clean (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code)
    (vs : List VertexCode) (out : List Sym) (h : ClearSlotsTM2.clean out) :
    ∀ k,ClearSlotsTM2.clean (mem (final q all e vs out) k) := by
  intro k
  cases k with
  | reg r =>
    intro a ha
    have E := List.eq_of_mem_replicate ha
    subst a; decide
  | annotation => exact RecordFilterTM2.rows_nonblank _
  | swapped => exact RecordFilterTM2.rows_nonblank _
  | vertices => exact RecordLookupTM2.records_nonblank _
  | endpointKey => exact RecordLookupTM2.word_nonblank _
  | wireKey => exact RecordLookupTM2.word_nonblank _
  | payload => exact RecordLookupTM2.records_nonblank _
  | output => exact rfield_clean _ _ h
  | _ => simp [mem,ClearSlotsTM2.clean]

/-- A common bound for all stacks, including the output, after lookup. -/
def bound (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (B O : Nat) : Nat :=
  (rows (annotated q all)).length+(rows (swapped q all)).length+
  (records (vs.map (key vertexFields))).length+9*(B+1)+O+vs.length+2

theorem key_length (xs : List Nat) : (BitLanguage.toBits xs).length=xs.sum+xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [BitLanguage.toBits,BitLanguage.token]; omega
theorem sum_le_mul (xs : List Nat) (B : Nat) (h : ∀ x∈xs,x≤B) : xs.sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have H := ih (fun y hy=>h y (by simp [hy]))
    simp [Nat.add_mul]
    omega
theorem endpoint_key_bound (e : Endpoint Code) (B : Nat) (h : ∀ x∈endpointFields e,x≤B) :
    (key endpointFields e).length≤8*(B+1) := by
  have hl : (endpointFields e).length=8 := by simp [endpointFields,RecordEncoding.registryFields_length]
  have hs := sum_le_mul _ B h
  rw [hl] at hs
  rw [key,key_length,hl]
  omega

theorem final_bound (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code)
    (vs : List VertexCode) (out : List Sym) (B O : Nat)
    (hw : logicalVertex q e≤B) (ht : (terminals q all (logicalVertex q e)).length≤B)
    (hk : (key endpointFields e).length≤8*(B+1)) (ho : out.length≤O) :
    ∀ k,(mem (final q all e vs out) k).length≤bound q all vs B O := by
  have hp := RecordFilterTM2.filtered_length (annotated q all) (wireKey (logicalVertex q e))
  rw [EndpointResolveSpec.terminal_matches] at hp
  have hi : (terminals q all (logicalVertex q e)).idxOf e≤B := le_trans List.idxOf_le_length ht
  have hv : vs.idxOf (placeCode q e all)≤vs.length := List.idxOf_le_length
  have hW : (wireKey (logicalVertex q e)).length=logicalVertex q e+1 := by
    unfold wireKey
    simp [BitLanguage.toBits,BitLanguage.token]
  intro k
  cases k with
  | reg r => cases r <;> simp [mem,final,EndpointResolveTM2.values,bound] <;> omega
  | annotation => simp [mem,final,bound]; omega
  | swapped => simp [mem,final,bound]; omega
  | vertices => simp [mem,final,bound]; omega
  | endpointKey => simp [mem,final,RecordLookupTM2.word_length,bound]; omega
  | wireKey => simp [mem,final,RecordLookupTM2.word_length,bound]; omega
  | payload => simp [mem,final,bound]; omega
  | output => simp [mem,final,rfield_length,bound]; omega
  | _ => simp [mem,bound]
#print axioms ep_mem
#print axioms rowOut_length
#print axioms final_clean
#print axioms final_bound
end ViramelisII.RegSerializeSpec
