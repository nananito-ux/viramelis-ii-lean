module
public import Viramelis_II_EndpointResolveTM2

@[expose] public section
namespace ViramelisII.EndpointResolveTM2
open FieldMachine (Sym)
open Controller (Steps)
open NumericRegistry (Code)
open NumericPhysical (VertexCode placeCode)
open RecordEncoding (key vertexFields endpointFields)
open RecordFilterTM2 (rows filtered)
open RecordLookupTM2 (records word)
open TerminalFilterTM2 (annotated wireKey)
open DataRealization (Endpoint logicalVertex terminals)
open GateEmitTM2 (rfield)
open EndpointResolveSpec (swapped)

def initial (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code) (vs : List VertexCode) (out : List Sym) : Frame :=
 ⟨rows (annotated q all),rows (swapped q all),records (vs.map (key vertexFields)),
    word (key endpointFields e),[],[],out,0,0⟩
def final (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code) (vs : List VertexCode) (out : List Sym) : Frame :=
 let w := logicalVertex q e
 let ts := terminals q all w
 ⟨rows (annotated q all),rows (swapped q all),records (vs.map (key vertexFields)),
    word (key endpointFields e),word (wireKey w),records (ts.map (key endpointFields)),
    rfield (vs.idxOf (placeCode q e all)) out,w,ts.idxOf e⟩
theorem wire_word (w : Nat) : word (wireKey w)=FieldExtractTM2.field w [] := by
  change FieldExtractTM2.fields [w]=_
  rw [FieldExtractTM2.fields_cons]
  rfl

theorem resolve_run (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code)
    (vs : List VertexCode) (out : List Sym) (B : Nat)
    (he : e∈all) (hw : logicalVertex q e≤B)
    (ht : (terminals q all (logicalVertex q e)).length≤B) :
    ∃ t≤5*(rows (swapped q all)).length+8*(rows (annotated q all)).length+
        12*B+5*(records (vs.map (key vertexFields))).length+60,
      Steps (Turing.TM2.step program) t
        (state (.filter true .start) (initial q all e vs out))
        (state .done (final q all e vs out)) := by
  let f0 := initial q all e vs out
  let w := logicalVertex q e
  let ts := terminals q all w
  let s := swapped q all
  let a := annotated q all
  let ek := key endpointFields e
  obtain ⟨r,hr⟩ := EndpointResolveSpec.wire_head q all e he
  obtain ⟨t,ht',H⟩ := filter_stage true f0 s ek rfl rfl rfl
  change filtered ek s=wireKey w::r at hr
  rw [hr] at H
  let tail := .fence::records r
  let f1 := {f0 with payload:=records (wireKey w::r)}
  have hP : f1.payload=FieldExtractTM2.field w tail := by
    change records (wireKey w::r)=_
    rw [RecordLookupTM2.records_cons,wire_word]
    simp [tail,FieldExtractTM2.field,List.append_assoc]
  have A := read_stage f1 w tail hP
  let f2 := {f1 with w:=w,payload:=tail}
  have clean : StackCopyTM2.clean tail := by
    intro x hx
    simp [tail] at hx
    rcases hx with rfl|hx
    · decide
    · exact RecordLookupTM2.records_nonblank r x hx
  have C := clear_stage f2 tail clean
  let f3 := {f2 with payload:=[]}
  have D := emit_stage f3 rfl
  let f4 := {f3 with wireQuery:=FieldExtractTM2.field w []}
  obtain ⟨u,hu,E⟩ := filter_stage false f4 a (wireKey w) rfl (wire_word w).symm rfl
  have hTerm : filtered (wireKey w) a = ts.map (key endpointFields) := EndpointResolveSpec.terminal_matches q all e
  rw [hTerm] at E
  let f5 := {f4 with payload:=records (ts.map (key endpointFields))}
  obtain ⟨v,hv,F⟩ := terminal_stage f5 ts e rfl rfl rfl
  let f6 := {f5 with i:=ts.idxOf e}
  have hi : ts.idxOf e≤B := Nat.le_trans List.idxOf_le_length ht
  obtain ⟨z,hz,G⟩ := vertex_stage f6 vs B rfl hw hi
  have hlen := RecordFilterTM2.filtered_length s ek
  rw [hr,RecordLookupTM2.records_cons] at hlen
  have htail : tail.length≤(rows s).length := by simp [tail,List.length_append] at hlen ⊢; omega
  have hlen2 := RecordFilterTM2.filtered_length a (wireKey w)
  rw [hTerm] at hlen2
  have T := ((((((H.thenDo A).thenDo C).thenDo D).thenDo E).thenDo F).thenDo G)
  refine ⟨t+(w+3)+(tail.length+1)+(2*w+4)+u+v+z,?_,?_⟩
  · change _≤5*(rows s).length+8*(rows a).length+12*B+5*(records (vs.map (key vertexFields))).length+60
    change v≤4*(records (ts.map (key endpointFields))).length+3 at hv
    change z≤9*B+5*(records (vs.map (key vertexFields))).length+27 at hz
    omega
  · simpa [f6,f5,f4,f3,f2,f1,f0,initial,final,w,ts,tail,wire_word,EndpointResolveSpec.vertex_index] using T

#print axioms resolve_run
end ViramelisII.EndpointResolveTM2
