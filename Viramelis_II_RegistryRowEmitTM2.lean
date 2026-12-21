module
public import Viramelis_II_WireRanksTM2

@[expose] public section
namespace ViramelisII.RegistryRowEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2
open StraightLineTM2
open TableEmitTM2
open NumericRegistry (Code)
open RecordEncoding (key registryFields endpointFields)
open RecordLookupTM2 (records)
open TerminalFilterTM2 (annotated)
open RecordFilterTM2 (rows)

inductive Mode | control | guard | output | noneMark | mark (b : Bool)
 deriving DecidableEq
noncomputable instance : Fintype Mode := derive_fintype% Mode
inductive R | wire | index | zero | one | two | three
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
def values (w i : Nat) : R → Nat
 | .wire => w
 | .index => i
 | .zero => 0
 | .one => 1
 | .two => 2
 | .three => 3
def flag (b : Bool) : R := if b then .one else .zero
structure Desc where
  fields : List R
  a : R
  b : R
  c : R
  d : R
def relation (a b c d copy : R) : Desc := ⟨[.one,a,b,c,d,copy],a,b,c,d⟩
def descriptors : Mode → List Desc
 | .control => [⟨[.zero,.zero,.zero,.zero,.zero,.zero],.zero,.two,.zero,.two⟩]
 | .guard => [relation .wire .zero .wire .one .zero,relation .wire .zero .wire .one .one]
 | .output => [relation .three .zero .wire .zero .zero,relation .three .zero .wire .zero .one]
 | .noneMark => [⟨[.two,.zero,.zero,.zero,.zero,.zero],.zero,.wire,.two,.wire⟩]
 | .mark b => [⟨[.three,.index,flag b,.zero,.zero,.zero],.zero,.wire,.two,.wire⟩]

def registrySchema (m : Mode) : List (List R) := (descriptors m).map Desc.fields
def annFor (d : Desc) : List (List R) :=
 [[d.a],d.fields++[.zero,.zero],[d.b],d.fields++[.zero,.one],
  [d.c],d.fields++[.one,.zero],[d.d],d.fields++[.one,.one]]
def annSchema (m : Mode) : List (List R) := (descriptors m).flatMap annFor

def codes (m : Mode) (w i : Nat) : List Code :=
 match m with
 | .control => [.control]
 | .guard => [.relation ((w,0),(w,1)) false,.relation ((w,0),(w,1)) true]
 | .output => [.relation ((3,0),(w,0)) false,.relation ((3,0),(w,0)) true]
 | .noneMark => [.mark none]
 | .mark b => [.mark (some (i,b))]
def consistent (m : Mode) (w i : Nat) (marks : Option (Nat × Bool) → Nat) : Prop :=
 match m with
 | .noneMark => marks none=w
 | .mark b => marks (some (i,b))=w
 | _ => True

theorem registry_data (m : Mode) (w i : Nat) :
    blockData (values w i) (registrySchema m) = records ((codes m w i).map (key registryFields)) := by
  cases m with
  | mark b => cases b <;> rfl
  | _ => rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem ann_data (m : Mode) (w i : Nat) (marks : Option (Nat × Bool) → Nat) (h : consistent m w i marks) :
    blockData (values w i) (annSchema m) = rows (annotated (NumericRegistry.pair 0 2 marks) (NumericGraph.endpoints (codes m w i))) := by
  cases m with
  | mark b =>
    cases b <;> simp [consistent] at h <;>
      simp [blockData,annSchema,annFor,descriptors,relation,values,rows,annotated,
        NumericGraph.endpoints,codes,listProduct,boolList,NumericRegistry.pair,DataRealization.logicalVertex,
        DataRealization.logicalEdge,TerminalFilterTM2.wireKey,key,registryFields,endpointFields,RecordEncoding.bitField,
        FieldExtractTM2.fields,flag,h,List.append_assoc]
  | _ =>
    simp [consistent] at h
    simp [blockData,annSchema,annFor,descriptors,relation,values,rows,annotated,
        NumericGraph.endpoints,codes,listProduct,boolList,NumericRegistry.pair,DataRealization.logicalVertex,
        DataRealization.logicalEdge,TerminalFilterTM2.wireKey,key,registryFields,endpointFields,RecordEncoding.bitField,
        FieldExtractTM2.fields,flag,h,List.append_assoc]

theorem value_bound (w i B : Nat) (hw : w≤B) (hi : i≤B) (h : 3≤B) : ∀ r,values w i r≤B := by
  intro r; cases r <;> simp [values] <;> omega
theorem registry_run (m : Mode) (w i : Nat) (out : List Sym) (B : Nat) (h : ∀ r,values w i r≤B) :
    ∃ t≤14*(2*B+4), TR (code (blockOps (registrySchema m))) t
      (cfg (.run ⟨0,by omega⟩) (values w i) 0 out)
      (cfg (.run (Fin.last (blockOps (registrySchema m)).length)) (values w i) 0
        ((records ((codes m w i).map (key registryFields))).reverse++out)) := by
  obtain ⟨t,ht,H⟩ := blocks_run (registrySchema m) (values w i) out B h
  rw [registry_data] at H
  refine ⟨t,?_,H⟩
  have E : ((List.map List.length (registrySchema m)).sum+(registrySchema m).length)≤14 := by
    cases m with
    | mark b => cases b <;> decide
    | _ => decide
  exact Nat.le_trans ht (Nat.mul_le_mul_right _ E)

theorem ann_run (m : Mode) (w i : Nat) (marks : Option (Nat × Bool) → Nat) (hm : consistent m w i marks)
    (out : List Sym) (B : Nat) (h : ∀ r,values w i r≤B) :
    ∃ t≤88*(2*B+4), TR (code (blockOps (annSchema m))) t
      (cfg (.run ⟨0,by omega⟩) (values w i) 0 out)
      (cfg (.run (Fin.last (blockOps (annSchema m)).length)) (values w i) 0
        ((rows (annotated (NumericRegistry.pair 0 2 marks) (NumericGraph.endpoints (codes m w i)))).reverse++out)) := by
  obtain ⟨t,ht,H⟩ := blocks_run (annSchema m) (values w i) out B h
  rw [ann_data _ _ _ marks hm] at H
  refine ⟨t,?_,H⟩
  have E : ((List.map List.length (annSchema m)).sum+(annSchema m).length)≤88 := by
    cases m with
    | mark b => cases b <;> decide
    | _ => decide
  exact Nat.le_trans ht (Nat.mul_le_mul_right _ E)

#print axioms registry_run
#print axioms ann_run
end ViramelisII.RegistryRowEmitTM2
