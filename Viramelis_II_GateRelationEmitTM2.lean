module
public import Viramelis_II_TableEmitTM2

@[expose] public section
namespace ViramelisII.GateRelationEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2
open StraightLineTM2
open TableEmitTM2
open SourceWireRanks (NumericGate gateRelations)
open NumericRegistry (Code)
open RecordEncoding (key registryFields endpointFields)
open RecordLookupTM2 (records)
open TerminalFilterTM2 (annotated)
open RecordFilterTM2 (rows)

inductive R | gate (r : GateReadTM2.R) | zero | one
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
def values (g : NumericGate) : R → Nat
 | .gate r => GateReadTM2.gateRegs g r
 | .zero => 0
 | .one => 1

def flag (b : Bool) : R := if b then .one else .zero
def regFields (a b c d copy : R) : List R := [.one,a,b,c,d,copy]
def registrySchema : List (List R) :=
  [regFields (.gate .cond) .zero (.gate .output) (.gate .yes) .zero,
   regFields (.gate .cond) .zero (.gate .output) (.gate .yes) .one,
   regFields (.gate .cond) .one (.gate .output) (.gate .no) .zero,
   regFields (.gate .cond) .one (.gate .output) (.gate .no) .one]
def annSchemaFor (a b c d copy : R) : List (List R) :=
  let f := regFields a b c d copy
  [[a],f++[.zero,.zero],[b],f++[.zero,.one],
   [c],f++[.one,.zero],[d],f++[.one,.one]]
def annSchema : List (List R) :=
  annSchemaFor (.gate .cond) .zero (.gate .output) (.gate .yes) .zero ++
  annSchemaFor (.gate .cond) .zero (.gate .output) (.gate .yes) .one ++
  annSchemaFor (.gate .cond) .one (.gate .output) (.gate .no) .zero ++
  annSchemaFor (.gate .cond) .one (.gate .output) (.gate .no) .one

def codes (g : NumericGate) : List Code :=
  (listProduct (gateRelations 0 1 g) boolList).map (fun q => .relation q.1 q.2)

theorem registry_data (g : NumericGate) :
    blockData (values g) registrySchema = records ((codes g).map (key registryFields)) := by rfl

set_option maxHeartbeats 1000000 in
set_option linter.unusedSimpArgs false in
theorem ann_data (g : NumericGate) (marks : Option (Nat × Bool) → Nat) :
    blockData (values g) annSchema = rows (annotated (NumericRegistry.pair 0 2 marks) (NumericGraph.endpoints (codes g))) := by
  simp [blockData,annSchema,annSchemaFor,regFields,values,GateReadTM2.gateRegs,rows,annotated,
    NumericGraph.endpoints,codes,listProduct,boolList,gateRelations,NumericRegistry.pair,DataRealization.logicalVertex,
    DataRealization.logicalEdge,TerminalFilterTM2.wireKey,key,registryFields,endpointFields,RecordEncoding.bitField,
    FieldExtractTM2.fields,List.append_assoc]

theorem value_bound (g : NumericGate) (B : Nat) (h1 : g.output≤B) (h2 : g.cond≤B)
    (h3 : g.yes≤B) (h4 : g.no≤B) (h5 : 1≤B) : ∀ r,values g r≤B := by
  intro r
  cases r with
  | gate r => cases r <;> assumption
  | zero => exact Nat.zero_le _
  | one => exact h5

theorem registry_run (g : NumericGate) (out : List Sym) (B : Nat)
    (h : ∀ r,values g r≤B) :
    ∃ t ≤ 28*(2*B+4), TR (code (blockOps registrySchema)) t
      (cfg (.run ⟨0,by omega⟩) (values g) 0 out)
      (cfg (.run (Fin.last (blockOps registrySchema).length)) (values g) 0
        ((records ((codes g).map (key registryFields))).reverse++out)) := by
  obtain ⟨t,ht,H⟩ := blocks_run registrySchema (values g) out B h
  rw [registry_data] at H
  exact ⟨t,ht,H⟩

theorem ann_run (g : NumericGate) (marks : Option (Nat × Bool) → Nat) (out : List Sym) (B : Nat)
    (h : ∀ r,values g r≤B) :
    ∃ t ≤ 176*(2*B+4), TR (code (blockOps annSchema)) t
      (cfg (.run ⟨0,by omega⟩) (values g) 0 out)
      (cfg (.run (Fin.last (blockOps annSchema).length)) (values g) 0
        ((rows (annotated (NumericRegistry.pair 0 2 marks) (NumericGraph.endpoints (codes g)))).reverse++out)) := by
  obtain ⟨t,ht,H⟩ := blocks_run annSchema (values g) out B h
  rw [ann_data _ marks] at H
  exact ⟨t,ht,H⟩

#print axioms registry_run
#print axioms ann_run
end ViramelisII.GateRelationEmitTM2
