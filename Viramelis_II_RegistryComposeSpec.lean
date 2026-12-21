module
public import Viramelis_II_TableNormalizeTM2

@[expose] public section
namespace ViramelisII.RegistryComposeSpec
open FieldMachine (Sym)
open SourceWireRanks (NumericGate)
open RegistryRowEmitTM2 (codes)
open NumericRegistry (Code)
open RecordEncoding (key registryFields)
open RecordLookupTM2 (records)
open TerminalFilterTM2 (annotated)
open RecordFilterTM2 (rows)
open RegistryRowMachineTM2 (registryData annData)

def sectionCodes (ws : List Nat) (gs : List NumericGate) (out : Nat) (zs : List Nat) : List Code :=
 codes .control 0 0 ++ GuardPassTM2.allCodes ws ++ GateRelationPassTM2.allCodes gs.reverse ++
 codes .output out 0 ++ codes .noneMark 3 0 ++ MarkRegistryPassTM2.markedCodes 0 zs

theorem sectionCodes_agree (n : Nat) (ws : List Nat) (gs : List NumericGate) (out : Nat)
    (zs : List Nat) (h : zs.length=n+1) :
    sectionCodes ws gs out zs = NumericRegistry.registry n (NumericRegistry.rawRelations ws gs 0 1 3 out) := by
  rw [sectionCodes,GuardPassTM2.codes_guards,GateRelationPassTM2.codes_constraint]
  simp [NumericRegistry.registry,NumericRegistry.rawRelations,NumericRegistry.labels,MarkRegistryPassTM2.markedCodes,
    h,List.range_eq_range',listProduct,boolList,Function.comp_def,List.flatMap_append,List.append_assoc,codes]

def regParts (ws : List Nat) (gs : List NumericGate) (out : Nat) (zs : List Nat) : List Sym :=
 registryData .control 0 0 ++ GuardPassTM2.allRegistry ws ++ GateRelationPassTM2.allRegistry gs.reverse ++
 registryData .output out 0 ++ registryData .noneMark 3 0 ++ MarkRegistryPassTM2.allRegistry 0 zs

def annParts (m : Option (Nat × Bool) → Nat) (ws : List Nat) (gs : List NumericGate) (out : Nat) (zs : List Nat) : List Sym :=
 annData .control 0 0 m ++ GuardPassTM2.allAnn m ws ++ GateRelationPassTM2.allAnn m gs.reverse ++
 annData .output out 0 m ++ annData .noneMark 3 0 m ++ MarkRegistryPassTM2.allAnn m 0 zs

theorem regParts_agree (n : Nat) (ws : List Nat) (gs : List NumericGate) (out : Nat)
    (zs : List Nat) (h : zs.length=n+1) :
    regParts ws gs out zs = records ((NumericRegistry.registry n (NumericRegistry.rawRelations ws gs 0 1 3 out)).map (key registryFields)) := by
  rw [← sectionCodes_agree n ws gs out zs h]
  simp [regParts,sectionCodes,registryData,GuardPassTM2.allRegistry,GateRelationPassTM2.allRegistry,MarkRegistryPassTM2.allRegistry,
    records,List.flatMap_append,List.append_assoc]

theorem annParts_agree (n : Nat) (m : Option (Nat × Bool) → Nat) (ws : List Nat) (gs : List NumericGate) (out : Nat)
    (zs : List Nat) (h : zs.length=n+1) :
    annParts m ws gs out zs = rows (annotated (NumericRegistry.pair 0 2 m)
      (NumericGraph.endpoints (NumericRegistry.registry n (NumericRegistry.rawRelations ws gs 0 1 3 out)))) := by
  rw [← sectionCodes_agree n ws gs out zs h]
  simp [annParts,sectionCodes,annData,GuardPassTM2.allAnn,GateRelationPassTM2.allAnn,MarkRegistryPassTM2.allAnn,
    NumericGraph.endpoints,listProduct,annotated,rows,List.flatMap_append,List.append_assoc]

#print axioms regParts_agree
#print axioms annParts_agree
end ViramelisII.RegistryComposeSpec
