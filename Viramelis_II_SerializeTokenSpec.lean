module
public import Viramelis_II_WireRanksTM2
public import Viramelis_II_NumericGraph

@[expose] public section
namespace ViramelisII.SerializeTokenSpec
open FieldMachine (Sym)
open NumericPhysical (VertexCode FlagCode flagEnds serializeTokens)
open NumericRegistry (Code)
open DataRealization (Endpoint)
open RecordLookupTM2 (word)
open GateEmitTM2 (rfield)
open WireRanksTM2 (accum accum_append)

def flagTokens (vs : List VertexCode) (f : FlagCode) : List Nat :=
 [vs.idxOf (flagEnds f).1,vs.idxOf (flagEnds f).2]
def regTokens (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (check : Bool) (r : Code) : List Nat :=
 let p := NumericGraph.physicalRegister q all r
 [vs.idxOf p.1.1,vs.idxOf p.1.2,vs.idxOf p.2.1,vs.idxOf p.2.2,BitLanguage.bitToken (NumericGraph.stored check r)]
def headerTokens (vs : List VertexCode) (fs : List FlagCode) : List Nat :=
 [vs.length,vs.idxOf ⟨0,.terminal,0⟩,fs.length]

theorem tokens_split (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (fs : List FlagCode) (rs : List Code) (check : Bool) :
    serializeTokens vs fs rs ⟨0,.terminal,0⟩ flagEnds (NumericGraph.physicalRegister q all) (NumericGraph.stored check)
      = headerTokens vs fs++fs.flatMap (flagTokens vs)++rs.flatMap (regTokens q all vs check) := rfl
theorem wire_fields (xs : List Nat) : AllPhysicalTM2.wireInputs xs=FieldExtractTM2.fields xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [FieldExtractTM2.fields_cons]
    simp [AllPhysicalTM2.wireInputs,AllPhysicalTM2.field,FieldExtractTM2.field,ih]
theorem accumulation_tokens (xs : List Nat) (out : List Sym) :
    accum xs out=(word (BitLanguage.toBits xs)).reverse++out := by
  rw [WireRanksTM2.accum_forward,wire_fields]
  rfl
theorem serialize_accum (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (fs : List FlagCode) (rs : List Code) (check : Bool) :
    accum (rs.flatMap (regTokens q all vs check))
       (accum (fs.flatMap (flagTokens vs)) (accum (headerTokens vs fs) [])) =
      (word (BitLanguage.toBits (serializeTokens vs fs rs ⟨0,.terminal,0⟩ flagEnds
        (NumericGraph.physicalRegister q all) (NumericGraph.stored check)))).reverse := by
  rw [tokens_split,← accum_append,← accum_append,accumulation_tokens,List.append_nil,List.append_assoc]

#print axioms serialize_accum
end ViramelisII.SerializeTokenSpec
