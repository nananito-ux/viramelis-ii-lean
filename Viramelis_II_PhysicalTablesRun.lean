module
public import Viramelis_II_PhysicalTablesTM2

@[expose] public section
namespace ViramelisII.PhysicalTablesTM2
open FieldMachine (Sym)
open Controller (Steps)
open RecordLookupTM2 (records)
open NumericRegistry (Code)
open NumericPhysical (VertexCode FlagCode numericVertices numericFlags)
open RecordEncoding (key registryFields vertexFields flagFields key_unique)
open DataRealization (Endpoint)
open WirePhysicalTM2 (annTable)

def vertexRecords (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) :=
 (numericVertices q all ws).map (key vertexFields)
def flagRecords (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) :=
 (numericFlags q all ws).map (key flagFields)
def regRecords (rs : List Code) := rs.map (key registryFields)
def initial (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (rs : List Code) : Frame :=
 ⟨(annTable q all).reverse,[],AllPhysicalTM2.wireInputs ws,(records (regRecords rs)).reverse,[],[],[],[],[]⟩
def final (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (rs : List Code) : Frame :=
 ⟨[],annTable q all,[],[],[],[],
   records ((Indexed.unique rs).map (key registryFields)),
   records ((Indexed.unique (numericVertices q all ws)).map (key vertexFields)),
   records ((Indexed.unique (numericFlags q all ws)).map (key flagFields))⟩
def normBudget (xs : List (List Bool)) : Nat := (records xs).length*(9*(records xs).length+14)+7
def tableBudget (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (rs : List Code) (W : Nat) : Nat :=
  (annTable q all).length+4+ws.length*AllPhysicalTM2.wireBudget W (annTable q all).length+
    normBudget (regRecords rs)+normBudget (vertexRecords q all ws)+normBudget (flagRecords q all ws)

theorem tables_run (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (rs : List Code) (W : Nat)
    (hw : ∀ w∈ws,w≤W) :
    ∃ t≤tableBudget q all ws rs W, Steps (Turing.TM2.step program) t
      (state (.reverse .reverse) (initial q all ws rs))
      (state .done (final q all ws rs)) := by
  let f0 := initial q all ws rs
  let a := annTable q all
  have hc : StackCopyTM2.clean a := clean_rows _
  have A := reverse_stage f0 a rfl hc rfl
  let f1 := {f0 with annRaw:=[],ann:=a}
  obtain ⟨b,hb,B⟩ := physical_stage f1 q all ws W rfl rfl hw
  let f2 := {f1 with wires:=[],vRaw:=(records (vertexRecords q all ws)).reverse,fRaw:=(records (flagRecords q all ws)).reverse}
  have B' : Steps (Turing.TM2.step program) b (state (.physical .start) f1) (state (startNorm .reg) f2) := by
    simpa [f1,f0,initial,f2,vertexRecords,flagRecords] using B
  obtain ⟨c,hc',C⟩ := norm_stage .reg f2 (regRecords rs) rfl rfl
  let f3 := put f2 .reg [] (records (Indexed.unique (regRecords rs)))
  obtain ⟨d,hd,D⟩ := norm_stage .vertex f3 (vertexRecords q all ws) rfl rfl
  let f4 := put f3 .vertex [] (records (Indexed.unique (vertexRecords q all ws)))
  obtain ⟨e,he,E⟩ := norm_stage .flag f4 (flagRecords q all ws) rfl rfl
  have H := ((((A.thenDo B').thenDo C).thenDo D).thenDo E)
  refine ⟨a.length+2+b+c+d+e,?_,?_⟩
  · simp only [tableBudget,normBudget]
    dsimp [a]
    omega
  · simpa [f4,f3,f2,f1,f0,initial,final,put,afterNorm,a,regRecords,vertexRecords,flagRecords,
      key_unique registryFields RecordEncoding.registryFields_inj,
      key_unique vertexFields RecordEncoding.vertexFields_inj,
      key_unique flagFields RecordEncoding.flagFields_inj] using H

#print axioms tables_run
end ViramelisII.PhysicalTablesTM2
