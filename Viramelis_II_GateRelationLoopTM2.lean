module
public import Viramelis_II_GateRelationPassTM2

@[expose] public section
namespace ViramelisII.GateRelationPassTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceWireRanks (NumericGate gateRelations constraintTable)
open GateEmitTM2 (gateAcc accumulation rfield)
open GateRelationEmitTM2 (codes values)
open RecordEncoding (key registryFields)
open RecordLookupTM2 (records)
open TerminalFilterTM2 (annotated)
open RecordFilterTM2 (rows)

def inputRows : List NumericGate → List Sym
 | [] => []
 | g::gs => gateAcc g (inputRows gs)

theorem input_boundary (gs : List NumericGate) : ReverseFieldTM2.boundary (inputRows gs) := by
  cases gs <;> simp [inputRows,ReverseFieldTM2.boundary,gateAcc]

theorem gate_append (g : NumericGate) (a b : List Sym) :
    gateAcc g (a++b) = gateAcc g a++b := by simp [gateAcc,rfield,List.append_assoc]
theorem input_append (xs ys : List NumericGate) : inputRows (xs++ys) = inputRows xs++inputRows ys := by
  induction xs with
  | nil => rfl
  | cons g xs ih => simp [inputRows,ih,gate_append]
theorem input_accum (gs : List NumericGate) (out : List Sym) :
    accumulation gs out = inputRows gs.reverse++out := by
  induction gs generalizing out with
  | nil => rfl
  | cons g gs ih => simp [accumulation,ih,inputRows,input_append,gateAcc,rfield,List.reverse_cons,List.append_assoc]

def allCodes (gs : List NumericGate) := gs.flatMap codes
def allRegistry (gs : List NumericGate) : List Sym := records ((allCodes gs).map (key registryFields))
def allAnn (marks : Option (Nat × Bool) → Nat) (gs : List NumericGate) : List Sym :=
  rows (annotated (NumericRegistry.pair 0 2 marks) (NumericGraph.endpoints (allCodes gs)))
theorem allRegistry_cons (g : NumericGate) (gs : List NumericGate) :
    allRegistry (g::gs) = registryData g++allRegistry gs := by
  simp [allRegistry,registryData,allCodes,records,List.flatMap_append]
theorem allAnn_cons (marks : Option (Nat × Bool) → Nat) (g : NumericGate) (gs : List NumericGate) :
    allAnn marks (g::gs) = annData marks g++allAnn marks gs := by
  simp [allAnn,annData,allCodes,NumericGraph.endpoints,listProduct,annotated,rows,List.flatMap_append]

theorem codes_constraint (gs : List NumericGate) :
    allCodes gs.reverse =
      (listProduct (constraintTable 0 1 gs) boolList).map (fun q => NumericRegistry.Code.relation q.1 q.2) := by
  unfold constraintTable
  generalize gs.reverse = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [allCodes,codes,listProduct,List.flatMap_append]
    simpa [allCodes,listProduct] using ih

theorem one_gate (g : NumericGate) (tail : List Sym) (S : GateReadTM2.R → Nat)
    (marks : Option (Nat × Bool) → Nat) (rs es : List Sym) (B : Nat)
    (hb : ReverseFieldTM2.boundary tail) (hs : ∀ r,S r≤B)
    (hg : ∀ r,GateReadTM2.gateRegs g r≤B) (h1 : 1≤B) :
    ∃ t≤500*B+1000, Steps (Turing.TM2.step program) t
      (state .start (gateAcc g tail) S rs es)
      (state .start tail (GateReadTM2.gateRegs g) ((registryData g).reverse++rs) ((annData marks g).reverse++es)) := by
  have A := read_stage g tail S rs es hb
  have hv := GateRelationEmitTM2.value_bound g B (hg .output) (hg .cond) (hg .yes) (hg .no) h1
  obtain ⟨b,hb',H⟩ := emit_registry g tail rs es B hv
  obtain ⟨c,hc,F⟩ := emit_annotation g marks tail ((registryData g).reverse++rs) es B hv
  have s1 := hs .no
  have s2 := hs .yes
  have s3 := hs .cond
  have s4 := hs .output
  have g1 := hg .no
  have g2 := hg .yes
  have g3 := hg .cond
  have g4 := hg .output
  change g.no≤B at g1
  change g.yes≤B at g2
  change g.cond≤B at g3
  change g.output≤B at g4
  exact ⟨S .no+S .yes+S .cond+S .output+g.no+g.yes+g.cond+g.output+19+b+c,by omega,(A.thenDo H).thenDo F⟩

theorem loop_run (gs : List NumericGate) (S : GateReadTM2.R → Nat)
    (marks : Option (Nat × Bool) → Nat) (rs es : List Sym) (B : Nat)
    (hs : ∀ r,S r≤B) (hg : ∀ g∈gs,∀ r,GateReadTM2.gateRegs g r≤B) (h1 : 1≤B) :
    ∃ t Z, t≤gs.length*(500*B+1000)+1 ∧ (∀ r,Z r≤B) ∧
      Steps (Turing.TM2.step program) t (state .start (inputRows gs) S rs es)
        (state .done [] Z ((allRegistry gs).reverse++rs) ((allAnn marks gs).reverse++es)) := by
  induction gs generalizing S rs es with
  | nil =>
    have J : Turing.TM2.step program (state .start [] S rs es) = some (state .done [] S rs es) := rfl
    exact ⟨1,S,by simp,hs,Steps.cons J (Steps.nil _)⟩
  | cons g gs ih =>
    have gB := hg g (by simp)
    obtain ⟨a,ha,A⟩ := one_gate g (inputRows gs) S marks rs es B (input_boundary gs) hs gB h1
    obtain ⟨b,Z,hb,hZ,H⟩ := ih (GateReadTM2.gateRegs g) ((registryData g).reverse++rs) ((annData marks g).reverse++es)
      gB (by intro x hx; exact hg x (by simp [hx]))
    refine ⟨a+b,Z,?_,hZ,?_⟩
    · simp [Nat.add_mul]; omega
    · simpa [inputRows,allRegistry_cons,allAnn_cons,List.reverse_append,List.append_assoc] using A.thenDo H

theorem pass_run (gs : List NumericGate) (S : GateReadTM2.R → Nat) (marks : Option (Nat × Bool) → Nat)
    (rs es : List Sym) (B : Nat) (hs : ∀ r,S r≤B)
    (hg : ∀ g∈gs,∀ r,GateReadTM2.gateRegs g r≤B) (h1 : 1≤B) :
    ∃ t Z, t≤gs.length*(500*B+1000)+1 ∧ (∀ r,Z r≤B) ∧
      Steps (Turing.TM2.step program) t (state .start (accumulation gs []) S rs es)
        (state .done [] Z ((allRegistry gs.reverse).reverse++rs) ((allAnn marks gs.reverse).reverse++es)) := by
  obtain ⟨t,Z,ht,hZ,H⟩ := loop_run gs.reverse S marks rs es B hs (by simpa using hg) h1
  rw [input_accum,List.append_nil]
  exact ⟨t,Z,by simpa using ht,hZ,H⟩

#print axioms pass_run
#print axioms codes_constraint
end ViramelisII.GateRelationPassTM2
