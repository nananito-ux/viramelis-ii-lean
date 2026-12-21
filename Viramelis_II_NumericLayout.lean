module
public import Viramelis_II_NumericGraph
public import Viramelis_II_NumericRebase

@[expose] public section
namespace ViramelisII.NumericCompile
open SourceWireRanks NumericRebase NumericExpression SourceBits

def atCode {n : Nat} (m : MarkResult n) : Option (Nat × Bool) → Nat
  | none => m.marks none
  | some (i,b) => if h : i < n+1 then m.marks (some (⟨i,h⟩,b)) else 0

theorem atCode_agrees {n : Nat} (m : MarkResult n) (l : MarkLabel n) :
    (atCode m) (NumericRegistry.markCode l) = m.marks l := by
  cases l with
  | none => rfl
  | some p =>
    obtain ⟨i,b⟩ := p
    simp [atCode,NumericRegistry.markCode,i.isLt]

def layout (n j count : Nat) (table : List NumericGate) (out : Nat) (check : Bool) : List Nat :=
  let m := markBankNumeric (@genRank n j) (genBase n j+count)
  NumericGraph.tokens n (refRanks (genBase n j) (m.next-genBase n j))
    (table++m.gates) out (atCode m) check

theorem stored_fix {n j : Nat} {V : Type} {phi : (Fin (n+1) → Bool) → (Fin j → Bool) → Bool}
    (p : MarkProgram n (Fin j) V phi) (r : V → Nat) (a : p.Registry) :
    NumericGraph.stored false (NumericRegistry.encode p r a) = false := by
  rcases a with ⟨⟩ | (⟨rel,b⟩ | l)
  · rfl
  · rfl
  · cases l with
    | none => rfl
    | some l => obtain ⟨i,b⟩ := l; rfl

theorem stored_check {j : Nat} {V : Type} {psi : (Fin j → Bool) → Bool}
    (p : MarkProgram 0 (Fin j) V (fun _ => psi)) (r : V → Nat) (a : p.Registry) :
    NumericGraph.stored true (NumericRegistry.encode p r a) = p.checkBasis a := by
  rcases a with ⟨⟩ | (⟨rel,b⟩ | l)
  · rfl
  · cases b <;> rfl
  · cases l with
    | none => rfl
    | some l => obtain ⟨i,b⟩ := l; rfl

def transportProgram {n j : Nat} {V : Type}
    {phi psi : (Fin (n+1) → Bool) → (Fin j → Bool) → Bool}
    (e : phi = psi) (p : MarkProgram n (Fin j) V phi) : MarkProgram n (Fin j) V psi := e ▸ p

theorem layout_agrees {n j : Nat} {V : Type} (p : MuxCircuit (GenInput n (Fin j)) V)
    (out : V) (hi : ∀ m sel x y, p.extend (GenInput.assignment m sel x y) out = phiFrom p out x y)
    {phi : (Fin (n+1) → Bool) → (Fin j → Bool) → Bool} (e : phiFrom p out = phi)
    (setting : (transportProgram e (buildMarkProgram p out hi).2).Registry → Bool) (check : Bool)
    (hs : ∀ a, NumericGraph.stored check
       (NumericRegistry.encode (transportProgram e (buildMarkProgram p out hi).2)
         (wireRank (genBase n j) genRank (transportProgram e (buildMarkProgram p out hi).2).circuit) a) = setting a) :
    let q := transportProgram e (buildMarkProgram p out hi).2
    letI : DecidableEq (buildMarkProgram p out hi).1 := q.circuit.wireDecEq
    BitLanguage.graphTokens (q.numberedGraph (universalWires j) universalWires_mem setting) =
      layout n j p.gateCount (gateTable (genBase n j) genRank p)
        (wireRank (genBase n j) genRank p out) check := by
  cases e
  let q := (buildMarkProgram p out hi).2
  let m := markBankNumeric (@genRank n j) (genBase n j+p.gateCount)
  letI : DecidableEq (buildMarkProgram p out hi).1 := q.circuit.wireDecEq
  obtain ⟨hg,hn,hm,ho⟩ := markBank_agrees p out hi (genBase n j) genRank
  change gateTable (genBase n j) genRank q.circuit = gateTable (genBase n j) genRank p ++ m.gates at hg
  change genBase n j+q.circuit.gateCount = m.next at hn
  change ∀ l, wireRank (genBase n j) genRank q.circuit (q.mark l) = m.marks l at hm
  change wireRank (genBase n j) genRank q.circuit q.out = wireRank (genBase n j) genRank p out at ho
  have E := NumericGraph.graph_tokens_agree q (atCode m)
    (fun l => (atCode_agrees m l).trans (hm l).symm) setting check hs
  rw [hg,ho,show q.circuit.gateCount = m.next-genBase n j by omega] at E
  exact E



#print axioms layout_agrees
end ViramelisII.NumericCompile
