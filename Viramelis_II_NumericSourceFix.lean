module
public import Viramelis_II_NumericLayout

@[expose] public section
namespace ViramelisII.NumericCompile
open SourceWireRanks NumericRebase NumericExpression SourceBits

set_option maxHeartbeats 400000 in
theorem compiledFix_tokens {n j : Nat} {V : Type}
    (p : MuxCircuit ((Fin (n+1) ⊕ Fin j) ⊕ Bool) V) (out : V) :
    BitLanguage.graphTokens (SourceCompiler.compileFix p out (universalWires j) universalWires_mem).graph =
      layout n j p.gateCount
        ((gateTable (2+(n+1)+j) fixInputRank p).map (shiftGate (2+(n+1)+j) (genBase n j) (fixRemap n)))
        (shiftRank (2+(n+1)+j) (genBase n j) (fixRemap n) (wireRank (2+(n+1)+j) fixInputRank p out)) false := by
  let r := p.rebase embedSourceInput
  have hc : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out) =
      p.extend (sourceBits x y) out := by
    intro m sel x y
    rw [r.correct, assignment_restrict]
  have hi : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out) =
      phiFrom r.circuit (r.wire out) x y := fun m sel x y =>
    (hc m sel x y).trans (hc false (fun _ => false) x y).symm
  let q := (buildMarkProgram r.circuit (r.wire out) hi).2
  letI : DecidableEq (buildMarkProgram r.circuit (r.wire out) hi).1 := q.circuit.wireDecEq
  have H := layout_agrees r.circuit (r.wire out) hi rfl (fun _ => false) false
    (stored_fix q (wireRank (genBase n j) genRank q.circuit))
  change BitLanguage.graphTokens (q.numberedGraph (universalWires j) universalWires_mem (fun _ => false)) = _ at H
  change BitLanguage.graphTokens (q.numberedGraph (universalWires j) universalWires_mem (fun _ => false)) = _
  dsimp only [r] at H
  rw [MuxCircuit.rebase_gateCount,fix_rebased_table,fix_rebased_out] at H
  exact H

def codeTokens (check : Bool) (c : Code) : List Nat :=
  let n := if check then 0 else c.exMinusOne
  let j := c.universals
  let oldBase := if check then 2+j else 2+(n+1)+j
  let base := genBase n j
  let remap := if check then checkRemap else fixRemap n
  let gs := (translateGates oldBase 0 c.gates).map (shiftGate oldBase base remap)
  let out := shiftRank oldBase base remap (numericRef oldBase c.gates.length c.output)
  layout n j c.gates.length gs out check

set_option maxHeartbeats 400000 in
theorem fixGraph_tokens {c : Code} {g : NumberedGraph} (h : fixGraph c = some g) :
    BitLanguage.graphTokens g = codeTokens false c := by
  cases hb : fixBuild c with
  | none => simp [fixGraph,hb] at h
  | some p =>
    simp [fixGraph,hb] at h
    subst g
    have H := compiledFix_tokens p.2.1 p.2.2
    have hn := build_count c.gates c.output MuxCircuit.inputs (fixRefs c.exMinusOne c.universals) p hb
    have hr : (fixRefs c.exMinusOne c.universals).map
      (wireRank (2+(c.exMinusOne+1)+c.universals) fixInputRank MuxCircuit.inputs) =
        refRanks (2+(c.exMinusOne+1)+c.universals) 0 := by
          simpa only [wireRank,refRanks] using fix_refs_ranks c.exMinusOne c.universals
    have ⟨hg,ho⟩ := build_numeric _ _ MuxCircuit.inputs _ _ _ hr p hb
    simp only [MuxCircuit.gateCount,Nat.zero_add,gateTable,List.nil_append] at hg ho hn
    rw [H,hn,hg,ho]
    rfl


#print axioms compiledFix_tokens
#print axioms fixGraph_tokens
end ViramelisII.NumericCompile
