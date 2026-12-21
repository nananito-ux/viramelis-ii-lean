module
public import Viramelis_II_NumericSourceFix

@[expose] public section
namespace ViramelisII.NumericCompile
open SourceWireRanks NumericRebase NumericExpression SourceBits

set_option maxHeartbeats 400000 in
theorem compiledCheck_tokens {j : Nat} {V : Type} (p : MuxCircuit (Fin j ⊕ Bool) V) (out : V) :
    BitLanguage.graphTokens (SourceCompiler.compileCheck p out (universalWires j) universalWires_mem).graph =
      layout 0 j p.gateCount
        ((gateTable (2+j) checkInputRank p).map (shiftGate (2+j) (genBase 0 j) checkRemap))
        (shiftRank (2+j) (genBase 0 j) checkRemap (wireRank (2+j) checkInputRank p out)) true := by
  let r := p.rebase checkEmbed
  have hc : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out) =
      p.extend (checkInput y) out := by
    intro m sel x y
    rw [r.correct, check_assignment_restrict]
  have hp : phiFrom r.circuit (r.wire out) = fun _ y => p.extend (checkInput y) out := by
    funext x y
    exact hc false (fun _ => false) x y
  have hi : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out) =
      phiFrom r.circuit (r.wire out) x y := by
    intro m sel x y
    rw [hc,hp]
  let q := transportProgram hp (buildMarkProgram r.circuit (r.wire out) hi).2
  letI : DecidableEq (buildMarkProgram r.circuit (r.wire out) hi).1 := q.circuit.wireDecEq
  have H := layout_agrees r.circuit (r.wire out) hi hp q.checkBasis true
    (stored_check q (wireRank (genBase 0 j) genRank q.circuit))
  change BitLanguage.graphTokens (q.numberedCheck (universalWires j) universalWires_mem) = _ at H
  simp only [SourceCompiler.compileCheck]
  change BitLanguage.graphTokens (q.numberedCheck (universalWires j) universalWires_mem) = _
  dsimp only [r] at H
  rw [MuxCircuit.rebase_gateCount,check_rebased_table,check_rebased_out] at H
  exact H

set_option maxHeartbeats 400000 in
theorem checkGraph_tokens {c : Code} {g : NumberedGraph} (h : checkGraph c = some g) :
    BitLanguage.graphTokens g = codeTokens true c := by
  by_cases hn : c.exMinusOne = 0
  · have hb : (build c.gates c.output .inputs (checkRefs c.universals)).isSome = true := by
      have hh := congrArg Option.isSome h
      simpa [checkGraph,checkBuild,hn] using hh
    cases hp : build c.gates c.output .inputs (checkRefs c.universals) with
    | none => simp [hp] at hb
    | some p =>
      simp [checkGraph,checkBuild,hn,hp] at h
      subst g
      have H := compiledCheck_tokens p.2.1 p.2.2
      have hc := build_count c.gates c.output MuxCircuit.inputs (checkRefs c.universals) p hp
      have hr : (checkRefs c.universals).map (wireRank (2+c.universals) checkInputRank MuxCircuit.inputs) =
        refRanks (2+c.universals) 0 := by
          simpa only [wireRank,refRanks] using check_refs_ranks c.universals
      have ⟨hg,ho⟩ := build_numeric _ _ MuxCircuit.inputs _ _ _ hr p hp
      simp only [MuxCircuit.gateCount,Nat.zero_add,gateTable,List.nil_append] at hg ho hc
      rw [H,hc,hg,ho]
      rfl
  · simp [checkGraph,checkBuild,hn] at h

#print axioms compiledCheck_tokens
#print axioms checkGraph_tokens

end ViramelisII.NumericCompile
