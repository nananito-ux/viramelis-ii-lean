module
public import Viramelis_II_NumericExpression

@[expose] public section
namespace ViramelisII.NumericRebase
open SourceWireRanks NumericExpression SourceBits

/-- Only initial inputs change their location when the source circuit is
embedded into the graph generator; allocated outputs move by a constant. -/
def shiftRank (oldBase newBase : Nat) (remap : Nat → Nat) (i : Nat) : Nat :=
  if i < oldBase then remap i else newBase+(i-oldBase)

def shiftGate (oldBase newBase : Nat) (remap : Nat → Nat) (g : NumericGate) : NumericGate :=
  let f := shiftRank oldBase newBase remap
  ⟨f g.output,f g.cond,f g.yes,f g.no⟩

theorem wireRank_shift {I V : Type} (p : MuxCircuit I V)
    (oldBase newBase : Nat) (r : I → Nat) (remap : Nat → Nat)
    (hr : ∀ i, r i < oldBase) :
    ∀ v, wireRank newBase (remap ∘ r) p v =
      shiftRank oldBase newBase remap (wireRank oldBase r p v) := by
  induction p with
  | inputs => intro v; simp [wireRank,shiftRank,hr]
  | gate q u a b ih =>
    intro v
    cases v with
    | none => simp [wireRank,shiftRank,show ¬ oldBase+q.gateCount < oldBase by omega]
    | some v => exact ih v

theorem gateTable_shift {I V : Type} (p : MuxCircuit I V)
    (oldBase newBase : Nat) (r : I → Nat) (remap : Nat → Nat)
    (hr : ∀ i, r i < oldBase) :
    gateTable newBase (remap ∘ r) p =
      (gateTable oldBase r p).map (shiftGate oldBase newBase remap) := by
  induction p with
  | inputs => rfl
  | gate q u a b ih =>
    simp [gateTable,ih,shiftGate,wireRank_shift q oldBase newBase r remap hr,
      shiftRank,show ¬ oldBase+q.gateCount < oldBase by omega]

theorem checkInput_lt {j : Nat} (i : Fin j ⊕ Bool) : checkInputRank i < 2+j := by
  rcases i with i | b
  · simp [checkInputRank] <;> omega
  · cases b <;> simp [checkInputRank] <;> omega

theorem fixInput_lt {n j : Nat} (i : (Fin (n+1) ⊕ Fin j) ⊕ Bool) :
    fixInputRank i < 2+(n+1)+j := by
  rcases i with (i | i) | b
  · simp [fixInputRank] <;> omega
  · simp [fixInputRank] <;> omega
  · cases b <;> simp [fixInputRank] <;> omega

def checkRemap (i : Nat) : Nat := if i < 2 then i else i+3
def fixRemap (n i : Nat) : Nat := if i < 2 then i else i+2+n

theorem checkRemap_rank {j : Nat} :
    (@genRank 0 j) ∘ checkEmbed = checkRemap ∘ checkInputRank := by
  funext i
  rcases i with i | b
  · simp [checkEmbed,genRank,checkRemap,checkInputRank,show ¬ 2+i.val < 2 by omega] <;> omega
  · cases b <;> rfl

theorem fixRemap_rank {n j : Nat} :
    (@genRank n j) ∘ embedSourceInput = fixRemap n ∘ fixInputRank := by
  funext i
  rcases i with (i | i) | b
  · simp [embedSourceInput,genRank,fixRemap,fixInputRank,show ¬ 2+i.val < 2 by omega] <;> omega
  · simp [embedSourceInput,genRank,fixRemap,fixInputRank,show ¬ 2+(n+1)+i.val < 2 by omega] <;> omega
  · cases b <;> rfl

theorem check_rebased_table {j : Nat} {V : Type} (p : MuxCircuit (Fin j ⊕ Bool) V) :
    gateTable (genBase 0 j) genRank (p.rebase checkEmbed).circuit =
      (gateTable (2+j) checkInputRank p).map (shiftGate (2+j) (genBase 0 j) checkRemap) := by
  rw [gateTable_rebase,checkRemap_rank,gateTable_shift _ _ _ _ _ checkInput_lt]

theorem fix_rebased_table {n j : Nat} {V : Type}
    (p : MuxCircuit ((Fin (n+1) ⊕ Fin j) ⊕ Bool) V) :
    gateTable (genBase n j) genRank (p.rebase embedSourceInput).circuit =
      (gateTable (2+(n+1)+j) fixInputRank p).map (shiftGate (2+(n+1)+j) (genBase n j) (fixRemap n)) := by
  rw [gateTable_rebase,fixRemap_rank,gateTable_shift _ _ _ _ _ fixInput_lt]

theorem check_rebased_out {j : Nat} {V : Type} (p : MuxCircuit (Fin j ⊕ Bool) V) (out : V) :
    wireRank (genBase 0 j) genRank (p.rebase checkEmbed).circuit ((p.rebase checkEmbed).wire out) =
      shiftRank (2+j) (genBase 0 j) checkRemap (wireRank (2+j) checkInputRank p out) := by
  rw [rank_rebase,checkRemap_rank,wireRank_shift _ _ _ _ _ checkInput_lt]

theorem fix_rebased_out {n j : Nat} {V : Type}
    (p : MuxCircuit ((Fin (n+1) ⊕ Fin j) ⊕ Bool) V) (out : V) :
    wireRank (genBase n j) genRank (p.rebase embedSourceInput).circuit ((p.rebase embedSourceInput).wire out) =
      shiftRank (2+(n+1)+j) (genBase n j) (fixRemap n) (wireRank (2+(n+1)+j) fixInputRank p out) := by
  rw [rank_rebase,fixRemap_rank,wireRank_shift _ _ _ _ _ fixInput_lt]

#print axioms check_rebased_table
#print axioms fix_rebased_table
#print axioms check_rebased_out
#print axioms fix_rebased_out
end ViramelisII.NumericRebase
