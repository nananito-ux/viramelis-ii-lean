module
public import Viramelis_II_NumericSourceCheck
public import Viramelis_II_RebasedRef

@[expose] public section
namespace ViramelisII.NumericTotal
open SourceWireRanks NumericRebase NumericCompile SourceBits TotalSource

def validGates (live out : Nat) : List Gate → Bool
  | [] => decide (out < live)
  | g::gs => decide (g.cond < live ∧ g.yes < live ∧ g.no < live) && validGates (live+1) out gs

theorem validGates_spec (live out : Nat) (gs : List Gate) :
    validGates live out gs = true ↔ valid gs live out := by
  induction gs generalizing live with
  | nil => simp [validGates,valid]
  | cons g gs ih => simp [validGates,valid,ih, and_assoc]

/-- End-to-end total nondependent numeric implementation. Malformed inputs
produce the same empty string as the proven logical reductions. -/
def reduce (check : Bool) (s : List Bool) : List Bool :=
  match decodeSource s with
  | none => []
  | some c =>
    let ok := if check then c.exMinusOne = 0 ∧ validGates (checkRefsCount c) c.output c.gates = true
      else validGates (fixRefsCount c) c.output c.gates = true
    if ok then BitLanguage.toBits (codeTokens check c) else []

theorem reduce_fix (s : List Bool) : reduce false s = totalFix s := by
  cases hd : decodeSource s with
  | none => simp [reduce,totalFix,fixReduce,hd]
  | some c =>
    cases hg : fixGraph c with
    | none =>
      have hn : ¬ valid c.gates (fixRefsCount c) c.output := by
        simpa [hg] using (fixGraph_valid c).symm
      simp [reduce,totalFix,fixReduce,hd,hg,validGates_spec,hn]
    | some g =>
      have hv : valid c.gates (fixRefsCount c) c.output := (fixGraph_valid c).mp (by simp [hg])
      simp [reduce,totalFix,fixReduce,hd,hg,validGates_spec,hv,BitLanguage.encode,fixGraph_tokens hg]

theorem reduce_check (s : List Bool) : reduce true s = totalCheck s := by
  cases hd : decodeSource s with
  | none => simp [reduce,totalCheck,checkReduce,hd]
  | some c =>
    cases hg : checkGraph c with
    | none =>
      have hn : ¬ (c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output) := by
        simpa [hg] using (checkGraph_valid c).symm
      simp [reduce,totalCheck,checkReduce,hd,hg,validGates_spec,hn]
    | some g =>
      have hv : c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output :=
        (checkGraph_valid c).mp (by simp [hg])
      simp [reduce,totalCheck,checkReduce,hd,hg,validGates_spec,hv.1,hv.2,BitLanguage.encode,checkGraph_tokens hg]

theorem reduce_fix_correct (s : List Bool) : BitLanguage.FixLanguage (reduce false s) ↔ SourceFIX s := by
  rw [reduce_fix,totalFix_correct]

theorem reduce_check_correct (s : List Bool) : BitLanguage.CheckLanguage (reduce true s) ↔ SourceCHECK s := by
  rw [reduce_check,totalCheck_correct]

theorem reduce_size (check : Bool) (s : List Bool) : (reduce check s).length ≤ outputBound s.length := by
  cases check
  · rw [reduce_fix]; exact totalFix_bound s
  · rw [reduce_check]; exact totalCheck_bound s

def codeTokensDirect (check : Bool) (c : Code) : List Nat :=
  let n := if check then 0 else c.exMinusOne
  let j := c.universals
  let base := genBase n j
  let remap := if check then checkRemap else fixRemap n
  let gs := RebasedRef.gates base 0 remap c.gates
  let out := RebasedRef.reference base c.gates.length remap c.output
  layout n j c.gates.length gs out check

theorem valid_out (gs : List Gate) (live out : Nat) (h : valid gs live out) :
    out < live+gs.length := by
  induction gs generalizing live with
  | nil => simpa [valid] using h
  | cons g gs ih =>
    have H := ih (live+1) h.2.2.2
    simp at *
    omega

theorem direct_fix {c : Code} (h : valid c.gates (fixRefsCount c) c.output) :
    codeTokensDirect false c = codeTokens false c := by
  have H := valid_out _ _ _ h
  unfold codeTokensDirect codeTokens
  simp only [Bool.false_eq_true, ite_false]
  rw [RebasedRef.gates_agree (fixRefsCount c) _ _ _ _ _ (by simpa using h),
      RebasedRef.reference_agrees (fixRefsCount c) _ _ _ _ H]
  rfl

theorem direct_check {c : Code} (h : valid c.gates (checkRefsCount c) c.output) :
    codeTokensDirect true c = codeTokens true c := by
  have H := valid_out _ _ _ h
  unfold codeTokensDirect codeTokens
  simp only [ite_true]
  rw [RebasedRef.gates_agree (checkRefsCount c) _ _ _ _ _ (by simpa using h),
      RebasedRef.reference_agrees (checkRefsCount c) _ _ _ _ H]
  rfl

#print axioms reduce_fix_correct
#print axioms reduce_check_correct
#print axioms reduce_size
#print axioms direct_fix
#print axioms direct_check
end ViramelisII.NumericTotal
