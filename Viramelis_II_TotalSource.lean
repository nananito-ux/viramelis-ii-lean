module
public import Viramelis_II_SourceBits

@[expose] public section
namespace ViramelisII.TotalSource
open SourceBits BitLanguage

def valid : List Gate → Nat → Nat → Prop
  | [], live, out => out < live
  | g::gs, live, out => g.cond < live ∧ g.yes < live ∧ g.no < live ∧ valid gs (live+1) out

theorem get_lt {V : Type} (refs : List V) (i : Nat) :
    (refs[i]?).isSome = true ↔ i < refs.length := by
  simp

set_option linter.unusedSimpArgs false in
theorem build_valid {I V : Type} (gs : List Gate) (out : Nat)
    (p : MuxCircuit I V) (refs : List V) :
    (build gs out p refs).isSome = true ↔ valid gs refs.length out := by
  induction gs generalizing V with
  | nil => simp [build,valid]
  | cons g gs ih =>
    have h₁ := get_lt refs g.cond
    have h₂ := get_lt refs g.yes
    have h₃ := get_lt refs g.no
    cases ha : refs[g.cond]? <;> cases hb : refs[g.yes]? <;> cases hc : refs[g.no]? <;>
      simp only [ha,hb,hc,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,true_iff,false_iff] at h₁ h₂ h₃ <;>
      simp (config := { singlePass := false }) [build,valid,ha,hb,hc,h₁,h₂,h₃,ih]

def fixRefsCount (c : Code) := 2+(c.exMinusOne+1)+c.universals
def checkRefsCount (c : Code) := 2+c.universals

theorem fixRefs_length (n j : Nat) :
    (fixRefs n j).length = 2+(n+1)+j := by simp [fixRefs, universalWires]; omega
theorem checkRefs_length (j : Nat) :
    (checkRefs j).length = 2+j := by simp [checkRefs, universalWires]; omega

theorem fixGraph_valid (c : Code) :
    (fixGraph c).isSome = true ↔ valid c.gates (fixRefsCount c) c.output := by
  simpa [fixGraph,fixBuild,fixRefs_length,fixRefsCount] using
    (build_valid c.gates c.output .inputs (fixRefs c.exMinusOne c.universals))

theorem checkGraph_valid (c : Code) :
    (checkGraph c).isSome = true ↔ c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output := by
  by_cases hn : c.exMinusOne = 0
  · simpa [checkGraph,checkBuild,hn,checkRefs_length,checkRefsCount] using
      (build_valid c.gates c.output .inputs (checkRefs c.universals))
  · simp [checkGraph,checkBuild,hn]

def SourceFIX (s : List Bool) : Prop :=
  ∃ c, decodeSource s = some c ∧ valid c.gates (fixRefsCount c) c.output ∧
    ∃ (x : Fin (c.exMinusOne+1) → Bool), ∀ (y : Fin c.universals → Bool),
      evaluate c.gates c.output ((fixRefs c.exMinusOne c.universals).map (sourceBits x y)) = some true

def SourceCHECK (s : List Bool) : Prop :=
  ∃ c, decodeSource s = some c ∧ c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output ∧
    ∀ (y : Fin c.universals → Bool),
      evaluate c.gates c.output ((checkRefs c.universals).map (checkInput y)) = some true

def totalFix (s : List Bool) : List Bool := (fixReduce s).getD []
def totalCheck (s : List Bool) : List Bool := (checkReduce s).getD []

theorem empty_rejected : ¬ FixLanguage [] ∧ ¬ CheckLanguage [] := malformed [] rfl

theorem totalFix_correct (s : List Bool) : FixLanguage (totalFix s) ↔ SourceFIX s := by
  cases hd : decodeSource s with
  | none => simpa [totalFix,fixReduce,hd,SourceFIX] using empty_rejected.1
  | some c =>
    cases hg : fixGraph c with
    | none =>
      have hn : ¬ valid c.gates (fixRefsCount c) c.output := by
        simpa [hg] using (fixGraph_valid c).symm
      simpa [totalFix,fixReduce,hd,hg,SourceFIX,hn] using empty_rejected.1
    | some g =>
      have hv : valid c.gates (fixRefsCount c) c.output := (fixGraph_valid c).mp (by simp [hg])
      simpa [totalFix,fixReduce,hd,hg,SourceFIX,hv] using fix_correct hg

theorem totalCheck_correct (s : List Bool) : CheckLanguage (totalCheck s) ↔ SourceCHECK s := by
  cases hd : decodeSource s with
  | none => simpa [totalCheck,checkReduce,hd,SourceCHECK] using empty_rejected.2
  | some c =>
    cases hg : checkGraph c with
    | none =>
      have hn : ¬ (c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output) := by
        simpa [hg] using (checkGraph_valid c).symm
      have hm (h : c.exMinusOne = 0) : ¬ valid c.gates (checkRefsCount c) c.output :=
        fun hv => hn ⟨h,hv⟩
      by_cases h : c.exMinusOne = 0
      · simpa [totalCheck,checkReduce,hd,hg,SourceCHECK,h,hm h] using empty_rejected.2
      · simpa [totalCheck,checkReduce,hd,hg,SourceCHECK,h] using empty_rejected.2
    | some g =>
      obtain ⟨hn,hv⟩ := (checkGraph_valid c).mp (by simp [hg])
      simpa [totalCheck,checkReduce,hd,hg,SourceCHECK,hn,hv] using check_correct hg

theorem totalFix_bound (s : List Bool) : (totalFix s).length ≤ outputBound s.length := by
  unfold totalFix
  cases h : fixReduce s with
  | none => exact Nat.zero_le _
  | some t => exact fix_reduce_bound h

theorem totalCheck_bound (s : List Bool) : (totalCheck s).length ≤ outputBound s.length := by
  unfold totalCheck
  cases h : checkReduce s with
  | none => exact Nat.zero_le _
  | some t => exact check_reduce_bound h


/-- Each lookup is charged the whole live list plus one, including failures.
    A successful gate is also charged a full lift of the list and one prepend.
    Charges are for list cells/word operations, not bit-machine transitions. -/
def meteredBuild {I V : Type} (gs : List Gate) (out : Nat)
    (p : MuxCircuit I V) (refs : List V) :
    Option ((W : Type) × (MuxCircuit I W × W)) × Nat :=
  match gs with
  | [] => (refs[out]?.map (fun w => ⟨V,p,w⟩),refs.length+1)
  | g::gs =>
    match refs[g.cond]?, refs[g.yes]?, refs[g.no]? with
    | some a, some b, some d =>
      let r := meteredBuild gs out (.gate p a b d) (none :: refs.map some)
      (r.1, 4*(refs.length+1) + r.2)
    | _, _, _ => (none,3*(refs.length+1))

theorem metered_agrees {I V : Type} (gs : List Gate) (out : Nat)
    (p : MuxCircuit I V) (refs : List V) :
    (meteredBuild gs out p refs).1 = build gs out p refs := by
  induction gs generalizing V with
  | nil => rfl
  | cons g gs ih =>
    cases ha : refs[g.cond]? <;> cases hb : refs[g.yes]? <;> cases hc : refs[g.no]? <;>
      simp only [meteredBuild,build,ha,hb,hc,ih]

theorem metered_budget {I V : Type} (gs : List Gate) (out : Nat)
    (p : MuxCircuit I V) (refs : List V) :
    (meteredBuild gs out p refs).2 ≤ 4*(gs.length+1)*(refs.length+gs.length+1) := by
  induction gs generalizing V with
  | nil => simp [meteredBuild]; omega
  | cons g gs ih =>
    cases ha : refs[g.cond]? <;> cases hb : refs[g.yes]? <;> cases hc : refs[g.no]? <;>
      simp only [meteredBuild,ha,hb,hc,List.length_cons]
    all_goals
      first
      | exact Nat.le_trans (show 3*(refs.length+1) ≤ 4*(refs.length+1) by omega)
          (by
            have h := Nat.mul_le_mul
              (show 4 ≤ 4*(gs.length+1+1) by omega)
              (show refs.length+1 ≤ refs.length+(gs.length+1)+1 by omega)
            exact h)
      | rename_i a b d
        have h := ih (.gate p a b d) (none::refs.map some)
        simp only [List.length_cons,List.length_map] at h
        have he : refs.length+1+gs.length+1 = refs.length+(gs.length+1)+1 := by omega
        rw [he] at h
        let B := refs.length+(gs.length+1)+1
        change _ ≤ 4*(gs.length+1)*B at h
        change 4*(refs.length+1) + _ ≤ 4*(gs.length+1+1)*B
        have hb' : 4*(refs.length+1) ≤ 4*B := Nat.mul_le_mul_left _ (by dsimp [B]; omega)
        rw [show 4*(gs.length+1+1)*B = 4*(gs.length+1)*B + 4*B by simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul]]
        omega

theorem metered_source_budget {c : Code} {s : List Bool} (hd : decodeSource s = some c) :
    (meteredBuild c.gates c.output .inputs (fixRefs c.exMinusOne c.universals)).2
      ≤ 4*(s.length+1)*(3*s.length+4) ∧
    (meteredBuild c.gates c.output .inputs (checkRefs c.universals)).2
      ≤ 4*(s.length+1)*(3*s.length+4) := by
  have hs := source_size c
  rw [encodeSource_decode _ _ hd] at hs
  obtain ⟨hn,hj,hg⟩ := hs
  constructor
  · apply Nat.le_trans (metered_budget _ _ _ _)
    rw [fixRefs_length]
    exact Nat.mul_le_mul (by omega) (by omega)
  · apply Nat.le_trans (metered_budget _ _ _ _)
    rw [checkRefs_length]
    exact Nat.mul_le_mul (by omega) (by omega)

end ViramelisII.TotalSource
