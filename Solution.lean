module
public import Viramelis_II_ComplexityCertificate

/-! Compared statements and proofs from the complete verified development. -/
@[expose] public section
namespace PalomarII
open ViramelisII SourceBits TotalSource

/-- Accumulate complete gate triples, from right to left. -/
def gateStep (a : Nat) (st : List Nat × List Gate) : List Nat × List Gate :=
  if st.1.length = 2 then
    ([], ⟨a, st.1[0]?.getD 0, st.1[1]?.getD 0⟩ :: st.2)
  else (a :: st.1, st.2)

def parseGates (xs : List Nat) : Option (List Gate) :=
  let st := xs.foldr gateStep ([],[])
  if st.1.isEmpty then some st.2 else none

/-- Read the three header fields and a list of MUX gate triples. -/
def parseCode (xs : List Nat) : Option Code := do
  let n ← xs[0]?
  let j ← xs[1]?
  let out ← xs[2]?
  let gs ← parseGates (xs.drop 3)
  pure ⟨n,j,out,gs⟩

def parseSource (s : List Bool) : Option Code :=
  (BitLanguage.scanTokens s 0).bind parseCode

/-- Evaluate one MUX gate and prepend its output to the live wire list. -/
def evalGate (values : List Bool) (g : Gate) : Option (List Bool) := do
  let a ← values[g.cond]?
  let b ← values[g.yes]?
  let c ← values[g.no]?
  pure ((if a then b else c)::values)

/-- Sequential evaluation; references point backwards into the live list. -/
def eval (gs : List Gate) (out : Nat) (values : List Bool) : Option Bool := do
  let vs ← gs.foldlM evalGate values
  vs[out]?

def sourceFix (s : List Bool) : Prop :=
  ∃ c, parseSource s = some c ∧ valid c.gates (fixRefsCount c) c.output ∧
    ∃ (x : Fin (c.exMinusOne+1) → Bool), ∀ (y : Fin c.universals → Bool),
      eval c.gates c.output ((fixRefs c.exMinusOne c.universals).map (sourceBits x y)) = some true

def sourceCheck (s : List Bool) : Prop :=
  ∃ c, parseSource s = some c ∧ c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output ∧
    ∀ (y : Fin c.universals → Bool),
      eval c.gates c.output ((checkRefs c.universals).map (checkInput y)) = some true

theorem gate_remainder_bound (xs : List Nat) :
    (xs.foldr gateStep ([],[])).1.length ≤ 2 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons, gateStep]
    split <;> simp_all; omega

theorem parseGates_eq (xs : List Nat) : parseGates xs = SourceBits.readGates xs := by
  induction xs using SourceBits.readGates.induct with
  | case1 => rfl
  | case2 a b c xs ih =>
    have H := gate_remainder_bound xs
    cases e : xs.foldr gateStep ([],[]) with
    | mk rem gs =>
      rw [e] at H
      cases rem with
      | nil =>
        have h : readGates xs = some gs := by simpa [parseGates,e] using ih.symm
        simp [parseGates, gateStep, SourceBits.readGates, e, h]
      | cons x rem =>
        cases rem with
        | nil =>
          have h : readGates xs = none := by simpa [parseGates,e] using ih.symm
          simp [parseGates, gateStep, SourceBits.readGates, e, h]
        | cons y rem =>
          cases rem with
          | nil =>
            have h : readGates xs = none := by simpa [parseGates,e] using ih.symm
            simp [parseGates, gateStep, SourceBits.readGates, e, h]
          | cons z rem => simp at H
  | case3 xs hn h3 =>
    cases xs with
    | nil => exact False.elim (hn rfl)
    | cons a xs =>
      cases xs with
      | nil => rfl
      | cons b xs =>
        cases xs with
        | nil => rfl
        | cons c xs => exact False.elim (h3 a b c xs rfl)

theorem parseCode_eq (xs : List Nat) : parseCode xs = SourceBits.readCode xs := by
  cases xs with
  | nil => rfl
  | cons n xs =>
    cases xs with
    | nil => rfl
    | cons j xs =>
      cases xs with
      | nil => rfl
      | cons out rest =>
        cases h : readGates rest <;> simp [parseCode, SourceBits.readCode, parseGates_eq, h]

theorem parseSource_eq (s : List Bool) : parseSource s = SourceBits.decodeSource s := by
  rw [parseSource, SourceBits.decodeSource, show parseCode = SourceBits.readCode from funext parseCode_eq]

theorem eval_eq (gs : List Gate) (out : Nat) (values : List Bool) :
    eval gs out values = SourceBits.evaluate gs out values := by
  induction gs generalizing values with
  | nil => rfl
  | cons g gs ih =>
    cases ha : values[g.cond]? <;> cases hb : values[g.yes]? <;> cases hc : values[g.no]? <;>
      simp [eval, evalGate, SourceBits.evaluate, ha, hb, hc, ← ih]

theorem sourceFix_eq : sourceFix = TotalSource.SourceFIX := by
  funext s
  apply propext
  simp only [sourceFix, TotalSource.SourceFIX, eval_eq, parseSource_eq]

theorem sourceCheck_eq : sourceCheck = TotalSource.SourceCHECK := by
  funext s
  apply propext
  simp only [sourceCheck, TotalSource.SourceCHECK, eval_eq, parseSource_eq]


/-- The target FIX language has a polynomial existential-universal verifier. -/
theorem fix_membership :
    FixTM2.Sigma2PViaThreeWords BitLanguage.FixLanguage := FixTM2.fix_sigma2P_threeWords

/-- The complement of CHECK has a polynomially bounded certificate verifier. -/
theorem check_membership :
    TM2Bridge.CoNPViaTwoWords BitLanguage.CheckLanguage := TM2Bridge.check_coNP_twoWords

/-- Explicit existential-universal circuit truth reduces to FIX in polynomial time. -/
theorem fix_reduction :
    Nonempty (ComplexityCertificate.PolyReduction sourceFix BitLanguage.FixLanguage) := by
  rw [sourceFix_eq]
  exact ⟨ComplexityCertificate.fromExistsForall⟩

/-- Explicit circuit tautology reduces to CHECK in polynomial time. -/
theorem check_reduction :
    Nonempty (ComplexityCertificate.PolyReduction sourceCheck BitLanguage.CheckLanguage) := by
  rw [sourceCheck_eq]
  exact ⟨ComplexityCertificate.fromCircuitTautology⟩

end PalomarII

#print axioms PalomarII.fix_membership
#print axioms PalomarII.check_membership
#print axioms PalomarII.fix_reduction
#print axioms PalomarII.check_reduction
