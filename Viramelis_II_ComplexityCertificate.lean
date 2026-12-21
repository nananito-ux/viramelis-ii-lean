module
public import Viramelis_II_ReductionPolyTM2
public import Viramelis_II_SourceEncodingBound
public import Viramelis_II_FixTM2

@[expose] public section
namespace ViramelisII.ComplexityCertificate
open RecordLookupTM2 (word)

/-- A polynomial-time many-one reduction on raw bit strings using
Mathlib's bundled finite-stack Turing machine and an exact iff. -/
structure PolyReduction (A B : List Bool → Prop) where
  transform : List Bool → List Bool
  computation : Turing.TM2ComputableInPolyTime word word transform
  preserves : ∀ s, A s ↔ B (transform s)

noncomputable def fromExistsForall :
    PolyReduction TotalSource.SourceFIX BitLanguage.FixLanguage :=
  ⟨NumericTotal.reduce false, ReductionPolyTM2.reducePoly false,
    fun s => (NumericTotal.reduce_fix_correct s).symm⟩

noncomputable def fromCircuitTautology :
    PolyReduction TotalSource.SourceCHECK BitLanguage.CheckLanguage :=
  ⟨NumericTotal.reduce true, ReductionPolyTM2.reducePoly true,
    fun s => (NumericTotal.reduce_check_correct s).symm⟩

/-- All four target-side obligations, stated precisely: quantified
polynomial verifier membership and reductions from the explicit circuit
languages. The classical completeness of these source languages is a
literature premise, not asserted here as a machine-checked theorem. -/
theorem target_complexity_certificate :
    FixTM2.Sigma2PViaThreeWords BitLanguage.FixLanguage ∧
    TM2Bridge.CoNPViaTwoWords BitLanguage.CheckLanguage ∧
    Nonempty (PolyReduction TotalSource.SourceFIX BitLanguage.FixLanguage) ∧
    Nonempty (PolyReduction TotalSource.SourceCHECK BitLanguage.CheckLanguage) :=
  ⟨FixTM2.fix_sigma2P_threeWords, TM2Bridge.check_coNP_twoWords,
   ⟨fromExistsForall⟩, ⟨fromCircuitTautology⟩⟩

#print axioms fromExistsForall
#print axioms fromCircuitTautology
#print axioms target_complexity_certificate
end ViramelisII.ComplexityCertificate
