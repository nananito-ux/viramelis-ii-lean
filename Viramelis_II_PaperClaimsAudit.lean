module
public import Viramelis_II_EndToEndAudit
public import Viramelis_II_BornMeasure
public import Viramelis_II_JointEventPOVM
public import Viramelis_II_FiniteSummary
public import Viramelis_II_OneBroadcast
public import Viramelis_II_GraphBounds

@[expose] public section

namespace ViramelisII.PaperClaimsAudit
#print axioms BornMeasure.bornFunctional_eq_trace
#print axioms BornMeasure.QubitPOVM.bornMeasure_real_eq_trace
#print axioms BornMeasure.QubitPOVM.bornMeasure_null_iff
#print axioms BornMeasure.sharp_bases_preserve
#print axioms BornMeasure.sharp_decoder_of_perfect_decoder
#print axioms ComplexCollective.graph_col_iff_complex
#print axioms ComplexCollective.event_graph_col_necessary
#print axioms finite_product_singular_iff
#print axioms four_law_product_summary
#print axioms DataRealization.graph_crosses
#print axioms DataRealization.graph_simple
#print axioms DataRealization.slot_injective
#print axioms DataRealization.colliding_data_endpoints
#print axioms FlagPaths.flag_rank
#print axioms FlagPaths.global_start
#print axioms FlagPaths.global_finish
#print axioms FlagPaths.flag_not_both_terminals
#print axioms DataRealization.settings_iff
#print axioms FlagCover.transcript_settings_iff
#print axioms BitLanguage.compiler_fix_encoded
#print axioms BitLanguage.compiler_check_encoded
#print axioms MarkProgram.one_broadcast_decoder
#print axioms ComplexityCertificate.target_complexity_certificate
end ViramelisII.PaperClaimsAudit
