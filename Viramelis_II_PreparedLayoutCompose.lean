module
public import Viramelis_II_PreparedLayoutTM2

@[expose] public section
namespace ViramelisII.PreparedLayoutTM2
open Controller (Steps)

/-- Concrete connection of the complete registry compiler to the physical
table compiler. The shared raw registry and annotation outputs are exactly
the inputs to the latter; all other physical stacks remain unchanged. -/
theorem compose_run (rf rf' : RegistryComposeMachineTM2.Frame)
    (pf pf' : PhysicalTablesTM2.Frame) (a b : Nat)
    (A : Steps (Turing.TM2.step RegistryComposeMachineTM2.program) a
      (RegistryComposeMachineTM2.state (RegistryComposeMachineTM2.rowStart .control) rf)
      (RegistryComposeMachineTM2.state .done rf'))
    (B : Steps (Turing.TM2.step PhysicalTablesTM2.program) b
      (PhysicalTablesTM2.state (.reverse .reverse) (shared rf' pf))
      (PhysicalTablesTM2.state .done pf')) :
    Steps (Turing.TM2.step program) (a+b+2)
      (state (.registry (RegistryComposeMachineTM2.rowStart .control)) rf (shared rf pf))
      (state .done (regResult rf rf') pf') := by
  have H := registry_stage rf rf' pf a A
  have E := physical_stage (regResult rf rf') (shared rf' pf) pf' b B
  have F := H.thenDo E
  convert F using 1
  omega

#print axioms compose_run
end ViramelisII.PreparedLayoutTM2
