module
public import Viramelis_II_RecordFilterTM2

@[expose] public section
namespace ViramelisII.TerminalFilterTM2
open NumericRegistry NumericPhysical RecordEncoding RecordFilterTM2 DataRealization
open RecordLookupTM2 (word records)

def wireKey (v : Nat) : List Bool := BitLanguage.toBits [v]

theorem wireKey_inj : Function.Injective wireKey := by
  intro u v e
  have E := toBits_inj e
  exact List.cons.inj E |>.1

/-- Annotate every endpoint record with its logical vertex. The filter
selects a wire's terminal list without changing endpoint order or identity. -/
def annotated (pair : Code → EdgePair Nat) (all : List (Endpoint Code)) :
    List (List Bool × List Bool) :=
  all.map fun e => (wireKey (logicalVertex pair e),RecordEncoding.key endpointFields e)

theorem filtered_terminals (pair : Code → EdgePair Nat) (all : List (Endpoint Code)) (v : Nat) :
    filtered (wireKey v) (annotated pair all) =
      (terminals pair all v).map (RecordEncoding.key endpointFields) := by
  induction all with
  | nil => rfl
  | cons e es ih =>
    change filtered (wireKey v) ((wireKey (logicalVertex pair e),RecordEncoding.key endpointFields e) ::
      annotated pair es) = _
    rw [filtered_cons,ih]
    by_cases h : logicalVertex pair e = v
    · simp [terminals,h]
    · have h' : wireKey (logicalVertex pair e) ≠ wireKey v := fun eq => h (wireKey_inj eq)
      simp [terminals,h,h']

theorem terminal_filter_run (pair : Code → EdgePair Nat) (all : List (Endpoint Code)) (v : Nat) :
    let data := rows (annotated pair all)
    let query := word (wireKey v)
    ∃ t ≤ 4*data.length+3,
      Controller.Steps (Turing.TM2.step program) t (cfg .start data query [] [] [] [])
        (cfg .done data query [] [] [] (records ((terminals pair all v).map (RecordEncoding.key endpointFields)))) := by
  have H := filter_run (annotated pair all) (wireKey v)
  rw [filtered_terminals] at H
  exact H

#print axioms terminal_filter_run
#print axioms filtered_terminals
end ViramelisII.TerminalFilterTM2
