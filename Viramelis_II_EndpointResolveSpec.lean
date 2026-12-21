module
public import Viramelis_II_PairSwapTM2

@[expose] public section
namespace ViramelisII.EndpointResolveSpec
open FieldMachine (Sym)
open NumericRegistry (Code)
open DataRealization (Endpoint logicalVertex terminals)
open RecordEncoding (key endpointFields)
open TerminalFilterTM2 (annotated wireKey)
open RecordFilterTM2 (rows filtered)

def swapped (q : Code→EdgePair Nat) (all : List (Endpoint Code)) :=
 PairSwapTM2.swap (annotated q all)

/-- Searching by the endpoint key returns repeated copies of the same
logical wire if the source registry has duplicate occurrences. -/
theorem wire_matches (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code) :
    filtered (key endpointFields e) (swapped q all) =
      (all.filter (fun x=>x==e)).map (fun _=>wireKey (logicalVertex q e)) := by
  induction all with
  | nil => rfl
  | cons a all ih =>
    change filtered (key endpointFields e)
       ((key endpointFields a,wireKey (logicalVertex q a))::swapped q all) = _
    rw [RecordFilterTM2.filtered_cons,ih]
    by_cases h : a=e
    · subst a; simp
    · have h' : (key endpointFields a == key endpointFields e)=false := by
        apply beq_eq_false_iff_ne.mpr
        exact fun eq=>h (RecordEncoding.key_inj endpointFields RecordEncoding.endpointFields_inj eq)
      have ha : (a==e)=false := by simp [h]
      simp [h',ha]

theorem wire_head (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code) (h : e∈all) :
    ∃ tail, filtered (key endpointFields e) (swapped q all) = wireKey (logicalVertex q e)::tail := by
  rw [wire_matches]
  have he : e∈all.filter (fun x=>x==e) := List.mem_filter.mpr ⟨h,by simp⟩
  generalize all.filter (fun x=>x==e) = xs at *
  cases xs with
  | nil => simp at he
  | cons a xs => exact ⟨xs.map (fun _=>wireKey (logicalVertex q e)),rfl⟩

theorem terminal_matches (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code) :
    filtered (wireKey (logicalVertex q e)) (annotated q all) =
      (terminals q all (logicalVertex q e)).map (key endpointFields) :=
  TerminalFilterTM2.filtered_terminals q all (logicalVertex q e)

theorem vertex_index (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (e : Endpoint Code) :
    NumericPhysical.placeCode q e all =
       ⟨logicalVertex q e,.terminal,(terminals q all (logicalVertex q e)).idxOf e⟩ := rfl
#print axioms wire_head
#print axioms terminal_matches
end ViramelisII.EndpointResolveSpec
