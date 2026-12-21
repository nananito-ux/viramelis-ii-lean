module
public import Viramelis_II_RecordEncoding
public import Viramelis_II_RecordLookupTM2

@[expose] public section
namespace ViramelisII.RecordIndexTM2
open RecordEncoding RecordLookupTM2

theorem encoded_contains {A : Type} [DecidableEq A] (fields : A → List Nat)
    (inj : Function.Injective fields) (xs : List A) (a : A) :
    (xs.map (key fields)).contains (key fields a) = xs.contains a := by
  have E : key fields a ∈ xs.map (key fields) ↔ a ∈ xs := by
    rw [List.mem_map]
    constructor
    · rintro ⟨x,h,e⟩
      exact key_inj fields inj e ▸ h
    · intro h
      exact ⟨a,h,rfl⟩
  simp [List.contains_eq_mem,E]

/-- Every encoded key is searched in the same actual finite machine, not a
machine with a variable-sized alphabet of graph objects. -/
theorem index_run {A : Type} [DecidableEq A] (fields : A → List Nat)
    (inj : Function.Injective fields) (xs : List A) (a : A) (n : Nat) :
    let data := records (xs.map (key fields))
    let query := word (key fields a)
    ∃ t ≤ 4*data.length+2,
      Controller.Steps (Turing.TM2.step program) t
        (cfg .start data query [] [] n)
        (cfg (.done (xs.contains a)) data query [] [] (n+xs.idxOf a)) := by
  have H := lookup_run (xs.map (key fields)) (key fields a) n
  rw [key_index fields inj,encoded_contains fields inj] at H
  exact H

#print axioms index_run
end ViramelisII.RecordIndexTM2
