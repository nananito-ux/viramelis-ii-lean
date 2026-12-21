module
public import Viramelis_II_NumberingCost

@[expose] public section
namespace ViramelisII.TerminalCost
open DataRealization

/-- Count a position in the filtered list without materializing that list.
One visit is charged per examined endpoint; at most one predicate test
and one endpoint equality test are performed at that visit. -/
def rank {A : Type} [BEq A] (keep : A → Bool) (target : A) :
    List A → Nat × Nat
  | [] => (0,0)
  | a::as =>
    if keep a then
      if a == target then (0,1)
      else
        let r := rank keep target as
        (r.1+1,r.2+1)
    else
      let r := rank keep target as
      (r.1,r.2+1)

theorem rank_agrees {A : Type} [BEq A] (keep : A → Bool)
    (target : A) (as : List A) :
    (rank keep target as).1 = (as.filter keep).idxOf target := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases hk : keep a <;> cases he : (a == target) <;>
      simp [rank,hk,he,List.idxOf_cons,ih]

theorem rank_budget {A : Type} [BEq A] (keep : A → Bool)
    (target : A) (as : List A) : (rank keep target as).2 ≤ as.length := by
  induction as with
  | nil => simp [rank]
  | cons a as ih =>
    cases hk : keep a <;> cases ht : (a == target) <;> simp [rank,hk,ht] <;> omega

section
variable {V R : Type} [DecidableEq V] [DecidableEq R]
variable (pair : R → EdgePair V) (all : List (Endpoint R)) (hall : ∀ e, e ∈ all)

def position (e : Endpoint R) :
    FlagPaths.Physical (chainLength pair all) (terminalColour pair all) × Nat :=
  let v := logicalVertex pair e
  let d := rank (fun x => logicalVertex pair x == v) e all
  (⟨v,.terminal ⟨d.1,by
    change (rank _ _ _).1 < _
    rw [rank_agrees]
    exact terminalIndex_lt pair all hall e⟩⟩,d.2)

theorem position_agrees (e : Endpoint R) :
    (position pair all hall e).1 = place pair all hall e := by
  unfold position place
  dsimp only
  congr 2
  apply Fin.ext
  exact rank_agrees (fun x => logicalVertex pair x == logicalVertex pair e) e all

theorem position_budget (e : Endpoint R) : (position pair all hall e).2 ≤ all.length :=
  rank_budget _ _ _

def edge (r : R × Bool) :=
  let a := position pair all hall (r,false)
  let b := position pair all hall (r,true)
  ((a.1,b.1),a.2+b.2)

theorem edge_agrees (r : R × Bool) :
    (edge pair all hall r).1 = physicalEdge pair all hall r := by
  simp [edge,physicalEdge,position_agrees]

theorem edge_budget (r : R × Bool) : (edge pair all hall r).2 ≤ 2*all.length := by
  have ha := position_budget pair all hall (r,false)
  have hb := position_budget pair all hall (r,true)
  unfold edge
  dsimp only
  omega

def register (r : R) :=
  let a := edge pair all hall (r,false)
  let b := edge pair all hall (r,true)
  ((a.1,b.1),a.2+b.2)

theorem register_agrees (r : R) :
    (register pair all hall r).1 = physicalRegister pair all hall r := by
  simp [register,physicalRegister,edge_agrees]

theorem register_budget (r : R) : (register pair all hall r).2 ≤ 4*all.length := by
  have ha := edge_budget pair all hall (r,false)
  have hb := edge_budget pair all hall (r,true)
  unfold register
  dsimp only
  omega

def registerTable (rs : List R) (basis : R → Bool) :=
  NumberingCost.meterMap
    (fun r => let a := register pair all hall r; ((a.1,basis r),a.2)) rs

theorem registerTable_agrees (rs : List R) (basis : R → Bool) :
    (registerTable pair all hall rs basis).1 =
      rs.map (fun r => (physicalRegister pair all hall r,basis r)) := by
  simp [registerTable,NumberingCost.map_agrees,register_agrees]

theorem registerTable_budget (rs : List R) (basis : R → Bool) :
    (registerTable pair all hall rs basis).2 ≤ rs.length*(4*all.length) :=
  NumberingCost.map_budget _ _ _ (fun r _ => register_budget pair all hall r)

end


section Mark
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V] [DecidableEq J]
variable (js : List J) (hj : ∀ j, j ∈ js)

def markRows (b : p.Registry → Bool) :=
  registerTable p.pair (p.endpointList js hj) (p.mem_endpointList js hj)
    (p.registerNumbers js hj).entries b

omit [DecidableEq J] in
theorem markRows_agrees (b : p.Registry → Bool) :
    (markRows p js hj b).1 =
      (p.registerNumbers js hj).entries.map (fun r => (p.enumeratedPair js hj r,b r)) :=
  registerTable_agrees _ _ _ _ _

theorem markRows_budget (b : p.Registry → Bool) (s : Nat)
    (hs : p.circuit.gateCount ≤ s+2*((n+1)*(n+2))) :
    (markRows p js hj b).2 ≤ SourceCompiler.termBudget n js.length s * SourceCompiler.termBudget n js.length s := by
  have hh := SourceCompiler.markTableBounds p js hj b s hs
  have hd := hh.2.2
  rw [p.numberedGraph_data_length js hj b] at hd
  have he := p.endpointList_length_le js hj
  have he' : (p.endpointList js hj).length ≤ SourceCompiler.termBudget n js.length s := by
    unfold SourceCompiler.termBudget
    omega
  apply Nat.le_trans (registerTable_budget _ _ _ _ _)
  rw [← Nat.mul_assoc,Nat.mul_comm _ 4]
  exact Nat.mul_le_mul hd he'
end Mark

section Colours
variable {V R : Type} [DecidableEq V]
variable (pair : R → EdgePair V) (all : List (Endpoint R))

def colourCache (v : V) : List Bool × Nat :=
  let f := CountedList.filter (fun e => logicalVertex pair e == v) all
  (f.1.map Prod.snd,f.2+f.1.length)

theorem colourCache_length (v : V) :
    (colourCache pair all v).1.length = (terminals pair all v).length := by
  unfold colourCache terminals
  rw [CountedList.filter_spec]
  simp

theorem colourCache_agrees (v : V) (i : Fin (chainLength pair all v+1)) :
    ((colourCache pair all v).1[i.val]?).getD false = terminalColour pair all v i := by
  unfold colourCache terminalColour terminals
  rw [CountedList.filter_spec]
  simp only [List.getElem?_map]
  cases ((List.filter (fun e => logicalVertex pair e == v) all)[i.val]?) <;> rfl

theorem colourCache_budget (v : V) : (colourCache pair all v).2 ≤ 2*all.length := by
  unfold colourCache
  rw [CountedList.filter_spec]
  have h := List.length_filter_le (fun e => logicalVertex pair e == v) all
  dsimp only
  omega

theorem colourBatch_budget (vs : List V) :
    (NumberingCost.meterMap (colourCache pair all) vs).2 ≤ vs.length*(2*all.length) :=
  NumberingCost.map_budget _ _ _ (fun v _ => colourCache_budget pair all v)
end Colours

end ViramelisII.TerminalCost
