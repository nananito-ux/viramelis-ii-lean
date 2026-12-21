module
public import Viramelis_II_PathIncidence

@[expose] public section
namespace ViramelisII.DataRealization

variable {V R : Type} [DecidableEq V] [DecidableEq R]
variable (pair : R → EdgePair V) (all : List (Endpoint R))

abbrev Phys := FlagPaths.Physical (chainLength pair all) (terminalColour pair all)
abbrev FEdge := FlagPaths.Flags (chainLength pair all) (terminalColour pair all)
abbrev Edge := FEdge pair all ⊕ (R × Bool)

def graphEdge (hall : ∀ e, e ∈ all) : Edge pair all → Phys pair all × Phys pair all
  | .inl f => FlagPaths.ends _ _ f
  | .inr r => physicalEdge pair all hall r

theorem graph_crosses (hall : ∀ e, e ∈ all) (e : Edge pair all) :
    FlagPaths.shade _ _ (graphEdge pair all hall e).1 ≠
    FlagPaths.shade _ _ (graphEdge pair all hall e).2 := by
  cases e
  · exact FlagPaths.flag_crosses _ _ _
  · exact data_crosses pair all hall _

theorem flag_not_data (hall : ∀ e, e ∈ all) (f : FEdge pair all) (r : R × Bool)
    (a b : Bool) (h₁ : (FlagPaths.ends _ _ f).1 = place pair all hall (r,a))
    (h₂ : (FlagPaths.ends _ _ f).2 = place pair all hall (r,b)) : False := by
  apply FlagPaths.flag_not_both_terminals _ _ f
  rw [h₁,h₂]
  exact ⟨rfl,rfl⟩

theorem graph_simple (hall : ∀ e, e ∈ all) (e f : Edge pair all) :
    let a := graphEdge pair all hall e
    let b := graphEdge pair all hall f
    a.1 ≠ a.2 ∧ ((a.1 = b.1 ∧ a.2 = b.2) ∨ (a.1 = b.2 ∧ a.2 = b.1) → e = f) := by
  constructor
  · intro h
    exact graph_crosses pair all hall e (congrArg (FlagPaths.shade _ _) h)
  · rintro (⟨h₁,h₂⟩ | ⟨h₁,h₂⟩)
    all_goals rcases e with (e | e) <;> rcases f with (f | f)
    · exact congrArg Sum.inl (FlagPaths.global_start _ _ h₁)
    · exact False.elim (flag_not_data pair all hall e f false true h₁ h₂)
    · exact False.elim (flag_not_data pair all hall f e false true h₁.symm h₂.symm)
    · exact congrArg Sum.inr (colliding_data_endpoints pair all hall e f false false h₁).1
    · exact False.elim (FlagPaths.flag_ne_reverse _ _ e f h₁ h₂)
    · exact False.elim (flag_not_data pair all hall e f true false h₁ h₂)
    · exact False.elim (flag_not_data pair all hall f e true false h₂.symm h₁.symm)
    · exact False.elim (Bool.noConfusion (colliding_data_endpoints pair all hall e f false true h₁).2)

/-- An injection into three slots (outgoing flag, incoming flag, data)
certifies degree at most three without choosing a graph library. -/
noncomputable def slot (p : Phys pair all) (e : Edge pair all) : Fin 3 := by
  classical
  exact match e with
  | .inl f => if (FlagPaths.ends _ _ f).1 = p then 0 else 1
  | .inr _ => 2

theorem slot_injective (hall : ∀ e, e ∈ all) (p : Phys pair all)
    (e f : Edge pair all)
    (he : (graphEdge pair all hall e).1 = p ∨ (graphEdge pair all hall e).2 = p)
    (hf : (graphEdge pair all hall f).1 = p ∨ (graphEdge pair all hall f).2 = p)
    (hs : slot pair all p e = slot pair all p f) : e = f := by
  classical
  rcases e with (e | e) <;> rcases f with (f | f)
  · by_cases s : (FlagPaths.ends _ _ e).1 = p <;>
      by_cases t : (FlagPaths.ends _ _ f).1 = p
    · exact congrArg Sum.inl (FlagPaths.global_start _ _ (s.trans t.symm))
    · simp [slot, s, t] at hs
    · simp [slot, s, t] at hs
    · exact congrArg Sum.inl
        (FlagPaths.global_finish _ _ ((he.resolve_left s).trans (hf.resolve_left t).symm))
  · by_cases s : (FlagPaths.ends _ _ e).1 = p <;> simp [slot, s] at hs
  · by_cases t : (FlagPaths.ends _ _ f).1 = p <;> simp [slot, t] at hs
  · rcases he with u | u <;> rcases hf with v | v
    · exact congrArg Sum.inr (colliding_data_endpoints pair all hall e f false false (u.trans v.symm)).1
    · exact congrArg Sum.inr (colliding_data_endpoints pair all hall e f false true (u.trans v.symm)).1
    · exact congrArg Sum.inr (colliding_data_endpoints pair all hall e f true false (u.trans v.symm)).1
    · exact congrArg Sum.inr (colliding_data_endpoints pair all hall e f true true (u.trans v.symm)).1

end ViramelisII.DataRealization
