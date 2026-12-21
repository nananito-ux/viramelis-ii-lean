module
public import Viramelis_II_Transcripts

@[expose] public section
namespace ViramelisII

namespace FlagCover
def LayerAccepted {P F R : Type} (flag : F → P × P)
    (root : P) (pair : R → EdgePair P) (x₀ : Bits P) (b : R → Bool) : Prop :=
  ∀ u h : Bits P, u root = false → h root = false →
    SameFlags flag x₀ u → ZeroFlags flag h → (∃ v, h v = true) →
    ∃ r, separates (pair r) (b r) u h

theorem all_layers_iff {P F R : Type} (flag : F → P × P) (root : P)
    (pair : R → EdgePair P) :
    (∀ x₀ : Bits P, x₀ root = false → ∃ b, LayerAccepted flag root pair x₀ b) ↔
      ∃ b, SettingsAccepted root pair b (ZeroFlags flag) := by
  constructor
  · intro step
    let x₀ : Bits P := fun _ => false
    obtain ⟨b,hb⟩ := step x₀ rfl
    let inv := fun r => toggleBasis x₀ (pair r) (b r)
    refine ⟨inv,(transcript_settings_iff flag root pair x₀ rfl inv).mp ?_⟩
    intro u h hu hh hc hzh hn
    obtain ⟨r,hr⟩ := hb u h hu hh hc hzh hn
    exact ⟨r,by simpa only [inv, toggle_twice] using hr⟩
  · rintro ⟨b,hb⟩ x₀ hx
    exact ⟨fun r => toggleBasis x₀ (pair r) (b r),
      (transcript_settings_iff flag root pair x₀ hx b).mpr hb⟩

end FlagCover

namespace MarkProgram
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi)

abbrev Registry := Unit ⊕ ((p.Rel × Bool) ⊕ MarkLabel n)

def pair : p.Registry → EdgePair V
  | .inl _ => control p.a p.b
  | .inr (.inl (r,_)) => r.val
  | .inr (.inr l) => labelReg p.a p.b (p.mark l)

def pack (b : Bool) (r₀ r₁ : p.Rel → Bool) (colour : MarkLabel n → Bool) :
    p.Registry → Bool
  | .inl _ => b
  | .inr (.inl (r,false)) => r₀ r
  | .inr (.inl (r,true)) => r₁ r
  | .inr (.inr l) => colour l

theorem accepted_iff_packed (b : Bool) (r₀ r₁ : p.Rel → Bool) (colour : MarkLabel n → Bool) :
    Accepted p.a p.b (fun r : p.Rel => r.val) p.mark b r₀ r₁ colour ↔
    FlagCover.SettingsAccepted p.a p.pair (p.pack b r₀ r₁ colour) (fun _ => True) := by
  constructor
  · intro hs u h hu hh _ _ hn
    obtain hs | ⟨r,hs | hs⟩ | ⟨l,hs⟩ := hs h hh hn u hu
    · exact ⟨.inl (),hs⟩
    · exact ⟨.inr (.inl (r,false)),hs⟩
    · exact ⟨.inr (.inl (r,true)),hs⟩
    · exact ⟨.inr (.inr l),hs⟩
  · intro hs h hh hn u hu
    obtain ⟨r,hr⟩ := hs u h hu hh trivial trivial hn
    rcases r with tag | (⟨r,b⟩ | l)
    · exact Or.inl hr
    · cases b
      · exact Or.inr (Or.inl ⟨r,Or.inl hr⟩)
      · exact Or.inr (Or.inl ⟨r,Or.inr hr⟩)
    · exact Or.inr (Or.inr ⟨l,hr⟩)

theorem logical_register_iff :
    (∃ b, FlagCover.SettingsAccepted p.a p.pair b (fun _ => True)) ↔ ∃ x, ∀ y, phi x y = true := by
  rw [← p.logical_fix_iff]
  constructor
  · rintro ⟨b,hb⟩
    let r₀ := fun r => b (.inr (.inl (r,false)))
    let r₁ := fun r => b (.inr (.inl (r,true)))
    let colour := fun l => b (.inr (.inr l))
    have he : p.pack (b (.inl ())) r₀ r₁ colour = b := by
      funext r
      rcases r with ⟨⟩ | (⟨r,t⟩ | l)
      · rfl
      · cases t <;> rfl
      · rfl
    refine ⟨colour,b (.inl ()),r₀,r₁,(p.accepted_iff_packed _ _ _ _).mpr ?_⟩
    rwa [he]
  · rintro ⟨colour,b,r₀,r₁,h⟩
    exact ⟨p.pack b r₀ r₁ colour,(p.accepted_iff_packed _ _ _ _).mp h⟩

/-- Synthesis criterion on every attainable transcript of the constructed
graph, given a complete list of register endpoints. This is a support-level
result and is not a class-completeness or arbitrary-POVM claim. -/
theorem graph_synthesis_iff [DecidableEq V] [DecidableEq p.Registry]
    (all : List (DataRealization.Endpoint p.Registry)) (hall : ∀ e, e ∈ all) :
    let G := FlagPaths.cover (DataRealization.chainLength p.pair all) (DataRealization.terminalColour p.pair all)
    (∀ x₀, x₀ (G.rep p.a) = false → ∃ b, FlagCover.LayerAccepted G.flags (G.rep p.a)
      (DataRealization.physicalRegister p.pair all hall) x₀ b) ↔ ∃ x, ∀ y, phi x y = true := by
  dsimp only
  rw [FlagCover.all_layers_iff]
  simp only [DataRealization.settings_iff]
  exact p.logical_register_iff

end MarkProgram
end ViramelisII
