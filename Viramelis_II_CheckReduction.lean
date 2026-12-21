module
public import Viramelis_II_Reduction

@[expose] public section
namespace ViramelisII

theorem canonical_accepted_iff {V R L : Type} (A B : V) (hab : A ≠ B)
    (rel : R → EdgePair V) (mark : L → V) (colour : L → Bool) :
    Accepted A B rel mark false (fun _ => false) (fun _ => true) colour ↔
      SplitsResidual A B rel mark colour := by
  constructor
  · intro h
    exact (accepted_iff_splits_residual A B hab rel mark colour).mp
      ⟨false,(fun _ => false),(fun _ => true),h⟩
  · intro hs h ha hn u _
    classical
    cases hb : h B with
    | true => exact Or.inl (control_separates A B u h ha hb)
    | false =>
      by_cases good : ∀ r, relationHolds (rel r) h
      · obtain ⟨l,hl,hc⟩ := hs h ⟨ha,hn,hb,good⟩ (Bool.xor (u A) (u B))
        exact Or.inr (Or.inr ⟨l,(label_separates_iff A B (mark l) (colour l) u h ha hb).mpr ⟨hl,hc⟩⟩)
      · have bad : ∃ r, ¬ relationHolds (rel r) h := by
          apply Classical.byContradiction
          intro hnone
          exact good (fun r => Classical.byContradiction (fun hbad => hnone ⟨r,hbad⟩))
        obtain ⟨r,hr⟩ := bad
        exact Or.inr (Or.inl ⟨r,violated_relation_doubled (rel r) u h hr⟩)

def checkColour : MarkLabel 0 → Bool
  | none => false
  | some (_,v) => v

theorem check_colours_iff {Y : Type} (psi : Y → Bool) :
    (∀ (c : MarkCase 0 Y (fun _ => psi)) (s : Bool), ∃ l, c.contains l ∧ checkColour l = s) ↔
      ∀ y, psi y = true := by
  rw [mark_family_splits_iff]
  constructor
  · rintro ⟨_,bad⟩ y
    cases hy : psi y with
    | true => rfl
    | false =>
      obtain ⟨i,hi⟩ := bad (fun _ => false) y hy
      exact False.elim (hi rfl)
  · intro good
    refine ⟨fun _ => by change false ≠ true; decide, fun x y hy => ?_⟩
    rw [good y] at hy
    contradiction

namespace MarkProgram
variable {J V : Type} {psi : (J → Bool) → Bool}
variable (p : MarkProgram 0 J V (fun _ => psi))

def checkBasis : p.Registry → Bool :=
  p.pack false (fun _ => false) (fun _ => true) checkColour

theorem check_logical_iff :
    FlagCover.SettingsAccepted p.a p.pair p.checkBasis (fun _ => True) ↔ ∀ y, psi y = true := by
  have hab : p.a ≠ p.b := by
    intro h
    have hh := p.circuit.inputRef_injective h
    cases hh
  rw [checkBasis, ← p.accepted_iff_packed, canonical_accepted_iff p.a p.b hab]
  rw [splits_iff_realized_family p.a p.b (fun r : p.Rel => r.val) p.mark checkColour
    MarkCase.contains p.residual_sound p.residual_complete]
  exact check_colours_iff psi

/-- The prescribed CHECK settings, shifted by the public transcript
representative, work exactly for tautologies. No synthesized settings
occur in this statement. -/
theorem graph_check_iff [DecidableEq V] [DecidableEq p.Registry]
    (all : List (DataRealization.Endpoint p.Registry)) (hall : ∀ e, e ∈ all) :
    let G := FlagPaths.cover (DataRealization.chainLength p.pair all) (DataRealization.terminalColour p.pair all)
    let pair := DataRealization.physicalRegister p.pair all hall
    ∀ x₀, x₀ (G.rep p.a) = false →
      (FlagCover.LayerAccepted G.flags (G.rep p.a) pair x₀
        (fun r => toggleBasis x₀ (pair r) (p.checkBasis r)) ↔ ∀ y, psi y = true) := by
  dsimp only
  intro x₀ hx
  exact (FlagCover.transcript_settings_iff _ _ _ x₀ hx p.checkBasis).trans
    ((DataRealization.settings_iff p.pair all hall p.a p.checkBasis).trans p.check_logical_iff)

end MarkProgram
def checkEmbed {J : Type} : J ⊕ Bool → GenInput 0 J
  | .inl j => .y j
  | .inr false => .a
  | .inr true => .s

def checkInput {J : Type} (y : J → Bool) : J ⊕ Bool → Bool
  | .inl j => y j
  | .inr v => v

theorem check_assignment_restrict {J : Type}
    (m : Bool) (sel : Fin 0 → Bool) (x : Fin 1 → Bool) (y : J → Bool) :
    GenInput.assignment m sel x y ∘ checkEmbed = checkInput y := by
  funext i
  rcases i with j | (v | v) <;> rfl

/-- Construction from a source circuit on universal variables only.
No promise that phi ignores x is assumed: it follows from the embedding. -/
def buildCheckProgram {J V : Type} (p : MuxCircuit (J ⊕ Bool) V) (out : V) :
    Σ W : Type, MarkProgram 0 J W (fun _ y => p.extend (checkInput y) out) := by
  let r := p.rebase checkEmbed
  have hc : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out)
      = p.extend (checkInput y) out := by
    intro m sel x y
    rw [r.correct, check_assignment_restrict]
  have hp : phiFrom r.circuit (r.wire out) = fun _ y => p.extend (checkInput y) out := by
    funext x y
    exact hc false (fun _ => false) x y
  let q := buildMarkProgram r.circuit (r.wire out) (by
    intro m sel x y
    rw [hc, hp])
  exact ⟨q.1,hp ▸ q.2⟩

end ViramelisII
