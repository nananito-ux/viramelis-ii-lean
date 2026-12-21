module
public import Viramelis_II_FlagCover

@[expose] public section
namespace ViramelisII

theorem FlagConnected.symm {P F : Type} {flag : F → P × P} {a b : P}
    (h : FlagConnected F flag a b) : FlagConnected F flag b a := by
  induction h with
  | refl a => exact .refl a
  | fwd e => exact .bwd e
  | bwd e => exact .fwd e
  | trans _ _ h₁ h₂ => exact .trans h₂ h₁

namespace FlagPaths

variable {V : Type} (length : V → Nat) (colour : ∀ v, Fin (length v + 1) → Bool)

def Opp (v : V) := { j : Fin (length v) // colour v j.castSucc ≠ colour v j.succ }

inductive LocalVertex (v : V)
  | terminal (i : Fin (length v+1))
  | middle (j : Fin (length v))
  | extra (j : Opp length colour v)

inductive LocalFlag (v : V)
  | left (j : Fin (length v))
  | direct (j : Fin (length v)) (h : colour v j.castSucc = colour v j.succ)
  | cross (j : Opp length colour v)
  | right (j : Opp length colour v)

abbrev Physical := Σ v, LocalVertex length colour v
abbrev Flags := Σ v, LocalFlag length colour v

def ends : Flags length colour → Physical length colour × Physical length colour
  | ⟨v,.left j⟩ => (⟨v,.terminal j.castSucc⟩,⟨v,.middle j⟩)
  | ⟨v,.direct j _⟩ => (⟨v,.middle j⟩,⟨v,.terminal j.succ⟩)
  | ⟨v,.cross j⟩ => (⟨v,.middle j.val⟩,⟨v,.extra j⟩)
  | ⟨v,.right j⟩ => (⟨v,.extra j⟩,⟨v,.terminal j.val.succ⟩)

def shade : Physical length colour → Bool
  | ⟨v,.terminal i⟩ => colour v i
  | ⟨v,.middle j⟩ => !(colour v j.castSucc)
  | ⟨v,.extra j⟩ => colour v j.val.castSucc

theorem flag_crosses (e : Flags length colour) :
    shade length colour (ends length colour e).1 ≠ shade length colour (ends length colour e).2 := by
  obtain ⟨v,e⟩ := e
  cases e with
  | left j => simp [shade, ends]
  | direct j h => simp [shade, ends, h]
  | cross j => simp [shade, ends]
  | right j => exact j.property

abbrev Reach (a b : Physical length colour) :=
  FlagConnected (Flags length colour) (ends length colour) a b

def rep (v : V) : Physical length colour := ⟨v,.terminal 0⟩

theorem step (v : V) (j : Fin (length v)) :
    Reach length colour ⟨v,.terminal j.castSucc⟩ ⟨v,.terminal j.succ⟩ := by
  by_cases same : colour v j.castSucc = colour v j.succ
  · exact .trans (FlagConnected.fwd (flag := ends length colour) ⟨v,.left j⟩) (FlagConnected.fwd (flag := ends length colour) ⟨v,.direct j same⟩)
  · let jj : Opp length colour v := ⟨j,same⟩
    exact .trans (FlagConnected.fwd (flag := ends length colour) ⟨v,.left j⟩) (.trans (FlagConnected.fwd (flag := ends length colour) ⟨v,.cross jj⟩) (FlagConnected.fwd (flag := ends length colour) ⟨v,.right jj⟩))

theorem reach_terminal (v : V) (i : Fin (length v+1)) :
    Reach length colour (rep length colour v) ⟨v,.terminal i⟩ :=
  Fin.induction (.refl _) (fun j ih => .trans ih (step length colour v j)) i

theorem reach_rep (v : V) (x : LocalVertex length colour v) :
    Reach length colour (rep length colour v) ⟨v,x⟩ := by
  cases x with
  | terminal i => exact reach_terminal length colour v i
  | middle j =>
    exact .trans (reach_terminal length colour v j.castSucc) (FlagConnected.fwd (flag := ends length colour) ⟨v,.left j⟩)
  | extra j =>
    exact .trans (reach_terminal length colour v j.val.castSucc)
      (.trans (FlagConnected.fwd (flag := ends length colour) ⟨v,.left j.val⟩) (FlagConnected.fwd (flag := ends length colour) ⟨v,.cross j⟩))

def cover : FlagCover V (Physical length colour) (Flags length colour) where
  proj := Sigma.fst
  rep := rep length colour
  rep_ok := fun _ => rfl
  flags := ends length colour
  flag_inside := by rintro ⟨v,e⟩; cases e <;> rfl
  connected := by
    rintro ⟨v,a⟩ ⟨w,b⟩ h
    change v = w at h
    subst w
    exact .trans (reach_rep length colour v a).symm (reach_rep length colour v b)

end FlagPaths
end ViramelisII
