module
public import Viramelis_II_Compiler

@[expose] public section
namespace ViramelisII

/-- Connectivity by a finite sequence of undirected flag edges. -/
inductive FlagConnected {P : Type} (F : Type) (flag : F → P × P) : P → P → Prop
  | refl (a : P) : FlagConnected F flag a a
  | fwd (e : F) : FlagConnected F flag (flag e).1 (flag e).2
  | bwd (e : F) : FlagConnected F flag (flag e).2 (flag e).1
  | trans {a b c : P} : FlagConnected F flag a b →
      FlagConnected F flag b c → FlagConnected F flag a c

def ZeroFlags {P F : Type} (flag : F → P × P) (h : Bits P) : Prop :=
  ∀ e, edgeParity h (flag e) = false

theorem edge_zero_iff {P : Type} (h : Bits P) (e : P × P) :
    edgeParity h e = false ↔ h e.1 = h e.2 := by
  unfold edgeParity
  cases h e.1 <;> cases h e.2 <;> decide

theorem FlagConnected.bit_eq {P F : Type} {flag : F → P × P} {h : Bits P}
    (hz : ZeroFlags flag h) {a b : P} (path : FlagConnected F flag a b) : h a = h b := by
  induction path with
  | refl => rfl
  | fwd e => exact (edge_zero_iff h (flag e)).mp (hz e)
  | bwd e => exact ((edge_zero_iff h (flag e)).mp (hz e)).symm
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- Physical vertices with connected fibers; each flag stays inside a fiber.
The construction of these data by paths is a separate step. -/
structure FlagCover (V P F : Type) where
  proj : P → V
  rep : V → P
  rep_ok : ∀ v, proj (rep v) = v
  flags : F → P × P
  flag_inside : ∀ e, proj (flags e).1 = proj (flags e).2
  connected : ∀ a b, proj a = proj b → FlagConnected F flags a b

namespace FlagCover
variable {V P F : Type} (G : FlagCover V P F)

theorem connected_iff {a b : P} : FlagConnected F G.flags a b ↔ G.proj a = G.proj b := by
  constructor
  · intro path
    induction path with
    | refl => rfl
    | fwd e => exact G.flag_inside e
    | bwd e => exact (G.flag_inside e).symm
    | trans _ _ h₁ h₂ => exact h₁.trans h₂
  · exact G.connected a b

def pull (h : Bits V) : Bits P := h ∘ G.proj
def descend (h : Bits P) : Bits V := h ∘ G.rep

theorem pull_zero (h : Bits V) : ZeroFlags G.flags (G.pull h) := by
  intro e
  apply (edge_zero_iff _ _).mpr
  exact congrArg h (G.flag_inside e)

theorem descend_pull (h : Bits V) : G.descend (G.pull h) = h := by
  funext v
  exact congrArg h (G.rep_ok v)

theorem pull_descend {h : Bits P} (hz : ZeroFlags G.flags h) :
    G.pull (G.descend h) = h := by
  funext a
  exact FlagConnected.bit_eq hz (G.connected _ _ (G.rep_ok (G.proj a)))

def VWord (root : V) := { h : Bits V // h root = false }
def PWord (root : V) := { h : Bits P // h (G.rep root) = false ∧ ZeroFlags G.flags h }

def liftWord (root : V) (x : VWord root) : G.PWord root :=
  ⟨G.pull x.val, ⟨(congrArg x.val (G.rep_ok root)).trans x.property, G.pull_zero _⟩⟩

def lowerWord (root : V) (x : G.PWord root) : VWord root :=
  ⟨G.descend x.val, x.property.1⟩

theorem lower_lift (root : V) (x : VWord root) :
    G.lowerWord root (G.liftWord root x) = x :=
  Subtype.ext (G.descend_pull x.val)

theorem lift_lower (root : V) (x : G.PWord root) :
    G.liftWord root (G.lowerWord root x) = x :=
  Subtype.ext (G.pull_descend x.property.2)

theorem pull_nonzero_iff (h : Bits V) :
    (∃ p, G.pull h p = true) ↔ ∃ v, h v = true := by
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨G.proj p,hp⟩
  · rintro ⟨v,hv⟩
    exact ⟨G.rep v,(congrArg h (G.rep_ok v)).trans hv⟩

def mapEdge (e : P × P) : V × V := (G.proj e.1,G.proj e.2)
def mapRegister (r : EdgePair P) : EdgePair V := (G.mapEdge r.1,G.mapEdge r.2)

theorem edge_preserved (h : Bits V) (e : P × P) :
    edgeParity (G.pull h) e = edgeParity h (G.mapEdge e) := rfl

theorem separation_preserved (r : EdgePair P) (b : Bool) (u h : Bits V) :
    separates r b (G.pull u) (G.pull h) ↔ separates (G.mapRegister r) b u h := Iff.rfl

def SettingsAccepted {W R : Type} (root : W) (pair : R → EdgePair W)
    (setting : R → Bool) (Legal : Bits W → Prop) : Prop :=
  ∀ u h : Bits W, u root = false → h root = false →
    Legal u → Legal h → (∃ v, h v = true) →
    ∃ r, separates (pair r) (setting r) u h

/-- Exact certificate transfer on the zero flag transcript. Registers keep
their own identities even if their logical endpoints agree. -/
theorem settings_iff {R : Type} (root : V) (pair : R → EdgePair P) (b : R → Bool) :
    SettingsAccepted (G.rep root) pair b (ZeroFlags G.flags) ↔
      SettingsAccepted root (fun r => G.mapRegister (pair r)) b (fun _ => True) := by
  constructor
  · intro cert u h hu hh _ _ hn
    obtain ⟨r,hr⟩ := cert (G.pull u) (G.pull h)
      ((congrArg u (G.rep_ok root)).trans hu) ((congrArg h (G.rep_ok root)).trans hh)
      (G.pull_zero u) (G.pull_zero h) ((G.pull_nonzero_iff h).mpr hn)
    exact ⟨r,(G.separation_preserved _ _ _ _).mp hr⟩
  · intro cert u h hu hh hzu hzh hn
    have hu' := G.pull_descend hzu
    have hh' := G.pull_descend hzh
    have hn' : ∃ v, G.descend h v = true := by
      apply (G.pull_nonzero_iff _).mp
      rwa [hh']
    obtain ⟨r,hr⟩ := cert (G.descend u) (G.descend h) hu hh trivial trivial hn'
    have hsep := (G.separation_preserved _ _ _ _).mpr hr
    rw [hu',hh'] at hsep
    exact ⟨r,hsep⟩

end FlagCover
end ViramelisII
