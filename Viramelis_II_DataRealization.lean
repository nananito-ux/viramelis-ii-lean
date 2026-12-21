module
public import Viramelis_II_FlagPaths

@[expose] public section
namespace ViramelisII
namespace DataRealization

abbrev Endpoint (R : Type) := (R × Bool) × Bool

def logicalEdge {V R : Type} (pair : R → EdgePair V) (r : R × Bool) : V × V :=
  if r.2 then (pair r.1).2 else (pair r.1).1

def logicalVertex {V R : Type} (pair : R → EdgePair V) (e : Endpoint R) : V :=
  if e.2 then (logicalEdge pair e.1).2 else (logicalEdge pair e.1).1

section
variable {V R : Type} [DecidableEq V] [DecidableEq R]
variable (pair : R → EdgePair V) (all : List (Endpoint R))

def terminals (v : V) : List (Endpoint R) := all.filter (fun e => logicalVertex pair e == v)
def chainLength (v : V) : Nat := (terminals pair all v).length - 1
def terminalColour (v : V) (i : Fin (chainLength pair all v + 1)) : Bool :=
  ((terminals pair all v)[i.val]?).elim false Prod.snd

omit [DecidableEq R] in
theorem mem_terminal (hall : ∀ e, e ∈ all) (e : Endpoint R) :
    e ∈ terminals pair all (logicalVertex pair e) := by
  simp [terminals, hall e]

theorem terminalIndex_lt (hall : ∀ e, e ∈ all) (e : Endpoint R) :
    (terminals pair all (logicalVertex pair e)).idxOf e <
      chainLength pair all (logicalVertex pair e) + 1 := by
  have hh := List.idxOf_lt_length_iff.mpr (mem_terminal pair all hall e)
  unfold chainLength
  omega

def place (hall : ∀ e, e ∈ all) (e : Endpoint R) :
    FlagPaths.Physical (chainLength pair all) (terminalColour pair all) :=
  ⟨logicalVertex pair e, .terminal
    ⟨(terminals pair all (logicalVertex pair e)).idxOf e,terminalIndex_lt pair all hall e⟩⟩

def recover (p : FlagPaths.Physical (chainLength pair all) (terminalColour pair all)) :
    Option (Endpoint R) :=
  match p with
  | ⟨v,.terminal i⟩ => (terminals pair all v)[i.val]?
  | _ => none

theorem recover_place (hall : ∀ e, e ∈ all) (e : Endpoint R) :
    recover pair all (place pair all hall e) = some e := by
  change (terminals pair all (logicalVertex pair e))[(terminals pair all (logicalVertex pair e)).idxOf e]? = some e
  generalize he : terminals pair all (logicalVertex pair e) = xs
  have hm := mem_terminal pair all hall e
  rw [he] at hm
  clear he
  induction xs with
  | nil => simp at hm
  | cons a xs ih =>
    by_cases ha : a = e
    · subst a; simp
    · have htail : e ∈ xs := by simpa [Ne.symm ha] using hm
      have hbe : (a == e) = false := by cases h : (a == e) <;> simp_all
      rw [List.idxOf_cons, hbe]
      exact ih htail

theorem place_injective (hall : ∀ e, e ∈ all) {a b : Endpoint R}
    (h : place pair all hall a = place pair all hall b) : a = b := by
  have hh := congrArg (recover pair all) h
  rw [recover_place, recover_place] at hh
  exact Option.some.inj hh

theorem place_colour (hall : ∀ e, e ∈ all) (e : Endpoint R) :
    FlagPaths.shade _ _ (place pair all hall e) = e.2 := by
  change ((recover pair all (place pair all hall e)).elim false Prod.snd) = e.2
  rw [recover_place]
  rfl

def physicalEdge (hall : ∀ e, e ∈ all) (r : R × Bool) :
    FlagPaths.Physical (chainLength pair all) (terminalColour pair all) ×
      FlagPaths.Physical (chainLength pair all) (terminalColour pair all) :=
  (place pair all hall (r,false),place pair all hall (r,true))

def physicalRegister (hall : ∀ e, e ∈ all) (r : R) :=
  (physicalEdge pair all hall (r,false),physicalEdge pair all hall (r,true))

theorem data_crosses (hall : ∀ e, e ∈ all) (r : R × Bool) :
    FlagPaths.shade _ _ (physicalEdge pair all hall r).1 ≠
    FlagPaths.shade _ _ (physicalEdge pair all hall r).2 := by
  unfold physicalEdge
  simp only [place_colour]
  decide

theorem colliding_data_endpoints (hall : ∀ e, e ∈ all) (r s : R × Bool) (a b : Bool)
    (h : place pair all hall (r,a) = place pair all hall (s,b)) : r = s ∧ a = b := by
  have he := place_injective pair all hall h
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem mapped_register (hall : ∀ e, e ∈ all) (r : R) :
    (FlagPaths.cover (chainLength pair all) (terminalColour pair all)).mapRegister
      (physicalRegister pair all hall r) = pair r := by
  unfold physicalRegister FlagCover.mapRegister FlagCover.mapEdge physicalEdge
  simp [FlagPaths.cover, place, logicalVertex, logicalEdge]

theorem settings_iff (hall : ∀ e, e ∈ all) (root : V) (b : R → Bool) :
    let G := FlagPaths.cover (chainLength pair all) (terminalColour pair all)
    FlagCover.SettingsAccepted (G.rep root) (physicalRegister pair all hall) b (ZeroFlags G.flags) ↔
      FlagCover.SettingsAccepted root pair b (fun _ => True) := by
  dsimp only
  rw [(FlagPaths.cover (chainLength pair all) (terminalColour pair all)).settings_iff]
  simp only [mapped_register]

end
end DataRealization
end ViramelisII
