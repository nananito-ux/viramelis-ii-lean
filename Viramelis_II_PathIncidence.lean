module
public import Viramelis_II_DataRealization

@[expose] public section
namespace ViramelisII.FlagPaths
variable {V : Type} (length : V → Nat) (colour : ∀ v, Fin (length v + 1) → Bool)

def start {v : V} : LocalFlag length colour v → LocalVertex length colour v
  | .left j => .terminal j.castSucc
  | .direct j _ => .middle j
  | .cross j => .middle j.val
  | .right j => .extra j

def finish {v : V} : LocalFlag length colour v → LocalVertex length colour v
  | .left j => .middle j
  | .direct j _ => .terminal j.succ
  | .cross j => .extra j
  | .right j => .terminal j.val.succ

theorem start_injective {v : V} {e f : LocalFlag length colour v}
    (h : start length colour e = start length colour f) : e = f := by
  cases e <;> cases f <;> simp_all [start]
  case left.left j k => exact Fin.ext (congrArg (fun x : Fin (length v + 1) => x.val) h)
  case direct.cross j hj k =>
    obtain rfl : j = k.val := h
    exact False.elim (k.property hj)
  case cross.direct j k hk =>
    obtain rfl : j.val = k := h
    exact False.elim (j.property hk)
  case cross.cross j k => exact Subtype.ext h

theorem finish_injective {v : V} {e f : LocalFlag length colour v}
    (h : finish length colour e = finish length colour f) : e = f := by
  cases e <;> cases f <;> simp_all [finish]
  all_goals solve
    | rfl
    | contradiction
    | exact Fin.ext (congrArg Fin.val h)
    | exact Subtype.ext h
    | rename_i j hj k
      obtain rfl : j = k.val := by assumption
      exact False.elim (k.property hj)
    | rename_i j k hk
      obtain rfl : j.val = k := by assumption
      exact False.elim (j.property hk)

theorem global_start_eq {v : V} (e : LocalFlag length colour v) :
    (ends length colour ⟨v,e⟩).1 = ⟨v,start length colour e⟩ := by cases e <;> rfl
theorem global_finish_eq {v : V} (e : LocalFlag length colour v) :
    (ends length colour ⟨v,e⟩).2 = ⟨v,finish length colour e⟩ := by cases e <;> rfl

theorem global_start {e f : Flags length colour}
    (h : (ends length colour e).1 = (ends length colour f).1) : e = f := by
  obtain ⟨v,e⟩ := e
  obtain ⟨w,f⟩ := f
  rw [global_start_eq, global_start_eq] at h
  have eq := congrArg Sigma.fst h
  change v = w at eq
  subst w
  have h' := (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk v) (start_injective length colour (eq_of_heq h'))

theorem global_finish {e f : Flags length colour}
    (h : (ends length colour e).2 = (ends length colour f).2) : e = f := by
  obtain ⟨v,e⟩ := e
  obtain ⟨w,f⟩ := f
  rw [global_finish_eq, global_finish_eq] at h
  have eq := congrArg Sigma.fst h
  change v = w at eq
  subst w
  have h' := (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk v) (finish_injective length colour (eq_of_heq h'))

def rank : Physical length colour → Nat
  | ⟨_,.terminal i⟩ => 3*i.val
  | ⟨_,.middle j⟩ => 3*j.val + 1
  | ⟨_,.extra j⟩ => 3*j.val.val + 2

theorem flag_rank (e : Flags length colour) :
    rank length colour (ends length colour e).1 < rank length colour (ends length colour e).2 := by
  obtain ⟨v,e⟩ := e
  cases e <;> simp only [ends, rank, Fin.val_castSucc, Fin.val_succ] <;> omega

theorem flag_ne_reverse (e f : Flags length colour)
    (h₁ : (ends length colour e).1 = (ends length colour f).2)
    (h₂ : (ends length colour e).2 = (ends length colour f).1) : False := by
  have he := flag_rank length colour e
  rw [h₁,h₂] at he
  exact Nat.lt_asymm he (flag_rank length colour f)

def isTerminal : Physical length colour → Bool
  | ⟨_,.terminal _⟩ => true
  | _ => false

theorem flag_not_both_terminals (e : Flags length colour) :
    ¬ (isTerminal length colour (ends length colour e).1 = true ∧
       isTerminal length colour (ends length colour e).2 = true) := by
  obtain ⟨v,e⟩ := e
  cases e <;> simp [ends, isTerminal]

end ViramelisII.FlagPaths
