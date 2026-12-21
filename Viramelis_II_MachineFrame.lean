module
public import Viramelis_II_PathEmitTM2

@[expose] public section
namespace ViramelisII.MachineFrame
open Controller (Steps)
open Turing.TM2

/-- A finite stack injection with an explicitly specified partial inverse.
All other stacks are preserved by the lifted subroutine. -/
structure StackMap (K G : Type) where
  place : K → G
  back : G → Option K
  left : ∀ i, back (place i) = some i
  right : ∀ {g i}, back g = some i → place i = g

variable {K G Q L V Γ : Type}

def overlay (m : StackMap K G) (frame : G → List Γ) (S : K → List Γ) (g : G) : List Γ :=
  (m.back g).elim (frame g) S

@[simp] theorem overlay_read (m : StackMap K G) (frame : G → List Γ) (S : K → List Γ) (i : K) :
    overlay m frame S (m.place i) = S i := by simp [overlay,m.left]

theorem overlay_update [DecidableEq K] [DecidableEq G] (m : StackMap K G)
    (frame : G → List Γ) (S : K → List Γ) (i : K) (xs : List Γ) :
    Function.update (overlay m frame S) (m.place i) xs =
      overlay m frame (Function.update S i xs) := by
  funext g
  by_cases e : g = m.place i
  · subst g; simp
  · cases h : m.back g with
    | none => simp [overlay,h,Function.update,e]
    | some j =>
      have ne : j ≠ i := fun z => e (z ▸ (m.right h).symm)
      simp [overlay,h,Function.update,e,ne]

def liftStmt (m : StackMap K G) (f : Q → L) :
    Stmt (fun _ : K => Γ) Q V → Stmt (fun _ : G => Γ) L V
  | .push k g t => .push (m.place k) g (liftStmt m f t)
  | .peek k g t => .peek (m.place k) g (liftStmt m f t)
  | .pop k g t => .pop (m.place k) g (liftStmt m f t)
  | .load g t => .load g (liftStmt m f t)
  | .branch g t u => .branch g (liftStmt m f t) (liftStmt m f u)
  | .goto g => .goto fun v => f (g v)
  | .halt => .halt

def embed (m : StackMap K G) (f : Q → L) (frame : G → List Γ)
    (c : Cfg (fun _ : K => Γ) Q V) : Cfg (fun _ : G => Γ) L V :=
  ⟨c.l.map f,c.var,overlay m frame c.stk⟩

theorem lift_aux [DecidableEq K] [DecidableEq G] [Inhabited Γ] (m : StackMap K G) (f : Q → L)
    (frame : G → List Γ) (t : Stmt (fun _ : K => Γ) Q V) (v : V) (S : K → List Γ) :
    stepAux (liftStmt m f t) v (overlay m frame S) = embed m f frame (stepAux t v S) := by
  induction t generalizing v S with
  | push k g t ih => simp [liftStmt,ih,overlay_update]
  | peek k g t ih => simp [liftStmt,ih]
  | pop k g t ih => simp [liftStmt,ih,overlay_update]
  | load g t ih => simp [liftStmt,ih]
  | branch g t u ih1 ih2 => cases e : g v <;> simp [liftStmt,e,ih1,ih2]
  | goto g => rfl
  | halt => rfl

theorem halt_preserved [DecidableEq K] [Inhabited Γ] {prog : Q → Stmt (fun _ : K => Γ) Q V}
    {a b : Cfg (fun _ : K => Γ) Q V} {t : Nat}
    (tr : Steps (step prog) t a b) (h : a.l = none) : b.l = none := by
  cases tr with
  | nil => exact h
  | cons e _ =>
    rcases a with ⟨l,v,S⟩
    simp at h
    subst l
    simp at e

/-- The caller may replace a halted terminal label with its continuation.
A finite trace reaching a nonhalted subroutine label never takes that
terminal halt step. -/
theorem lift_trace [DecidableEq K] [DecidableEq G] [Inhabited Γ]
    (m : StackMap K G) (f : Q → L) (frame : G → List Γ)
    (prog : Q → Stmt (fun _ : K => Γ) Q V) (controller : L → Stmt (fun _ : G => Γ) L V)
    (hprog : ∀ q, controller (f q) = liftStmt m f (prog q) ∨ prog q = .halt)
    {a b : Cfg (fun _ : K => Γ) Q V} {t : Nat}
    (tr : Steps (step prog) t a b) (endLabel : b.l.isSome = true) :
    Steps (step controller) t (embed m f frame a) (embed m f frame b) := by
  induction tr with
  | nil => exact .nil _
  | @cons n a b c e tail ih =>
    refine .cons ?_ (ih endLabel)
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp at e
    | some q =>
      have hb : b = stepAux (prog q) v S := (Option.some.inj e).symm
      rcases hprog q with h|h
      · subst b; simp [embed,h,lift_aux]
      · rw [h] at hb
        have hc := halt_preserved tail (show b.l = none by rw [hb]; rfl)
        simp [hc] at endLabel

#print axioms lift_trace
end ViramelisII.MachineFrame
