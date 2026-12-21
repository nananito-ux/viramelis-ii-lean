module
public import Viramelis_II_MachineFrame

@[expose] public section
namespace ViramelisII.VariableFrameTM2
open Controller (Steps)
open Turing.TM2
open MachineFrame (StackMap overlay overlay_update)

variable {K G Q L V U W Γ : Type}

/-- An embedding of one subroutine's local variable state into a larger
finite variable state, with a second unchanged component retained. -/
structure VarMap (V U W : Type) where
 pack : V → W → U
 read : U → V
 rest : U → W
 read_pack : ∀ v w,read (pack v w)=v
 rest_pack : ∀ v w,rest (pack v w)=w

def leftMap (V W : Type) : VarMap V (V×W) W :=
 ⟨Prod.mk,Prod.fst,Prod.snd,by intros; rfl,by intros; rfl⟩
def rightMap (V W : Type) : VarMap W (V×W) V :=
 ⟨fun w v=>(v,w),Prod.snd,Prod.fst,by intros; rfl,by intros; rfl⟩

def liftStmt (m : StackMap K G) (f : Q → L) (vmap : VarMap V U W) :
    Stmt (fun _ : K => Γ) Q V → Stmt (fun _ : G => Γ) L U
  | .push k g t => .push (m.place k) (fun u=>g (vmap.read u)) (liftStmt m f vmap t)
  | .peek k g t => .peek (m.place k) (fun u x=>vmap.pack (g (vmap.read u) x) (vmap.rest u)) (liftStmt m f vmap t)
  | .pop k g t => .pop (m.place k) (fun u x=>vmap.pack (g (vmap.read u) x) (vmap.rest u)) (liftStmt m f vmap t)
  | .load g t => .load (fun u=>vmap.pack (g (vmap.read u)) (vmap.rest u)) (liftStmt m f vmap t)
  | .branch g t u => .branch (fun x=>g (vmap.read x)) (liftStmt m f vmap t) (liftStmt m f vmap u)
  | .goto g => .goto fun u=>f (g (vmap.read u))
  | .halt => .halt

def embed (m : StackMap K G) (f : Q → L) (vmap : VarMap V U W) (frame : G → List Γ) (w : W)
    (c : Cfg (fun _ : K => Γ) Q V) : Cfg (fun _ : G => Γ) L U :=
 ⟨c.l.map f,vmap.pack c.var w,overlay m frame c.stk⟩

theorem lift_aux [DecidableEq K] [DecidableEq G] [Inhabited Γ] (m : StackMap K G) (f : Q → L)
    (vmap : VarMap V U W) (frame : G → List Γ) (w : W)
    (t : Stmt (fun _ : K => Γ) Q V) (v : V) (S : K → List Γ) :
    stepAux (liftStmt m f vmap t) (vmap.pack v w) (overlay m frame S) =
      embed m f vmap frame w (stepAux t v S) := by
  induction t generalizing v S with
  | push k g t ih => simp [liftStmt,ih,overlay_update,vmap.read_pack]
  | peek k g t ih => simp [liftStmt,ih,vmap.read_pack,vmap.rest_pack]
  | pop k g t ih => simp [liftStmt,ih,overlay_update,vmap.read_pack,vmap.rest_pack]
  | load g t ih => simp [liftStmt,ih,vmap.read_pack,vmap.rest_pack]
  | branch g t u ih1 ih2 => cases e : g v <;> simp [liftStmt,e,ih1,ih2,vmap.read_pack]
  | goto g => simp [liftStmt,embed,vmap.read_pack]
  | halt => rfl

theorem lift_trace [DecidableEq K] [DecidableEq G] [Inhabited Γ]
    (m : StackMap K G) (f : Q → L) (vmap : VarMap V U W) (frame : G → List Γ) (w : W)
    (prog : Q → Stmt (fun _ : K => Γ) Q V) (controller : L → Stmt (fun _ : G => Γ) L U)
    (hprog : ∀ q,controller (f q) = liftStmt m f vmap (prog q) ∨ prog q = .halt)
    {a b : Cfg (fun _ : K => Γ) Q V} {t : Nat}
    (tr : Steps (step prog) t a b) (endLabel : b.l.isSome = true) :
    Steps (step controller) t (embed m f vmap frame w a) (embed m f vmap frame w b) := by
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
        have hc := MachineFrame.halt_preserved tail (show b.l = none by rw [hb]; rfl)
        simp [hc] at endLabel

#print axioms lift_trace
end ViramelisII.VariableFrameTM2
