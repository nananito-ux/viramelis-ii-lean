module
public import Viramelis_II_MarkSingleTM2

@[expose] public section
namespace ViramelisII.StraightLineTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2

inductive Op (R : Type)
  | inc (r : R)
  | clear (r : R)
  | copy (src dst : R)
  | emit (r : R)
  | fence
  deriving DecidableEq

variable {R : Type} [DecidableEq R]
def Op.valid : Op R → Prop
  | .copy a b => a ≠ b
  | _ => True

def Op.exec (o : Op R) (S : R → Nat) (out : List Sym) : (R → Nat) × List Sym × Nat :=
  match o with
  | .inc r => (Function.update S r (S r+1),out,1)
  | .clear r => (Function.update S r 0,out,S r+2)
  | .copy a b => (Function.update S b (S b+S a),out,2*S a+3)
  | .emit r => (S,.zero::List.replicate (S r) .one++out,2*S r+3)
  | .fence => (S,.fence::out,1)

def execute : List (Op R) → (R → Nat) → List Sym → (R → Nat) × List Sym × Nat
  | [],S,out => (S,out,0)
  | op::ops,S,out =>
    let e := op.exec S out
    let tail := execute ops e.1 e.2.1
    (tail.1,tail.2.1,e.2.2+tail.2.2)

def Op.instr {P : Type} (o : Op R) (p : P) : Instruction R P :=
  match o with
  | .inc r => .inc r p
  | .clear r => .clear r p
  | .copy a b => .addCopy a b p
  | .emit r => .emit r p
  | .fence => .fence p

def pcNext (ops : List (Op R)) (p : Fin (ops.length+1)) : Fin (ops.length+1) :=
  ⟨min (p.val+1) ops.length,by omega⟩
def code (ops : List (Op R)) (p : Fin (ops.length+1)) : Instruction R (Fin (ops.length+1)) :=
  match (ops.drop p.val).head? with
  | some op => op.instr (pcNext ops p)
  | none => .halt

theorem one (ops : List (Op R)) (p : Fin (ops.length+1)) (op : Op R) (rest : List (Op R))
    (h : ops.drop p.val = op::rest) (hv : op.valid) (S : R → Nat) (out : List Sym) :
    let e := op.exec S out
    TR (code ops) e.2.2 (cfg (.run p) S 0 out)
      (cfg (.run (pcNext ops p)) e.1 0 e.2.1) := by
  have E : code ops p = op.instr (pcNext ops p) := by simp [code,h]
  cases op with
  | inc r => exact inc_step _ _ _ _ E S out
  | clear r => exact clear_run _ _ _ _ E S out
  | copy a b => exact add_run _ _ _ _ _ E hv S out
  | emit r => exact emit_run _ _ _ _ E S out
  | fence => exact fence_step _ _ _ E S out

omit [DecidableEq R] in theorem next_drop (ops : List (Op R)) (p : Fin (ops.length+1)) (op : Op R) (rest : List (Op R))
    (h : ops.drop p.val = op::rest) :
    ops.drop (pcNext ops p).val = rest := by
  have H := congrArg List.length h
  simp at H
  have e : (pcNext ops p).val = p.val+1 := by unfold pcNext; simp; omega
  rw [e, ← List.drop_drop]
  rw [h]
  rfl

theorem run_suffix (ops rest : List (Op R)) (p : Fin (ops.length+1)) (h : ops.drop p.val = rest)
    (hv : ∀ o ∈ rest, Op.valid o) (S : R → Nat) (out : List Sym) :
    let e := execute rest S out
    TR (code ops) e.2.2 (cfg (.run p) S 0 out)
      (cfg (.run (Fin.last ops.length)) e.1 0 e.2.1) := by
  induction rest generalizing p S out with
  | nil =>
    have H := congrArg List.length h
    simp at H
    have e : p = Fin.last ops.length := by apply Fin.ext; simp; omega
    subst p
    exact Steps.nil _
  | cons op rest ih =>
    have A := one ops p op rest h (hv op (by simp)) S out
    let e := op.exec S out
    have B := ih (pcNext ops p) (next_drop ops p op rest h)
      (by intro o ho; exact hv o (by simp [ho])) e.1 e.2.1
    exact A.thenDo B

theorem run (ops : List (Op R)) (hv : ∀ o ∈ ops, Op.valid o) (S : R → Nat) (out : List Sym) :
    let e := execute ops S out
    TR (code ops) e.2.2 (cfg (.run ⟨0,by omega⟩) S 0 out)
       (cfg (.run (Fin.last ops.length)) e.1 0 e.2.1) :=
  run_suffix ops ops ⟨0,by omega⟩ rfl hv S out

#print axioms run
end ViramelisII.StraightLineTM2
