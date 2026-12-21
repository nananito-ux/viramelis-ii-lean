module
public import Viramelis_II_GateEmitTM2

@[expose] public section
namespace ViramelisII.CompilerHeaderTM2
open FieldMachine (Sym)
open Controller (Steps Slot)
open TM2Bridge (Idx Vars blankVars Stacks setTemp)
open RebasedRefTM2 (baseStack kStack scratchStack outStack offsetStack)
open Turing.TM2.Stmt

def nStack : Idx := .tape .c true
def jStack : Idx := .tape .d true
def refStack : Idx := .tape .u true

inductive Label
  | start (check : Bool) | readN (check : Bool) | readJ | readOut | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def one (v : Vars) : Bool := decide (v.temp = Sym.one)
def zero (v : Vars) : Bool := decide (v.temp = Sym.zero)
def pushOne (k : Idx) (t : Stmt) : Stmt := push k (fun _ => .one) t
def pushFive (k : Idx) (t : Stmt) : Stmt := pushOne k (pushOne k (pushOne k (pushOne k (pushOne k t))))
def readField (inc next : Stmt) : Stmt :=
  pop .io setTemp (branch one inc (branch zero next (jump .bad)))

/-- Header yields target generator base and remapping offset, preserving
explicit n,j and raw output reference for later source and mark stages. -/
def program : Label → Stmt
  | .start check => pushFive baseStack (pushOne offsetStack (pushOne offsetStack
      (if check then pushOne offsetStack (jump (.readN check)) else jump (.readN check))))
  | .readN check => readField
    (if check then jump .bad else pushOne nStack (pushOne offsetStack (pushOne baseStack (pushOne baseStack (jump (.readN false))))))
    (jump .readJ)
  | .readJ => readField (pushOne jStack (pushOne baseStack (jump .readJ))) (jump .readOut)
  | .readOut => readField (pushOne refStack (jump .readOut)) (jump .done)
  | .done | .bad => .halt

def mem (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) : Stacks
  | .io => tail
  | .tape .c true => List.replicate n .one
  | .tape .d true => List.replicate j .one
  | .tape .u true => List.replicate o .one
  | .tape .vertices true => List.replicate base .one
  | .tape .b true => List.replicate offset .one
  | i => frame i
def cfg (q : Label) (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) : Cfg :=
    ⟨some q,blankVars,mem tail n j o base offset frame⟩

@[simp] theorem mem_io (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) : mem tail n j o base offset frame .io = tail := rfl
@[simp] theorem mem_n (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) : mem tail n j o base offset frame nStack = List.replicate n .one := rfl
@[simp] theorem mem_j (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) : mem tail n j o base offset frame jStack = List.replicate j .one := rfl
@[simp] theorem mem_o (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) : mem tail n j o base offset frame refStack = List.replicate o .one := rfl
@[simp] theorem mem_base (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) : mem tail n j o base offset frame baseStack = List.replicate base .one := rfl
@[simp] theorem mem_offset (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) : mem tail n j o base offset frame offsetStack = List.replicate offset .one := rfl

@[simp] theorem upd_io (tail new : List Sym) (n j o base offset : Nat) (frame : Stacks) :
    Function.update (mem tail n j o base offset frame) .io new = mem new n j o base offset frame := by
  funext k; cases k with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl
@[simp] theorem upd_n (tail : List Sym) (n j o base offset x : Nat) (frame : Stacks) :
    Function.update (mem tail n j o base offset frame) nStack (List.replicate x .one) = mem tail x j o base offset frame := by
  funext k; cases k with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl
@[simp] theorem upd_j (tail : List Sym) (n j o base offset x : Nat) (frame : Stacks) :
    Function.update (mem tail n j o base offset frame) jStack (List.replicate x .one) = mem tail n x o base offset frame := by
  funext k; cases k with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl
@[simp] theorem upd_o (tail : List Sym) (n j o base offset x : Nat) (frame : Stacks) :
    Function.update (mem tail n j o base offset frame) refStack (List.replicate x .one) = mem tail n j x base offset frame := by
  funext k; cases k with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl
@[simp] theorem upd_base (tail : List Sym) (n j o base offset x : Nat) (frame : Stacks) :
    Function.update (mem tail n j o base offset frame) baseStack (List.replicate x .one) = mem tail n j o x offset frame := by
  funext k; cases k with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl
@[simp] theorem upd_offset (tail : List Sym) (n j o base offset x : Nat) (frame : Stacks) :
    Function.update (mem tail n j o base offset frame) offsetStack (List.replicate x .one) = mem tail n j o base x frame := by
  funext k; cases k with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl

theorem start_step (check : Bool) (tail : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg (.start check) tail 0 0 0 0 0 frame) =
      some (cfg (.readN check) tail 0 0 0 5 (if check then 3 else 2) frame) := by
  cases check <;> simp [program,cfg,jump,pushFive,pushOne] <;> funext i <;> cases i with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl

theorem n_one (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg (.readN false) (.one::tail) n j o base offset frame) =
      some (cfg (.readN false) tail (n+1) j o (base+2) (offset+1) frame) := by
  simp [program,cfg,jump,readField,pushOne,one,zero,setTemp,← List.replicate_succ,Nat.add_assoc]

theorem n_zero (check : Bool) (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg (.readN check) (.zero::tail) n j o base offset frame) =
      some (cfg .readJ tail n j o base offset frame) := by
  simp [program,cfg,jump,readField,one,zero,setTemp]

theorem j_one (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg .readJ (.one::tail) n j o base offset frame) =
      some (cfg .readJ tail n (j+1) o (base+1) offset frame) := by
  simp [program,cfg,jump,readField,pushOne,one,zero,setTemp,← List.replicate_succ]
theorem j_zero (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg .readJ (.zero::tail) n j o base offset frame) =
      some (cfg .readOut tail n j o base offset frame) := by
  simp [program,cfg,jump,readField,one,zero,setTemp]

theorem out_one (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg .readOut (.one::tail) n j o base offset frame) =
      some (cfg .readOut tail n j (o+1) base offset frame) := by
  simp [program,cfg,jump,readField,pushOne,one,zero,setTemp,← List.replicate_succ]
theorem out_zero (tail : List Sym) (n j o base offset : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg .readOut (.zero::tail) n j o base offset frame) =
      some (cfg .done tail n j o base offset frame) := by
  simp [program,cfg,jump,readField,one,zero,setTemp]

open GateEmitTM2 (field)
theorem n_run (q n j o base offset : Nat) (tail : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (q+1) (cfg (.readN false) (field q tail) n j o base offset frame)
      (cfg .readJ tail (n+q) j o (base+2*q) (offset+q) frame) := by
  induction q generalizing n base offset with
  | zero => simpa [field] using Steps.cons (n_zero false tail n j o base offset frame) (Steps.nil _)
  | succ q ih =>
    have H := Steps.cons (n_one (field q tail) n j o base offset frame) (ih (n+1) (base+2) (offset+1))
    have E : base+2+2*q = base+2*(q+1) := by omega
    rw [E] at H
    simpa [field,List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H
theorem j_run (q n j o base offset : Nat) (tail : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (q+1) (cfg .readJ (field q tail) n j o base offset frame)
      (cfg .readOut tail n (j+q) o (base+q) offset frame) := by
  induction q generalizing j base with
  | zero => simpa [field] using Steps.cons (j_zero tail n j o base offset frame) (Steps.nil _)
  | succ q ih =>
    simpa [field,List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Steps.cons (j_one (field q tail) n j o base offset frame) (ih (j+1) (base+1))
theorem out_run (q n j o base offset : Nat) (tail : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (q+1) (cfg .readOut (field q tail) n j o base offset frame)
      (cfg .done tail n j (o+q) base offset frame) := by
  induction q generalizing o with
  | zero => simpa [field] using Steps.cons (out_zero tail n j o base offset frame) (Steps.nil _)
  | succ q ih =>
    simpa [field,List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Steps.cons (out_one (field q tail) n j o base offset frame) (ih (o+1))

theorem header_run (check : Bool) (n j o : Nat) (tail : List Sym) (frame : Stacks)
    (h : check = true → n=0) :
    Steps (Turing.TM2.step program) (n+j+o+4)
      (cfg (.start check) (field n (field j (field o tail))) 0 0 0 0 0 frame)
      (cfg .done tail n j o (SourceWireRanks.genBase n j) (if check then 3 else 2+n) frame) := by
  cases check with
  | false =>
    have H := Steps.cons (start_step false (field n (field j (field o tail))) frame)
      (n_run n 0 0 0 5 2 (field j (field o tail)) frame)
    simp only [Nat.zero_add] at H
    have A := j_run j n 0 0 (5+2*n) (2+n) (field o tail) frame
    simp only [Nat.zero_add] at A
    have B := out_run o n j 0 (5+2*n+j) (2+n) tail frame
    simp only [Nat.zero_add] at B
    have F := (H.thenDo A).thenDo B
    rw [show SourceWireRanks.genBase n j = 5+2*n+j by unfold SourceWireRanks.genBase; omega]
    convert F using 1 <;> first | rfl | omega
  | true =>
    have hn := h rfl
    subst n
    have H := Steps.cons (start_step true (field 0 (field j (field o tail))) frame)
      (Steps.cons (n_zero true (field j (field o tail)) 0 0 0 5 3 frame) (Steps.nil _))
    have A := j_run j 0 0 0 5 3 (field o tail) frame
    simp only [Nat.zero_add] at A
    have B := out_run o 0 j 0 (5+j) 3 tail frame
    simp only [Nat.zero_add] at B
    have F := (H.thenDo A).thenDo B
    convert F using 1 <;> first | rfl | omega

#print axioms header_run
end ViramelisII.CompilerHeaderTM2
