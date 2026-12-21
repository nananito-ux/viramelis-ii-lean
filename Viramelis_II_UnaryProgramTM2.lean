module
public import Viramelis_II_AllPhysicalTM2

@[expose] public section
namespace ViramelisII.UnaryProgramTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA)

variable {R P : Type}

inductive Instruction (R P : Type)
  | inc (r : R) (next : P)
  | dec (r : R) (nonzero zero : P)
  | test (r : R) (nonzero zero : P)
  | addCopy (src dst : R) (next : P)
  | clear (r : R) (next : P)
  | emit (r : R) (next : P)
  | fence (next : P)
  | goto (next : P)
  | halt

inductive Idx (R : Type)
  | reg (r : R)
  | scratch | output
  deriving DecidableEq
noncomputable instance [Fintype R] : Fintype (Idx R) := derive_fintype% (Idx R)

inductive Label (R P : Type)
  | run (p : P)
  | addDrain (src dst : R) (next : P)
  | addRestore (src : R) (next : P)
  | emitDrain (src : R) (next : P)
  | emitRestore (src : R) (next : P)
  | clear (r : R) (next : P)
noncomputable instance [Fintype R] [Fintype P] : Fintype (Label R P) := derive_fintype% (Label R P)

abbrev Stmt (R P : Type) := Turing.TM2.Stmt (fun _ : Idx R => Sym) (Label R P) Vars
abbrev Cfg (R P : Type) := Turing.TM2.Cfg (fun _ : Idx R => Sym) (Label R P) Vars
def jump (l : Label R P) : Stmt R P := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx R) (l : Label R P) : Stmt R P := pop a setA (push b Vars.a (jump l))

/-- Finite instruction interpreter on ordinary TM2 stacks. Registers are
unary, emit prepends a reverse-encoded field, and all microprograms restore
scratch to empty. addCopy requires distinct source and destination. -/
def program (prog : P → Instruction R P) : Label R P → Stmt R P
  | .run p => match prog p with
    | .inc r n => push (.reg r) (fun _ => .one) (jump (.run n))
    | .dec r n z => peek (.reg r) setA (branch emptyA (jump (.run z)) (pop (.reg r) setA (jump (.run n))))
    | .test r n z => peek (.reg r) setA (branch emptyA (jump (.run z)) (jump (.run n)))
    | .addCopy src dst n => jump (.addDrain src dst n)
    | .clear r n => jump (.clear r n)
    | .emit r n => jump (.emitDrain r n)
    | .fence n => push .output (fun _ => .fence) (jump (.run n))
    | .goto n => jump (.run n)
    | .halt => .halt
  | .addDrain src dst n => peek (.reg src) setA (branch emptyA (jump (.addRestore src n))
      (pop (.reg src) setA (push .scratch Vars.a (push (.reg dst) Vars.a (jump (.addDrain src dst n))))))
  | .addRestore src n => peek .scratch setA (branch emptyA (jump (.run n)) (move .scratch (.reg src) (.addRestore src n)))
  | .emitDrain src n => peek (.reg src) setA (branch emptyA (jump (.emitRestore src n))
      (pop (.reg src) setA (push .scratch Vars.a (push .output Vars.a (jump (.emitDrain src n))))))
  | .emitRestore src n => peek .scratch setA (branch emptyA (push .output (fun _ => .zero) (jump (.run n)))
      (move .scratch (.reg src) (.emitRestore src n)))
  | .clear r n => peek (.reg r) setA (branch emptyA (jump (.run n)) (pop (.reg r) setA (jump (.clear r n))))

def mem (regs : R → Nat) (scratch : Nat) (out : List Sym) : Idx R → List Sym
  | .reg r => List.replicate (regs r) .one
  | .scratch => List.replicate scratch .one
  | .output => out
def cfg (q : Label R P) (regs : R → Nat) (scratch : Nat) (out : List Sym) : Cfg R P :=
    ⟨some q,blankVars,mem regs scratch out⟩
@[simp] theorem mem_reg (S : R → Nat) (s : Nat) (out : List Sym) (r : R) : mem S s out (.reg r) = List.replicate (S r) .one := rfl
@[simp] theorem mem_scratch (S : R → Nat) (s : Nat) (out : List Sym) : mem S s out .scratch = List.replicate s .one := rfl
@[simp] theorem mem_output (S : R → Nat) (s : Nat) (out : List Sym) : mem S s out .output = out := rfl
variable [DecidableEq R]
@[simp] theorem upd_reg (S : R → Nat) (s : Nat) (out : List Sym) (r : R) (x : Nat) :
    Function.update (mem S s out) (.reg r) (List.replicate x .one) = mem (Function.update S r x) s out := by
  funext k
  cases k with
  | reg k => by_cases h : k=r <;> simp [mem,Function.update,h]
  | scratch => rfl
  | output => rfl
@[simp] theorem upd_scratch (S : R → Nat) (s n : Nat) (out : List Sym) :
    Function.update (mem S s out) .scratch (List.replicate n .one) = mem S n out := by funext k; cases k <;> rfl
@[simp] theorem upd_output (S : R → Nat) (s : Nat) (out next : List Sym) :
    Function.update (mem S s out) .output next = mem S s next := by funext k; cases k <;> rfl
@[simp] theorem head_marks (n : Nat) : (List.replicate (n+1) Sym.one).head?.getD Sym.blank = .one := rfl

variable (prog : P → Instruction R P)
abbrev TR (t : Nat) (a b : Cfg R P) := Steps (Turing.TM2.step (program prog)) t a b

theorem inc_step (pc : P) (r : R) (n : P) (h : prog pc = .inc r n) (S : R → Nat) (out : List Sym) :
    TR prog 1 (cfg (.run pc) S 0 out) (cfg (.run n) (Function.update S r (S r+1)) 0 out) := by
  apply Steps.cons ?_ (Steps.nil _)
  simp [program,h,cfg,jump,← List.replicate_succ]

theorem dec_pos (pc : P) (r : R) (n z : P) (h : prog pc = .dec r n z) (S : R → Nat) (out : List Sym)
    (x : Nat) (hx : S r = x+1) :
    TR prog 1 (cfg (.run pc) S 0 out) (cfg (.run n) (Function.update S r x) 0 out) := by
  apply Steps.cons ?_ (Steps.nil _)
  simp [program,h,cfg,jump,setA,emptyA,blankVars,hx]
theorem dec_zero (pc : P) (r : R) (n z : P) (h : prog pc = .dec r n z) (S : R → Nat) (out : List Sym)
    (hx : S r = 0) : TR prog 1 (cfg (.run pc) S 0 out) (cfg (.run z) S 0 out) := by
  apply Steps.cons ?_ (Steps.nil _)
  simp [program,h,cfg,jump,setA,emptyA,blankVars,hx]

theorem test_pos (pc : P) (r : R) (n z : P) (h : prog pc = .test r n z) (S : R → Nat) (out : List Sym)
    (x : Nat) (hx : S r = x+1) : TR prog 1 (cfg (.run pc) S 0 out) (cfg (.run n) S 0 out) := by
  apply Steps.cons ?_ (Steps.nil _)
  simp [program,h,cfg,jump,setA,emptyA,blankVars,hx]
theorem test_zero (pc : P) (r : R) (n z : P) (h : prog pc = .test r n z) (S : R → Nat) (out : List Sym)
    (hx : S r = 0) : TR prog 1 (cfg (.run pc) S 0 out) (cfg (.run z) S 0 out) := by
  apply Steps.cons ?_ (Steps.nil _)
  simp [program,h,cfg,jump,setA,emptyA,blankVars,hx]
theorem goto_step (pc n : P) (h : prog pc = .goto n) (S : R → Nat) (out : List Sym) :
    TR prog 1 (cfg (.run pc) S 0 out) (cfg (.run n) S 0 out) := by
  exact Steps.cons (by simp [program,h,cfg,jump]) (Steps.nil _)
theorem fence_step (pc n : P) (h : prog pc = .fence n) (S : R → Nat) (out : List Sym) :
    TR prog 1 (cfg (.run pc) S 0 out) (cfg (.run n) S 0 (.fence::out)) := by
  exact Steps.cons (by simp [program,h,cfg,jump]) (Steps.nil _)

theorem add_one (src dst : R) (n : P) (S : R → Nat) (s x : Nat) (out : List Sym) (hx : S src = x+1) (hne : src ≠ dst) :
    Turing.TM2.step (program prog) (cfg (.addDrain src dst n) S s out) =
      some (cfg (.addDrain src dst n) (Function.update (Function.update S src x) dst (S dst+1)) (s+1) out) := by
  simp [program,cfg,jump,setA,emptyA,blankVars,hx,← List.replicate_succ,Function.update,Ne.symm hne]
theorem add_zero (src dst : R) (n : P) (S : R → Nat) (s : Nat) (out : List Sym) (h : S src = 0) :
    Turing.TM2.step (program prog) (cfg (.addDrain src dst n) S s out) =
      some (cfg (.addRestore src n) S s out) := by simp [program,cfg,jump,setA,emptyA,blankVars,h]

theorem restore_one (emit : Bool) (src : R) (n : P) (S : R → Nat) (s : Nat) (out : List Sym) :
    Turing.TM2.step (program prog) (cfg (if emit then .emitRestore src n else .addRestore src n) S (s+1) out) =
      some (cfg (if emit then .emitRestore src n else .addRestore src n) (Function.update S src (S src+1)) s out) := by
  cases emit <;> simp [program,cfg,jump,move,setA,emptyA,blankVars,← List.replicate_succ]

theorem restore_zero (emit : Bool) (src : R) (n : P) (S : R → Nat) (out : List Sym) :
    Turing.TM2.step (program prog) (cfg (if emit then .emitRestore src n else .addRestore src n) S 0 out) =
      some (cfg (.run n) S 0 (if emit then .zero::out else out)) := by
  cases emit <;> simp [program,cfg,jump,setA,emptyA,blankVars]

theorem restore_run (emit : Bool) (src : R) (n : P) (S : R → Nat) (s : Nat) (out : List Sym) :
    TR prog (s+1) (cfg (if emit then .emitRestore src n else .addRestore src n) S s out)
      (cfg (.run n) (Function.update S src (S src+s)) 0 (if emit then .zero::out else out)) := by
  induction s generalizing S with
  | zero => simpa [Function.update_eq_self] using Steps.cons (restore_zero prog emit src n S out) (Steps.nil _)
  | succ s ih =>
    have H := Steps.cons (restore_one prog emit src n S s out) (ih (Function.update S src (S src+1)))
    simpa [Function.update_idem,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem emit_one (src : R) (n : P) (S : R → Nat) (s x : Nat) (out : List Sym) (hx : S src = x+1) :
    Turing.TM2.step (program prog) (cfg (.emitDrain src n) S s out) =
      some (cfg (.emitDrain src n) (Function.update S src x) (s+1) (.one::out)) := by
  simp [program,cfg,jump,setA,emptyA,blankVars,hx,← List.replicate_succ]
theorem emit_zero (src : R) (n : P) (S : R → Nat) (s : Nat) (out : List Sym) (h : S src = 0) :
    Turing.TM2.step (program prog) (cfg (.emitDrain src n) S s out) =
      some (cfg (.emitRestore src n) S s out) := by simp [program,cfg,jump,setA,emptyA,blankVars,h]

theorem emit_drain (src : R) (n : P) (S : R → Nat) (x s : Nat) (out : List Sym) (hx : S src = x) :
    TR prog (x+1) (cfg (.emitDrain src n) S s out)
      (cfg (.emitRestore src n) (Function.update S src 0) (s+x) (List.replicate x .one++out)) := by
  induction x generalizing S s out with
  | zero =>
    have e : Function.update S src 0 = S := by rw [← hx,Function.update_eq_self]
    simpa [e] using Steps.cons (emit_zero prog src n S s out hx) (Steps.nil _)
  | succ x ih =>
    have H := Steps.cons (emit_one prog src n S s x out hx)
      (ih (Function.update S src x) (s+1) (.one::out) (by simp))
    simpa [Function.update_idem,List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem emit_run (pc : P) (src : R) (n : P) (h : prog pc = .emit src n) (S : R → Nat) (out : List Sym) :
    TR prog (2*S src+3) (cfg (.run pc) S 0 out)
      (cfg (.run n) S 0 (.zero::List.replicate (S src) .one++out)) := by
  have E : Turing.TM2.step (program prog) (cfg (.run pc) S 0 out) =
      some (cfg (.emitDrain src n) S 0 out) := by simp [program,h,cfg,jump]
  have A := Steps.cons E (emit_drain prog src n S (S src) 0 out rfl)
  simp only [Nat.zero_add] at A
  have B := restore_run prog true src n (Function.update S src 0) (S src) (List.replicate (S src) .one++out)
  simp only [ite_true,Function.update_self,Nat.zero_add,Function.update_idem,Function.update_eq_self] at B
  have C := A.thenDo B
  convert C using 1 <;> first | rfl | omega

theorem add_drain (src dst : R) (n : P) (S : R → Nat) (x s : Nat) (out : List Sym)
    (hx : S src = x) (hne : src ≠ dst) :
    TR prog (x+1) (cfg (.addDrain src dst n) S s out)
      (cfg (.addRestore src n) (Function.update (Function.update S src 0) dst (S dst+x)) (s+x) out) := by
  induction x generalizing S s with
  | zero =>
    have e : Function.update S src 0 = S := by rw [← hx,Function.update_eq_self]
    simpa [e,Function.update_eq_self] using Steps.cons (add_zero prog src dst n S s out hx) (Steps.nil _)
  | succ x ih =>
    let S' := Function.update (Function.update S src x) dst (S dst+1)
    have hsrc : S' src = x := by simp [S',hne]
    have H := Steps.cons (add_one prog src dst n S s x out hx hne) (ih S' (s+1) hsrc)
    have E : Function.update (Function.update S' src 0) dst (S' dst+x) =
        Function.update (Function.update S src 0) dst (S dst+(x+1)) := by
      funext r
      by_cases h1 : r=src
      · subst r; simp [S',hne]
      · by_cases h2 : r=dst
        · subst r; simp [S']; omega
        · simp [S',Function.update,h1,h2]
    rw [E] at H
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem add_run (pc : P) (src dst : R) (n : P) (h : prog pc = .addCopy src dst n) (hne : src ≠ dst)
    (S : R → Nat) (out : List Sym) :
    TR prog (2*S src+3) (cfg (.run pc) S 0 out)
      (cfg (.run n) (Function.update S dst (S dst+S src)) 0 out) := by
  have E : Turing.TM2.step (program prog) (cfg (.run pc) S 0 out) =
      some (cfg (.addDrain src dst n) S 0 out) := by simp [program,h,cfg,jump]
  have A := Steps.cons E (add_drain prog src dst n S (S src) 0 out rfl hne)
  simp only [Nat.zero_add] at A
  let S' := Function.update (Function.update S src 0) dst (S dst+S src)
  have hs : S' src = 0 := by simp [S',hne]
  have B := restore_run prog false src n S' (S src) out
  simp only [Bool.false_eq_true,ite_false,hs,Nat.zero_add] at B
  have e : Function.update S' src (S src) = Function.update S dst (S dst+S src) := by
    funext r
    by_cases h1 : r=src
    · subst r; simp [S',hne]
    · by_cases h2 : r=dst
      · subst r; simp [S',Ne.symm hne]
      · simp [S',Function.update,h1,h2]
  rw [e] at B
  have C := A.thenDo B
  convert C using 1
  omega

theorem clear_one (r : R) (n : P) (S : R → Nat) (x : Nat) (out : List Sym) (h : S r = x+1) :
    Turing.TM2.step (program prog) (cfg (.clear r n) S 0 out) =
      some (cfg (.clear r n) (Function.update S r x) 0 out) := by
  simp [program,cfg,jump,setA,emptyA,blankVars,h]
theorem clear_zero (r : R) (n : P) (S : R → Nat) (out : List Sym) (h : S r = 0) :
    Turing.TM2.step (program prog) (cfg (.clear r n) S 0 out) =
      some (cfg (.run n) S 0 out) := by simp [program,cfg,jump,setA,emptyA,blankVars,h]
theorem clear_internal (r : R) (n : P) (S : R → Nat) (x : Nat) (out : List Sym) (h : S r=x) :
    TR prog (x+1) (cfg (.clear r n) S 0 out) (cfg (.run n) (Function.update S r 0) 0 out) := by
  induction x generalizing S with
  | zero =>
    have e : Function.update S r 0 = S := by rw [← h,Function.update_eq_self]
    simpa [e] using Steps.cons (clear_zero prog r n S out h) (Steps.nil _)
  | succ x ih =>
    simpa [Function.update_idem] using Steps.cons (clear_one prog r n S x out h)
      (ih (Function.update S r x) (by simp))
theorem clear_run (pc : P) (r : R) (n : P) (h : prog pc=.clear r n) (S : R → Nat) (out : List Sym) :
    TR prog (S r+2) (cfg (.run pc) S 0 out) (cfg (.run n) (Function.update S r 0) 0 out) := by
  exact Steps.cons (by simp [program,h,cfg,jump]) (clear_internal prog r n S (S r) out rfl)

#print axioms emit_run
#print axioms add_run
#print axioms clear_run
end ViramelisII.UnaryProgramTM2
