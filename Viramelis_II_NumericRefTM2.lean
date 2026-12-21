module
public import Viramelis_II_SourceWireRanks
public import Viramelis_II_TM2Bridge

@[expose] public section
namespace ViramelisII.NumericRefTM2
open FieldMachine (Sym)
open TM2Bridge (Idx Vars blankVars Stacks setTemp)
open Controller (Slot Steps)
open Turing.TM2.Stmt
open SourceWireRanks (numericRef)

inductive Label
  | scan
  | excess
  | emitRest
  | restoreK (withBase : Bool)
  | emitBase
  | restoreBase
  | emitZero
  | done
  | bad
  deriving DecidableEq

noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def baseStack : Idx := .tape .vertices true
def kStack : Idx := .tape .count true
def scratchStack : Idx := .tape .a true
def outStack : Idx := .tape .root true

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def one (v : Vars) : Bool := decide (v.temp = Sym.one)
def zero (v : Vars) : Bool := decide (v.temp = Sym.zero)
def blank (v : Vars) : Bool := decide (v.temp = Sym.blank)
def pushMark (k : Idx) (t : Stmt) : Stmt := push k (fun _ => .one) t
def moveMark (src dst : Idx) (t : Stmt) : Stmt := pop src setTemp (pushMark dst t)

/-- Numeric conversion of one newest-first reference. All counts are
unary stacks. Output is prepended in reverse order to the output stack.
The base/count words are restored exactly. -/
def program : Label → Stmt
  | .scan =>
    pop .io setTemp (branch one
      (peek kStack setTemp (branch blank (pushMark outStack (jump .excess))
        (moveMark kStack scratchStack (jump .scan))))
      (branch zero (peek kStack setTemp (branch blank (jump (.restoreK false))
        (moveMark kStack scratchStack (jump .emitRest)))) (jump .bad)))
  | .excess => pop .io setTemp (branch one (pushMark outStack (jump .excess))
      (branch zero (jump (.restoreK false)) (jump .bad)))
  | .emitRest => peek kStack setTemp (branch blank (jump (.restoreK true))
      (moveMark kStack scratchStack (pushMark outStack (jump .emitRest))))
  | .restoreK withBase => peek scratchStack setTemp (branch blank
      (jump (if withBase then .emitBase else .emitZero))
      (moveMark scratchStack kStack (jump (.restoreK withBase))))
  | .emitBase => peek baseStack setTemp (branch blank (jump .restoreBase)
      (moveMark baseStack scratchStack (pushMark outStack (jump .emitBase))))
  | .restoreBase => peek scratchStack setTemp (branch blank (jump .emitZero)
      (moveMark scratchStack baseStack (jump .restoreBase)))
  | .emitZero => push outStack (fun _ => .zero) (jump .done)
  | .done | .bad => .halt

def mem (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) : Stacks
  | .io => tail
  | .tape .vertices true => List.replicate base .one
  | .tape .count true => List.replicate k .one
  | .tape .a true => List.replicate scratch .one
  | .tape .root true => acc
  | i => frame i

def cfg (q : Label) (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) : Cfg :=
    ⟨some q,blankVars,mem tail base k scratch acc frame⟩

theorem mem_io (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    mem tail base k scratch acc frame .io = tail := rfl
theorem mem_base (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    mem tail base k scratch acc frame baseStack = List.replicate base .one := rfl
theorem mem_k (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    mem tail base k scratch acc frame kStack = List.replicate k .one := rfl
theorem mem_scratch (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    mem tail base k scratch acc frame scratchStack = List.replicate scratch .one := rfl
theorem mem_out (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    mem tail base k scratch acc frame outStack = acc := rfl

theorem mem_upd_io (tail next : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Function.update (mem tail base k scratch acc frame) .io next = mem next base k scratch acc frame := by
  funext i; cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl
theorem mem_upd_base (tail : List Sym) (base k scratch next : Nat) (acc : List Sym) (frame : Stacks) :
    Function.update (mem tail base k scratch acc frame) baseStack (List.replicate next .one) =
      mem tail next k scratch acc frame := by
  funext i; cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl
theorem mem_upd_k (tail : List Sym) (base k scratch next : Nat) (acc : List Sym) (frame : Stacks) :
    Function.update (mem tail base k scratch acc frame) kStack (List.replicate next .one) =
      mem tail base next scratch acc frame := by
  funext i; cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl
theorem mem_upd_scratch (tail : List Sym) (base k scratch next : Nat) (acc : List Sym) (frame : Stacks) :
    Function.update (mem tail base k scratch acc frame) scratchStack (List.replicate next .one) =
      mem tail base k next acc frame := by
  funext i; cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl
theorem mem_upd_out (tail : List Sym) (base k scratch : Nat) (acc next : List Sym) (frame : Stacks) :
    Function.update (mem tail base k scratch acc frame) outStack next =
      mem tail base k scratch next frame := by
  funext i; cases i with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

@[simp] theorem head_marks (n : Nat) :
    (List.replicate (n+1) Sym.one).head?.getD Sym.blank = Sym.one := rfl

theorem scan_one (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .scan (.one::tail) base (k+1) scratch acc frame) =
      some (cfg .scan tail base k (scratch+1) acc frame) := by
  simp [program,cfg,jump,one,blank,setTemp,pushMark,moveMark,mem_io,mem_k,mem_scratch,
    mem_upd_io,mem_upd_k,mem_upd_scratch,← List.replicate_succ]

theorem scan_exhaust (tail : List Sym) (base scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .scan (.one::tail) base 0 scratch acc frame) =
      some (cfg .excess tail base 0 scratch (.one::acc) frame) := by
  simp [program,cfg,jump,one,blank,setTemp,pushMark,mem_io,mem_k,mem_out,mem_upd_io,mem_upd_out]

theorem scan_zero_pos (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .scan (.zero::tail) base (k+1) scratch acc frame) =
      some (cfg .emitRest tail base k (scratch+1) acc frame) := by
  simp [program,cfg,jump,one,zero,blank,setTemp,pushMark,moveMark,mem_io,mem_k,mem_scratch,
    mem_upd_io,mem_upd_k,mem_upd_scratch,← List.replicate_succ]

theorem scan_zero_neg (tail : List Sym) (base scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .scan (.zero::tail) base 0 scratch acc frame) =
      some (cfg (.restoreK false) tail base 0 scratch acc frame) := by
  simp [program,cfg,jump,one,zero,blank,setTemp,mem_io,mem_k,mem_upd_io]

theorem excess_one (tail : List Sym) (base scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .excess (.one::tail) base 0 scratch acc frame) =
      some (cfg .excess tail base 0 scratch (.one::acc) frame) := by
  simp [program,cfg,jump,one,setTemp,pushMark,mem_io,mem_out,mem_upd_io,mem_upd_out]

theorem excess_zero (tail : List Sym) (base scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .excess (.zero::tail) base 0 scratch acc frame) =
      some (cfg (.restoreK false) tail base 0 scratch acc frame) := by
  simp [program,cfg,jump,one,zero,setTemp,mem_io,mem_upd_io]

theorem emitRest_one (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .emitRest tail base (k+1) scratch acc frame) =
      some (cfg .emitRest tail base k (scratch+1) (.one::acc) frame) := by
  simp [program,cfg,jump,blank,setTemp,pushMark,moveMark,mem_k,mem_scratch,mem_out,
    mem_upd_k,mem_upd_scratch,mem_upd_out,← List.replicate_succ]

theorem emitRest_zero (tail : List Sym) (base scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .emitRest tail base 0 scratch acc frame) =
      some (cfg (.restoreK true) tail base 0 scratch acc frame) := by
  simp [program,cfg,jump,blank,setTemp,mem_k]

theorem restoreK_one (withBase : Bool) (tail : List Sym) (base k scratch : Nat)
    (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg (.restoreK withBase) tail base k (scratch+1) acc frame) =
      some (cfg (.restoreK withBase) tail base (k+1) scratch acc frame) := by
  simp [program,cfg,jump,blank,setTemp,pushMark,moveMark,mem_k,mem_scratch,mem_upd_k,
    mem_upd_scratch,← List.replicate_succ]

theorem restoreK_zero (withBase : Bool) (tail : List Sym) (base k : Nat) (acc : List Sym)
    (frame : Stacks) :
    Turing.TM2.step program (cfg (.restoreK withBase) tail base k 0 acc frame) =
      some (cfg (if withBase then .emitBase else .emitZero) tail base k 0 acc frame) := by
  simp [program,cfg,jump,blank,setTemp,mem_scratch]

theorem emitBase_one (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .emitBase tail (base+1) k scratch acc frame) =
      some (cfg .emitBase tail base k (scratch+1) (.one::acc) frame) := by
  simp [program,cfg,jump,blank,setTemp,pushMark,moveMark,mem_base,mem_scratch,mem_out,
    mem_upd_base,mem_upd_scratch,mem_upd_out,← List.replicate_succ]

theorem emitBase_zero (tail : List Sym) (k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .emitBase tail 0 k scratch acc frame) =
      some (cfg .restoreBase tail 0 k scratch acc frame) := by
  simp [program,cfg,jump,blank,setTemp,mem_base]

theorem restoreBase_one (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .restoreBase tail base k (scratch+1) acc frame) =
      some (cfg .restoreBase tail (base+1) k scratch acc frame) := by
  simp [program,cfg,jump,blank,setTemp,pushMark,moveMark,mem_base,mem_scratch,mem_upd_base,
    mem_upd_scratch,← List.replicate_succ]

theorem restoreBase_zero (tail : List Sym) (base k : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .restoreBase tail base k 0 acc frame) =
      some (cfg .emitZero tail base k 0 acc frame) := by
  simp [program,cfg,jump,blank,setTemp,mem_scratch]

theorem emitZero_step (tail : List Sym) (base k : Nat) (acc : List Sym) (frame : Stacks) :
    Turing.TM2.step program (cfg .emitZero tail base k 0 acc frame) =
      some (cfg .done tail base k 0 (.zero::acc) frame) := by
  simp [program,cfg,jump,mem_out,mem_upd_out]

theorem scan_prefix (q base k scratch : Nat) (tail acc : List Sym) (frame : Stacks) (h : q ≤ k) :
    Steps (Turing.TM2.step program) q
      (cfg .scan (List.replicate q .one ++ tail) base k scratch acc frame)
      (cfg .scan tail base (k-q) (scratch+q) acc frame) := by
  induction q generalizing k scratch with
  | zero => simpa using Steps.nil (cfg .scan tail base k scratch acc frame)
  | succ q ih =>
    cases k with
    | zero => omega
    | succ k =>
      have p := Steps.cons (scan_one (List.replicate q .one++tail) base k scratch acc frame)
        (ih k (scratch+1) (by omega))
      simpa [List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem excess_run (q base scratch : Nat) (tail acc : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (q+1)
      (cfg .excess (List.replicate q .one ++ .zero::tail) base 0 scratch acc frame)
      (cfg (.restoreK false) tail base 0 scratch (List.replicate q .one ++ acc) frame) := by
  induction q generalizing acc with
  | zero => exact .cons (excess_zero tail base scratch acc frame) (.nil _)
  | succ q ih =>
    have p := Steps.cons (excess_one (List.replicate q .one ++ .zero::tail) base scratch acc frame)
      (ih (.one::acc))
    have e : List.replicate q Sym.one ++ Sym.one::acc = List.replicate (q+1) Sym.one ++ acc := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    rw [e] at p
    exact p

theorem rest_run (r base scratch : Nat) (tail acc : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (r+1)
      (cfg .emitRest tail base r scratch acc frame)
      (cfg (.restoreK true) tail base 0 (scratch+r) (List.replicate r .one++acc) frame) := by
  induction r generalizing scratch acc with
  | zero => exact .cons (emitRest_zero tail base scratch acc frame) (.nil _)
  | succ r ih =>
    have p := Steps.cons (emitRest_one tail base r scratch acc frame) (ih (scratch+1) (.one::acc))
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem restoreK_run (withBase : Bool) (scratch base k : Nat) (tail acc : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (scratch+1)
      (cfg (.restoreK withBase) tail base k scratch acc frame)
      (cfg (if withBase then .emitBase else .emitZero) tail base (k+scratch) 0 acc frame) := by
  induction scratch generalizing k with
  | zero => exact .cons (restoreK_zero withBase tail base k acc frame) (.nil _)
  | succ scratch ih =>
    have p := Steps.cons (restoreK_one withBase tail base k scratch acc frame) (ih (k+1))
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem emitBase_run (base k scratch : Nat) (tail acc : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (base+1)
      (cfg .emitBase tail base k scratch acc frame)
      (cfg .restoreBase tail 0 k (scratch+base) (List.replicate base .one++acc) frame) := by
  induction base generalizing scratch acc with
  | zero => exact .cons (emitBase_zero tail k scratch acc frame) (.nil _)
  | succ base ih =>
    have p := Steps.cons (emitBase_one tail base k scratch acc frame) (ih (scratch+1) (.one::acc))
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem restoreBase_run (scratch base k : Nat) (tail acc : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (scratch+1)
      (cfg .restoreBase tail base k scratch acc frame)
      (cfg .emitZero tail (base+scratch) k 0 acc frame) := by
  induction scratch generalizing base with
  | zero => exact .cons (restoreBase_zero tail base k acc frame) (.nil _)
  | succ scratch ih =>
    have p := Steps.cons (restoreBase_one tail base k scratch acc frame) (ih (base+1))
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem excess_finish (q base scratch : Nat) (tail acc : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (q+1)
      (cfg .scan (List.replicate q .one ++ .zero::tail) base 0 scratch acc frame)
      (cfg (.restoreK false) tail base 0 scratch (List.replicate q .one++acc) frame) := by
  cases q with
  | zero => exact .cons (scan_zero_neg tail base scratch acc frame) (.nil _)
  | succ q =>
    have p := Steps.cons (scan_exhaust (List.replicate q .one++ .zero::tail) base scratch acc frame)
      (excess_run q base scratch tail (.one::acc) frame)
    have e : List.replicate q Sym.one ++ Sym.one::acc = List.replicate (q+1) Sym.one ++ acc := by
      rw [List.replicate_succ',List.append_assoc]
      rfl
    rw [e] at p
    exact p

/-- A standard TM2 subroutine for the numeric reference formula. It
preserves the base/gate counts and arbitrary caller-frame stacks, and
prepends the reverse encoding of the translated reference. -/
theorem numeric_ref_run (q base k : Nat) (tail acc : List Sym) (frame : Stacks) :
    ∃ t, Steps (Turing.TM2.step program) t
      (cfg .scan (List.replicate q .one ++ .zero::tail) base k 0 acc frame)
      (cfg .done tail base k 0 (.zero::(List.replicate (numericRef base k q) .one++acc)) frame) ∧
      t ≤ 2*(q+k+base)+10 := by
  by_cases h : q < k
  · let r := k-1-q
    have e : k-q = r+1 := by dsimp [r]; omega
    have er : q+1+r = k := by dsimp [r]; omega
    have p := scan_prefix q base k 0 (.zero::tail) acc frame (by omega)
    simp only [Nat.zero_add] at p
    rw [e] at p
    have z := scan_zero_pos tail base r q acc frame
    have rest := rest_run r base (q+1) tail acc frame
    rw [er] at rest
    have restore := restoreK_run true k base 0 tail (List.replicate r .one++acc) frame
    simp only [ite_true,Nat.zero_add] at restore
    have baseP := emitBase_run base k 0 tail (List.replicate r .one++acc) frame
    simp only [Nat.zero_add] at baseP
    have baseR := restoreBase_run base 0 k tail (List.replicate base .one++(List.replicate r .one++acc)) frame
    simp only [Nat.zero_add] at baseR
    have ee := emitZero_step tail base k (List.replicate base .one++(List.replicate r .one++acc)) frame
    have path := (((((p.thenDo (.cons z (.nil _))).thenDo rest).thenDo restore).thenDo baseP).thenDo baseR).thenDo (.cons ee (.nil _))
    refine ⟨q+(0+1)+(r+1)+(k+1)+(base+1)+(base+1)+(0+1),?_,?_⟩
    · have R : numericRef base k q = base+r := by simp [numericRef,h,r]
      rw [R]
      have E : List.replicate base Sym.one ++ (List.replicate r Sym.one ++ acc) =
          List.replicate (base+r) Sym.one ++ acc := by rw [← List.append_assoc,← List.replicate_add]
      rw [E] at path
      exact path
    · dsimp [r]; omega
  · let r := q-k
    have eq : k+r = q := by dsimp [r]; omega
    have p := scan_prefix k base k 0 (List.replicate r .one++ .zero::tail) acc frame (by omega)
    simp only [Nat.sub_self,Nat.zero_add] at p
    have z := excess_finish r base k tail acc frame
    have restore := restoreK_run false k base 0 tail (List.replicate r .one++acc) frame
    simp only [Nat.zero_add] at restore
    have ee := emitZero_step tail base k (List.replicate r .one++acc) frame
    have path := ((p.thenDo z).thenDo restore).thenDo (.cons ee (.nil _))
    have enc : List.replicate k Sym.one ++ (List.replicate r .one++ .zero::tail) =
        List.replicate q .one ++ .zero::tail := by rw [← List.append_assoc,← List.replicate_add,eq]
    rw [enc] at path
    refine ⟨k+(r+1)+(k+1)+(0+1),?_,?_⟩
    · simpa [numericRef,h,r] using path
    · dsimp [r]; omega

#print axioms numeric_ref_run
#print axioms scan_prefix
#print axioms restoreBase_run
end ViramelisII.NumericRefTM2
