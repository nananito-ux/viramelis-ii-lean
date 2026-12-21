module
public import Viramelis_II_MarkBankPrepTM2

@[expose] public section
namespace ViramelisII.MarkBankAdvanceTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2
open MarkBankPrepTM2

inductive P | check | test | incX | incD | incC | lastX | clearY | incP | next | done
noncomputable instance : Fintype P := derive_fintype% P
def prog : P → Instruction R P
  | .check => .dec .left .test .done
  | .test => .test .left .incX .lastX
  | .incX => .inc .x .incD
  | .incD => .inc .depth .incC
  | .incC => .inc .cond .next
  | .lastX => .inc .x .clearY
  | .clearY => .clear .yes .incP
  | .incP => .inc .prev .next
  | .next | .done => .halt

def cLeft (c : Counters) (x : Nat) : Counters := {c with left := x}
def cX (c : Counters) (x : Nat) : Counters := {c with x := x}
def cDepth (c : Counters) (x : Nat) : Counters := {c with depth := x}
def cCond (c : Counters) (x : Nat) : Counters := {c with cond := x}
def cYes (c : Counters) (x : Nat) : Counters := {c with yes := x}
def cPrev (c : Counters) (x : Nat) : Counters := {c with prev := x}
@[simp] theorem upd_left (S : MarkSingleTM2.R → Nat) (c : Counters) (x : Nat) :
    Function.update (regs S c) .left x = regs S (cLeft c x) := by funext r; cases r <;> rfl
@[simp] theorem upd_x (S : MarkSingleTM2.R → Nat) (c : Counters) (x : Nat) :
    Function.update (regs S c) .x x = regs S (cX c x) := by funext r; cases r <;> rfl
@[simp] theorem upd_depth (S : MarkSingleTM2.R → Nat) (c : Counters) (x : Nat) :
    Function.update (regs S c) .depth x = regs S (cDepth c x) := by funext r; cases r <;> rfl
@[simp] theorem upd_cond (S : MarkSingleTM2.R → Nat) (c : Counters) (x : Nat) :
    Function.update (regs S c) .cond x = regs S (cCond c x) := by funext r; cases r <;> rfl
@[simp] theorem upd_yes (S : MarkSingleTM2.R → Nat) (c : Counters) (x : Nat) :
    Function.update (regs S c) .yes x = regs S (cYes c x) := by funext r; cases r <;> rfl
@[simp] theorem upd_prev (S : MarkSingleTM2.R → Nat) (c : Counters) (x : Nat) :
    Function.update (regs S c) .prev x = regs S (cPrev c x) := by funext r; cases r <;> rfl

theorem advance_done (n : Nat) (S : MarkSingleTM2.R → Nat) (out : List Sym) :
    TR prog 1 (cfg (.run .check) (regs S (counters n n)) 0 out)
      (cfg (.run .done) (regs S (counters n n)) 0 out) :=
  dec_zero prog .check .left .test .done rfl _ out (by simp [regs,counters])

theorem advance_normal (n i : Nat) (h : i+1<n) (S : MarkSingleTM2.R → Nat) (out : List Sym) :
    TR prog 5 (cfg (.run .check) (regs S (counters n i)) 0 out)
      (cfg (.run .next) (regs S (counters n (i+1))) 0 out) := by
  let c := counters n i
  let a := cLeft c (n-i-1)
  let b := cX a (c.x+1)
  let d := cDepth b (c.depth+1)
  let e := cCond d (c.cond+1)
  have A := dec_pos prog .check .left .test .done rfl (regs S c) out (n-i-1) (by simp [regs,c,counters]; omega)
  have B := test_pos prog .test .left .incX .lastX rfl (regs S a) out (n-i-2) (by simp [regs,a,cLeft]; omega)
  have C := inc_step prog .incX .x .incD rfl (regs S a) out
  have D := inc_step prog .incD .depth .incC rfl (regs S b) out
  have E := inc_step prog .incC .cond .next rfl (regs S d) out
  simp only [upd_left] at A
  rw [upd_x] at C
  rw [upd_depth] at D
  rw [upd_cond] at E
  change TR prog 1 (cfg (.run .incX) (regs S a) 0 out) (cfg (.run .incD) (regs S b) 0 out) at C
  change TR prog 1 (cfg (.run .incD) (regs S b) 0 out) (cfg (.run .incC) (regs S d) 0 out) at D
  change TR prog 1 (cfg (.run .incC) (regs S d) 0 out) (cfg (.run .next) (regs S e) 0 out) at E
  have H := (((A.thenDo B).thenDo C).thenDo D).thenDo E
  have he : e = counters n (i+1) := by
    simp [e,d,b,a,c,cLeft,cX,cDepth,cCond,counters,NumericMarksDirect.depth, Nat.min_eq_left (show i+1≤n by omega), Nat.min_eq_left (show i+1+1≤n by omega),show i<n by omega,h]
    omega
  rw [he] at H
  exact H

theorem advance_last (n i : Nat) (h : i+1=n) (S : MarkSingleTM2.R → Nat) (out : List Sym) :
    TR prog 7 (cfg (.run .check) (regs S (counters n i)) 0 out)
      (cfg (.run .next) (regs S (counters n (i+1))) 0 out) := by
  let c := counters n i
  let a := cLeft c 0
  let b := cX a (c.x+1)
  let d := cYes b 0
  let e := cPrev d 1
  have A := dec_pos prog .check .left .test .done rfl (regs S c) out 0 (by simp [regs,c,counters]; omega)
  have B := test_zero prog .test .left .incX .lastX rfl (regs S a) out rfl
  have C := inc_step prog .lastX .x .clearY rfl (regs S a) out
  have D := clear_run prog .clearY .yes .incP rfl (regs S b) out
  have E := inc_step prog .incP .prev .next rfl (regs S d) out
  simp only [upd_left] at A
  rw [upd_x] at C
  change TR prog 1 (cfg (.run .lastX) (regs S a) 0 out) (cfg (.run .clearY) (regs S b) 0 out) at C
  have hy : regs S b .yes = 1 := by simp [regs,b,a,c,cX,cLeft,counters,show i<n by omega]
  rw [hy,upd_yes] at D
  change TR prog 3 (cfg (.run .clearY) (regs S b) 0 out) (cfg (.run .incP) (regs S d) 0 out) at D
  have hp : regs S d .prev = 0 := by simp [regs,d,b,a,c,cYes,cX,cLeft,counters,show i<n by omega]
  rw [hp,upd_prev] at E
  change TR prog 1 (cfg (.run .incP) (regs S d) 0 out) (cfg (.run .next) (regs S e) 0 out) at E
  have H := (((A.thenDo B).thenDo C).thenDo D).thenDo E
  have he : e = counters n (i+1) := by
    subst n
    simp [e,d,b,a,c,cLeft,cX,cYes,cPrev,counters,NumericMarksDirect.depth]
    omega
  rw [he] at H
  exact H

#print axioms advance_normal
#print axioms advance_last
#print axioms advance_done
end ViramelisII.MarkBankAdvanceTM2
