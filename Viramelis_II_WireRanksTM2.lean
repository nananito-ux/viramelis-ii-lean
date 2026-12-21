module
public import Viramelis_II_StackCopyTM2

@[expose] public section
namespace ViramelisII.WireRanksTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2
open GateEmitTM2 (rfield)
open SourceWireRanks (refRanks)

inductive R | base | count | high | low
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
inductive P | highCheck | decHigh | emitHigh | lowCheck | emitLow | incLow | done | bad
noncomputable instance : Fintype P := derive_fintype% P

def prog : P → Instruction R P
 | .highCheck => .dec .count .decHigh .lowCheck
 | .decHigh => .dec .high .emitHigh .bad
 | .emitHigh => .emit .high .highCheck
 | .lowCheck => .dec .base .emitLow .done
 | .emitLow => .emit .low .incLow
 | .incLow => .inc .low .lowCheck
 | .done | .bad => .halt

def regs (b k hi lo : Nat) : R → Nat
 | .base => b
 | .count => k
 | .high => hi
 | .low => lo
@[simp] theorem base_read (b k h l : Nat) : regs b k h l .base = b := rfl
@[simp] theorem count_read (b k h l : Nat) : regs b k h l .count = k := rfl
@[simp] theorem high_read (b k h l : Nat) : regs b k h l .high = h := rfl
@[simp] theorem low_read (b k h l : Nat) : regs b k h l .low = l := rfl
@[simp] theorem upd_base (b k h l x : Nat) : Function.update (regs b k h l) .base x = regs x k h l := by funext r; cases r <;> rfl
@[simp] theorem upd_count (b k h l x : Nat) : Function.update (regs b k h l) .count x = regs b x h l := by funext r; cases r <;> rfl
@[simp] theorem upd_high (b k h l x : Nat) : Function.update (regs b k h l) .high x = regs b k x l := by funext r; cases r <;> rfl
@[simp] theorem upd_low (b k h l x : Nat) : Function.update (regs b k h l) .low x = regs b k h x := by funext r; cases r <;> rfl

def descend (b : Nat) : Nat → List Nat
 | 0 => []
 | k+1 => (b+k)::descend b k
theorem ranks_eq (b k : Nat) : descend b k ++ List.range b = refRanks b k := by
 induction k with
 | zero => rfl
 | succ k ih => simp [descend,refRanks,ih]

def accum : List Nat → List Sym → List Sym
 | [],out => out
 | x::xs,out => accum xs (rfield x out)
theorem accum_append (xs ys : List Nat) (out : List Sym) :
    accum (xs++ys) out = accum ys (accum xs out) := by
 induction xs generalizing out with
 | nil => rfl
 | cons x xs ih => exact ih (rfield x out)
theorem accum_forward (xs : List Nat) (out : List Sym) :
    accum xs out = (AllPhysicalTM2.wireInputs xs).reverse++out := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => simp [accum,ih,AllPhysicalTM2.wireInputs,AllPhysicalTM2.field,rfield,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc]

theorem high_once (b k lo : Nat) (out : List Sym) :
    TR prog (2*(b+k)+5)
      (cfg (.run .highCheck) (regs b (k+1) (b+k+1) lo) 0 out)
      (cfg (.run .highCheck) (regs b k (b+k) lo) 0 (rfield (b+k) out)) := by
  have A := dec_pos prog .highCheck .count .decHigh .lowCheck rfl (regs b (k+1) (b+k+1) lo) out k rfl
  have B := dec_pos prog .decHigh .high .emitHigh .bad rfl (regs b k (b+k+1) lo) out (b+k) rfl
  have C := emit_run prog .emitHigh .high .highCheck rfl (regs b k (b+k) lo) out
  simp at A B C
  have H := (A.thenDo B).thenDo C
  convert H using 1 <;> first | rfl | omega

theorem high_loop (b k lo W : Nat) (out : List Sym) (h : b+k≤W) :
    ∃ t≤k*(2*W+5)+1, TR prog t
      (cfg (.run .highCheck) (regs b k (b+k) lo) 0 out)
      (cfg (.run .lowCheck) (regs b 0 b lo) 0 (accum (descend b k) out)) := by
  induction k generalizing out with
  | zero => exact ⟨1,by simp,dec_zero prog .highCheck .count .decHigh .lowCheck rfl _ out rfl⟩
  | succ k ih =>
    obtain ⟨t,ht,H⟩ := ih (rfield (b+k) out) (by omega)
    have E := high_once b k lo out
    refine ⟨2*(b+k)+5+t,?_,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · exact E.thenDo H

theorem low_once (b hi lo : Nat) (out : List Sym) :
    TR prog (2*lo+5) (cfg (.run .lowCheck) (regs (b+1) 0 hi lo) 0 out)
      (cfg (.run .lowCheck) (regs b 0 hi (lo+1)) 0 (rfield lo out)) := by
  have A := dec_pos prog .lowCheck .base .emitLow .done rfl (regs (b+1) 0 hi lo) out b rfl
  have B := emit_run prog .emitLow .low .incLow rfl (regs b 0 hi lo) out
  have C := inc_step prog .incLow .low .lowCheck rfl (regs b 0 hi lo) (rfield lo out)
  simp at A B C
  have H := (A.thenDo B).thenDo C
  convert H using 1
  omega

def ascend (lo : Nat) : Nat → List Nat
 | 0 => []
 | b+1 => lo::ascend (lo+1) b
theorem ascend_eq (lo b : Nat) : ascend lo b = List.range' lo b := by
  induction b generalizing lo with
  | zero => rfl
  | succ b ih => simp [ascend,List.range'_succ,ih]

theorem low_loop (b hi lo W : Nat) (out : List Sym) (h : b+lo≤W) :
    ∃ t≤b*(2*W+5)+1, TR prog t
      (cfg (.run .lowCheck) (regs b 0 hi lo) 0 out)
      (cfg (.run .done) (regs 0 0 hi (lo+b)) 0 (accum (ascend lo b) out)) := by
  induction b generalizing lo out with
  | zero => exact ⟨1,by simp,dec_zero prog .lowCheck .base .emitLow .done rfl _ out rfl⟩
  | succ b ih =>
    obtain ⟨t,ht,H⟩ := ih (lo+1) (rfield lo out) (by omega)
    have E := low_once b hi lo out
    refine ⟨2*lo+5+t,?_,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · simpa [ascend,accum,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using E.thenDo H

theorem ranks_run (b k : Nat) (out : List Sym) :
    ∃ t≤(b+k)*(2*(b+k)+5)+2, TR prog t
      (cfg (.run .highCheck) (regs b k (b+k) 0) 0 out)
      (cfg (.run .done) (regs 0 0 b b) 0 ((AllPhysicalTM2.wireInputs (refRanks b k)).reverse++out)) := by
  obtain ⟨a,ha,A⟩ := high_loop b k 0 (b+k) out (by omega)
  obtain ⟨c,hc,C⟩ := low_loop b b 0 (b+k) (accum (descend b k) out) (by omega)
  have H := A.thenDo C
  simp only [Nat.zero_add] at H
  rw [← accum_append,ascend_eq,← List.range_eq_range',ranks_eq,accum_forward] at H
  refine ⟨a+c,?_,H⟩
  rw [Nat.add_mul]
  omega

#print axioms ranks_run
end ViramelisII.WireRanksTM2
