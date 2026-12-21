module
public import Viramelis_II_RecordOrderTM2

@[expose] public section
namespace ViramelisII.WireRankPrepTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2
open WireRanksTM2 (R regs)

inductive P | copyHigh | copyBase | check | decCount | done | bad
noncomputable instance : Fintype P := derive_fintype% P
def prog : P → Instruction R P
 | .copyHigh => .addCopy .high .count .copyBase
 | .copyBase => .addCopy .base .low .check
 | .check => .dec .low .decCount .done
 | .decCount => .dec .count .check .bad
 | .done | .bad => .halt
theorem subtract (b c h l : Nat) (out : List Sym) (hl : l≤c) :
    TR prog (2*l+1)
      (cfg (.run .check) (regs b c h l) 0 out)
      (cfg (.run .done) (regs b (c-l) h 0) 0 out) := by
  induction l generalizing c with
  | zero => exact dec_zero prog .check .low .decCount .done rfl _ out rfl
  | succ l ih =>
    have A := dec_pos prog .check .low .decCount .done rfl (regs b c h (l+1)) out l rfl
    have hc : c=(c-1)+1 := by omega
    have B := dec_pos prog .decCount .count .check .bad rfl (regs b c h l) out (c-1) hc
    simp at A B
    have H := (A.thenDo B).thenDo (ih (c-1) (by omega))
    rw [show c-1-l=c-(l+1) by omega] at H
    convert H using 1
    omega

theorem prep_run (b k : Nat) (out : List Sym) :
    TR prog (2*(b+k)+4*b+7)
      (cfg (.run .copyHigh) (regs b 0 (b+k) 0) 0 out)
      (cfg (.run .done) (regs b k (b+k) 0) 0 out) := by
  have A := add_run prog .copyHigh .high .count .copyBase rfl (by decide)
    (regs b 0 (b+k) 0) out
  have C := add_run prog .copyBase .base .low .check rfl (by decide)
    (regs b (b+k) (b+k) 0) out
  simp at A C
  have H := subtract b (b+k) (b+k) b out (by omega)
  simp at H
  have F := (A.thenDo C).thenDo H
  convert F using 1
  omega
#print axioms prep_run
end ViramelisII.WireRankPrepTM2
