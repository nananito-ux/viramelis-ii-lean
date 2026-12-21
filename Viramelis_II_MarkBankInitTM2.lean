module
public import Viramelis_II_MarkBankLoopTM2

@[expose] public section
namespace ViramelisII.MarkBankInitTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2
open StraightLineTM2
open MarkBankPrepTM2 (Counters counters)

inductive R
 | total
 | bank (r : MarkBankPrepTM2.R)
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R

def regs (n : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) : R → Nat
 | .total => n
 | .bank r => MarkBankPrepTM2.regs S c r

def common : List (Op R) :=
 [.clear (.bank .left),.copy .total (.bank .left),
  .clear (.bank .x),.copy .total (.bank .x),
  .inc (.bank .x),.inc (.bank .x),.inc (.bank .x),.inc (.bank .x),
  .clear (.bank .depth),.clear (.bank .cond),
  .inc (.bank .cond),.inc (.bank .cond),.inc (.bank .cond),
  .clear (.bank .yes),.clear (.bank .prev)]
def ops (positive : Bool) : List (Op R) :=
 common ++ if positive then [.inc (.bank .depth),.inc (.bank .cond),.inc (.bank .yes)]
 else [.inc (.bank .prev)]

theorem ops_valid (positive : Bool) : ∀ o ∈ ops positive, Op.valid o := by
 cases positive <;> simp [ops,common,Op.valid]

theorem init_exec (positive : Bool) (n : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) (out : List Sym)
    (h : positive = decide (0<n)) :
    (execute (ops positive) (regs n S c) out).1 = regs n S (counters n 0) ∧
    (execute (ops positive) (regs n S c) out).2.1 = out := by
  constructor
  · funext r
    cases n with
    | zero =>
      have hp : positive=false := h
      subst positive
      cases r with
      | total => simp [ops,common,execute,Op.exec,regs,MarkBankPrepTM2.regs]
      | bank r => cases r <;> simp [ops,common,execute,Op.exec,regs,MarkBankPrepTM2.regs,counters,NumericMarksDirect.depth]
    | succ n =>
      have hp : positive=true := h
      subst positive
      cases r with
      | total => simp [ops,common,execute,Op.exec,regs,MarkBankPrepTM2.regs]
      | bank r =>
        cases r <;> simp [ops,common,execute,Op.exec,regs,MarkBankPrepTM2.regs,counters,NumericMarksDirect.depth]; omega
  · cases positive <;> rfl

theorem init_budget (positive : Bool) (n : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) (out : List Sym)
    (B : Nat) (hn : n≤B) (hs : ∀ r, S r≤B)
    (hl : c.left≤B) (hx : c.x≤B) (hd : c.depth≤B) (hc : c.cond≤B) (hy : c.yes≤B) (hp : c.prev≤B) :
 (execute (ops positive) (regs n S c) out).2.2 ≤ 2000000*(B+1) := by
  apply Nat.le_trans (execute_bound (ops positive) (regs n S c) out B ?_)
  · have H := bound_formula (ops positive).length B
    cases positive <;>
      simp only [ops,common,List.length_append,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true] at H ⊢ <;> omega
  · intro r
    cases r with
    | total => exact hn
    | bank r => cases r <;> simp [regs,MarkBankPrepTM2.regs,hs,hl,hx,hd,hc,hy,hp]

theorem init_run (positive : Bool) (n : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) (out : List Sym)
    (B : Nat) (h : positive = decide (0<n)) (hn : n≤B) (hs : ∀ r,S r≤B)
    (hl : c.left≤B) (hx : c.x≤B) (hd : c.depth≤B) (hc : c.cond≤B) (hy : c.yes≤B) (hp : c.prev≤B) :
    ∃ t ≤ 2000000*(B+1),
      TR (code (ops positive)) t (cfg (.run ⟨0,by omega⟩) (regs n S c) 0 out)
        (cfg (.run (Fin.last (ops positive).length)) (regs n S (counters n 0)) 0 out) := by
  have H := StraightLineTM2.run (ops positive) (ops_valid positive) (regs n S c) out
  obtain ⟨A,C⟩ := init_exec positive n S c out h
  dsimp only at H
  rw [A,C] at H
  exact ⟨_,init_budget positive n S c out B hn hs hl hx hd hc hy hp,H⟩

#print axioms init_run
end ViramelisII.MarkBankInitTM2
