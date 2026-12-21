module
public import Viramelis_II_StraightLineBound

@[expose] public section
namespace ViramelisII.MarkBankPrepTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2
open StraightLineTM2

inductive R
  | sub (r : MarkSingleTM2.R)
  | left | x | depth | cond | yes | prev
  deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R

structure Counters where
  left : Nat
  x : Nat
  depth : Nat
  cond : Nat
  yes : Nat
  prev : Nat

def counters (n i : Nat) : Counters :=
  ⟨n-i,4+n+i,NumericMarksDirect.depth n i,4+NumericMarksDirect.depth n i-1,
    if i<n then 1 else 0,if i<n then 0 else 1⟩

def regs (S : MarkSingleTM2.R → Nat) (c : Counters) : R → Nat
  | .sub r => S r
  | .left => c.left
  | .x => c.x
  | .depth => c.depth
  | .cond => c.cond
  | .yes => c.yes
  | .prev => c.prev

def w (r : SelectorLoopTM2.R) : R := .sub (.work r)
def sub (r : MarkSingleTM2.R) : R := .sub r

def common : List (Op R) :=
  [.clear (w .remaining),.clear (w .cond),.clear (w .yes),.clear (w .prev),
   .clear (sub .depth),.copy .depth (sub .depth),
   .clear (sub .cond0),.copy .cond (sub .cond0),
   .clear (sub .yes0),.copy .yes (sub .yes0),
   .clear (sub .prev0),.copy .prev (sub .prev0),
   .clear (sub .markVal)]

def prepOps (b : Bool) : List (Op R) :=
  common ++ if b then
    [.copy .depth (w .remaining),.copy .cond (w .cond),.copy .yes (w .yes),
     .copy .prev (w .prev),.copy .x (sub .markVal)]
  else [.inc (w .remaining),.copy .x (w .cond),.inc (w .prev),
    .copy (w .next) (sub .markVal)]

def prepared (c : Counters) (b : Bool) (next : Nat) : MarkSingleTM2.R → Nat :=
  MarkSingleTM2.regs
    (if b then SelectorLoopTM2.regs c.depth c.cond next c.yes c.prev
     else SelectorLoopTM2.regs 1 c.x next 0 1)
    ⟨c.depth,c.cond,c.yes,c.prev,if b then c.x else next⟩

theorem prep_valid (b : Bool) : ∀ o ∈ prepOps b, Op.valid o := by
  cases b <;> simp [prepOps,common,w,sub,Op.valid]

theorem prep_exec (S : MarkSingleTM2.R → Nat) (c : Counters) (b : Bool) (out : List Sym)
    (hm : S .mode = 3) :
    (execute (prepOps b) (regs S c) out).1 =
      regs (prepared c b (S (.work .next))) c ∧
    (execute (prepOps b) (regs S c) out).2.1 = out := by
  constructor
  · funext r
    cases b <;> cases r with
    | sub r =>
      cases r with
      | work r => cases r <;> simp [prepOps,common,w,sub,execute,Op.exec,regs,prepared,MarkSingleTM2.regs,SelectorLoopTM2.regs]
      | _ => simp [prepOps,common,w,sub,execute,Op.exec,regs,prepared,MarkSingleTM2.regs,hm]
    | _ => simp [prepOps,common,w,sub,execute,Op.exec,regs]
  · cases b <;> rfl

theorem prep_budget (S : MarkSingleTM2.R → Nat) (c : Counters) (b : Bool) (out : List Sym) (B : Nat)
    (hs : ∀ r, S r ≤ B) (hx : c.x ≤ B) (hd : c.depth ≤ B)
    (hc : c.cond ≤ B) (hy : c.yes ≤ B) (hp : c.prev ≤ B) (hl : c.left ≤ B) :
    (execute (prepOps b) (regs S c) out).2.2 ≤ 2000000*(B+1) := by
  apply Nat.le_trans (execute_bound (prepOps b) (regs S c) out B ?_)
  · have H := bound_formula (prepOps b).length B
    cases b <;> (change bound _ B + 2*(B+1) = _ at H) <;>
      simp only [prepOps,common,List.length_append,List.length_cons,List.length_nil,Bool.false_eq_true,ite_false,ite_true] at H ⊢ <;>
      omega
  · intro r
    cases r <;> simp [regs,hs,hx,hd,hc,hy,hp,hl]

/-- Prepares the complete single-mark subroutine from previous work/fixed
register values and caller counters. All source counters and the allocation
counter are preserved. Each micro-operation is an actual finite TM2 trace. -/
theorem prep_run (S : MarkSingleTM2.R → Nat) (c : Counters) (b : Bool) (out : List Sym) (B : Nat)
    (hm : S .mode=3) (hs : ∀ r, S r ≤ B) (hx : c.x ≤ B) (hd : c.depth ≤ B)
    (hc : c.cond ≤ B) (hy : c.yes ≤ B) (hp : c.prev ≤ B) (hl : c.left ≤ B) :
    ∃ t ≤ 2000000*(B+1),
      TR (code (prepOps b)) t (cfg (.run ⟨0,by omega⟩) (regs S c) 0 out)
        (cfg (.run (Fin.last (prepOps b).length)) (regs (prepared c b (S (.work .next))) c) 0 out) := by
  have H := StraightLineTM2.run (prepOps b) (prep_valid b) (regs S c) out
  obtain ⟨A,C⟩ := prep_exec S c b out hm
  dsimp only at H
  rw [A,C] at H
  exact ⟨_,prep_budget S c b out B hs hx hd hc hy hp hl,H⟩

#print axioms prep_run
end ViramelisII.MarkBankPrepTM2
