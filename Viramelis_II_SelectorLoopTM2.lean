module
public import Viramelis_II_UnaryProgramTM2
public import Viramelis_II_NumericMarksDirect
public import Viramelis_II_GateEmitTM2

@[expose] public section
namespace ViramelisII.SelectorLoopTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceWireRanks (NumericGate)
open GateEmitTM2 (rfield gateAcc accumulation)
open UnaryProgramTM2

inductive R | remaining | cond | next | yes | prev
  deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
inductive P | check | emitOut | emitCond | emitYes | emitNo | fence | clearPrev | copyNext | incNext | clearYes | decCond | decRem | halt
noncomputable instance : Fintype P := derive_fintype% P

def prog : P → Instruction R P
  | .check => .test .remaining .emitOut .halt
  | .emitOut => .emit .next .emitCond
  | .emitCond => .emit .cond .emitYes
  | .emitYes => .emit .yes .emitNo
  | .emitNo => .emit .prev .fence
  | .fence => .fence .clearPrev
  | .clearPrev => .clear .prev .copyNext
  | .copyNext => .addCopy .next .prev .incNext
  | .incNext => .inc .next .clearYes
  | .clearYes => .clear .yes .decCond
  | .decCond => .dec .cond .decRem .decRem
  | .decRem => .dec .remaining .check .halt
  | .halt => .halt

def regs (rem cond next yes prev : Nat) : R → Nat
  | .remaining => rem
  | .cond => cond
  | .next => next
  | .yes => yes
  | .prev => prev

@[simp] theorem regs_rem (r c n y p : Nat) : regs r c n y p .remaining = r := rfl
@[simp] theorem regs_cond (r c n y p : Nat) : regs r c n y p .cond = c := rfl
@[simp] theorem regs_next (r c n y p : Nat) : regs r c n y p .next = n := rfl
@[simp] theorem regs_yes (r c n y p : Nat) : regs r c n y p .yes = y := rfl
@[simp] theorem regs_prev (r c n y p : Nat) : regs r c n y p .prev = p := rfl
@[simp] theorem upd_rem (r c n y p x : Nat) :
    Function.update (regs r c n y p) .remaining x = regs x c n y p := by funext i; cases i <;> rfl
@[simp] theorem upd_cond (r c n y p x : Nat) :
    Function.update (regs r c n y p) .cond x = regs r x n y p := by funext i; cases i <;> rfl
@[simp] theorem upd_next (r c n y p x : Nat) :
    Function.update (regs r c n y p) .next x = regs r c x y p := by funext i; cases i <;> rfl
@[simp] theorem upd_yes (r c n y p x : Nat) :
    Function.update (regs r c n y p) .yes x = regs r c n x p := by funext i; cases i <;> rfl
@[simp] theorem upd_prev (r c n y p x : Nat) :
    Function.update (regs r c n y p) .prev x = regs r c n y x := by funext i; cases i <;> rfl

def Cfg (pc : P) (r c n y p : Nat) (out : List Sym) : UnaryProgramTM2.Cfg R P :=
  cfg (.run pc) (regs r c n y p) 0 out

theorem decCond_run (r c n p : Nat) (out : List Sym) :
    TR prog 1 (Cfg .decCond r c n 0 p out) (Cfg .decRem r (c-1) n 0 p out) := by
  cases c with
  | zero => exact dec_zero prog .decCond .cond .decRem .decRem rfl _ _ rfl
  | succ c => simpa [Cfg] using dec_pos prog .decCond .cond .decRem .decRem rfl (regs r (c+1) n 0 p) out c rfl

theorem one_gate (r c n y p : Nat) (out : List Sym) :
    TR prog (4*n+2*c+3*y+3*p+24)
      (Cfg .check (r+1) c n y p out)
      (Cfg .check r (c-1) (n+1) 0 n (gateAcc ⟨n,c,y,p⟩ out)) := by
  let S := regs (r+1) c n y p
  let a := rfield n out
  let b := rfield c a
  let cc := rfield y b
  let d := rfield p cc
  let o := .fence::d
  have A := test_pos prog .check .remaining .emitOut .halt rfl S out r rfl
  have B := emit_run prog .emitOut .next .emitCond rfl S out
  have C := emit_run prog .emitCond .cond .emitYes rfl S a
  have D := emit_run prog .emitYes .yes .emitNo rfl S b
  have E := emit_run prog .emitNo .prev .fence rfl S cc
  have F := fence_step prog .fence .clearPrev rfl S d
  have G := clear_run prog .clearPrev .prev .copyNext rfl S o
  have H := add_run prog .copyNext .next .prev .incNext rfl (by decide)
    (regs (r+1) c n y 0) o
  have I := inc_step prog .incNext .next .clearYes rfl (regs (r+1) c n y n) o
  have J := clear_run prog .clearYes .yes .decCond rfl (regs (r+1) c (n+1) y n) o
  have K := decCond_run (r+1) c (n+1) n o
  have L := dec_pos prog .decRem .remaining .check .halt rfl (regs (r+1) (c-1) (n+1) 0 n) o r rfl
  simp only [S,regs_next,regs_cond,regs_yes,regs_prev,upd_prev,upd_next,upd_yes,upd_rem,Nat.zero_add] at B C D E G H I J L
  have M := ((((((((((A.thenDo B).thenDo C).thenDo D).thenDo E).thenDo F).thenDo G).thenDo H).thenDo I).thenDo J).thenDo K).thenDo L
  convert M using 1 <;> first | rfl | omega

def loopGates : Nat → Nat → Nat → Nat → Nat → List NumericGate
  | 0,_,_,_,_ => []
  | r+1,c,n,y,p => ⟨n,c,y,p⟩::loopGates r (c-1) (n+1) 0 n

def finalRegs (r c n y p : Nat) : R → Nat :=
  regs 0 (c-r) (n+r) (if r=0 then y else 0) (if r=0 then p else n+r-1)

theorem finalRegs_succ (r c n y p : Nat) :
    finalRegs r (c-1) (n+1) 0 n = finalRegs (r+1) c n y p := by
  unfold finalRegs
  cases r <;> simp [Nat.sub_sub,Nat.add_comm,Nat.add_left_comm]

/-- Selector chain loop using actual standard finite unary-register
microprograms. A supplied uniform bound B controls every emitted field. -/
theorem selector_loop (r c n y p B : Nat) (out : List Sym)
    (hn : n+r ≤ B) (hc : c ≤ B) (hy : y ≤ B) (hp : p ≤ B) :
    ∃ t ≤ r*(12*B+30)+1,
      TR prog t (Cfg .check r c n y p out)
        (cfg (.run .halt) (finalRegs r c n y p) 0 (accumulation (loopGates r c n y p) out)) := by
  induction r generalizing c n y p out with
  | zero =>
    refine ⟨1,by simp,?_⟩
    simpa [Cfg,finalRegs,loopGates,accumulation] using
      test_zero prog .check .remaining .emitOut .halt rfl (regs 0 c n y p) out rfl
  | succ r ih =>
    obtain ⟨t,ht,H⟩ := ih (c-1) (n+1) 0 n (gateAcc ⟨n,c,y,p⟩ out) (by omega) (by omega) (by omega) (by omega)
    have E := (one_gate r c n y p out).thenDo H
    rw [finalRegs_succ] at E
    refine ⟨4*n+2*c+3*y+3*p+24+t,?_,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]; omega
    · exact E

def genericRow (c n y p j : Nat) : NumericGate :=
  ⟨n+j,c-j,if j=0 then y else 0,if j=0 then p else n+j-1⟩

theorem loop_rows (r c n y p : Nat) :
    loopGates r c n y p = (List.range r).map (genericRow c n y p) := by
  induction r generalizing c n y p with
  | zero => rfl
  | succ r ih =>
    rw [loopGates,List.range_succ_eq_map,List.map_cons,List.map_map,ih]
    simp only [genericRow,Nat.add_zero,Nat.sub_zero,ite_true]
    congr 1
    apply List.map_congr_left
    intro j _
    unfold genericRow
    simp
    omega

theorem selector_rows (n start i next : Nat) :
    loopGates (NumericMarksDirect.depth n i) (start+NumericMarksDirect.depth n i-1) next
      (if i<n then 1 else 0) (if i<n then 0 else 1) =
      (NumericMarksDirect.selector n start i next).gates := by
  rw [loop_rows]
  unfold NumericMarksDirect.selector
  apply List.map_congr_left
  intro j hj
  have h := List.mem_range.mp hj
  unfold genericRow NumericMarksDirect.selectorRow
  congr 1
  · omega
  · by_cases e : j=0 <;> by_cases f : i<n <;> simp [e,f]

#print axioms selector_loop
#print axioms selector_rows
end ViramelisII.SelectorLoopTM2
