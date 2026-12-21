module
public import Viramelis_II_SelectorLoopTM2

@[expose] public section
namespace ViramelisII.MarkSingleTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open SourceWireRanks (NumericGate)
open GateEmitTM2 (gateAcc accumulation)
open UnaryProgramTM2
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩

inductive R
  | work (r : SelectorLoopTM2.R)
  | depth | cond0 | yes0 | prev0 | markVal | mode
  deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
structure Fixed where
  depth : Nat
  cond : Nat
  yes : Nat
  prev : Nat
  markVal : Nat

def regs (S : SelectorLoopTM2.R → Nat) (f : Fixed) : R → Nat
  | .work r => S r
  | .depth => f.depth
  | .cond0 => f.cond
  | .yes0 => f.yes
  | .prev0 => f.prev
  | .markVal => f.markVal
  | .mode => 3
@[simp] theorem work_read (S : SelectorLoopTM2.R → Nat) (f : Fixed) (r : SelectorLoopTM2.R) :
    regs S f (.work r) = S r := rfl
@[simp] theorem depth_read (S : SelectorLoopTM2.R → Nat) (f : Fixed) : regs S f .depth = f.depth := rfl
@[simp] theorem cond_read (S : SelectorLoopTM2.R → Nat) (f : Fixed) : regs S f .cond0 = f.cond := rfl
@[simp] theorem yes_read (S : SelectorLoopTM2.R → Nat) (f : Fixed) : regs S f .yes0 = f.yes := rfl
@[simp] theorem prev_read (S : SelectorLoopTM2.R → Nat) (f : Fixed) : regs S f .prev0 = f.prev := rfl
@[simp] theorem val_read (S : SelectorLoopTM2.R → Nat) (f : Fixed) : regs S f .markVal = f.markVal := rfl
@[simp] theorem mode_read (S : SelectorLoopTM2.R → Nat) (f : Fixed) : regs S f .mode = 3 := rfl
@[simp] theorem upd_work (S : SelectorLoopTM2.R → Nat) (f : Fixed) (r : SelectorLoopTM2.R) (x : Nat) :
    Function.update (regs S f) (.work r) x = regs (Function.update S r x) f := by
  funext k
  cases k with
  | work k => by_cases h : k=r <;> simp [regs,Function.update,h]
  | depth | cond0 | yes0 | prev0 | markVal | mode => rfl

inductive P | clearCond | copyCond | copyRem | copyYes | clearPrev | copyPrev | prepared
  | incRem | clearCondF | copyMode | clearYesF | copyMark | finalReady
noncomputable instance : Fintype P := derive_fintype% P

def prep : P → Instruction R P
  | .clearCond => .clear (.work .cond) .copyCond
  | .copyCond => .addCopy .cond0 (.work .cond) .copyRem
  | .copyRem => .addCopy .depth (.work .remaining) .copyYes
  | .copyYes => .addCopy .yes0 (.work .yes) .clearPrev
  | .clearPrev => .clear (.work .prev) .copyPrev
  | .copyPrev => .addCopy .prev0 (.work .prev) .prepared
  | .prepared => .halt
  | .incRem => .inc (.work .remaining) .clearCondF
  | .clearCondF => .clear (.work .cond) .copyMode
  | .copyMode => .addCopy .mode (.work .cond) .clearYesF
  | .clearYesF => .clear (.work .yes) .copyMark
  | .copyMark => .addCopy .markVal (.work .yes) .finalReady
  | .finalReady => .halt

theorem prep_selector (f : Fixed) (c n p : Nat) (out : List Sym) :
    TR prep (c+p+2*(f.cond+f.depth+f.yes+f.prev)+16)
      (cfg (.run .clearCond) (regs (SelectorLoopTM2.regs 0 c n 0 p) f) 0 out)
      (cfg (.run .prepared) (regs (SelectorLoopTM2.regs f.depth f.cond n f.yes f.prev) f) 0 out) := by
  have A := clear_run prep .clearCond (.work .cond) .copyCond rfl (regs (SelectorLoopTM2.regs 0 c n 0 p) f) out
  have B := add_run prep .copyCond .cond0 (.work .cond) .copyRem rfl (by decide)
    (regs (SelectorLoopTM2.regs 0 0 n 0 p) f) out
  have C := add_run prep .copyRem .depth (.work .remaining) .copyYes rfl (by decide)
    (regs (SelectorLoopTM2.regs 0 f.cond n 0 p) f) out
  have D := add_run prep .copyYes .yes0 (.work .yes) .clearPrev rfl (by decide)
    (regs (SelectorLoopTM2.regs f.depth f.cond n 0 p) f) out
  have E := clear_run prep .clearPrev (.work .prev) .copyPrev rfl
    (regs (SelectorLoopTM2.regs f.depth f.cond n f.yes p) f) out
  have F := add_run prep .copyPrev .prev0 (.work .prev) .prepared rfl (by decide)
    (regs (SelectorLoopTM2.regs f.depth f.cond n f.yes 0) f) out
  simp at A B C D E F
  have H := ((((A.thenDo B).thenDo C).thenDo D).thenDo E).thenDo F
  convert H using 1
  omega

theorem prep_final (f : Fixed) (c n y p : Nat) (out : List Sym) :
    TR prep (c+y+2*f.markVal+17)
      (cfg (.run .incRem) (regs (SelectorLoopTM2.regs 0 c n y p) f) 0 out)
      (cfg (.run .finalReady) (regs (SelectorLoopTM2.regs 1 3 n f.markVal p) f) 0 out) := by
  have A := inc_step prep .incRem (.work .remaining) .clearCondF rfl (regs (SelectorLoopTM2.regs 0 c n y p) f) out
  have B := clear_run prep .clearCondF (.work .cond) .copyMode rfl (regs (SelectorLoopTM2.regs 1 c n y p) f) out
  have C := add_run prep .copyMode .mode (.work .cond) .clearYesF rfl (by decide) (regs (SelectorLoopTM2.regs 1 0 n y p) f) out
  have D := clear_run prep .clearYesF (.work .yes) .copyMark rfl (regs (SelectorLoopTM2.regs 1 3 n y p) f) out
  have E := add_run prep .copyMark .markVal (.work .yes) .finalReady rfl (by decide) (regs (SelectorLoopTM2.regs 1 3 n 0 p) f) out
  simp at A B C D E
  have H := (((A.thenDo B).thenDo C).thenDo D).thenDo E
  convert H using 1
  omega

def place : UnaryProgramTM2.Idx SelectorLoopTM2.R → UnaryProgramTM2.Idx R
  | .reg r => .reg (.work r)
  | .scratch => .scratch
  | .output => .output
def back : UnaryProgramTM2.Idx R → Option (UnaryProgramTM2.Idx SelectorLoopTM2.R)
  | .reg (.work r) => some (.reg r)
  | .scratch => some .scratch
  | .output => some .output
  | _ => none
def workMap : StackMap (UnaryProgramTM2.Idx SelectorLoopTM2.R) (UnaryProgramTM2.Idx R) :=
  ⟨place,back,by intro i; cases i <;> rfl,
    by intro g i h; cases g with
       | reg r => cases r <;> simp [back] at h; subst i; rfl
       | scratch | output => simp [back] at h; subst i; rfl⟩
inductive Stage | neg | select | final
noncomputable instance : Fintype Stage := derive_fintype% Stage
inductive Label
  | sel (s : Stage) (q : UnaryProgramTM2.Label SelectorLoopTM2.R SelectorLoopTM2.P)
  | prep (q : UnaryProgramTM2.Label R P)
  | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : UnaryProgramTM2.Idx R => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : UnaryProgramTM2.Idx R => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def idMap : StackMap (UnaryProgramTM2.Idx R) (UnaryProgramTM2.Idx R) :=
  ⟨id,some,by intro i; rfl,by intro g i h; simpa using h.symm⟩
def program : Label → Stmt
  | .sel .neg (.run .halt) => jump (.prep (.run .clearCond))
  | .sel .select (.run .halt) => jump (.prep (.run .incRem))
  | .sel .final (.run .halt) => jump .done
  | .sel s q => liftStmt workMap (Label.sel s) (UnaryProgramTM2.program SelectorLoopTM2.prog q)
  | .prep (.run .prepared) => jump (.sel .select (.run .check))
  | .prep (.run .finalReady) => jump (.sel .final (.run .check))
  | .prep q => liftStmt idMap Label.prep (UnaryProgramTM2.program prep q)
  | .done => .halt

def state (q : Label) (S : SelectorLoopTM2.R → Nat) (f : Fixed) (out : List Sym) : Cfg :=
    ⟨some q,blankVars,UnaryProgramTM2.mem (regs S f) 0 out⟩

theorem sel_embed (s : Stage) (q : UnaryProgramTM2.Label SelectorLoopTM2.R SelectorLoopTM2.P)
    (S : SelectorLoopTM2.R → Nat) (f : Fixed) (out : List Sym) :
    embed workMap (Label.sel s) (UnaryProgramTM2.mem (regs (fun _ => 0) f) 0 [])
      (cfg q S 0 out) = state (.sel s q) S f out := by
  unfold MachineFrame.embed UnaryProgramTM2.cfg state
  congr 1
  funext g
  cases g with
  | reg r => cases r <;> rfl
  | scratch | output => rfl
theorem prep_embed (q : UnaryProgramTM2.Label R P) (S : SelectorLoopTM2.R → Nat) (f : Fixed) (out : List Sym) :
    embed idMap Label.prep (fun _ => []) (cfg q (regs S f) 0 out) = state (.prep q) S f out := by
  rfl

theorem sel_prog (s : Stage) (q : UnaryProgramTM2.Label SelectorLoopTM2.R SelectorLoopTM2.P) :
    program (.sel s q) = liftStmt workMap (Label.sel s) (UnaryProgramTM2.program SelectorLoopTM2.prog q) ∨
      UnaryProgramTM2.program SelectorLoopTM2.prog q = .halt := by
  cases s <;> cases q with
  | run p => cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
  | _ => exact Or.inl rfl
theorem prep_prog (q : UnaryProgramTM2.Label R P) :
    program (.prep q) = liftStmt idMap Label.prep (UnaryProgramTM2.program prep q) ∨ UnaryProgramTM2.program prep q = .halt := by
  cases q with
  | run p => cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
  | _ => exact Or.inl rfl

theorem selector_stage (s : Stage) (f : Fixed) (r c n y p B : Nat) (out : List Sym)
    (hn : n+r ≤ B) (hc : c ≤ B) (hy : y ≤ B) (hp : p ≤ B) :
    ∃ t ≤ r*(12*B+30)+1, Steps (Turing.TM2.step program) t
      (state (.sel s (.run .check)) (SelectorLoopTM2.regs r c n y p) f out)
      (state (.sel s (.run .halt)) (SelectorLoopTM2.finalRegs r c n y p) f
        (accumulation (SelectorLoopTM2.loopGates r c n y p) out)) := by
  obtain ⟨t,ht,H⟩ := SelectorLoopTM2.selector_loop r c n y p B out hn hc hy hp
  have E := lift_trace workMap (Label.sel s) (UnaryProgramTM2.mem (regs (fun _ => 0) f) 0 [])
    (UnaryProgramTM2.program SelectorLoopTM2.prog) program (sel_prog s) H rfl
  simp only [SelectorLoopTM2.Cfg,sel_embed] at E
  exact ⟨t,ht,E⟩

theorem prepare_selector_stage (f : Fixed) (c n p : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (c+p+2*(f.cond+f.depth+f.yes+f.prev)+18)
      (state (.sel .neg (.run .halt)) (SelectorLoopTM2.regs 0 c n 0 p) f out)
      (state (.sel .select (.run .check)) (SelectorLoopTM2.regs f.depth f.cond n f.yes f.prev) f out) := by
  have H := prep_selector f c n p out
  have E := lift_trace idMap Label.prep (fun _ => []) (UnaryProgramTM2.program prep) program prep_prog H rfl
  simp only [prep_embed] at E
  have A : Turing.TM2.step program (state (.sel .neg (.run .halt)) (SelectorLoopTM2.regs 0 c n 0 p) f out) =
    some (state (.prep (.run .clearCond)) (SelectorLoopTM2.regs 0 c n 0 p) f out) := rfl
  have B : Turing.TM2.step program (state (.prep (.run .prepared)) (SelectorLoopTM2.regs f.depth f.cond n f.yes f.prev) f out) =
    some (state (.sel .select (.run .check)) (SelectorLoopTM2.regs f.depth f.cond n f.yes f.prev) f out) := rfl
  have F := (Steps.cons A E).thenDo (Steps.cons B (Steps.nil _))
  convert F using 1

theorem prepare_final_stage (f : Fixed) (c n y p : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (c+y+2*f.markVal+19)
      (state (.sel .select (.run .halt)) (SelectorLoopTM2.regs 0 c n y p) f out)
      (state (.sel .final (.run .check)) (SelectorLoopTM2.regs 1 3 n f.markVal p) f out) := by
  have H := prep_final f c n y p out
  have E := lift_trace idMap Label.prep (fun _ => []) (UnaryProgramTM2.program prep) program prep_prog H rfl
  simp only [prep_embed] at E
  have A : Turing.TM2.step program (state (.sel .select (.run .halt)) (SelectorLoopTM2.regs 0 c n y p) f out) =
    some (state (.prep (.run .incRem)) (SelectorLoopTM2.regs 0 c n y p) f out) := rfl
  have B : Turing.TM2.step program (state (.prep (.run .finalReady)) (SelectorLoopTM2.regs 1 3 n f.markVal p) f out) =
    some (state (.sel .final (.run .check)) (SelectorLoopTM2.regs 1 3 n f.markVal p) f out) := rfl
  have F := (Steps.cons A E).thenDo (Steps.cons B (Steps.nil _))
  convert F using 1

def fixed (n i : Nat) (b : Bool) (next : Nat) : Fixed :=
  ⟨NumericMarksDirect.depth n i,4+NumericMarksDirect.depth n i-1,
    if i<n then 1 else 0,if i<n then 0 else 1,if b then 4+n+i else next⟩

/-- Actual completed mark compiler with preloaded selector and mark-value
counters, after any negative-x gate. The bank driver must initialize those
counters and distribute output IDs; this is not yet a full bank machine. -/
theorem finish_mark (f : Fixed) (n B : Nat) (out : List Sym)
    (hn : n+f.depth+1 ≤ B) (hc : f.cond ≤ B) (hy : f.yes ≤ B) (hp : f.prev ≤ B)
    (hv : f.markVal ≤ B) (h3 : 3 ≤ B) :
    let sel := SelectorLoopTM2.loopGates f.depth f.cond n f.yes f.prev
    let final := SelectorLoopTM2.finalRegs f.depth f.cond n f.yes f.prev
    let gate : NumericGate := ⟨n+f.depth,3,f.markVal,final .prev⟩
    ∃ t ≤ (f.depth+1)*(12*B+30)+4*B+22,
      Steps (Turing.TM2.step program) t
        (state (.sel .select (.run .check)) (SelectorLoopTM2.regs f.depth f.cond n f.yes f.prev) f out)
        (state .done (SelectorLoopTM2.regs 0 2 (n+f.depth+1) 0 (n+f.depth)) f
          (gateAcc gate (accumulation sel out))) := by
  let sel := SelectorLoopTM2.loopGates f.depth f.cond n f.yes f.prev
  let final := SelectorLoopTM2.finalRegs f.depth f.cond n f.yes f.prev
  let d := accumulation sel out
  obtain ⟨a,ha,A⟩ := selector_stage .select f f.depth f.cond n f.yes f.prev B out (by omega) hc hy hp
  let c := f.cond-f.depth
  let y := if f.depth=0 then f.yes else 0
  let p := if f.depth=0 then f.prev else n+f.depth-1
  have hc' : c ≤ B := by dsimp [c]; omega
  have hy' : y ≤ B := by dsimp [y]; split <;> omega
  have hp' : p ≤ B := by dsimp [p]; split <;> omega
  have E := prepare_final_stage f c (n+f.depth) y p d
  obtain ⟨b,hb,F⟩ := selector_stage .final f 1 3 (n+f.depth) f.markVal p B d hn h3 hv hp'
  have G := (A.thenDo E).thenDo F
  have H : Turing.TM2.step program (state (.sel .final (.run .halt))
    (SelectorLoopTM2.regs 0 2 (n+f.depth+1) 0 (n+f.depth)) f
    (gateAcc ⟨n+f.depth,3,f.markVal,p⟩ d)) =
      some (state .done (SelectorLoopTM2.regs 0 2 (n+f.depth+1) 0 (n+f.depth)) f
        (gateAcc ⟨n+f.depth,3,f.markVal,p⟩ d)) := rfl
  have J := G.thenDo (Steps.cons H (Steps.nil _))
  refine ⟨a+(c+y+2*f.markVal+19)+b+(0+1),?_,?_⟩
  · rw [Nat.add_mul,Nat.one_mul]; omega
  · exact J


theorem accumulation_append (xs ys : List NumericGate) (out : List Sym) :
    accumulation (xs++ys) out = accumulation ys (accumulation xs out) := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => exact ih (gateAcc x out)

theorem selector_prev (n i next : Nat) (hi : i ≤ n) :
    SelectorLoopTM2.finalRegs (NumericMarksDirect.depth n i) (4+NumericMarksDirect.depth n i-1) next
      (if i<n then 1 else 0) (if i<n then 0 else 1) .prev =
      (NumericMarksDirect.selector n 4 i next).out := by
  unfold SelectorLoopTM2.finalRegs NumericMarksDirect.selector
  simp only [SelectorLoopTM2.regs_prev]
  by_cases h : NumericMarksDirect.depth n i=0
  · have hn : n=0 := by unfold NumericMarksDirect.depth at h; omega
    subst n
    have hi0 : i=0 := by omega
    subst i
    rfl
  · simp [h]

def markStart (n i : Nat) (b : Bool) (next : Nat) (out : List Sym) : Cfg :=
    let f := fixed n i b next
    if b then state (.sel .select (.run .check)) (SelectorLoopTM2.regs f.depth f.cond next f.yes f.prev) f out
    else state (.sel .neg (.run .check)) (SelectorLoopTM2.regs 1 (4+n+i) next 0 1) f out

/-- Entire preloaded single mark, from negative-x gate if needed through
the selector and final mode mux, matching the direct numeric compiler. -/
theorem mark_run (n i : Nat) (b : Bool) (next B : Nat) (out : List Sym)
    (hi : i ≤ n) (hx : 4+n+i ≤ B) (hn : next+NumericMarksDirect.depth n i+2 ≤ B) :
    let m := NumericMarksDirect.mark n i b next
    ∃ t ≤ (NumericMarksDirect.depth n i+2)*(12*B+30)+14*B+60,
      Steps (Turing.TM2.step program) t (markStart n i b next out)
        (state .done (SelectorLoopTM2.regs 0 2 m.next 0 m.out) (fixed n i b next) (accumulation m.gates out)) := by
  let f := fixed n i b next
  have hd : f.depth = NumericMarksDirect.depth n i := rfl
  have hc : f.cond ≤ B := by
    change 4+NumericMarksDirect.depth n i-1 ≤ B
    have z : NumericMarksDirect.depth n i ≤ n := Nat.min_le_right _ _
    omega
  have hy : f.yes ≤ B := by change (if i<n then 1 else 0) ≤ B; split <;> omega
  have hp : f.prev ≤ B := by change (if i<n then 0 else 1) ≤ B; split <;> omega
  have hv : f.markVal ≤ B := by change (if b then 4+n+i else next) ≤ B; split <;> omega
  have h3 : 3 ≤ B := by omega
  cases b with
  | true =>
    obtain ⟨t,ht,H⟩ := finish_mark f next B out (by omega) hc hy hp hv h3
    have hg : SelectorLoopTM2.loopGates f.depth f.cond next f.yes f.prev =
      (NumericMarksDirect.selector n 4 i next).gates := SelectorLoopTM2.selector_rows n 4 i next
    have ho : SelectorLoopTM2.finalRegs f.depth f.cond next f.yes f.prev .prev =
      (NumericMarksDirect.selector n 4 i next).out := selector_prev n i next hi
    rw [hg,ho] at H
    refine ⟨t,?_,?_⟩
    · rw [hd] at ht
      rw [show NumericMarksDirect.depth n i+2 = (NumericMarksDirect.depth n i+1)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
    · simpa [markStart,f,fixed,NumericMarksDirect.mark,NumericMarksDirect.selector,accumulation_append,accumulation] using H
  | false =>
    let neg : NumericGate := ⟨next,4+n+i,0,1⟩
    obtain ⟨a,ha,A⟩ := selector_stage .neg f 1 (4+n+i) next 0 1 B out (by omega) hx (by omega) (by omega)
    have E := prepare_selector_stage f (4+n+i-1) (next+1) next (gateAcc neg out)
    obtain ⟨t,ht,H⟩ := finish_mark f (next+1) B (gateAcc neg out) (by omega) hc hy hp hv h3
    have hg : SelectorLoopTM2.loopGates f.depth f.cond (next+1) f.yes f.prev =
      (NumericMarksDirect.selector n 4 i (next+1)).gates := SelectorLoopTM2.selector_rows n 4 i (next+1)
    have ho : SelectorLoopTM2.finalRegs f.depth f.cond (next+1) f.yes f.prev .prev =
      (NumericMarksDirect.selector n 4 i (next+1)).out := selector_prev n i (next+1) hi
    rw [hg,ho] at H
    have F := (A.thenDo E).thenDo H
    refine ⟨a+((4+n+i-1)+next+2*(f.cond+f.depth+f.yes+f.prev)+18)+t,?_,?_⟩
    · rw [hd] at ht
      have hdepth : f.depth ≤ B := by omega
      rw [show NumericMarksDirect.depth n i+2 = (NumericMarksDirect.depth n i+1)+1 by omega,Nat.add_mul,Nat.one_mul]
      omega
    · simpa [markStart,f,fixed,neg,NumericMarksDirect.mark,NumericMarksDirect.selector,
        accumulation_append,accumulation] using F

#print axioms mark_run
#print axioms finish_mark
end ViramelisII.MarkSingleTM2
