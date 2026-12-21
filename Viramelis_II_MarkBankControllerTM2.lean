module
public import Viramelis_II_MarkBankAdvanceTM2

@[expose] public section
namespace ViramelisII.MarkBankControllerTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open MachineFrame
open MarkBankPrepTM2 (R Counters regs counters prepared prepOps)
open UnaryProgramTM2
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | reg (r : R) | scratch | gates | ids
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def place (ids : Bool) : UnaryProgramTM2.Idx R → Idx
 | .reg r => .reg r
 | .scratch => .scratch
 | .output => if ids then .ids else .gates
def back (ids : Bool) : Idx → Option (UnaryProgramTM2.Idx R)
 | .reg r => some (.reg r)
 | .scratch => some .scratch
 | .gates => if ids then none else some .output
 | .ids => if ids then some .output else none
def outerMap (ids : Bool) : StackMap (UnaryProgramTM2.Idx R) Idx :=
 ⟨place ids,back ids,by intro i; cases ids <;> cases i <;> rfl,
  by intro g i h; cases ids <;> cases g <;> simp [back] at h <;> subst i <;> rfl⟩

def markPlace : UnaryProgramTM2.Idx MarkSingleTM2.R → Idx
 | .reg r => .reg (.sub r)
 | .scratch => .scratch
 | .output => .gates
def markBack : Idx → Option (UnaryProgramTM2.Idx MarkSingleTM2.R)
 | .reg (.sub r) => some (.reg r)
 | .scratch => some .scratch
 | .gates => some .output
 | _ => none
def markMap : StackMap (UnaryProgramTM2.Idx MarkSingleTM2.R) Idx :=
 ⟨markPlace,markBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | reg r => cases r <;> simp [markBack] at h; subst i; rfl
     | scratch | gates => simp [markBack] at h; subst i; rfl
     | ids => simp [markBack] at h⟩

inductive EmitP | start | done
noncomputable instance : Fintype EmitP := derive_fintype% EmitP
def emitProg : EmitP → Instruction R EmitP
 | .start => .emit (.sub (.work .prev)) .done
 | .done => .halt

inductive Label (b : Bool)
 | prep (q : UnaryProgramTM2.Label R (Fin ((prepOps b).length+1)))
 | mark (q : MarkSingleTM2.Label)
 | emit (q : UnaryProgramTM2.Label R EmitP)
 | advance (q : UnaryProgramTM2.Label R MarkBankAdvanceTM2.P)
 | done
noncomputable instance (b : Bool) : Fintype (Label b) := derive_fintype% (Label b)
abbrev Stmt (b : Bool) := Turing.TM2.Stmt (fun _ : Idx => Sym) (Label b) Vars
abbrev Cfg (b : Bool) := Turing.TM2.Cfg (fun _ : Idx => Sym) (Label b) Vars

def jump {b : Bool} (l : Label b) : Stmt b := .load (fun _ => blankVars) (.goto (fun _ => l))
def entry (b : Bool) : MarkSingleTM2.Label :=
 if b then .sel .select (.run .check) else .sel .neg (.run .check)
def start (b : Bool) : Label b := .prep (.run ⟨0,by omega⟩)

def program (b : Bool) : Label b → Stmt b
 | .prep (.run p) => if p = Fin.last (prepOps b).length then jump (.mark (entry b))
      else liftStmt (outerMap false) Label.prep (UnaryProgramTM2.program (StraightLineTM2.code (prepOps b)) (.run p))
 | .prep q => liftStmt (outerMap false) Label.prep (UnaryProgramTM2.program (StraightLineTM2.code (prepOps b)) q)
 | .mark .done => jump (.emit (.run .start))
 | .mark q => liftStmt markMap Label.mark (MarkSingleTM2.program q)
 | .emit (.run .done) => jump (.advance (.run .check))
 | .emit q => liftStmt (outerMap true) Label.emit (UnaryProgramTM2.program emitProg q)
 | .advance (.run .next) => jump (start b)
 | .advance (.run .done) => jump .done
 | .advance q => liftStmt (outerMap false) Label.advance (UnaryProgramTM2.program MarkBankAdvanceTM2.prog q)
 | .done => .halt

def state {b : Bool} (q : Label b) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates ids : List Sym) : Cfg b :=
 ⟨some q,blankVars,fun
   | .reg r => List.replicate (regs S c r) .one
   | .scratch => []
   | .gates => gates
   | .ids => ids⟩

theorem prep_prog (b : Bool) (q : UnaryProgramTM2.Label R (Fin ((prepOps b).length+1))) :
    program b (.prep q) =
      liftStmt (outerMap false) Label.prep (UnaryProgramTM2.program (StraightLineTM2.code (prepOps b)) q) ∨
      UnaryProgramTM2.program (StraightLineTM2.code (prepOps b)) q = .halt := by
  cases q with
  | run p =>
    by_cases h : p = Fin.last (prepOps b).length
    · subst p
      right
      simp [UnaryProgramTM2.program,StraightLineTM2.code]
    · left; simp [program,h]
  | _ => exact Or.inl rfl

theorem mark_prog (b : Bool) (q : MarkSingleTM2.Label) :
    program b (.mark q) = liftStmt markMap Label.mark (MarkSingleTM2.program q) ∨
      MarkSingleTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem emit_prog (b : Bool) (q : UnaryProgramTM2.Label R EmitP) :
    program b (.emit q) =
      liftStmt (outerMap true) Label.emit (UnaryProgramTM2.program emitProg q) ∨
      UnaryProgramTM2.program emitProg q = .halt := by
  cases q with
  | run p => cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
  | _ => exact Or.inl rfl

theorem advance_prog (b : Bool) (q : UnaryProgramTM2.Label R MarkBankAdvanceTM2.P) :
    program b (.advance q) =
      liftStmt (outerMap false) Label.advance (UnaryProgramTM2.program MarkBankAdvanceTM2.prog q) ∨
      UnaryProgramTM2.program MarkBankAdvanceTM2.prog q = .halt := by
  cases q with
  | run p => cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
  | _ => exact Or.inl rfl

theorem outer_embed (b useIds : Bool) {P : Type} (f : UnaryProgramTM2.Label R P → Label b)
    (q : UnaryProgramTM2.Label R P) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates ids : List Sym) :
    embed (outerMap useIds) f (fun k => if useIds then (if k=.gates then gates else []) else
         (if k=.ids then ids else [])) (cfg q (regs S c) 0 (if useIds then ids else gates)) =
      state (f q) S c gates ids := by
  unfold embed state cfg
  congr 1
  funext k
  cases useIds <;> cases k <;> rfl

theorem mark_embed (b : Bool) (q : MarkSingleTM2.Label) (S : SelectorLoopTM2.R → Nat)
    (f : MarkSingleTM2.Fixed) (c : Counters) (frameGates gates ids : List Sym) :
    embed markMap (@Label.mark b) (fun k => (state (start b) (fun _ => 0) c frameGates ids).stk k)
      (MarkSingleTM2.state q S f gates) =
      state (.mark q) (MarkSingleTM2.regs S f) c gates ids := by
  unfold embed MarkSingleTM2.state state
  congr 1
  funext k
  cases k with
  | reg r => cases r <;> rfl
  | _ => rfl

theorem prep_stage (b : Bool) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates ids : List Sym)
    (B : Nat) (hm : S .mode=3) (hs : ∀ r,S r ≤ B) (hx : c.x≤B) (hd : c.depth≤B)
    (hc : c.cond≤B) (hy : c.yes≤B) (hp : c.prev≤B) (hl : c.left≤B) :
    ∃ t ≤ 2000000*(B+1)+1, Steps (Turing.TM2.step (program b)) t
      (state (start b) S c gates ids)
      (state (.mark (entry b)) (prepared c b (S (.work .next))) c gates ids) := by
  obtain ⟨t,ht,H⟩ := MarkBankPrepTM2.prep_run S c b gates B hm hs hx hd hc hy hp hl
  have E := lift_trace (outerMap false) (@Label.prep b) (fun k => if false then (if k=.gates then gates else []) else
         (if k=.ids then ids else []))
    (UnaryProgramTM2.program (StraightLineTM2.code (prepOps b))) (program b) (prep_prog b) H rfl
  have A := outer_embed b false (@Label.prep b) (.run ⟨0,by omega⟩) S c gates ids
  have C := outer_embed b false (@Label.prep b) (.run (Fin.last (prepOps b).length)) (prepared c b (S (.work .next))) c gates ids
  simp only [Bool.false_eq_true,ite_false] at A C E
  rw [A,C] at E
  have J : Turing.TM2.step (program b) (state (.prep (.run (Fin.last (prepOps b).length))) (prepared c b (S (.work .next))) c gates ids) =
      some (state (.mark (entry b)) (prepared c b (S (.work .next))) c gates ids) := by
    simp [state,program,jump]
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

def afterMark (n i : Nat) (b : Bool) (next : Nat) : MarkSingleTM2.R → Nat :=
  let m := NumericMarksDirect.mark n i b next
  MarkSingleTM2.regs (SelectorLoopTM2.regs 0 2 m.next 0 m.out) (MarkSingleTM2.fixed n i b next)

theorem mark_stage (n i : Nat) (b : Bool) (next B : Nat) (gates ids : List Sym)
    (hi : i≤n) (hx : 4+n+i≤B) (hn : next+NumericMarksDirect.depth n i+2≤B) :
    let m := NumericMarksDirect.mark n i b next
    ∃ t ≤ (NumericMarksDirect.depth n i+2)*(12*B+30)+14*B+61,
    Steps (Turing.TM2.step (program b)) t
      (state (.mark (entry b)) (prepared (counters n i) b next) (counters n i) gates ids)
      (state (.emit (.run .start)) (afterMark n i b next) (counters n i)
         (GateEmitTM2.accumulation m.gates gates) ids) := by
  obtain ⟨t,ht,H⟩ := MarkSingleTM2.mark_run n i b next B gates hi hx hn
  have E := lift_trace markMap (@Label.mark b)
    (fun k => (state (start b) (fun _ => 0) (counters n i) gates ids).stk k)
    MarkSingleTM2.program (program b) (mark_prog b) H rfl
  have A : embed markMap (@Label.mark b)
    (fun k => (state (start b) (fun _ => 0) (counters n i) gates ids).stk k)
    (MarkSingleTM2.markStart n i b next gates) =
    state (.mark (entry b)) (prepared (counters n i) b next) (counters n i) gates ids := by
    cases b <;> exact mark_embed _ _ _ _ _ _ _ _
  rw [A,mark_embed] at E
  have J : Turing.TM2.step (program b)
    (state (.mark .done) (afterMark n i b next) (counters n i)
      (GateEmitTM2.accumulation (NumericMarksDirect.mark n i b next).gates gates) ids) =
    some (state (.emit (.run .start)) (afterMark n i b next) (counters n i)
      (GateEmitTM2.accumulation (NumericMarksDirect.mark n i b next).gates gates) ids) := rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem emit_stage (b : Bool) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates ids : List Sym) :
    Steps (Turing.TM2.step (program b)) (2*S (.work .prev)+4)
      (state (.emit (.run .start)) S c gates ids)
      (state (.advance (.run .check)) S c gates (GateEmitTM2.rfield (S (.work .prev)) ids)) := by
  have H := emit_run emitProg .start (.sub (.work .prev)) .done rfl (regs S c) ids
  have E := lift_trace (outerMap true) (@Label.emit b) (fun k => if true then (if k=.gates then gates else []) else
         (if k=.ids then ids else [])) (UnaryProgramTM2.program emitProg) (program b) (emit_prog b) H rfl
  have A := outer_embed b true (@Label.emit b) (.run .start) S c gates ids
  have C := outer_embed b true (@Label.emit b) (.run .done) S c gates (GateEmitTM2.rfield (S (.work .prev)) ids)
  simp only [ite_true] at A C E
  change Steps _ (2*S (.work .prev)+3) _ (embed (outerMap true) (@Label.emit b) _ (cfg (.run .done) (regs S c) 0 (GateEmitTM2.rfield (S (.work .prev)) ids))) at E
  rw [A,C] at E
  have J : Turing.TM2.step (program b) (state (.emit (.run .done)) S c gates (GateEmitTM2.rfield (S (.work .prev)) ids)) =
      some (state (.advance (.run .check)) S c gates (GateEmitTM2.rfield (S (.work .prev)) ids)) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))

#print axioms prep_stage
#print axioms mark_stage
#print axioms emit_stage
end ViramelisII.MarkBankControllerTM2
