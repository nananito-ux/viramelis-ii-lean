module
public import Viramelis_II_MarkBankInitTM2

@[expose] public section
namespace ViramelisII.AllMarksTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA)
open UnaryProgramTM2
open MachineFrame
open MarkBankPrepTM2 (Counters counters)
open MarkBankInitTM2 (R regs ops)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | reg (r : R) | scratch | gates | ids (b : Bool)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def initPlace : UnaryProgramTM2.Idx R → Idx
 | .reg r => .reg r
 | .scratch => .scratch
 | .output => .gates
def initBack : Idx → Option (UnaryProgramTM2.Idx R)
 | .reg r => some (.reg r)
 | .scratch => some .scratch
 | .gates => some .output
 | _ => none
def initMap : StackMap (UnaryProgramTM2.Idx R) Idx :=
 ⟨initPlace,initBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | reg r => simp [initBack] at h; subst i; rfl
     | scratch | gates => simp [initBack] at h; subst i; rfl
     | ids b => simp [initBack] at h⟩

def bankPlace (b : Bool) : MarkBankControllerTM2.Idx → Idx
 | .reg r => .reg (.bank r)
 | .scratch => .scratch
 | .gates => .gates
 | .ids => .ids b
def bankBack (b : Bool) : Idx → Option MarkBankControllerTM2.Idx
 | .reg (.bank r) => some (.reg r)
 | .scratch => some .scratch
 | .gates => some .gates
 | .ids c => if b=c then some .ids else none
 | _ => none
def bankMap (b : Bool) : StackMap MarkBankControllerTM2.Idx Idx :=
 ⟨bankPlace b,bankBack b,by intro i; cases i <;> simp [bankPlace,bankBack],
  by intro g i h; cases g with
     | reg r => cases r <;> simp [bankBack] at h; subst i; rfl
     | scratch | gates => simp [bankBack] at h; subst i; rfl
     | ids c => by_cases e:b=c
                · subst c; simp [bankBack] at h; subst i; rfl
                · simp [bankBack,e] at h⟩

inductive Label
 | dispatch (b : Bool)
 | init (b positive : Bool) (q : UnaryProgramTM2.Label R (Fin ((ops positive).length+1)))
 | bank (b : Bool) (q : MarkBankControllerTM2.Label b)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def initStart (b positive : Bool) : Label := .init b positive (.run ⟨0,by omega⟩)
def after (b : Bool) : Label := if b then .done else .dispatch true
def program : Label → Stmt
 | .dispatch b => .peek (.reg .total) setA (.branch emptyA (jump (initStart b false)) (jump (initStart b true)))
 | .init b p (.run q) => if q=Fin.last (ops p).length then jump (.bank b (MarkBankControllerTM2.start b))
    else liftStmt initMap (Label.init b p) (UnaryProgramTM2.program (StraightLineTM2.code (ops p)) (.run q))
 | .init b p q => liftStmt initMap (Label.init b p) (UnaryProgramTM2.program (StraightLineTM2.code (ops p)) q)
 | .bank b .done => jump (after b)
 | .bank b q => liftStmt (bankMap b) (Label.bank b) (MarkBankControllerTM2.program b q)
 | .done => .halt

def state (q : Label) (n : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates z o : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
  | .reg r => List.replicate (regs n S c r) .one
  | .scratch => []
  | .gates => gates
  | .ids b => if b then o else z⟩

def initFrame (z o : List Sym) : Idx → List Sym
 | .ids b => if b then o else z
 | _ => []
def bankFrame (b : Bool) (n : Nat) (z o : List Sym) : Idx → List Sym
 | .reg .total => List.replicate n .one
 | .ids c => if c=b then [] else if c then o else z
 | _ => []

theorem init_prog (b p : Bool) (q : UnaryProgramTM2.Label R (Fin ((ops p).length+1))) :
    program (.init b p q) = liftStmt initMap (Label.init b p) (UnaryProgramTM2.program (StraightLineTM2.code (ops p)) q) ∨
      UnaryProgramTM2.program (StraightLineTM2.code (ops p)) q = .halt := by
  cases q with
  | run q =>
    by_cases h : q=Fin.last (ops p).length
    · subst q; right; simp [UnaryProgramTM2.program,StraightLineTM2.code]
    · left; simp [program,h]
  | _ => exact Or.inl rfl

theorem bank_prog (b : Bool) (q : MarkBankControllerTM2.Label b) :
    program (.bank b q) = liftStmt (bankMap b) (Label.bank b) (MarkBankControllerTM2.program b q) ∨
      MarkBankControllerTM2.program b q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem init_embed (b p : Bool) (q : UnaryProgramTM2.Label R (Fin ((ops p).length+1)))
    (n : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates z o : List Sym) :
    embed initMap (Label.init b p) (initFrame z o) (cfg q (regs n S c) 0 gates) =
      state (.init b p q) n S c gates z o := by
  unfold embed state cfg
  congr 1
  funext k
  cases k <;> rfl

theorem bank_embed (b : Bool) (q : MarkBankControllerTM2.Label b) (n : Nat)
    (S : MarkSingleTM2.R → Nat) (c : Counters) (gates z o : List Sym) :
    embed (bankMap b) (Label.bank b) (bankFrame b n z o)
      (MarkBankControllerTM2.state q S c gates (if b then o else z)) =
      state (.bank b q) n S c gates z o := by
  unfold embed state MarkBankControllerTM2.state
  congr 1
  funext k
  cases b <;> cases k with
  | reg r => cases r <;> rfl
  | ids d => cases d <;> rfl
  | _ => rfl

theorem dispatch_step (b : Bool) (n : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates z o : List Sym) :
    Turing.TM2.step program (state (.dispatch b) n S c gates z o) =
      some (state (initStart b (decide (0<n))) n S c gates z o) := by
  cases n <;> rfl

theorem init_stage (b : Bool) (n B : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates z o : List Sym)
    (hn : n≤B) (hs : ∀ r,S r≤B)
    (hl : c.left≤B) (hx : c.x≤B) (hd : c.depth≤B) (hc : c.cond≤B) (hy : c.yes≤B) (hp : c.prev≤B) :
    ∃ t ≤ 2000000*(B+1)+2, Steps (Turing.TM2.step program) t
      (state (.dispatch b) n S c gates z o)
      (state (.bank b (MarkBankControllerTM2.start b)) n S (counters n 0) gates z o) := by
  let p := decide (0<n)
  obtain ⟨t,ht,H⟩ := MarkBankInitTM2.init_run p n S c gates B rfl hn hs hl hx hd hc hy hp
  have E := lift_trace initMap (Label.init b p) (initFrame z o)
    (UnaryProgramTM2.program (StraightLineTM2.code (ops p))) program (init_prog b p) H rfl
  rw [init_embed,init_embed] at E
  have A := dispatch_step b n S c gates z o
  have J : Turing.TM2.step program (state (.init b p (.run (Fin.last (ops p).length))) n S (counters n 0) gates z o) =
      some (state (.bank b (MarkBankControllerTM2.start b)) n S (counters n 0) gates z o) := by simp [program,state,jump]
  exact ⟨t+1+1,by omega,(Steps.cons A E).thenDo (Steps.cons J (Steps.nil _))⟩

theorem bank_frame_false (n : Nat) (a z o : List Sym) : bankFrame false n a o = bankFrame false n z o := by
  funext k; cases k with
  | reg r => cases r <;> rfl
  | ids b => cases b <;> rfl
  | _ => rfl
theorem bank_frame_true (n : Nat) (z a o : List Sym) : bankFrame true n z a = bankFrame true n z o := by
  funext k; cases k with
  | reg r => cases r <;> rfl
  | ids b => cases b <;> rfl
  | _ => rfl

def markBudget (n B : Nat) : Nat := (n+1)*MarkBankLoopTM2.perMark n B
theorem bank_stage (b : Bool) (n B : Nat) (S : MarkSingleTM2.R → Nat) (gates z o : List Sym)
    (hm : S .mode=3) (hs : ∀ r,S r≤B) (hx : 4+2*n≤B)
    (hn : S (.work .next)+(n+1)*(n+2)≤B) :
    let m := NumericMarksDirect.bank n b (n+1) 0 (S (.work .next))
    let ids := MarkBankLoopTM2.idAcc m.2.1 (if b then o else z)
    ∃ t Z, t≤markBudget n B+1 ∧ Z (.work .next)=m.2.2 ∧ Z .mode=3 ∧ (∀ r,Z r≤B) ∧
      Steps (Turing.TM2.step program) t
        (state (.bank b (MarkBankControllerTM2.start b)) n S (counters n 0) gates z o)
        (state (after b) n Z (counters n n) (GateEmitTM2.accumulation m.1 gates)
           (if b then z else ids) (if b then ids else o)) := by
  let m := NumericMarksDirect.bank n b (n+1) 0 (S (.work .next))
  let ids := MarkBankLoopTM2.idAcc m.2.1 (if b then o else z)
  obtain ⟨t,Z,ht,hZ,hZm,hZb,H⟩ := MarkBankLoopTM2.bank_loop b n n 0 B S gates
    (if b then o else z) (by omega) hm hs hx hn
  have E := lift_trace (bankMap b) (Label.bank b) (bankFrame b n z o)
    (MarkBankControllerTM2.program b) program (bank_prog b) H rfl
  rw [bank_embed] at E
  have C : embed (bankMap b) (Label.bank b) (bankFrame b n z o)
    (MarkBankControllerTM2.state .done Z (counters n n) (GateEmitTM2.accumulation m.1 gates) ids) =
    state (.bank b .done) n Z (counters n n) (GateEmitTM2.accumulation m.1 gates)
      (if b then z else ids) (if b then ids else o) := by
    cases b
    · simp only [Bool.false_eq_true,ite_false] at *
      rw [bank_frame_false n z ids o]
      exact bank_embed false _ _ _ _ _ _ _
    · simp only [ite_true] at *
      rw [bank_frame_true n z o ids]
      exact bank_embed true _ _ _ _ _ _ _
  rw [C] at E
  have J : Turing.TM2.step program
    (state (.bank b .done) n Z (counters n n) (GateEmitTM2.accumulation m.1 gates)
      (if b then z else ids) (if b then ids else o)) =
      some (state (after b) n Z (counters n n) (GateEmitTM2.accumulation m.1 gates)
      (if b then z else ids) (if b then ids else o)) := rfl
  exact ⟨t+1,Z,by unfold markBudget; omega,hZ,hZm,hZb,E.thenDo (Steps.cons J (Steps.nil _))⟩

#print axioms init_stage
#print axioms bank_stage
end ViramelisII.AllMarksTM2
