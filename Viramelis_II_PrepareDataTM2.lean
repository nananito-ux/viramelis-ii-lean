module
public import Viramelis_II_RegistryPreparedInput

@[expose] public section
namespace ViramelisII.PrepareDataTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open MachineFrame
open MarkBankPrepTM2 (Counters counters)
local instance : Inhabited Sym := ⟨.blank⟩
inductive Idx
 | total | base | count | high | outID | gates | rawId (b : Bool) | wire (b : Bool) | ids (b : Bool)
 | copyScratch
 | markTmp (r : AllMarksTM2.Idx)
 | rankTmp (r : WireRanksMachineTM2.Idx)
 | orderTmp (r : MarkBankOrderTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def copyPlace (b : Bool) : StackCopyTM2.Idx→Idx
 | .input => if b then .count else .base
 | .scratch => .copyScratch
 | .output => .high
def copyBack (b : Bool) : Idx→Option StackCopyTM2.Idx
 | .base => if b then none else some .input
 | .count => if b then some .input else none
 | .copyScratch => some .scratch
 | .high => some .output
 | _ => none
def copyMap (b : Bool) : StackMap StackCopyTM2.Idx Idx :=
 ⟨copyPlace b,copyBack b,by intro i; cases b <;> cases i <;> rfl,
  by intro g i h; cases b <;> cases g <;> simp [copyBack] at h <;> subst i <;> rfl⟩
def markPlace : AllMarksTM2.Idx→Idx
 | .reg .total => .total
 | .reg (.bank (.sub (.work .next))) => .high
 | .gates => .gates
 | .ids b => .rawId b
 | r => .markTmp r
def markBack : Idx→Option AllMarksTM2.Idx
 | .total => some (.reg .total)
 | .high => some (.reg (.bank (.sub (.work .next))))
 | .gates => some .gates
 | .rawId b => some (.ids b)
 | .markTmp (.reg .total) | .markTmp (.reg (.bank (.sub (.work .next)))) | .markTmp .gates | .markTmp (.ids _) => none
 | .markTmp r => some r
 | _ => none
def markMap : StackMap AllMarksTM2.Idx Idx :=
 ⟨markPlace,markBack,by intro i; cases i with
    | reg r => cases r with
        | total => rfl
        | bank r => cases r with
          | sub r => cases r with
            | work r => cases r <;> rfl
            | _ => rfl
          | _ => rfl
    | _ => rfl,
  by intro g i h; cases g with
     | total | high | gates | rawId => simp [markBack] at h; subst i; rfl
     | markTmp r => cases r with
        | reg r => cases r with
          | total => simp [markBack] at h
          | bank r => cases r with
            | sub r => cases r with
              | work r => cases r <;> simp [markBack] at h <;> subst i <;> rfl
              | _ => simp [markBack] at h; subst i; rfl
            | _ => simp [markBack] at h; subst i; rfl
        | scratch => simp [markBack] at h; subst i; rfl
        | gates | ids => simp [markBack] at h
     | _ => simp [markBack] at h⟩

def rankPlace : WireRanksMachineTM2.Idx→Idx
 | .core (.reg .base) => .base
 | .core (.reg .high) => .high
 | .wire b => .wire b
 | r => .rankTmp r
def rankBack : Idx→Option WireRanksMachineTM2.Idx
 | .base => some (.core (.reg .base))
 | .high => some (.core (.reg .high))
 | .wire b => some (.wire b)
 | .rankTmp (.core (.reg .base)) | .rankTmp (.core (.reg .high)) | .rankTmp (.wire _) => none
 | .rankTmp r => some r
 | _ => none
def rankMap : StackMap WireRanksMachineTM2.Idx Idx :=
 ⟨rankPlace,rankBack,by intro i; cases i with
    | core r => cases r with | reg r => cases r <;> rfl | _ => rfl
    | wire => rfl,
  by intro g i h; cases g with
    | base | high | wire => simp [rankBack] at h; subst i; rfl
    | rankTmp r => cases r with
      | core r => cases r with
        | reg r => cases r <;> simp [rankBack] at h <;> subst i <;> rfl
        | _ => simp [rankBack] at h; subst i; rfl
      | wire => simp [rankBack] at h
    | _ => simp [rankBack] at h⟩
def orderPlace : MarkBankOrderTM2.Idx→Idx
 | .raw b => .rawId b
 | .forward b => .ids b
 | .scratch => .orderTmp .scratch
def orderBack : Idx→Option MarkBankOrderTM2.Idx
 | .rawId b => some (.raw b)
 | .ids b => some (.forward b)
 | .orderTmp .scratch => some .scratch
 | _ => none
def orderMap : StackMap MarkBankOrderTM2.Idx Idx :=
 ⟨orderPlace,orderBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
    | rawId | ids => simp [orderBack] at h; subst i; rfl
    | orderTmp r => cases r with
      | scratch => simp [orderBack] at h; subst i; rfl
      | _ => simp [orderBack] at h
    | _ => simp [orderBack] at h⟩

inductive Label
 | copy (b : Bool) (q : StackCopyTM2.Label)
 | mode
 | marks (q : AllMarksTM2.Label)
 | ranks (q : WireRanksMachineTM2.Label)
 | order (q : MarkBankOrderTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def modeIdx : Idx := .markTmp (.reg (.bank (.sub .mode)))
def program : Label→Stmt
 | .copy false .done => jump (.copy true .copy)
 | .copy true .done => jump .mode
 | .copy b q => liftStmt (copyMap b) (Label.copy b) (StackCopyTM2.program q)
 | .mode => .push modeIdx (fun _=>.one) (.push modeIdx (fun _=>.one) (.push modeIdx (fun _=>.one) (jump (.marks (.dispatch false)))))
 | .marks .done => jump (.ranks (.prep (.run .copyHigh)))
 | .marks q => liftStmt markMap Label.marks (AllMarksTM2.program q)
 | .ranks .done => jump (.order (.run false .reverse))
 | .ranks q => liftStmt rankMap Label.ranks (WireRanksMachineTM2.program q)
 | .order .done => jump .done
 | .order q => liftStmt orderMap Label.order (MarkBankOrderTM2.program q)
 | .done => .halt
structure Frame where
 total : Nat
 base : Nat
 count : Nat
 high : Nat
 outID : Nat
 gates : List Sym
 rawZ : List Sym
 rawO : List Sym
 wireZ : List Sym
 wireO : List Sym
 idsZ : List Sym
 idsO : List Sym
 markS : MarkSingleTM2.R→Nat
 markC : Counters
 rankK : Nat
 rankL : Nat
def markTempMem (S : MarkSingleTM2.R→Nat) (c : Counters) : AllMarksTM2.Idx→List Sym
 | .reg (.bank (.sub (.work .next))) => []
 | .reg (.bank r) => List.replicate (MarkBankPrepTM2.regs S c r) .one
 | _ => []
def rankTempMem (k l : Nat) : WireRanksMachineTM2.Idx→List Sym
 | .core (.reg .count) => List.replicate k .one
 | .core (.reg .low) => List.replicate l .one
 | _ => []
def mem (f : Frame) : Idx→List Sym
 | .total => List.replicate f.total .one
 | .base => List.replicate f.base .one
 | .count => List.replicate f.count .one
 | .high => List.replicate f.high .one
 | .outID => List.replicate f.outID .one
 | .gates => f.gates
 | .rawId b => if b then f.rawO else f.rawZ
 | .wire b => if b then f.wireO else f.wireZ
 | .ids b => if b then f.idsO else f.idsZ
 | .markTmp r => markTempMem f.markS f.markC r
 | .rankTmp r => rankTempMem f.rankK f.rankL r
 | _ => []
def state (q : Label) (f : Frame) : Cfg := ⟨some q,blankVars,mem f⟩
def initial (n base count out : Nat) (gates : List Sym) : Frame :=
 ⟨n,base,count,0,out,gates,[],[],[],[],[],[],fun _=>0,AllMarksTM2.emptyCounters,0,0⟩

theorem copy_prog (b : Bool) (q : StackCopyTM2.Label) :
    program (.copy b q)=liftStmt (copyMap b) (Label.copy b) (StackCopyTM2.program q) ∨ StackCopyTM2.program q=.halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem marks_prog (q : AllMarksTM2.Label) :
    program (.marks q)=liftStmt markMap Label.marks (AllMarksTM2.program q) ∨ AllMarksTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem ranks_prog (q : WireRanksMachineTM2.Label) :
    program (.ranks q)=liftStmt rankMap Label.ranks (WireRanksMachineTM2.program q) ∨ WireRanksMachineTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem order_prog (q : MarkBankOrderTM2.Label) :
    program (.order q)=liftStmt orderMap Label.order (MarkBankOrderTM2.program q) ∨ MarkBankOrderTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem copy_embed (b : Bool) (q : StackCopyTM2.Label) (f : Frame) (hi : Nat) :
    embed (copyMap b) (Label.copy b) (mem f)
      (StackCopyTM2.cfg q (List.replicate (if b then f.count else f.base) .one) [] (List.replicate hi .one)) =
      state (.copy b q) {f with high:=hi} := by
  unfold embed state StackCopyTM2.cfg
  congr 1; funext k
  cases b <;> cases k <;> rfl
theorem marks_embed (q : AllMarksTM2.Label) (f : Frame) (S : MarkSingleTM2.R→Nat) (c : Counters)
    (gates z o : List Sym) :
    embed markMap Label.marks (mem f) (AllMarksTM2.state q f.total S c gates z o)=
    state (.marks q) {f with high:=S (.work .next),markS:=S,markC:=c,gates:=gates,rawZ:=z,rawO:=o} := by
  unfold embed state AllMarksTM2.state
  congr 1; funext k
  cases k with
  | rawId b => cases b <;> rfl
  | markTmp r => cases r with
    | reg r => cases r with
      | bank r => cases r with
        | sub r => cases r with
          | work r => cases r <;> rfl
          | _ => rfl
        | _ => rfl
      | total => rfl
    | ids b => cases b <;> rfl
    | _ => rfl
  | _ => rfl
theorem ranks_embed (q : WireRanksMachineTM2.Label) (f : Frame) (b k hi lo : Nat) (z o : List Sym) :
    embed rankMap Label.ranks (mem f) (WireRanksMachineTM2.state q (WireRanksTM2.regs b k hi lo) [] z o)=
      state (.ranks q) {f with base:=b,high:=hi,rankK:=k,rankL:=lo,wireZ:=z,wireO:=o} := by
  unfold embed state WireRanksMachineTM2.state
  congr 1; funext r
  cases r with
  | wire b => cases b <;> rfl
  | rankTmp r => cases r with
    | core r => cases r with
      | reg r => cases r <;> rfl
      | _ => rfl
    | wire b => cases b <;> rfl
  | _ => rfl
theorem order_embed (q : MarkBankOrderTM2.Label) (f : Frame) (z o fz fo : List Sym) :
    embed orderMap Label.order (mem f) (MarkBankOrderTM2.state q z o fz fo)=
      state (.order q) {f with rawZ:=z,rawO:=o,idsZ:=fz,idsO:=fo} := by
  unfold embed state MarkBankOrderTM2.state
  congr 1; funext k
  cases k with
  | rawId b | ids b => cases b <;> rfl
  | orderTmp r => cases r <;> rfl
  | _ => rfl
#print axioms marks_embed
#print axioms ranks_embed
end ViramelisII.PrepareDataTM2
