module
public import Viramelis_II_PrepareDataTM2

@[expose] public section
namespace ViramelisII.PrepareDataTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open MachineFrame
open MarkBankPrepTM2 (Counters counters)
open NumericMarksDirect (bank)
open GateEmitTM2 (accumulation)
open MarkBankLoopTM2 (idAcc)
open SourceWireRanks (refRanks)
local instance : Inhabited Sym := ⟨.blank⟩

theorem clean_unary (n : Nat) : StackCopyTM2.clean (List.replicate n Sym.one) := by
  intro a ha
  have E := List.eq_of_mem_replicate ha
  subst a; decide

theorem copy_stage (b : Bool) (f : Frame) :
    let n := if b then f.count else f.base
    Steps (Turing.TM2.step program) (2*n+3)
      (state (.copy b .copy) f)
      (state (if b then .mode else .copy true .copy) {f with high:=n+f.high}) := by
  let n := if b then f.count else f.base
  have H := StackCopyTM2.reverse_copy (List.replicate n .one) (List.replicate f.high .one) (clean_unary n)
  simp only [List.length_replicate,List.reverse_replicate,← List.replicate_add] at H
  have E := lift_trace (copyMap b) (Label.copy b) (mem f) StackCopyTM2.program program (copy_prog b) H rfl
  change Steps (Turing.TM2.step program) (2*n+2)
    (embed (copyMap b) (Label.copy b) (mem f) (StackCopyTM2.cfg .copy (List.replicate n .one) [] (List.replicate f.high .one)))
    (embed (copyMap b) (Label.copy b) (mem f) (StackCopyTM2.cfg .done (List.replicate n .one) [] (List.replicate (n+f.high) .one))) at E
  rw [copy_embed,copy_embed] at E
  let g := {f with high:=n+f.high}
  have J : Turing.TM2.step program (state (.copy b .done) g)=
      some (state (if b then .mode else .copy true .copy) g) := by cases b <;> rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))

def copied (n b k out : Nat) (gates : List Sym) : Frame :=
 {initial n b k out gates with high:=b+k}
def markReady (n b k out : Nat) (gates : List Sym) : Frame :=
 {(copied n b k out gates) with markS:=AllMarksTM2.initial (b+k)}

theorem copy_both (n b k out : Nat) (gates : List Sym) :
    Steps (Turing.TM2.step program) (2*b+2*k+6)
      (state (.copy false .copy) (initial n b k out gates)) (state .mode (copied n b k out gates)) := by
  let f := initial n b k out gates
  have H := copy_stage false f
  change Steps (Turing.TM2.step program) (2*b+3)
      (state (.copy false .copy) f) (state (.copy true .copy) {f with high:=b}) at H
  have I := copy_stage true {f with high:=b}
  change Steps (Turing.TM2.step program) (2*k+3)
      (state (.copy true .copy) {f with high:=b}) (state .mode {f with high:=k+b}) at I
  have E := H.thenDo I
  unfold copied
  rw [Nat.add_comm k b] at E
  convert E using 1
  omega

theorem init_mode (n b k out : Nat) (gates : List Sym) :
    Steps (Turing.TM2.step program) 1 (state .mode (copied n b k out gates))
      (state (.marks (.dispatch false)) (markReady n b k out gates)) := by
  apply Steps.cons ?_ (Steps.nil _)
  simp [program,state,jump,modeIdx,blankVars]
  funext r
  cases r with
  | markTmp r => cases r with
    | reg r => cases r with
      | total => rfl
      | bank r => cases r with
        | sub r => cases r with
          | work r => cases r <;> rfl
          | _ => rfl
        | _ => rfl
    | _ => rfl
  | _ => rfl

def markBudget (n next : Nat) : Nat :=
  2*(2000000*(AllMarksTM2.B n next+1)+AllMarksTM2.markBudget n (AllMarksTM2.B n next)+3)+1
def marked (f : Frame) (S : MarkSingleTM2.R→Nat) (c : Counters) (gates z o : List Sym) : Frame :=
 {f with high:=S (.work .next),markS:=S,markC:=c,gates:=gates,rawZ:=z,rawO:=o}

theorem marks_stage (n b k out : Nat) (gates : List Sym) :
    let f := markReady n b k out gates
    let m0 := bank n false (n+1) 0 (b+k)
    let m1 := bank n true (n+1) 0 m0.2.2
    ∃ t S,t≤markBudget n (b+k) ∧ S (.work .next)=m1.2.2 ∧
      Steps (Turing.TM2.step program) t (state (.marks (.dispatch false)) f)
        (state (.ranks (.prep (.run .copyHigh))) (marked f S (counters n n)
          (accumulation (m0.1++m1.1) gates) (idAcc m0.2.1 []) (idAcc m1.2.1 []))) := by
  let f := markReady n b k out gates
  let m0 := bank n false (n+1) 0 (b+k)
  let m1 := bank n true (n+1) 0 m0.2.2
  obtain ⟨t,S,ht,hS,H⟩ := AllMarksTM2.all_run_poly n (b+k) gates
  have E := lift_trace markMap Label.marks (mem f) AllMarksTM2.program program marks_prog H rfl
  have E' : Steps (Turing.TM2.step program) t
      (state (.marks (.dispatch false)) f)
      (state (.marks .done) (marked f S (counters n n)
        (accumulation (m0.1++m1.1) gates) (idAcc m0.2.1 []) (idAcc m1.2.1 []))) := by
    have E0 : embed markMap Label.marks (mem f)
        (AllMarksTM2.state (.dispatch false) n (AllMarksTM2.initial (b+k)) AllMarksTM2.emptyCounters gates [] []) =
        state (.marks (.dispatch false)) f := marks_embed _ f _ _ _ _ _
    have E1 : embed markMap Label.marks (mem f)
        (AllMarksTM2.state .done n S (counters n n) (accumulation (m0.1++m1.1) gates)
          (idAcc m0.2.1 []) (idAcc m1.2.1 [])) =
        state (.marks .done) (marked f S (counters n n) (accumulation (m0.1++m1.1) gates)
          (idAcc m0.2.1 []) (idAcc m1.2.1 [])) := marks_embed _ f _ _ _ _ _
    rw [E0,E1] at E
    exact E
  let g := marked f S (counters n n) (accumulation (m0.1++m1.1) gates) (idAcc m0.2.1 []) (idAcc m1.2.1 [])
  have J : Turing.TM2.step program (state (.marks .done) g)=
      some (state (.ranks (.prep (.run .copyHigh))) g) := rfl
  exact ⟨t+1,S,by unfold markBudget; omega,hS,E'.thenDo (Steps.cons J (Steps.nil _))⟩

def rankBudget (H : Nat) : Nat :=
  2*H+4*H+8+(H*(2*H+5)+3)+(3*(H*(H+1))+5)+1
def ranked (f : Frame) (ws : List Sym) : Frame :=
 {f with base:=0,high:=f.base,rankK:=0,rankL:=f.base,wireZ:=ws,wireO:=ws}
theorem ranks_stage (f : Frame) (h : f.base≤f.high)
    (hk : f.rankK=0) (hl : f.rankL=0) (hz : f.wireZ=[]) (ho : f.wireO=[]) :
    let ws := AllPhysicalTM2.wireInputs (refRanks f.base (f.high-f.base))
    ∃ t,t≤rankBudget f.high ∧ Steps (Turing.TM2.step program) t
      (state (.ranks (.prep (.run .copyHigh))) f) (state (.order (.run false .reverse)) (ranked f ws)) := by
  let k := f.high-f.base
  let ws := AllPhysicalTM2.wireInputs (refRanks f.base k)
  have he : f.base+k=f.high := by unfold k; omega
  obtain ⟨t,ht,H⟩ := WireRanksMachineTM2.wires_run f.base k
  have E := lift_trace rankMap Label.ranks (mem f) WireRanksMachineTM2.program program ranks_prog H rfl
  rw [ranks_embed,ranks_embed] at E
  rw [he] at E ht
  have id : {f with high:=f.high,rankK:=0,rankL:=0,wireZ:=[],wireO:=[]} = f := by cases f; simp_all
  rw [id] at E
  let g := ranked f ws
  have J : Turing.TM2.step program (state (.ranks .done) g)=
      some (state (.order (.run false .reverse)) g) := rfl
  refine ⟨t+1,?_,E.thenDo (Steps.cons J (Steps.nil _))⟩
  unfold rankBudget
  omega

def ordered (f : Frame) (z o : List Sym) : Frame :=
 {f with rawZ:=[],rawO:=[],idsZ:=z,idsO:=o}
theorem order_stage (f : Frame) (zs os : List Nat)
    (hz : f.rawZ=idAcc zs []) (ho : f.rawO=idAcc os [])
    (hfz : f.idsZ=[]) (hfo : f.idsO=[]) :
    Steps (Turing.TM2.step program)
      ((AllPhysicalTM2.wireInputs zs).length+(AllPhysicalTM2.wireInputs os).length+5)
      (state (.order (.run false .reverse)) f)
      (state .done (ordered f (AllPhysicalTM2.wireInputs zs) (AllPhysicalTM2.wireInputs os))) := by
  have H := MarkBankOrderTM2.bank_order zs os
  have E := lift_trace orderMap Label.order (mem f) MarkBankOrderTM2.program program order_prog H rfl
  rw [order_embed,order_embed] at E
  have id : {f with rawZ:=idAcc zs [],rawO:=idAcc os [],idsZ:=[],idsO:=[]} = f := by cases f; simp_all
  rw [id] at E
  let g := ordered f (AllPhysicalTM2.wireInputs zs) (AllPhysicalTM2.wireInputs os)
  have J : Turing.TM2.step program (state (.order .done) g)=some (state .done g) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))

#print axioms copy_both
#print axioms init_mode
#print axioms marks_stage
#print axioms ranks_stage
#print axioms order_stage
end ViramelisII.PrepareDataTM2
