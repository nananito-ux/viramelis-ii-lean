module
public import Viramelis_II_RegistryComposeRun

@[expose] public section
namespace ViramelisII.MarkBankOrderTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | raw (b : Bool) | forward (b : Bool) | scratch
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def place (b : Bool) : StackCopyTM2.Idx → Idx
 | .input => .raw b
 | .output => .forward b
 | .scratch => .scratch
def back (b : Bool) : Idx → Option StackCopyTM2.Idx
 | .raw c => if b=c then some .input else none
 | .forward c => if b=c then some .output else none
 | .scratch => some .scratch
def stackMap (b : Bool) : StackMap StackCopyTM2.Idx Idx :=
 ⟨place b,back b,by intro i; cases i <;> simp [place,back],
 by intro g i h; cases g with
   | raw c => by_cases e:b=c
              · subst c; simp [back] at h; subst i; rfl
              · simp [back,e] at h
   | forward c => by_cases e:b=c
                  · subst c; simp [back] at h; subst i; rfl
                  · simp [back,e] at h
   | scratch => simp [back] at h; subst i; rfl⟩

inductive Label
 | run (b : Bool) (q : StackCopyTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def program : Label → Stmt
 | .run false .done => jump (.run true .reverse)
 | .run true .done => jump .done
 | .run b q => liftStmt (stackMap b) (Label.run b) (StackCopyTM2.program q)
 | .done => .halt
def state (q : Label) (z o fz fo : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
   | .raw b => if b then o else z
   | .forward b => if b then fo else fz
   | .scratch => []⟩
def frame (b : Bool) (z o fz fo : List Sym) : Idx → List Sym
 | .raw c => if c=b then [] else if c then o else z
 | .forward c => if c=b then [] else if c then fo else fz
 | .scratch => []
theorem prog_agree (b : Bool) (q : StackCopyTM2.Label) :
    program (.run b q)=liftStmt (stackMap b) (Label.run b) (StackCopyTM2.program q) ∨ StackCopyTM2.program q=.halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem frame_embed (b : Bool) (q : StackCopyTM2.Label) (z o fz fo : List Sym) :
    embed (stackMap b) (Label.run b) (frame b z o fz fo)
      (StackCopyTM2.cfg q (if b then o else z) [] (if b then fo else fz)) = state (.run b q) z o fz fo := by
  unfold embed state StackCopyTM2.cfg
  congr 1
  funext k
  cases b <;> cases k with
  | raw c | forward c => cases c <;> rfl
  | scratch => rfl
theorem frame_zero (z o fz fo z' fz' : List Sym) : frame false z o fz fo=frame false z' o fz' fo := by
  funext k; cases k with
  | raw c | forward c => cases c <;> rfl
  | scratch => rfl
theorem frame_one (z o fz fo o' fo' : List Sym) : frame true z o fz fo=frame true z o' fz fo' := by
  funext k; cases k with
  | raw c | forward c => cases c <;> rfl
  | scratch => rfl

theorem banks_reverse (z o : List Sym) (hz : StackCopyTM2.clean z) (ho : StackCopyTM2.clean o) :
    Steps (Turing.TM2.step program) (z.length+o.length+4)
      (state (.run false .reverse) z o [] [])
      (state .done [] [] z.reverse o.reverse) := by
  have H := StackCopyTM2.reverse_run z [] [] hz
  simp only [List.append_nil] at H
  have E := lift_trace (stackMap false) (Label.run false) (frame false z o [] []) StackCopyTM2.program program (prog_agree false) H rfl
  have A := frame_embed false .reverse z o [] []
  have C := frame_embed false .done [] o z.reverse []
  simp only [Bool.false_eq_true,ite_false] at A C
  rw [A,frame_zero _ _ _ _ [] z.reverse,C] at E
  have J : Turing.TM2.step program (state (.run false .done) [] o z.reverse []) =
      some (state (.run true .reverse) [] o z.reverse []) := rfl
  have F := StackCopyTM2.reverse_run o [] [] ho
  simp only [List.append_nil] at F
  have G := lift_trace (stackMap true) (Label.run true) (frame true [] o z.reverse []) StackCopyTM2.program program (prog_agree true) F rfl
  have D := frame_embed true .reverse [] o z.reverse []
  have K := frame_embed true .done [] [] z.reverse o.reverse
  simp only [ite_true] at D K
  rw [D,frame_one _ _ _ _ [] o.reverse,K] at G
  have L : Turing.TM2.step program (state (.run true .done) [] [] z.reverse o.reverse) =
    some (state .done [] [] z.reverse o.reverse) := rfl
  have M := (E.thenDo (Steps.cons J G)).thenDo (Steps.cons L (Steps.nil _))
  convert M using 1
  omega

theorem idAcc_eq (xs : List Nat) (out : List Sym) :
    MarkBankLoopTM2.idAcc xs out = WireRanksTM2.accum xs out := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih => exact ih _
theorem bank_order (zs os : List Nat) :
    let z := MarkBankLoopTM2.idAcc zs []
    let o := MarkBankLoopTM2.idAcc os []
    Steps (Turing.TM2.step program) ((AllPhysicalTM2.wireInputs zs).length+(AllPhysicalTM2.wireInputs os).length+4)
      (state (.run false .reverse) z o [] [])
      (state .done [] [] (AllPhysicalTM2.wireInputs zs) (AllPhysicalTM2.wireInputs os)) := by
  simp only [idAcc_eq,WireRanksTM2.accum_forward,List.append_nil]
  have hz : StackCopyTM2.clean (AllPhysicalTM2.wireInputs zs).reverse := by intro a ha; exact WireRanksMachineTM2.clean_wires zs a (by simpa using ha)
  have ho : StackCopyTM2.clean (AllPhysicalTM2.wireInputs os).reverse := by intro a ha; exact WireRanksMachineTM2.clean_wires os a (by simpa using ha)
  simpa only [List.length_reverse,List.reverse_reverse] using banks_reverse _ _ hz ho
#print axioms bank_order
end ViramelisII.MarkBankOrderTM2
