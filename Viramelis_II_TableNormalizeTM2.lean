module
public import Viramelis_II_WireRanksMachineTM2

@[expose] public section
namespace ViramelisII.TableNormalizeTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars records)
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | raw | forward | scratch | core (r : RecordUniqueTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def uniqueMap : StackMap RecordUniqueTM2.Idx Idx :=
 ⟨Idx.core,fun | .core i => some i | _ => none,
 by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def reversePlace : StackCopyTM2.Idx → Idx
 | .input => .raw
 | .scratch => .scratch
 | .output => .forward
def reverseBack : Idx → Option StackCopyTM2.Idx
 | .raw => some .input
 | .scratch => some .scratch
 | .forward => some .output
 | _ => none
def reverseMap : StackMap StackCopyTM2.Idx Idx :=
 ⟨reversePlace,reverseBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g <;> simp [reverseBack] at h <;> subst i <;> rfl⟩
def orderPlace : RecordOrderTM2.Idx → Idx
 | .input => .forward
 | .scratch => .scratch
 | .output => .core .pending
def orderBack : Idx → Option RecordOrderTM2.Idx
 | .forward => some .input
 | .scratch => some .scratch
 | .core .pending => some .output
 | _ => none
def orderMap : StackMap RecordOrderTM2.Idx Idx :=
 ⟨orderPlace,orderBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | core r => cases r <;> simp [orderBack] at h; subst i; rfl
     | raw => simp [orderBack] at h
     | forward | scratch => simp [orderBack] at h; subst i; rfl⟩

inductive Label
 | reverse (q : StackCopyTM2.Label)
 | order (q : RecordOrderTM2.Label)
 | unique (q : RecordUniqueTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def program : Label → Stmt
 | .reverse .done => jump (.order .start)
 | .reverse q => liftStmt reverseMap Label.reverse (StackCopyTM2.program q)
 | .order .done => jump (.unique .start)
 | .order q => liftStmt orderMap Label.order (RecordOrderTM2.program q)
 | .unique .done => jump .done
 | .unique q => liftStmt uniqueMap Label.unique (RecordUniqueTM2.program q)
 | .done => .halt
def state (q : Label) (raw fwd pending table : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
   | .raw => raw
   | .forward => fwd
   | .scratch => []
   | .core i => (RecordUniqueTM2.cfg .done pending table [] [] 0).stk i⟩

theorem reverse_prog (q : StackCopyTM2.Label) :
    program (.reverse q)=liftStmt reverseMap Label.reverse (StackCopyTM2.program q) ∨ StackCopyTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem order_prog (q : RecordOrderTM2.Label) :
    program (.order q)=liftStmt orderMap Label.order (RecordOrderTM2.program q) ∨ RecordOrderTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem unique_prog (q : RecordUniqueTM2.Label) :
    program (.unique q)=liftStmt uniqueMap Label.unique (RecordUniqueTM2.program q) ∨ RecordUniqueTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem reverse_embed (q : StackCopyTM2.Label) (raw fwd : List Sym) :
    embed reverseMap Label.reverse (fun _=>[]) (StackCopyTM2.cfg q raw [] fwd) = state (.reverse q) raw fwd [] [] := by
  unfold embed state StackCopyTM2.cfg
  congr 1
  funext k
  cases k with
  | core r => cases r with
    | pending => rfl
    | core r => cases r <;> rfl
  | _ => rfl
theorem order_embed (q : RecordOrderTM2.Label) (fwd pending : List Sym) :
    embed orderMap Label.order (fun _=>[]) (RecordOrderTM2.cfg q fwd [] pending) = state (.order q) [] fwd pending [] := by
  unfold embed state RecordOrderTM2.cfg
  congr 1
  funext k
  cases k with
  | core r => cases r with
    | pending => rfl
    | core r => cases r <;> rfl
  | _ => rfl
theorem unique_embed (q : RecordUniqueTM2.Label) (pending table : List Sym) :
    embed uniqueMap Label.unique (fun _=>[]) (RecordUniqueTM2.cfg q pending table [] [] 0) = state (.unique q) [] [] pending table := by
  unfold embed state RecordUniqueTM2.cfg
  congr 1
  funext k; cases k <;> rfl
theorem reverse_stage (xs : List (List Bool)) :
    Steps (Turing.TM2.step program) ((records xs).length+2)
      (state (.reverse .reverse) (records xs).reverse [] [] [])
      (state (.order .start) [] (records xs) [] []) := by
  have H := StackCopyTM2.reverse_run (records xs).reverse [] []
    (by intro a ha; exact RecordOrderTM2.clean_records xs a (by simpa using ha))
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H
  have E := lift_trace reverseMap Label.reverse (fun _=>[]) StackCopyTM2.program program reverse_prog H rfl
  rw [reverse_embed,reverse_embed] at E
  have J : Turing.TM2.step program (state (.reverse .done) [] (records xs) [] []) =
      some (state (.order .start) [] (records xs) [] []) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))
theorem order_stage (xs : List (List Bool)) :
    Steps (Turing.TM2.step program) (2*(records xs).length+xs.length+2)
      (state (.order .start) [] (records xs) [] [])
      (state (.unique .start) [] [] (records xs.reverse) []) := by
  have H := RecordOrderTM2.record_order xs []
  simp only [List.append_nil] at H
  have E := lift_trace orderMap Label.order (fun _=>[]) RecordOrderTM2.program program order_prog H rfl
  rw [order_embed,order_embed] at E
  have J : Turing.TM2.step program (state (.order .done) [] [] (records xs.reverse) []) =
      some (state (.unique .start) [] [] (records xs.reverse) []) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))
theorem unique_stage (xs : List (List Bool)) :
    ∃ t≤(records xs).length*(9*(records xs).length+10)+2, Steps (Turing.TM2.step program) t
      (state (.unique .start) [] [] (records xs.reverse) [])
      (state .done [] [] [] (records (Indexed.unique xs))) := by
  obtain ⟨t,ht,H⟩ := RecordUniqueTM2.unique_run xs
  have E := lift_trace uniqueMap Label.unique (fun _=>[]) RecordUniqueTM2.program program unique_prog H rfl
  rw [unique_embed,unique_embed] at E
  have J : Turing.TM2.step program (state (.unique .done) [] [] [] (records (Indexed.unique xs))) =
      some (state .done [] [] [] (records (Indexed.unique xs))) := rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem normalize (xs : List (List Bool)) :
    let L := (records xs).length
    ∃ t≤L*(9*L+14)+6, Steps (Turing.TM2.step program) t
      (state (.reverse .reverse) (records xs).reverse [] [] [])
      (state .done [] [] [] (records (Indexed.unique xs))) := by
  have A := reverse_stage xs
  have B := order_stage xs
  obtain ⟨t,ht,H⟩ := unique_stage xs
  have hl := RecordInsertTM2.records_length_ge xs
  refine ⟨_,?_,(A.thenDo B).thenDo H⟩
  rw [Nat.mul_add]
  rw [Nat.mul_add] at ht
  omega

theorem encoded_normalize {A : Type} [DecidableEq A] (fields : A → List Nat)
    (inj : Function.Injective fields) (xs : List A) :
    let data := records (xs.map (RecordEncoding.key fields))
    ∃ t≤data.length*(9*data.length+14)+6, Steps (Turing.TM2.step program) t
      (state (.reverse .reverse) data.reverse [] [] [])
      (state .done [] [] [] (records ((Indexed.unique xs).map (RecordEncoding.key fields)))) := by
  have H := normalize (xs.map (RecordEncoding.key fields))
  rw [RecordEncoding.key_unique fields inj] at H
  exact H

#print axioms encoded_normalize
end ViramelisII.TableNormalizeTM2
