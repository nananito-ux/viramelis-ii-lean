module
public import Viramelis_II_PreparedCompilerRun
public import Viramelis_II_VariableFrameTM2
public import Viramelis_II_SourceCompileTM2

@[expose] public section
namespace ViramelisII.SourcePreparedTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open MachineFrame (StackMap overlay)
open VariableFrameTM2 (liftStmt embed leftMap rightMap)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | source (r : TM2Bridge.Idx)
 | prepared (r : PreparedCompilerTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def sourcePlace : TM2Bridge.Idx→Idx
 | .tape .c true => .prepared (.prep .total)
 | .tape .vertices true => .prepared (.prep .base)
 | .tape .count true => .prepared (.prep .count)
 | .tape .u true => .prepared (.prep .outID)
 | .tape .root true => .prepared (.prep .gates)
 | r => .source r
def sourceBack : Idx→Option TM2Bridge.Idx
 | .prepared (.prep .total) => some (.tape .c true)
 | .prepared (.prep .base) => some (.tape .vertices true)
 | .prepared (.prep .count) => some (.tape .count true)
 | .prepared (.prep .outID) => some (.tape .u true)
 | .prepared (.prep .gates) => some (.tape .root true)
 | .source (.tape .c true) | .source (.tape .vertices true) | .source (.tape .count true)
 | .source (.tape .u true) | .source (.tape .root true) => none
 | .source r => some r
 | _ => none
def sourceMap : StackMap TM2Bridge.Idx Idx :=
 ⟨sourcePlace,sourceBack,by intro i; cases i with | io => rfl | tape j b => cases j <;> cases b <;> rfl,
  by intro g i h; cases g with
     | source r => cases r with
       | io => simp [sourceBack] at h; subst i; rfl
       | tape j b => cases j <;> cases b <;> simp [sourceBack] at h <;> subst i <;> rfl
     | prepared r => cases r with
       | prep r => cases r <;> simp [sourceBack] at h <;> subst i <;> rfl
       | registry r => simp [sourceBack] at h⟩
def prepMap : StackMap PreparedCompilerTM2.Idx Idx :=
 ⟨Idx.prepared,fun | .prepared r=>some r | _=>none,by intro i; rfl,
  by intro g i h; cases g <;> simp at h; subst i; rfl⟩

inductive Label
 | source (q : SourceCompileTM2.Label)
 | prepared (q : PreparedCompilerTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Vars := TM2Bridge.Vars × RecordLookupTM2.Vars
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def blankVars : Vars := (TM2Bridge.blankVars,RecordLookupTM2.blankVars)
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program (check : Bool) : Label→Stmt
 | .source .done => jump (.prepared (.prep (.copy false .copy)))
 | .source q => liftStmt sourceMap Label.source (leftMap _ _) (SourceCompileTM2.program q)
 | .prepared .done => jump .done
 | .prepared q => liftStmt prepMap Label.prepared (rightMap _ _) (PreparedCompilerTM2.program check q)
 | .done => .halt
def emptyFrame : Idx→List Sym := fun _=>[]
def sourceState (p : SourceCompileTM2.Cfg) : Cfg :=
 embed sourceMap Label.source (leftMap _ _) emptyFrame RecordLookupTM2.blankVars p
def sourceFrame (p : SourceCompileTM2.Cfg) : Idx→List Sym :=
 overlay sourceMap emptyFrame p.stk
def preparedState (s : SourceCompileTM2.Cfg) (p : PreparedCompilerTM2.Cfg) : Cfg :=
 embed prepMap Label.prepared (rightMap _ _) (sourceFrame s) TM2Bridge.blankVars p
def finalState (s : SourceCompileTM2.Cfg) (p : PreparedCompilerTM2.Cfg) : Cfg :=
 ⟨some .done,blankVars,overlay prepMap (sourceFrame s) p.stk⟩
def resultStack : Idx := .prepared PreparedCompilerTM2.resultStack

theorem source_prog (check : Bool) (q : SourceCompileTM2.Label) :
    program check (.source q)=liftStmt sourceMap Label.source (leftMap _ _) (SourceCompileTM2.program q) ∨ SourceCompileTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem prepared_prog (check : Bool) (q : PreparedCompilerTM2.Label) :
    program check (.prepared q)=liftStmt prepMap Label.prepared (rightMap _ _) (PreparedCompilerTM2.program check q) ∨ PreparedCompilerTM2.program check q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem handoff_stacks (n j out b k offset : Nat) (gates : List Sym) :
    let s := SourceCompileTM2.state .done [] b k n j out offset gates
    let p := PreparedCompilerTM2.prepState (.copy false .copy) (PrepareDataTM2.initial n b k out gates)
    sourceFrame s = overlay prepMap (sourceFrame s) p.stk := by
  intro s p
  funext r
  cases r with
  | source i => rfl
  | prepared r => cases r with
    | prep r => cases r with
      | rawId b | wire b | ids b => cases b <;> rfl
      | markTmp r => cases r with
        | reg r => cases r with
          | total => rfl
          | bank r => cases r with
            | sub r => cases r with
              | work r => cases r <;> rfl
              | _ => rfl
            | _ => rfl
        | _ => rfl
      | rankTmp r => cases r with
        | core r => cases r with
          | reg r => cases r <;> rfl
          | _ => rfl
        | wire b => cases b <;> rfl
      | _ => rfl
    | registry r => rfl

theorem handoff (check : Bool) (n j out b k offset : Nat) (gates : List Sym) :
    let s := SourceCompileTM2.state .done [] b k n j out offset gates
    let p := PreparedCompilerTM2.prepState (.copy false .copy) (PrepareDataTM2.initial n b k out gates)
    Turing.TM2.step (program check) (sourceState s)=some (preparedState s p) := by
  intro s p
  change some (⟨some (.prepared (.prep (.copy false .copy))),blankVars,sourceFrame s⟩ : Cfg)=some (preparedState s p)
  unfold preparedState embed rightMap
  change some (⟨some (.prepared (.prep (.copy false .copy))),blankVars,sourceFrame s⟩ : Cfg)=
    some ⟨some (.prepared (.prep (.copy false .copy))),blankVars,overlay prepMap (sourceFrame s) p.stk⟩
  exact congrArg (fun stk => some (⟨some (.prepared (.prep (.copy false .copy))),blankVars,stk⟩ : Cfg)) (handoff_stacks n j out b k offset gates)

theorem final_read (s : SourceCompileTM2.Cfg) (p : PreparedCompilerTM2.Cfg) :
    (finalState s p).stk resultStack=p.stk PreparedCompilerTM2.resultStack := rfl
theorem compose_run (check : Bool) (s0 : SourceCompileTM2.Cfg) (n j out b k offset : Nat)
    (gates : List Sym) (p : PreparedCompilerTM2.Cfg) (a c : Nat)
    (A : Steps (Turing.TM2.step SourceCompileTM2.program) a s0 (SourceCompileTM2.state .done [] b k n j out offset gates))
    (P : Steps (Turing.TM2.step (PreparedCompilerTM2.program check)) c
        (PreparedCompilerTM2.prepState (.copy false .copy) (PrepareDataTM2.initial n b k out gates)) p)
    (hL : p.l=some .done) (hv : p.var=RecordLookupTM2.blankVars) :
    Steps (Turing.TM2.step (program check)) (a+c+2)
      (sourceState s0) (finalState (SourceCompileTM2.state .done [] b k n j out offset gates) p) := by
  let s := SourceCompileTM2.state .done [] b k n j out offset gates
  have H := VariableFrameTM2.lift_trace sourceMap Label.source (leftMap _ _) emptyFrame RecordLookupTM2.blankVars
    SourceCompileTM2.program (program check) (source_prog check) A rfl
  have E := VariableFrameTM2.lift_trace prepMap Label.prepared (rightMap _ _) (sourceFrame s) TM2Bridge.blankVars
    (PreparedCompilerTM2.program check) (program check) (prepared_prog check) P (by rw [hL]; rfl)
  have J := handoff check n j out b k offset gates
  have K : Turing.TM2.step (program check) (preparedState s p)=some (finalState s p) := by
    simp [preparedState,finalState,embed,rightMap,hL,hv,program,jump,blankVars]
  have T := H.thenDo (Steps.cons J (E.thenDo (Steps.cons K (Steps.nil _))))
  simpa [sourceState,Nat.add_assoc] using T
#print axioms compose_run
end ViramelisII.SourcePreparedTM2
