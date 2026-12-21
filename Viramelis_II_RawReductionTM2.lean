module
public import Viramelis_II_SourcePreparedRun
public import Viramelis_II_SourceVerdictTM2

@[expose] public section
namespace ViramelisII.RawReductionTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open MachineFrame (StackMap overlay)
open VariableFrameTM2 (leftMap rightMap)
open RecordLookupTM2 (word)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | validator (r : TM2Bridge.Idx)
 | compiler (r : SourcePreparedTM2.Idx)
 | reverseCopy | scratch
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def inputStack : Idx := .validator .io
def compilerInput : Idx := .compiler (.source .io)
def resultStack : Idx := .compiler SourcePreparedTM2.resultStack
def validatorMap : StackMap TM2Bridge.Idx Idx :=
 ⟨Idx.validator,fun | .validator r=>some r | _=>none,by intro i; rfl,
  by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def compilerMap : StackMap SourcePreparedTM2.Idx Idx :=
 ⟨Idx.compiler,fun | .compiler r=>some r | _=>none,by intro i; rfl,
  by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def copyPlace (b : Bool) : StackCopyTM2.Idx→Idx
 | .input => if b then .reverseCopy else inputStack
 | .scratch => .scratch
 | .output => if b then compilerInput else .reverseCopy
def copyBack (b : Bool) : Idx→Option StackCopyTM2.Idx
 | .validator .io => if b then none else some .input
 | .reverseCopy => if b then some .input else some .output
 | .compiler (.source .io) => if b then some .output else none
 | .scratch => some .scratch
 | _ => none
set_option linter.unusedTactic false in
def copyMap (b : Bool) : StackMap StackCopyTM2.Idx Idx :=
 ⟨copyPlace b,copyBack b,by intro i; cases b <;> cases i <;> rfl,
  by intro g i h; cases b <;> cases g with
     | validator r => cases r <;> simp [copyBack] at h <;> subst i <;> rfl
     | compiler r => cases r with
        | source r => cases r <;> simp [copyBack] at h <;> subst i <;> rfl
        | prepared r => simp [copyBack] at h
     | reverseCopy | scratch => simp [copyBack] at h; subst i; rfl⟩

inductive Label
 | copy (b : Bool) (q : StackCopyTM2.Label)
 | validate (q : SourceLoopTM2.Label)
 | compile (q : SourcePreparedTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Vars := SourcePreparedTM2.Vars
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def blankVars : Vars := SourcePreparedTM2.blankVars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program (check : Bool) : Label→Stmt
 | .copy false .done => jump (.copy true .reverse)
 | .copy true .done => jump (.validate (.start check))
 | .copy b q => VariableFrameTM2.liftStmt (copyMap b) (Label.copy b) (rightMap _ _) (StackCopyTM2.program q)
 | .validate (.verdict false) => jump .done
 | .validate (.verdict true) => jump (.compile (.source (.header (.start check))))
 | .validate q => VariableFrameTM2.liftStmt validatorMap Label.validate (leftMap _ _) (SourceVerdictTM2.program q)
 | .compile .done => jump .done
 | .compile q => MachineFrame.liftStmt compilerMap Label.compile (SourcePreparedTM2.program check q)
 | .done => .halt
def copyMem (orig rev src : List Sym) : Idx→List Sym
 | .validator .io => orig
 | .reverseCopy => rev
 | .compiler (.source .io) => src
 | _ => []
def copyState (q : Label) (orig rev src : List Sym) : Cfg := ⟨some q,blankVars,copyMem orig rev src⟩
def initialState (s : List Sym) : Cfg := copyState (.copy false .copy) s [] []
def copyFrame (b : Bool) (orig : List Sym) : Idx→List Sym :=
 fun k=> if b ∧ k=inputStack then orig else []
def validateFrame (src : List Sym) : Idx→List Sym
 | .compiler (.source .io) => src
 | _ => []
def validateState (p : SourceLoopTM2.Cfg) (src : List Sym) : Cfg :=
 VariableFrameTM2.embed validatorMap Label.validate (leftMap _ _) (validateFrame src) RecordLookupTM2.blankVars p
def compileFrame (v : SourceLoopTM2.Cfg) : Idx→List Sym
 | .validator r => v.stk r
 | _ => []
def compileState (v : SourceLoopTM2.Cfg) (p : SourcePreparedTM2.Cfg) : Cfg :=
 MachineFrame.embed compilerMap Label.compile (compileFrame v) p
def finalState (v : SourceLoopTM2.Cfg) (p : SourcePreparedTM2.Cfg) : Cfg :=
 ⟨some .done,blankVars,overlay compilerMap (compileFrame v) p.stk⟩
def rejectedState (v : SourceLoopTM2.Cfg) (src : List Sym) : Cfg :=
 ⟨some .done,blankVars,overlay validatorMap (validateFrame src) v.stk⟩

theorem copy_prog (check b : Bool) (q : StackCopyTM2.Label) :
    program check (.copy b q)=VariableFrameTM2.liftStmt (copyMap b) (Label.copy b) (rightMap _ _) (StackCopyTM2.program q) ∨ StackCopyTM2.program q=.halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem validate_prog (check : Bool) (q : SourceLoopTM2.Label) :
    program check (.validate q)=VariableFrameTM2.liftStmt validatorMap Label.validate (leftMap _ _) (SourceVerdictTM2.program q) ∨ SourceVerdictTM2.program q=.halt := by
  cases q with
  | verdict b => exact Or.inr rfl
  | _ => exact Or.inl rfl
theorem compiler_prog (check : Bool) (q : SourcePreparedTM2.Label) :
    program check (.compile q)=MachineFrame.liftStmt compilerMap Label.compile (SourcePreparedTM2.program check q) ∨ SourcePreparedTM2.program check q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem copy_embed (q : StackCopyTM2.Label) (orig rev : List Sym) :
    VariableFrameTM2.embed (copyMap false) (Label.copy false) (rightMap _ _) (copyFrame false []) TM2Bridge.blankVars
      (StackCopyTM2.cfg q orig [] rev) = copyState (.copy false q) orig rev [] := by
  unfold VariableFrameTM2.embed copyState StackCopyTM2.cfg
  congr 1; funext k
  cases k with
  | validator r => cases r <;> rfl
  | compiler r => cases r with
    | source r => cases r <;> rfl
    | prepared r => rfl
  | _ => rfl
theorem reverse_embed (q : StackCopyTM2.Label) (orig rev src : List Sym) :
    VariableFrameTM2.embed (copyMap true) (Label.copy true) (rightMap _ _) (copyFrame true orig) TM2Bridge.blankVars
      (StackCopyTM2.cfg q rev [] src)=copyState (.copy true q) orig rev src := by
  unfold VariableFrameTM2.embed copyState StackCopyTM2.cfg
  congr 1; funext k
  cases k with
  | validator r => cases r <;> rfl
  | compiler r => cases r with
    | source r => cases r <;> rfl
    | prepared r => rfl
  | _ => rfl

theorem init_validate (check : Bool) (s : List Sym) :
    Turing.TM2.step (program check) (copyState (.copy true .done) s [] s)=
      some (validateState (SourceLoopTM2.cfg (.start check) s 0 0) s) := by
  change some (⟨some (.validate (.start check)),blankVars,copyMem s [] s⟩ : Cfg)=_
  unfold validateState VariableFrameTM2.embed SourceLoopTM2.cfg
  congr 1; congr 1; funext k
  cases k with
  | validator r => cases r with
    | io => rfl
    | tape j b => cases j <;> cases b <;> rfl
  | compiler r => cases r with
    | source r => cases r <;> rfl
    | prepared r => rfl
  | _ => rfl

theorem copy_both (check : Bool) (s : List Sym) (h : StackCopyTM2.clean s) :
    Steps (Turing.TM2.step (program check)) (3*s.length+5)
      (initialState s) (validateState (SourceLoopTM2.cfg (.start check) s 0 0) s) := by
  have H := StackCopyTM2.reverse_copy s [] h
  simp only [List.append_nil] at H
  have E := VariableFrameTM2.lift_trace (copyMap false) (Label.copy false) (rightMap _ _) (copyFrame false []) TM2Bridge.blankVars
    StackCopyTM2.program (program check) (copy_prog check false) H rfl
  rw [copy_embed,copy_embed] at E
  have J : Turing.TM2.step (program check) (copyState (.copy false .done) s s.reverse []) =
    some (copyState (.copy true .reverse) s s.reverse []) := rfl
  have hrev : StackCopyTM2.clean s.reverse := by intro x hx; exact h x (by simpa using hx)
  have F := StackCopyTM2.reverse_run s.reverse [] [] hrev
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at F
  have G := VariableFrameTM2.lift_trace (copyMap true) (Label.copy true) (rightMap _ _) (copyFrame true s) TM2Bridge.blankVars
    StackCopyTM2.program (program check) (copy_prog check true) F rfl
  rw [reverse_embed,reverse_embed] at G
  have T := (E.thenDo (Steps.cons J G)).thenDo (Steps.cons (init_validate check s) (Steps.nil _))
  have he : 2*s.length+2+(s.length+1+1)+(0+1)=3*s.length+5 := by omega
  rw [he] at T
  exact T
theorem word_bits (s : List Bool) : word s=s.map TM2Bridge.bitSym := rfl

theorem validate_stage (check : Bool) (s : List Bool) :
    ∃ t rem live out,t≤8*s.length+20 ∧
      Steps (Turing.TM2.step (program check)) t
        (validateState (SourceLoopTM2.cfg (.start check) (word s) 0 0) (word s))
        (validateState (SourceLoopTM2.cfg (.verdict (SourceValidate.validateRaw check s)) rem live out) (word s)) := by
  obtain ⟨t,rem,live,out,H,ht,_,_,_⟩ := SourceVerdictTM2.validate_run check s
  rw [← word_bits] at H
  exact ⟨t,rem,live,out,ht,VariableFrameTM2.lift_trace validatorMap Label.validate (leftMap _ _) (validateFrame (word s)) RecordLookupTM2.blankVars
     SourceVerdictTM2.program (program check) (validate_prog check) H rfl⟩

theorem true_handoff (check : Bool) (s : List Sym) (rem : List Sym) (live out : Nat) :
    let v := SourceLoopTM2.cfg (.verdict true) rem live out
    let p := SourcePreparedTM2.sourceState (SourceCompileTM2.headerState (.start check) s 0 0 0 0 0)
    Turing.TM2.step (program check) (validateState v s)=some (compileState v p) := by
  intro v p
  change some (⟨some (.compile (.source (.header (.start check)))),blankVars,
      overlay validatorMap (validateFrame s) v.stk⟩ : Cfg)=_
  unfold compileState MachineFrame.embed
  congr 1; congr 1; funext k
  cases k with
  | validator r => rfl
  | compiler r => cases r with
    | source r => cases r with
      | io => rfl
      | tape j b => cases j <;> cases b <;> rfl
    | prepared r => cases r with
      | prep r => cases r <;> rfl
      | registry r => rfl
  | _ => rfl
theorem false_handoff (check : Bool) (s rem : List Sym) (live out : Nat) :
    let v := SourceLoopTM2.cfg (.verdict false) rem live out
    Turing.TM2.step (program check) (validateState v s)=some (rejectedState v s) := rfl
theorem reject_read (v : SourceLoopTM2.Cfg) (s : List Sym) :
    (rejectedState v s).stk resultStack=[] := rfl
theorem final_read (v : SourceLoopTM2.Cfg) (p : SourcePreparedTM2.Cfg) :
    (finalState v p).stk resultStack=p.stk SourcePreparedTM2.resultStack := rfl

theorem compile_stage (check : Bool) (s : List Sym) (rem : List Sym) (live out : Nat)
    (p : SourcePreparedTM2.Cfg) (t : Nat)
    (P : Steps (Turing.TM2.step (SourcePreparedTM2.program check)) t
      (SourcePreparedTM2.sourceState (SourceCompileTM2.headerState (.start check) s 0 0 0 0 0)) p)
    (hL : p.l=some .done) (hv : p.var=blankVars) :
    let v := SourceLoopTM2.cfg (.verdict true) rem live out
    Steps (Turing.TM2.step (program check)) (t+2) (validateState v s) (finalState v p) := by
  let v := SourceLoopTM2.cfg (.verdict true) rem live out
  have E := MachineFrame.lift_trace compilerMap Label.compile (compileFrame v) (SourcePreparedTM2.program check) (program check)
    (compiler_prog check) P (by rw [hL]; rfl)
  have J := true_handoff check s rem live out
  have K : Turing.TM2.step (program check) (compileState v p)=some (finalState v p) := by
    simp [compileState,finalState,MachineFrame.embed,hL,hv,program,jump]
  have T := Steps.cons J (E.thenDo (Steps.cons K (Steps.nil _)))
  simpa [Nat.add_assoc] using T

#print axioms copy_both
#print axioms validate_stage
#print axioms compile_stage
end ViramelisII.RawReductionTM2
