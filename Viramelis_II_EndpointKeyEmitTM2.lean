module
public import Viramelis_II_EndpointResolveRun
public import Viramelis_II_ClearSlotsTM2

@[expose] public section
namespace ViramelisII.EndpointKeyEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars word records)
open MachineFrame
open NumericRegistry (Code)
open NumericPhysical (VertexCode)
open RecordEncoding (key endpointFields vertexFields)
open DataRealization (Endpoint logicalVertex terminals)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)
local instance : Inhabited Sym := ⟨.blank⟩
variable {R : Type}

inductive Idx (R : Type)
 | reg (r : R) | scratch | core (r : EndpointResolveTM2.Idx)
 deriving DecidableEq
noncomputable instance [Fintype R] : Fintype (Idx R) := derive_fintype% (Idx R)
def buildPlace : UnaryProgramTM2.Idx R→Idx R
 | .reg r => .reg r
 | .scratch => .scratch
 | .output => .core .endpointKey
def buildBack : Idx R→Option (UnaryProgramTM2.Idx R)
 | .reg r => some (.reg r)
 | .scratch => some .scratch
 | .core .endpointKey => some .output
 | _=>none
def buildMap : StackMap (UnaryProgramTM2.Idx R) (Idx R) :=
 ⟨buildPlace,buildBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | core r => cases r <;> simp [buildBack] at h; subst i; rfl
     | _ => simp [buildBack] at h; subst i; rfl⟩
def coreMap : StackMap EndpointResolveTM2.Idx (Idx R) :=
 ⟨Idx.core,fun | .core i => some i | _=>none,by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def cleanup : List EndpointResolveTM2.Idx := [.endpointKey,.wireKey,.payload,.reg .wire,.reg .index]

inductive Label (R : Type) (n : Nat)
 | build (q : KeyBuildTM2.Label R n) | resolve (q : EndpointResolveTM2.Label)
 | clear (q : ClearSlotsTM2.Label cleanup.length) | done
noncomputable instance [Fintype R] (n : Nat) : Fintype (Label R n) := derive_fintype% (Label R n)
abbrev Stmt (R : Type) (n : Nat) := Turing.TM2.Stmt (fun _ : Idx R=>Sym) (Label R n) Vars
abbrev Cfg (R : Type) (n : Nat) := Turing.TM2.Cfg (fun _ : Idx R=>Sym) (Label R n) Vars
def jump {n : Nat} (l : Label R n) : Stmt R n := .load (fun _=>blankVars) (.goto (fun _=>l))
def program (schema : List R) : Label R schema.reverse.length→Stmt R schema.reverse.length
 | .build .done => jump (.resolve (.filter true .start))
 | .build q => liftStmt buildMap Label.build (KeyBuildTM2.program schema.reverse q)
 | .resolve .done => jump (.clear (ClearSlotsTM2.start cleanup))
 | .resolve q => liftStmt coreMap Label.resolve (EndpointResolveTM2.program q)
 | .clear .done => jump .done
 | .clear q => liftStmt coreMap Label.clear (ClearSlotsTM2.program cleanup q)
 | .done => .halt
def start (schema : List R) : Label R schema.reverse.length := .build (.run ⟨0,by omega⟩)
def mem (S : R→Nat) (f : EndpointResolveTM2.Frame) : Idx R→List Sym
 | .reg r => List.replicate (S r) .one
 | .scratch => []
 | .core r => EndpointResolveTM2.mem f r
def state {n : Nat} (q : Label R n) (S : R→Nat) (f : EndpointResolveTM2.Frame) : Cfg R n := ⟨some q,blankVars,mem S f⟩

theorem build_prog (schema : List R) (q : KeyBuildTM2.Label R schema.reverse.length) :
    program schema (.build q)=liftStmt buildMap Label.build (KeyBuildTM2.program schema.reverse q) ∨ KeyBuildTM2.program schema.reverse q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem resolve_prog (schema : List R) (q : EndpointResolveTM2.Label) :
    program schema (.resolve q)=liftStmt coreMap Label.resolve (EndpointResolveTM2.program q) ∨ EndpointResolveTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem clear_prog (schema : List R) (q : ClearSlotsTM2.Label cleanup.length) :
    program schema (.clear q)=liftStmt coreMap Label.clear (ClearSlotsTM2.program cleanup q) ∨ ClearSlotsTM2.program cleanup q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem build_embed {n : Nat} (q : KeyBuildTM2.Label R n) (S : R→Nat) (f : EndpointResolveTM2.Frame) (k : List Sym) :
    embed buildMap Label.build (mem S f) (KeyBuildTM2.cfg q S k)=state (.build q) S {f with endpoint:=k} := by
  unfold embed state mem KeyBuildTM2.cfg
  congr 1; funext k
  cases k with
  | core r => cases r <;> rfl
  | _ => rfl
theorem resolve_embed (n : Nat) (q : EndpointResolveTM2.Label) (S : R→Nat) (f g : EndpointResolveTM2.Frame) :
    embed coreMap (@Label.resolve R n) (mem S f) (EndpointResolveTM2.state q g)=state (.resolve q) S g := by
  unfold embed state mem EndpointResolveTM2.state
  congr 1; funext k; cases k <;> rfl
theorem clear_embed (n : Nat) (q : ClearSlotsTM2.Label cleanup.length) (S : R→Nat) (f g : EndpointResolveTM2.Frame) :
    embed coreMap (@Label.clear R n) (mem S f) (ClearSlotsTM2.state q (EndpointResolveTM2.mem g))=state (.clear q) S g := by
  unfold embed state mem ClearSlotsTM2.state
  congr 1; funext k; cases k <;> rfl
def reset (f : EndpointResolveTM2.Frame) : EndpointResolveTM2.Frame :=
 {f with endpoint:=[],wireQuery:=[],payload:=[],w:=0,i:=0}
theorem clearMem_agree (f : EndpointResolveTM2.Frame) :
    ClearSlotsTM2.clearMem cleanup (EndpointResolveTM2.mem f)=EndpointResolveTM2.mem (reset f) := by
  funext k
  cases k with
  | reg r => cases r <;> rfl
  | _ => rfl

variable [DecidableEq R]
theorem build_stage (schema : List R) (S : R→Nat) (f : EndpointResolveTM2.Frame) (B : Nat)
    (h : ∀ r∈schema,S r≤B) (hk : f.endpoint=[]) :
    ∃ t≤schema.length*(2*B+5)+2,
      Steps (Turing.TM2.step (program schema)) t
        (state (start schema) S f)
        (state (.resolve (.filter true .start)) S {f with endpoint:=FieldExtractTM2.fields (schema.map S)}) := by
  obtain ⟨t,ht,H⟩ := KeyBuildTM2.build schema S [] B h
  simp only [List.append_nil] at H
  have E := lift_trace buildMap Label.build (mem S f) (KeyBuildTM2.program schema.reverse) (program schema) (build_prog schema) H rfl
  rw [build_embed,build_embed] at E
  have id : {f with endpoint:=[]} = f := by cases f; simp_all
  rw [id] at E
  let g := {f with endpoint:=FieldExtractTM2.fields (schema.map S)}
  have J : Turing.TM2.step (program schema) (state (.build .done) S g)=some (state (.resolve (.filter true .start)) S g) := rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem resolve_stage (schema : List R) (S : R→Nat) (f g : EndpointResolveTM2.Frame) (t : Nat)
    (H : Steps (Turing.TM2.step EndpointResolveTM2.program) t
      (EndpointResolveTM2.state (.filter true .start) f) (EndpointResolveTM2.state .done g)) :
    Steps (Turing.TM2.step (program schema)) (t+1)
      (state (.resolve (.filter true .start)) S f)
      (state (.clear (ClearSlotsTM2.start cleanup)) S g) := by
  have E := lift_trace coreMap (@Label.resolve R schema.reverse.length) (mem S f)
    EndpointResolveTM2.program (program schema) (resolve_prog schema) H rfl
  rw [resolve_embed,resolve_embed] at E
  have J : Turing.TM2.step (program schema) (state (.resolve .done) S g)=
      some (state (.clear (ClearSlotsTM2.start cleanup)) S g) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))

theorem clear_stage (schema : List R) (S : R→Nat) (f : EndpointResolveTM2.Frame) (B : Nat)
    (hb : ∀ r,(EndpointResolveTM2.mem f r).length≤B) (hc : ∀ r,ClearSlotsTM2.clean (EndpointResolveTM2.mem f r)) :
    ∃ t≤5*(B+1)+2,
      Steps (Turing.TM2.step (program schema)) t
        (state (.clear (ClearSlotsTM2.start cleanup)) S f)
        (state .done S (reset f)) := by
  obtain ⟨t,ht,H⟩ := ClearSlotsTM2.run cleanup (EndpointResolveTM2.mem f) B hb hc
  rw [clearMem_agree] at H
  have E := lift_trace coreMap (@Label.clear R schema.reverse.length) (mem S f)
    (ClearSlotsTM2.program cleanup) (program schema) (clear_prog schema) H rfl
  rw [clear_embed,clear_embed] at E
  have J : Turing.TM2.step (program schema) (state (.clear .done) S (reset f))=some (state .done S (reset f)) := rfl
  exact ⟨t+1,by exact Nat.add_le_add_right ht 1,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem endpoint_run (schema : List R) (S : R→Nat) (q : Code→EdgePair Nat) (all : List (Endpoint Code))
    (e : Endpoint Code) (vs : List VertexCode) (out : List Sym) (B C : Nat)
    (hs : schema.map S=endpointFields e) (hS : ∀ r∈schema,S r≤B) (he : e∈all) (hw : logicalVertex q e≤B)
    (hterm : (terminals q all (logicalVertex q e)).length≤B)
    (hb : ∀ r,(EndpointResolveTM2.mem (EndpointResolveTM2.final q all e vs out) r).length≤C)
    (hc : ∀ r,ClearSlotsTM2.clean (EndpointResolveTM2.mem (EndpointResolveTM2.final q all e vs out) r)) :
    let f := reset (EndpointResolveTM2.initial q all e vs out)
    let g := reset (EndpointResolveTM2.final q all e vs out)
    ∃ t≤schema.length*(2*B+5)+5*(rows (EndpointResolveSpec.swapped q all)).length+8*(rows (annotated q all)).length+
        12*B+5*(records (vs.map (key vertexFields))).length+5*(C+1)+65,
      Steps (Turing.TM2.step (program schema)) t (state (start schema) S f) (state .done S g) := by
  let f := reset (EndpointResolveTM2.initial q all e vs out)
  obtain ⟨a,ha,A⟩ := build_stage schema S f B hS rfl
  obtain ⟨b,hb',H⟩ := EndpointResolveTM2.resolve_run q all e vs out B he hw hterm
  have E := resolve_stage schema S (EndpointResolveTM2.initial q all e vs out) (EndpointResolveTM2.final q all e vs out) b H
  have e0 : {f with endpoint:=FieldExtractTM2.fields (schema.map S)}=EndpointResolveTM2.initial q all e vs out := by
    rw [hs]; rfl
  rw [e0] at A
  obtain ⟨c,hc',F⟩ := clear_stage schema S (EndpointResolveTM2.final q all e vs out) C hb hc
  exact ⟨a+(b+1)+c,by omega,(A.thenDo E).thenDo F⟩
#print axioms endpoint_run
end ViramelisII.EndpointKeyEmitTM2
