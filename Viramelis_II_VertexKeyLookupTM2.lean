module
public import Viramelis_II_HeaderSerializeTM2

@[expose] public section
namespace ViramelisII.VertexKeyLookupTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars records word)
open MachineFrame
open NumericPhysical (VertexCode)
open RecordEncoding (key vertexFields)
open GateEmitTM2 (rfield)
local instance : Inhabited Sym := ⟨.blank⟩
variable {R : Type}

inductive Idx (R : Type) | reg (r : R) | scratch | table | key | dataScratch | keyScratch | counter | output
 deriving DecidableEq
noncomputable instance [Fintype R] : Fintype (Idx R) := derive_fintype% (Idx R)

def buildPlace : UnaryProgramTM2.Idx R → Idx R
 | .reg r => .reg r
 | .scratch => .scratch
 | .output => .key
def buildBack : Idx R → Option (UnaryProgramTM2.Idx R)
 | .reg r => some (.reg r)
 | .scratch => some .scratch
 | .key => some .output
 | _ => none
def buildMap : StackMap (UnaryProgramTM2.Idx R) (Idx R) :=
 ⟨buildPlace,buildBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g <;> simp [buildBack] at h <;> subst i <;> rfl⟩
def lookPlace : LookupEmitTM2.Idx → Idx R
 | .core .data => .table
 | .core .key => .key
 | .core .dataScratch => .dataScratch
 | .core .keyScratch => .keyScratch
 | .core .counter => .counter
 | .output => .output
def lookBack : Idx R → Option LookupEmitTM2.Idx
 | .table => some (.core .data)
 | .key => some (.core .key)
 | .dataScratch => some (.core .dataScratch)
 | .keyScratch => some (.core .keyScratch)
 | .counter => some (.core .counter)
 | .output => some .output
 | _ => none
def lookMap : StackMap LookupEmitTM2.Idx (Idx R) :=
 ⟨lookPlace,lookBack,by intro i; cases i with
   | core r => cases r <;> rfl
   | output => rfl,
  by intro g i h; cases g <;> simp [lookBack] at h <;> subst i <;> rfl⟩

inductive Label (R : Type) (n : Nat)
 | build (q : KeyBuildTM2.Label R n) | lookup (q : LookupEmitTM2.Label) | done
noncomputable instance [Fintype R] (n : Nat) : Fintype (Label R n) := derive_fintype% (Label R n)
abbrev Stmt (R : Type) (n : Nat) := Turing.TM2.Stmt (fun _ : Idx R=>Sym) (Label R n) Vars
abbrev Cfg (R : Type) (n : Nat) := Turing.TM2.Cfg (fun _ : Idx R=>Sym) (Label R n) Vars
def jump {n : Nat} (l : Label R n) : Stmt R n := .load (fun _=>blankVars) (.goto (fun _=>l))
def program (schema : List R) : Label R schema.reverse.length → Stmt R schema.reverse.length
 | .build .done => jump (.lookup (.lookup .start))
 | .build q => liftStmt buildMap Label.build (KeyBuildTM2.program schema.reverse q)
 | .lookup .done => jump .done
 | .lookup q => liftStmt lookMap Label.lookup (LookupEmitTM2.program q)
 | .done => .halt
def start (schema : List R) : Label R schema.reverse.length := .build (.run ⟨0,by omega⟩)
def mem (S : R→Nat) (data k out : List Sym) : Idx R→List Sym
 | .reg r => List.replicate (S r) .one
 | .table => data
 | .key => k
 | .output => out
 | _=>[]
def cfg {n : Nat} (q : Label R n) (S : R→Nat) (data k out : List Sym) : Cfg R n := ⟨some q,blankVars,mem S data k out⟩
def buildFrame (data out : List Sym) : Idx R→List Sym
 | .table => data
 | .output => out
 | _=>[]
def lookFrame (S : R→Nat) : Idx R→List Sym
 | .reg r => List.replicate (S r) .one
 | _=>[]
theorem build_prog (schema : List R) (q : KeyBuildTM2.Label R schema.reverse.length) :
    program schema (.build q)=liftStmt buildMap Label.build (KeyBuildTM2.program schema.reverse q) ∨ KeyBuildTM2.program schema.reverse q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem look_prog (schema : List R) (q : LookupEmitTM2.Label) :
    program schema (.lookup q)=liftStmt lookMap Label.lookup (LookupEmitTM2.program q) ∨ LookupEmitTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem build_embed {n : Nat} (q : KeyBuildTM2.Label R n) (S : R→Nat) (data k out : List Sym) :
    embed buildMap Label.build (buildFrame data out) (KeyBuildTM2.cfg q S k)=cfg (.build q) S data k out := by
  unfold embed cfg KeyBuildTM2.cfg
  congr 1
  funext k; cases k <;> rfl
theorem look_embed (n : Nat) (q : LookupEmitTM2.Label) (S : R→Nat) (data k out : List Sym) :
    embed lookMap (@Label.lookup R n) (lookFrame S) (LookupEmitTM2.cfg q data k 0 out)=cfg (.lookup q) S data k out := by
  unfold embed cfg LookupEmitTM2.cfg
  congr 1
  funext k; cases k <;> rfl

variable [DecidableEq R]
theorem vertex_run (schema : List R) (S : R→Nat) (vs : List VertexCode) (v : VertexCode) (out : List Sym)
    (B : Nat) (h : schema.map S=vertexFields v) (hb : ∀ r∈schema,S r≤B) :
    let data := records (vs.map (key vertexFields))
    ∃ t≤schema.length*(2*B+5)+5*data.length+(key vertexFields v).length+8,
      Steps (Turing.TM2.step (program schema)) t
        (cfg (start schema) S data [] out)
        (cfg .done S data [] (rfield (vs.idxOf v) out)) := by
  let data := records (vs.map (key vertexFields))
  obtain ⟨a,ha,A⟩ := KeyBuildTM2.build schema S [] B hb
  simp only [List.append_nil,h] at A
  have E := lift_trace buildMap Label.build (buildFrame data out) (KeyBuildTM2.program schema.reverse)
    (program schema) (build_prog schema) A rfl
  rw [build_embed,build_embed] at E
  obtain ⟨b,hb',H⟩ := LookupEmitTM2.encoded_run vertexFields RecordEncoding.vertexFields_inj vs v out
  have F := lift_trace lookMap (@Label.lookup R schema.reverse.length) (lookFrame S) LookupEmitTM2.program
     (program schema) (look_prog schema) H rfl
  rw [look_embed,look_embed] at F
  have J : Turing.TM2.step (program schema) (cfg (.build .done) S data (FieldExtractTM2.fields (vertexFields v)) out) =
    some (cfg (.lookup (.lookup .start)) S data (word (key vertexFields v)) out) := rfl
  have K : Turing.TM2.step (program schema) (cfg (.lookup .done) S data [] (rfield (vs.idxOf v) out)) =
    some (cfg .done S data [] (rfield (vs.idxOf v) out)) := rfl
  refine ⟨a+b+2,?_,?_⟩
  · omega
  · exact (E.thenDo (Steps.cons J F)).thenDo (Steps.cons K (Steps.nil _))
#print axioms vertex_run
end ViramelisII.VertexKeyLookupTM2
