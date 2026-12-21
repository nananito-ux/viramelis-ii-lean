module
public import Viramelis_II_GateRelationEmitTM2

@[expose] public section
namespace ViramelisII.GateRelationPassTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA records)
open MachineFrame
open UnaryProgramTM2
open StraightLineTM2
open TableEmitTM2
open GateRelationEmitTM2 (R values registrySchema annSchema codes)
open SourceWireRanks (NumericGate)
open GateEmitTM2 (gateAcc accumulation)
open RecordEncoding (key registryFields)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | input | reg (r : R) | scratch | registry | annotation
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def readPlace : GateReadTM2.Idx → Idx
 | .input => .input
 | .reg r => .reg (.gate r)
def readBack : Idx → Option GateReadTM2.Idx
 | .input => some .input
 | .reg (.gate r) => some (.reg r)
 | _ => none
def readMap : StackMap GateReadTM2.Idx Idx :=
 ⟨readPlace,readBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | reg r => cases r <;> simp [readBack] at h; subst i; rfl
     | input => simp [readBack] at h; subst i; rfl
     | _ => simp [readBack] at h⟩

def emitPlace (ann : Bool) : UnaryProgramTM2.Idx R → Idx
 | .reg r => .reg r
 | .scratch => .scratch
 | .output => if ann then .annotation else .registry
def emitBack (ann : Bool) : Idx → Option (UnaryProgramTM2.Idx R)
 | .reg r => some (.reg r)
 | .scratch => some .scratch
 | .registry => if ann then none else some .output
 | .annotation => if ann then some .output else none
 | .input => none
def emitMap (ann : Bool) : StackMap (UnaryProgramTM2.Idx R) Idx :=
 ⟨emitPlace ann,emitBack ann,by intro i; cases ann <;> cases i <;> rfl,
  by intro g i h; cases ann <;> cases g <;> simp [emitBack] at h <;> subst i <;> rfl⟩

def schema (ann : Bool) : List (List R) := if ann then annSchema else registrySchema
def eps (ann : Bool) := blockOps (schema ann)
inductive Label
 | start | read (q : GateReadTM2.Label)
 | emit (ann : Bool) (q : UnaryProgramTM2.Label R (Fin ((eps ann).length+1)))
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def emitStart (ann : Bool) : Label := .emit ann (.run ⟨0,by omega⟩)
def emitEnd (ann : Bool) : Label := if ann then .start else emitStart true
def program : Label → Stmt
 | .start => .peek .input setA (.branch emptyA (jump .done) (jump (.read .start)))
 | .read .done => jump (emitStart false)
 | .read q => liftStmt readMap Label.read (GateReadTM2.program q)
 | .emit ann (.run p) => if p=Fin.last (eps ann).length then jump (emitEnd ann)
     else liftStmt (emitMap ann) (Label.emit ann) (UnaryProgramTM2.program (code (eps ann)) (.run p))
 | .emit ann q => liftStmt (emitMap ann) (Label.emit ann) (UnaryProgramTM2.program (code (eps ann)) q)
 | .done => .halt

def regs (S : GateReadTM2.R → Nat) : R → Nat
 | .gate r => S r
 | .zero => 0
 | .one => 1
def state (q : Label) (inp : List Sym) (S : GateReadTM2.R → Nat) (rs es : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
  | .input => inp
  | .reg r => List.replicate (regs S r) .one
  | .scratch => []
  | .registry => rs
  | .annotation => es⟩
def readFrame (rs es : List Sym) : Idx → List Sym
 | .registry => rs
 | .annotation => es
 | .reg .one => [.one]
 | _ => []
def emitFrame (ann : Bool) (inp rs es : List Sym) : Idx → List Sym
 | .input => inp
 | .registry => if ann then rs else []
 | .annotation => if ann then [] else es
 | _ => []

theorem read_prog (q : GateReadTM2.Label) :
    program (.read q) = liftStmt readMap Label.read (GateReadTM2.program q) ∨ GateReadTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem emit_prog (ann : Bool) (q : UnaryProgramTM2.Label R (Fin ((eps ann).length+1))) :
    program (.emit ann q) = liftStmt (emitMap ann) (Label.emit ann) (UnaryProgramTM2.program (code (eps ann)) q) ∨
      UnaryProgramTM2.program (code (eps ann)) q = .halt := by
  cases q with
  | run p =>
    by_cases h : p=Fin.last (eps ann).length
    · subst p; right; simp [UnaryProgramTM2.program,StraightLineTM2.code]
    · left; simp [program,h]
  | _ => exact Or.inl rfl

theorem read_embed (q : GateReadTM2.Label) (inp : List Sym) (S : GateReadTM2.R → Nat) (rs es : List Sym) :
    embed readMap Label.read (readFrame rs es) (GateReadTM2.cfg q inp S) = state (.read q) inp S rs es := by
  unfold embed GateReadTM2.cfg state
  congr 1
  funext k
  cases k with
  | reg r => cases r <;> rfl
  | _ => rfl

theorem emit_embed (ann : Bool) (q : UnaryProgramTM2.Label R (Fin ((eps ann).length+1)))
    (inp : List Sym) (S : GateReadTM2.R → Nat) (rs es : List Sym) :
    embed (emitMap ann) (Label.emit ann) (emitFrame ann inp rs es) (cfg q (regs S) 0 (if ann then es else rs)) =
      state (.emit ann q) inp S rs es := by
  unfold embed state cfg
  congr 1
  funext k
  cases ann <;> cases k <;> rfl

theorem read_stage (g : NumericGate) (tail : List Sym) (S : GateReadTM2.R → Nat) (rs es : List Sym)
    (h : ReverseFieldTM2.boundary tail) :
    Steps (Turing.TM2.step program) (S .no+S .yes+S .cond+S .output+g.no+g.yes+g.cond+g.output+19)
      (state .start (gateAcc g tail) S rs es)
      (state (emitStart false) tail (GateReadTM2.gateRegs g) rs es) := by
  have H := GateReadTM2.gate_run g tail S h
  have E := lift_trace readMap Label.read (readFrame rs es) GateReadTM2.program program read_prog H rfl
  rw [read_embed,read_embed] at E
  have A : Turing.TM2.step program (state .start (gateAcc g tail) S rs es) =
      some (state (.read .start) (gateAcc g tail) S rs es) := rfl
  have J : Turing.TM2.step program (state (.read .done) tail (GateReadTM2.gateRegs g) rs es) =
      some (state (emitStart false) tail (GateReadTM2.gateRegs g) rs es) := rfl
  have F := (Steps.cons A E).thenDo (Steps.cons J (Steps.nil _))
  convert F using 1

def registryData (g : NumericGate) : List Sym := records ((codes g).map (key registryFields))
def annData (marks : Option (Nat × Bool) → Nat) (g : NumericGate) : List Sym :=
  rows (annotated (NumericRegistry.pair 0 2 marks) (NumericGraph.endpoints (codes g)))

theorem emit_registry (g : NumericGate) (inp rs es : List Sym) (B : Nat) (h : ∀ r,values g r≤B) :
    ∃ t≤28*(2*B+4)+1, Steps (Turing.TM2.step program) t
      (state (emitStart false) inp (GateReadTM2.gateRegs g) rs es)
      (state (emitStart true) inp (GateReadTM2.gateRegs g) ((registryData g).reverse++rs) es) := by
  obtain ⟨t,ht,H⟩ := GateRelationEmitTM2.registry_run g rs B h
  have E := lift_trace (emitMap false) (Label.emit false) (emitFrame false inp rs es)
    (UnaryProgramTM2.program (code (eps false))) program (emit_prog false) H rfl
  have A := emit_embed false (.run ⟨0,by omega⟩) inp (GateReadTM2.gateRegs g) rs es
  have C := emit_embed false (.run (Fin.last (eps false).length)) inp (GateReadTM2.gateRegs g)
      ((registryData g).reverse++rs) es
  have e : emitFrame false inp rs es = emitFrame false inp ((registryData g).reverse++rs) es := by
    funext k; cases k <;> rfl
  simp only [Bool.false_eq_true,ite_false] at A C
  change Steps _ t (embed (emitMap false) (Label.emit false) (emitFrame false inp rs es)
       (cfg (.run ⟨0,by omega⟩) (regs (GateReadTM2.gateRegs g)) 0 rs))
       (embed (emitMap false) (Label.emit false) (emitFrame false inp rs es)
       (cfg (.run (Fin.last (eps false).length)) (regs (GateReadTM2.gateRegs g)) 0 ((registryData g).reverse++rs))) at E
  rw [A,e,C] at E
  have J : Turing.TM2.step program (state (.emit false (.run (Fin.last (eps false).length))) inp
    (GateReadTM2.gateRegs g) ((registryData g).reverse++rs) es) =
    some (state (emitStart true) inp (GateReadTM2.gateRegs g) ((registryData g).reverse++rs) es) := by simp [program,state,jump,emitEnd]
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem emit_annotation (g : NumericGate) (marks : Option (Nat × Bool) → Nat) (inp rs es : List Sym)
    (B : Nat) (h : ∀ r,values g r≤B) :
    ∃ t≤176*(2*B+4)+1, Steps (Turing.TM2.step program) t
      (state (emitStart true) inp (GateReadTM2.gateRegs g) rs es)
      (state .start inp (GateReadTM2.gateRegs g) rs ((annData marks g).reverse++es)) := by
  obtain ⟨t,ht,H⟩ := GateRelationEmitTM2.ann_run g marks es B h
  have E := lift_trace (emitMap true) (Label.emit true) (emitFrame true inp rs es)
    (UnaryProgramTM2.program (code (eps true))) program (emit_prog true) H rfl
  have A := emit_embed true (.run ⟨0,by omega⟩) inp (GateReadTM2.gateRegs g) rs es
  have C := emit_embed true (.run (Fin.last (eps true).length)) inp (GateReadTM2.gateRegs g)
      rs ((annData marks g).reverse++es)
  have e : emitFrame true inp rs es = emitFrame true inp rs ((annData marks g).reverse++es) := by
    funext k; cases k <;> rfl
  simp only [ite_true] at A C
  change Steps _ t (embed (emitMap true) (Label.emit true) (emitFrame true inp rs es)
       (cfg (.run ⟨0,by omega⟩) (regs (GateReadTM2.gateRegs g)) 0 es))
       (embed (emitMap true) (Label.emit true) (emitFrame true inp rs es)
       (cfg (.run (Fin.last (eps true).length)) (regs (GateReadTM2.gateRegs g)) 0 ((annData marks g).reverse++es))) at E
  rw [A,e,C] at E
  have J : Turing.TM2.step program (state (.emit true (.run (Fin.last (eps true).length))) inp
    (GateReadTM2.gateRegs g) rs ((annData marks g).reverse++es)) =
    some (state .start inp (GateReadTM2.gateRegs g) rs ((annData marks g).reverse++es)) := by simp [program,state,jump,emitEnd]
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

#print axioms read_stage
#print axioms emit_registry
#print axioms emit_annotation
end ViramelisII.GateRelationPassTM2
