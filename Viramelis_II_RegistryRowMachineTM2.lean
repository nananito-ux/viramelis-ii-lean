module
public import Viramelis_II_ForwardFieldTM2

@[expose] public section
namespace ViramelisII.RegistryRowMachineTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars records)
open MachineFrame
open UnaryProgramTM2
open StraightLineTM2
open TableEmitTM2
open RegistryRowEmitTM2 (Mode R values registrySchema annSchema codes consistent)
open RecordEncoding (key registryFields)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | reg (r : R) | scratch | registry | annotation
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def emitPlace (ann : Bool) : UnaryProgramTM2.Idx R → Idx
 | .reg r => .reg r
 | .scratch => .scratch
 | .output => if ann then .annotation else .registry
def emitBack (ann : Bool) : Idx → Option (UnaryProgramTM2.Idx R)
 | .reg r => some (.reg r)
 | .scratch => some .scratch
 | .registry => if ann then none else some .output
 | .annotation => if ann then some .output else none
def emitMap (ann : Bool) : StackMap (UnaryProgramTM2.Idx R) Idx :=
 ⟨emitPlace ann,emitBack ann,by intro i; cases ann <;> cases i <;> rfl,
  by intro g i h; cases ann <;> cases g <;> simp [emitBack] at h <;> subst i <;> rfl⟩

def schema (m : Mode) (ann : Bool) : List (List R) := if ann then annSchema m else registrySchema m
def eps (m : Mode) (ann : Bool) := blockOps (schema m ann)
inductive Label
 | emit (m : Mode) (ann : Bool) (q : UnaryProgramTM2.Label R (Fin ((eps m ann).length+1)))
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def start (m : Mode) (ann : Bool) : Label := .emit m ann (.run ⟨0,by omega⟩)
def finish (m : Mode) (ann : Bool) : Label := if ann then .done else start m true
def program : Label → Stmt
 | .emit m ann (.run p) => if p=Fin.last (eps m ann).length then jump (finish m ann)
      else liftStmt (emitMap ann) (Label.emit m ann) (UnaryProgramTM2.program (code (eps m ann)) (.run p))
 | .emit m ann q => liftStmt (emitMap ann) (Label.emit m ann) (UnaryProgramTM2.program (code (eps m ann)) q)
 | .done => .halt
def state (q : Label) (w i : Nat) (rs es : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
   | .reg r => List.replicate (values w i r) .one
   | .scratch => []
   | .registry => rs
   | .annotation => es⟩
def emitFrame (ann : Bool) (rs es : List Sym) : Idx → List Sym
 | .registry => if ann then rs else []
 | .annotation => if ann then [] else es
 | _ => []
theorem emit_prog (m : Mode) (ann : Bool) (q : UnaryProgramTM2.Label R (Fin ((eps m ann).length+1))) :
    program (.emit m ann q) = liftStmt (emitMap ann) (Label.emit m ann) (UnaryProgramTM2.program (code (eps m ann)) q) ∨
      UnaryProgramTM2.program (code (eps m ann)) q = .halt := by
  cases q with
  | run p =>
    by_cases h : p=Fin.last (eps m ann).length
    · subst p; right; simp [UnaryProgramTM2.program,StraightLineTM2.code]
    · left; simp [program,h]
  | _ => exact Or.inl rfl
theorem emit_embed (m : Mode) (ann : Bool) (q : UnaryProgramTM2.Label R (Fin ((eps m ann).length+1)))
    (w i : Nat) (rs es : List Sym) :
    embed (emitMap ann) (Label.emit m ann) (emitFrame ann rs es) (cfg q (values w i) 0 (if ann then es else rs)) =
      state (.emit m ann q) w i rs es := by
  unfold embed state cfg
  congr 1
  funext k
  cases ann <;> cases k <;> rfl

def registryData (m : Mode) (w i : Nat) : List Sym := records ((codes m w i).map (key registryFields))
def annData (m : Mode) (w i : Nat) (marks : Option (Nat × Bool) → Nat) : List Sym :=
  rows (annotated (NumericRegistry.pair 0 2 marks) (NumericGraph.endpoints (codes m w i)))

theorem emit_registry (m : Mode) (w i : Nat) (rs es : List Sym) (B : Nat) (h : ∀ r,values w i r≤B) :
    ∃ t≤14*(2*B+4)+1, Steps (Turing.TM2.step program) t
      (state (start m false) w i rs es)
      (state (start m true) w i ((registryData m w i).reverse++rs) es) := by
  obtain ⟨t,ht,H⟩ := RegistryRowEmitTM2.registry_run m w i rs B h
  have E := lift_trace (emitMap false) (Label.emit m false) (emitFrame false rs es)
    (UnaryProgramTM2.program (code (eps m false))) program (emit_prog m false) H rfl
  have A := emit_embed m false (.run ⟨0,by omega⟩) w i rs es
  have C := emit_embed m false (.run (Fin.last (eps m false).length)) w i ((registryData m w i).reverse++rs) es
  have e : emitFrame false rs es = emitFrame false ((registryData m w i).reverse++rs) es := by
    funext k; cases k <;> rfl
  simp only [Bool.false_eq_true,ite_false] at A C
  change Steps _ t (embed (emitMap false) (Label.emit m false) (emitFrame false rs es)
       (cfg (.run ⟨0,by omega⟩) (values w i) 0 rs))
       (embed (emitMap false) (Label.emit m false) (emitFrame false rs es)
       (cfg (.run (Fin.last (eps m false).length)) (values w i) 0 ((registryData m w i).reverse++rs))) at E
  rw [A,e,C] at E
  have J : Turing.TM2.step program (state (.emit m false (.run (Fin.last (eps m false).length))) w i
       ((registryData m w i).reverse++rs) es) =
    some (state (start m true) w i ((registryData m w i).reverse++rs) es) := by simp [program,state,jump,finish]
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem emit_annotation (m : Mode) (w i : Nat) (marks : Option (Nat × Bool) → Nat) (hm : consistent m w i marks)
    (rs es : List Sym) (B : Nat) (h : ∀ r,values w i r≤B) :
    ∃ t≤88*(2*B+4)+1, Steps (Turing.TM2.step program) t
      (state (start m true) w i rs es)
      (state .done w i rs ((annData m w i marks).reverse++es)) := by
  obtain ⟨t,ht,H⟩ := RegistryRowEmitTM2.ann_run m w i marks hm es B h
  have E := lift_trace (emitMap true) (Label.emit m true) (emitFrame true rs es)
    (UnaryProgramTM2.program (code (eps m true))) program (emit_prog m true) H rfl
  have A := emit_embed m true (.run ⟨0,by omega⟩) w i rs es
  have C := emit_embed m true (.run (Fin.last (eps m true).length)) w i rs ((annData m w i marks).reverse++es)
  have e : emitFrame true rs es = emitFrame true rs ((annData m w i marks).reverse++es) := by funext k; cases k <;> rfl
  simp only [ite_true] at A C
  change Steps _ t (embed (emitMap true) (Label.emit m true) (emitFrame true rs es)
       (cfg (.run ⟨0,by omega⟩) (values w i) 0 es))
       (embed (emitMap true) (Label.emit m true) (emitFrame true rs es)
       (cfg (.run (Fin.last (eps m true).length)) (values w i) 0 ((annData m w i marks).reverse++es))) at E
  rw [A,e,C] at E
  have J : Turing.TM2.step program (state (.emit m true (.run (Fin.last (eps m true).length))) w i rs
      ((annData m w i marks).reverse++es)) =
    some (state .done w i rs ((annData m w i marks).reverse++es)) := by simp [program,state,jump,finish]
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem row_run (m : Mode) (w i : Nat) (marks : Option (Nat × Bool) → Nat) (hm : consistent m w i marks)
    (rs es : List Sym) (B : Nat) (h : ∀ r,values w i r≤B) :
    ∃ t≤102*(2*B+4)+2, Steps (Turing.TM2.step program) t
      (state (start m false) w i rs es)
      (state .done w i ((registryData m w i).reverse++rs) ((annData m w i marks).reverse++es)) := by
  obtain ⟨a,ha,A⟩ := emit_registry m w i rs es B h
  obtain ⟨b,hb,H⟩ := emit_annotation m w i marks hm ((registryData m w i).reverse++rs) es B h
  exact ⟨a+b,by omega,A.thenDo H⟩

#print axioms row_run
end ViramelisII.RegistryRowMachineTM2
