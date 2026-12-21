module
public import Viramelis_II_RegistryResetTM2

@[expose] public section
namespace ViramelisII.RegistryComposeMachineTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open MachineFrame
open RegistryRowEmitTM2 (Mode values consistent)
open RegistryRowMachineTM2 (registryData annData)
open UnaryProgramTM2
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | row (r : RegistryRowMachineTM2.Idx)
 | gateReg (r : GateRelationEmitTM2.R) | gateScratch
 | wires | gates | markInput (b : Bool) | outID | resetOut
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def rowMap : StackMap RegistryRowMachineTM2.Idx Idx :=
 ⟨Idx.row,fun | .row i => some i | _ => none,
 by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def guardPlace : GuardPassTM2.Idx → Idx
 | .input => .wires
 | .core r => .row r
def guardBack : Idx → Option GuardPassTM2.Idx
 | .wires => some .input
 | .row r => some (.core r)
 | _ => none
def guardMap : StackMap GuardPassTM2.Idx Idx :=
 ⟨guardPlace,guardBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g <;> simp [guardBack] at h <;> subst i <;> rfl⟩
def gatePlace : GateRelationPassTM2.Idx → Idx
 | .input => .gates
 | .reg r => .gateReg r
 | .scratch => .gateScratch
 | .registry => .row .registry
 | .annotation => .row .annotation
def gateBack : Idx → Option GateRelationPassTM2.Idx
 | .gates => some .input
 | .gateReg r => some (.reg r)
 | .gateScratch => some .scratch
 | .row .registry => some .registry
 | .row .annotation => some .annotation
 | _ => none
def gateMap : StackMap GateRelationPassTM2.Idx Idx :=
 ⟨gatePlace,gateBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | row r => cases r <;> simp [gateBack] at h <;> subst i <;> rfl
     | gates | gateReg _ | gateScratch => simp [gateBack] at h; subst i; rfl
     | _ => simp [gateBack] at h⟩
def markPlace : MarkRegistryPassTM2.Idx → Idx
 | .input b => .markInput b
 | .core r => .row r
def markBack : Idx → Option MarkRegistryPassTM2.Idx
 | .markInput b => some (.input b)
 | .row r => some (.core r)
 | _ => none
def markMap : StackMap MarkRegistryPassTM2.Idx Idx :=
 ⟨markPlace,markBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g <;> simp [markBack] at h <;> subst i <;> rfl⟩
def resetPlace : UnaryProgramTM2.Idx RegistryResetTM2.R → Idx
 | .reg (.row r) => .row (.reg r)
 | .reg .source => .outID
 | .scratch => .row .scratch
 | .output => .resetOut
def resetBack : Idx → Option (UnaryProgramTM2.Idx RegistryResetTM2.R)
 | .row (.reg r) => some (.reg (.row r))
 | .outID => some (.reg .source)
 | .row .scratch => some .scratch
 | .resetOut => some .output
 | _ => none
def resetMap : StackMap (UnaryProgramTM2.Idx RegistryResetTM2.R) Idx :=
 ⟨resetPlace,resetBack,by intro i; cases i with
    | reg r => cases r <;> rfl
    | _ => rfl,
  by intro g i h; cases g with
    | row r => cases r <;> simp [resetBack] at h <;> subst i <;> rfl
    | outID | resetOut => simp [resetBack] at h; subst i; rfl
    | _ => simp [resetBack] at h⟩

inductive Phase | control | output | noneMark
noncomputable instance : Fintype Phase := derive_fintype% Phase
def mode : Phase → Mode
 | .control => .control
 | .output => .output
 | .noneMark => .noneMark

inductive Label
 | row (p : Phase) (q : RegistryRowMachineTM2.Label)
 | guard (q : GuardPassTM2.Label)
 | gate (q : GateRelationPassTM2.Label)
 | reset (none : Bool) (q : UnaryProgramTM2.Label RegistryResetTM2.R RegistryResetTM2.P)
 | mark (q : MarkRegistryPassTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def rowStart (p : Phase) : Label := .row p (RegistryRowMachineTM2.start (mode p) false)
def rowEnd : Phase → Label
 | .control => .guard .start
 | .output => .reset true (.run .clear)
 | .noneMark => .mark .start
def resetEnd (none : Bool) : Label := if none then rowStart .noneMark else rowStart .output
def program : Label → Stmt
 | .row p .done => jump (rowEnd p)
 | .row p q => liftStmt rowMap (Label.row p) (RegistryRowMachineTM2.program q)
 | .guard .done => jump (.gate .start)
 | .guard q => liftStmt guardMap Label.guard (GuardPassTM2.program q)
 | .gate .done => jump (.reset false (.run .clear))
 | .gate q => liftStmt gateMap Label.gate (GateRelationPassTM2.program q)
 | .reset n (.run .done) => jump (resetEnd n)
 | .reset n q => liftStmt resetMap (Label.reset n) (UnaryProgramTM2.program (RegistryResetTM2.prog n) q)
 | .mark .done => jump .done
 | .mark q => liftStmt markMap Label.mark (MarkRegistryPassTM2.program q)
 | .done => .halt

structure Frame where
 wires : List Sym
 gates : List Sym
 z : List Sym
 o : List Sym
 rs : List Sym
 es : List Sym
 w : Nat
 i : Nat
 outID : Nat
 G : GateReadTM2.R → Nat

def mem (f : Frame) : Idx → List Sym
 | .row r => (RegistryRowMachineTM2.state .done f.w f.i f.rs f.es).stk r
 | .gateReg r => List.replicate (GateRelationPassTM2.regs f.G r) .one
 | .gateScratch => []
 | .wires => f.wires
 | .gates => f.gates
 | .markInput b => if b then f.o else f.z
 | .outID => List.replicate f.outID .one
 | .resetOut => []
def state (q : Label) (f : Frame) : Cfg := ⟨some q,blankVars,mem f⟩

theorem row_prog (p : Phase) (q : RegistryRowMachineTM2.Label) :
    program (.row p q)=liftStmt rowMap (Label.row p) (RegistryRowMachineTM2.program q) ∨ RegistryRowMachineTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem guard_prog (q : GuardPassTM2.Label) :
    program (.guard q)=liftStmt guardMap Label.guard (GuardPassTM2.program q) ∨ GuardPassTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem gate_prog (q : GateRelationPassTM2.Label) :
    program (.gate q)=liftStmt gateMap Label.gate (GateRelationPassTM2.program q) ∨ GateRelationPassTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem reset_prog (n : Bool) (q : UnaryProgramTM2.Label RegistryResetTM2.R RegistryResetTM2.P) :
    program (.reset n q)=liftStmt resetMap (Label.reset n) (UnaryProgramTM2.program (RegistryResetTM2.prog n) q) ∨
      UnaryProgramTM2.program (RegistryResetTM2.prog n) q=.halt := by
  cases q with
  | run p => cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
  | _ => exact Or.inl rfl
theorem mark_prog (q : MarkRegistryPassTM2.Label) :
    program (.mark q)=liftStmt markMap Label.mark (MarkRegistryPassTM2.program q) ∨ MarkRegistryPassTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem row_embed (p : Phase) (q : RegistryRowMachineTM2.Label) (f : Frame) (w i : Nat) (rs es : List Sym) :
    embed rowMap (Label.row p) (mem f) (RegistryRowMachineTM2.state q w i rs es) =
      state (.row p q) {f with w:=w,i:=i,rs:=rs,es:=es} := by
  unfold embed state mem RegistryRowMachineTM2.state
  congr 1
  funext k; cases k <;> rfl
theorem guard_embed (q : GuardPassTM2.Label) (f : Frame) (inp : List Sym) (w i : Nat) (rs es : List Sym) :
    embed guardMap Label.guard (mem f) (GuardPassTM2.state q inp w i rs es) =
      state (.guard q) {f with wires:=inp,w:=w,i:=i,rs:=rs,es:=es} := by
  unfold embed state mem GuardPassTM2.state
  congr 1
  funext k; cases k <;> rfl
theorem gate_embed (q : GateRelationPassTM2.Label) (f : Frame) (inp : List Sym) (G : GateReadTM2.R→Nat) (rs es : List Sym) :
    embed gateMap Label.gate (mem f) (GateRelationPassTM2.state q inp G rs es) =
      state (.gate q) {f with gates:=inp,G:=G,rs:=rs,es:=es} := by
  unfold embed state mem GateRelationPassTM2.state
  congr 1
  funext k
  cases k with
  | row r => cases r <;> rfl
  | _ => rfl
theorem mark_embed (q : MarkRegistryPassTM2.Label) (f : Frame) (zs os : List Sym) (w i : Nat) (rs es : List Sym) :
    embed markMap Label.mark (mem f) (MarkRegistryPassTM2.state q zs os w i rs es) =
      state (.mark q) {f with z:=zs,o:=os,w:=w,i:=i,rs:=rs,es:=es} := by
  unfold embed state mem MarkRegistryPassTM2.state
  congr 1
  funext k; cases k <;> rfl
theorem reset_embed (n : Bool) (q : UnaryProgramTM2.Label RegistryResetTM2.R RegistryResetTM2.P)
    (f : Frame) (w i outID : Nat) :
    embed resetMap (Label.reset n) (mem f) (cfg q (RegistryResetTM2.regs w i outID) 0 []) =
      state (.reset n q) {f with w:=w,i:=i,outID:=outID} := by
  unfold embed state mem cfg
  congr 1
  funext k
  cases k with
  | row r => cases r <;> rfl
  | _ => rfl

theorem row_stage (p : Phase) (f : Frame) (m : Option (Nat × Bool) → Nat) (B : Nat)
    (hm : consistent (mode p) f.w f.i m) (hw : f.w≤B) (hi : f.i≤B) (hb : 3≤B) :
    let rs := (registryData (mode p) f.w f.i).reverse++f.rs
    let es := (annData (mode p) f.w f.i m).reverse++f.es
    ∃ t≤102*(2*B+4)+3, Steps (Turing.TM2.step program) t
      (state (rowStart p) f) (state (rowEnd p) {f with rs:=rs,es:=es}) := by
  obtain ⟨t,ht,H⟩ := RegistryRowMachineTM2.row_run (mode p) f.w f.i m hm f.rs f.es B
    (RegistryRowEmitTM2.value_bound _ _ _ hw hi hb)
  have E := lift_trace rowMap (Label.row p) (mem f) RegistryRowMachineTM2.program program (row_prog p) H rfl
  rw [row_embed,row_embed] at E
  let g := {f with rs:=(registryData (mode p) f.w f.i).reverse++f.rs, es:=(annData (mode p) f.w f.i m).reverse++f.es}
  have J : Turing.TM2.step program (state (.row p .done) g)=some (state (rowEnd p) g) := rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem guard_stage (f : Frame) (ws : List Nat) (m : Option (Nat × Bool) → Nat) (B : Nat)
    (h : f.wires=AllPhysicalTM2.wireInputs ws) (hw : f.w≤B) (hws : ∀ w∈ws,w≤B) (hi : f.i≤B) (hb : 3≤B) :
    ∃ t z, t≤ws.length*(220*B+450)+2 ∧ z≤B ∧
      Steps (Turing.TM2.step program) t (state (.guard .start) f)
        (state (.gate .start) {f with wires:=[],w:=z,rs:=(GuardPassTM2.allRegistry ws).reverse++f.rs, es:=(GuardPassTM2.allAnn m ws).reverse++f.es}) := by
  obtain ⟨t,z,ht,hz,H⟩ := GuardPassTM2.pass_run ws f.w f.i B f.rs f.es m hw hws hi hb
  have E := lift_trace guardMap Label.guard (mem f) GuardPassTM2.program program guard_prog H rfl
  rw [guard_embed,guard_embed,← h] at E
  let g := {f with wires:=[],w:=z,rs:=(GuardPassTM2.allRegistry ws).reverse++f.rs, es:=(GuardPassTM2.allAnn m ws).reverse++f.es}
  have J : Turing.TM2.step program (state (.guard .done) g)=some (state (.gate .start) g) := rfl
  exact ⟨t+1,z,by omega,hz,E.thenDo (Steps.cons J (Steps.nil _))⟩
theorem gate_stage (f : Frame) (gs : List SourceWireRanks.NumericGate) (m : Option (Nat × Bool) → Nat) (B : Nat)
    (h : f.gates=GateEmitTM2.accumulation gs []) (hG : ∀ r,f.G r≤B)
    (hgs : ∀ g∈gs,∀ r,GateReadTM2.gateRegs g r≤B) (hb : 1≤B) :
    ∃ t Z, t≤gs.length*(500*B+1000)+2 ∧ (∀ r,Z r≤B) ∧
      Steps (Turing.TM2.step program) t (state (.gate .start) f)
        (state (.reset false (.run .clear)) {f with gates:=[],G:=Z, rs:=(GateRelationPassTM2.allRegistry gs.reverse).reverse++f.rs, es:=(GateRelationPassTM2.allAnn m gs.reverse).reverse++f.es}) := by
  obtain ⟨t,Z,ht,hZ,H⟩ := GateRelationPassTM2.pass_run gs f.G m f.rs f.es B hG hgs hb
  have E := lift_trace gateMap Label.gate (mem f) GateRelationPassTM2.program program gate_prog H rfl
  rw [gate_embed,gate_embed,← h] at E
  let g := {f with gates:=[],G:=Z,rs:=(GateRelationPassTM2.allRegistry gs.reverse).reverse++f.rs, es:=(GateRelationPassTM2.allAnn m gs.reverse).reverse++f.es}
  have J : Turing.TM2.step program (state (.gate .done) g)=some (state (.reset false (.run .clear)) g) := rfl
  exact ⟨t+1,Z,by omega,hZ,E.thenDo (Steps.cons J (Steps.nil _))⟩
theorem reset_stage (n : Bool) (f : Frame) :
    let w := if n then 3 else f.outID
    Steps (Turing.TM2.step program) (f.w+2*w+6)
      (state (.reset n (.run .clear)) f) (state (resetEnd n) {f with w:=w}) := by
  have H := RegistryResetTM2.reset_run n f.w f.i f.outID []
  have E := lift_trace resetMap (Label.reset n) (mem f) (UnaryProgramTM2.program (RegistryResetTM2.prog n)) program (reset_prog n) H rfl
  rw [reset_embed,reset_embed] at E
  let g := {f with w:=if n then 3 else f.outID}
  have J : Turing.TM2.step program (state (.reset n (.run .done)) g)=some (state (resetEnd n) g) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))
theorem mark_stage (f : Frame) (zs os : List Nat) (m : Option (Nat × Bool) → Nat) (B : Nat)
    (h0 : f.z=AllPhysicalTM2.wireInputs zs) (h1 : f.o=AllPhysicalTM2.wireInputs os)
    (hl : zs.length=os.length) (hz : ∀ x∈zs,x≤B) (ho : ∀ x∈os,x≤B)
    (hmz : ∀ j (hj:j<zs.length),m (some (f.i+j,false))=zs[j])
    (hmo : ∀ j (hj:j<os.length),m (some (f.i+j,true))=os[j])
    (hw : f.w≤B) (hi : f.i+zs.length≤B) (hb : 3≤B) :
    ∃ t w, t≤zs.length*(420*B+850)+2 ∧ w≤B ∧
      Steps (Turing.TM2.step program) t (state (.mark .start) f)
        (state .done {f with z:=[],o:=[],w:=w,i:=f.i+zs.length, rs:=(MarkRegistryPassTM2.allRegistry f.i zs).reverse++f.rs, es:=(MarkRegistryPassTM2.allAnn m f.i zs).reverse++f.es}) := by
  obtain ⟨t,w,ht,hw',H⟩ := MarkRegistryPassTM2.same_length zs os f.i f.w B f.rs f.es m hl hz ho hmz hmo hw hi hb
  have E := lift_trace markMap Label.mark (mem f) MarkRegistryPassTM2.program program mark_prog H rfl
  rw [mark_embed,mark_embed,← h0,← h1] at E
  let g := {f with z:=[],o:=[],w:=w,i:=f.i+zs.length, rs:=(MarkRegistryPassTM2.allRegistry f.i zs).reverse++f.rs, es:=(MarkRegistryPassTM2.allAnn m f.i zs).reverse++f.es}
  have J : Turing.TM2.step program (state (.mark .done) g)=some (state .done g) := rfl
  exact ⟨t+1,w,by omega,hw',E.thenDo (Steps.cons J (Steps.nil _))⟩

#print axioms row_stage
#print axioms guard_stage
#print axioms gate_stage
#print axioms reset_stage
#print axioms mark_stage
end ViramelisII.RegistryComposeMachineTM2
