module
public import Viramelis_II_SwapPrepTM2
public import Viramelis_II_FlagSerializeTM2
public import Viramelis_II_RegSerializeRun

@[expose] public section
namespace ViramelisII.SerializeAllTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars word records)
open RecordFilterTM2 (rows)
open MachineFrame
open NumericRegistry (Code)
open NumericPhysical (VertexCode FlagCode flagEnds serializeTokens)
open DataRealization (Endpoint logicalVertex terminals)
open RecordEncoding (key vertexFields flagFields registryFields)
open TerminalFilterTM2 (annotated)
open EndpointResolveSpec (swapped)
open GateEmitTM2 (rfield)
open RegSerializeSpec
local instance : Inhabited Sym := ⟨.blank⟩
inductive Idx
 | ann | swap | vertices | flags | regs | acc | result | reverseScratch
 | prepTmp (r : SwapPrepTM2.Idx)
 | headerTmp (r : HeaderSerializeTM2.Idx)
 | flagTmp (r : FlagSerializeTM2.Idx)
 | regTmp (r : RegSerializeTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def prepPlace : SwapPrepTM2.Idx→Idx
 | .ann => .ann
 | .swap => .swap
 | r => .prepTmp r
def prepBack : Idx→Option SwapPrepTM2.Idx
 | .ann => some .ann
 | .swap => some .swap
 | .prepTmp .ann | .prepTmp .swap => none
 | .prepTmp r => some r
 | _ => none
def prepMap : StackMap SwapPrepTM2.Idx Idx :=
 ⟨prepPlace,prepBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | prepTmp r => cases r <;> simp [prepBack] at h <;> subst i <;> rfl
     | ann | swap => simp [prepBack] at h; subst i; rfl
     | _ => simp [prepBack] at h⟩
def headerPlace : HeaderSerializeTM2.Idx→Idx
 | .vertices => .vertices
 | .flags => .flags
 | .output => .acc
 | r => .headerTmp r
def headerBack : Idx→Option HeaderSerializeTM2.Idx
 | .vertices => some .vertices
 | .flags => some .flags
 | .acc => some .output
 | .headerTmp .vertices | .headerTmp .flags | .headerTmp .output => none
 | .headerTmp r => some r
 | _ => none
def headerMap : StackMap HeaderSerializeTM2.Idx Idx :=
 ⟨headerPlace,headerBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | headerTmp r => cases r <;> simp [headerBack] at h <;> subst i <;> rfl
     | vertices | flags | acc => simp [headerBack] at h; subst i; rfl
     | _ => simp [headerBack] at h⟩
def flagPlace : FlagSerializeTM2.Idx→Idx
 | .input => .flags
 | .core .table => .vertices
 | .core .output => .acc
 | r => .flagTmp r
def flagBack : Idx→Option FlagSerializeTM2.Idx
 | .flags => some .input
 | .vertices => some (.core .table)
 | .acc => some (.core .output)
 | .flagTmp .input | .flagTmp (.core .table) | .flagTmp (.core .output) => none
 | .flagTmp r => some r
 | _ => none
def flagMap : StackMap FlagSerializeTM2.Idx Idx :=
 ⟨flagPlace,flagBack,by intro i; cases i with | input => rfl | core r => cases r <;> rfl,
  by intro g i h; cases g with
     | flagTmp r => cases r with
        | input => simp [flagBack] at h
        | core r => cases r <;> simp [flagBack] at h <;> subst i <;> rfl
     | flags | vertices | acc => simp [flagBack] at h; subst i; rfl
     | _ => simp [flagBack] at h⟩
def regPlace : RegSerializeTM2.Idx→Idx
 | .input => .regs
 | .core (.core .annotation) => .ann
 | .core (.core .swapped) => .swap
 | .core (.core .vertices) => .vertices
 | .core (.core .output) => .acc
 | r => .regTmp r
def regBack : Idx→Option RegSerializeTM2.Idx
 | .regs => some .input
 | .ann => some (.core (.core .annotation))
 | .swap => some (.core (.core .swapped))
 | .vertices => some (.core (.core .vertices))
 | .acc => some (.core (.core .output))
 | .regTmp .input | .regTmp (.core (.core .annotation)) | .regTmp (.core (.core .swapped))
 | .regTmp (.core (.core .vertices)) | .regTmp (.core (.core .output)) => none
 | .regTmp r => some r
 | _ => none
def regMap : StackMap RegSerializeTM2.Idx Idx :=
 ⟨regPlace,regBack,by intro i; cases i with
    | input => rfl
    | core r => cases r with | core r => cases r <;> rfl | _ => rfl,
  by intro g i h; cases g with
     | regTmp r => cases r with
        | input => simp [regBack] at h
        | core r => cases r with
          | core r => cases r <;> simp [regBack] at h <;> subst i <;> rfl
          | _ => simp [regBack] at h; subst i; rfl
     | regs | ann | swap | vertices | acc => simp [regBack] at h; subst i; rfl
     | _ => simp [regBack] at h⟩
def reversePlace : StackCopyTM2.Idx→Idx
 | .input => .acc
 | .scratch => .reverseScratch
 | .output => .result
def reverseBack : Idx→Option StackCopyTM2.Idx
 | .acc => some .input
 | .reverseScratch => some .scratch
 | .result => some .output
 | _ => none
def reverseMap : StackMap StackCopyTM2.Idx Idx :=
 ⟨reversePlace,reverseBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g <;> simp [reverseBack] at h <;> subst i <;> rfl⟩

inductive Label
 | init
 | prep (q : SwapPrepTM2.Label)
 | header (q : HeaderSerializeTM2.Label)
 | flags (q : FlagSerializeTM2.Label)
 | regs (q : RegSerializeTM2.Label)
 | reverse (q : StackCopyTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program (check : Bool) : Label→Stmt
 | .init => .push (.flagTmp (.core (.reg .one))) (fun _=>.one)
     (.push (.flagTmp (.core (.reg .two))) (fun _=>.one)
     (.push (.flagTmp (.core (.reg .two))) (fun _=>.one)
     (.push (.regTmp (.core (.reg .one))) (fun _=>.one) (jump (.prep (.copy false .copy))))))
 | .prep .done => jump (.header (.count false (.count .start)))
 | .prep q => liftStmt prepMap Label.prep (SwapPrepTM2.program q)
 | .header .done => jump (.flags .start)
 | .header q => liftStmt headerMap Label.header (HeaderSerializeTM2.program q)
 | .flags .done => jump (.regs .start)
 | .flags q => liftStmt flagMap Label.flags (FlagSerializeTM2.program q)
 | .regs .done => jump (.reverse .reverse)
 | .regs q => liftStmt regMap Label.regs (RegSerializeTM2.program check q)
 | .reverse .done => jump .done
 | .reverse q => liftStmt reverseMap Label.reverse (StackCopyTM2.program q)
 | .done => .halt
structure Frame where
 ann : List Sym
 swap : List Sym
 vs : List Sym
 fs : List Sym
 rs : List Sym
 acc : List Sym
 result : List Sym
 fw : Nat
 fk : Nat
 fi : Nat
 rx : RegSerializeTM2.Row
def zeroRow : RegSerializeTM2.Row := ⟨0,0,0,0,0,0⟩
def flagTempMem (w k i : Nat) : FlagSerializeTM2.Idx→List Sym
 | .core (.reg r) => List.replicate (FlagSerializeTM2.values w k i r) .one
 | _ => []
def regTempMem (x : RegSerializeTM2.Row) : RegSerializeTM2.Idx→List Sym
 | .core (.reg r) => List.replicate (RegSerializeTM2.values x r) .one
 | _ => []
def mem (f : Frame) : Idx→List Sym
 | .ann => f.ann
 | .swap => f.swap
 | .vertices => f.vs
 | .flags => f.fs
 | .regs => f.rs
 | .acc => f.acc
 | .result => f.result
 | .flagTmp r => flagTempMem f.fw f.fk f.fi r
 | .regTmp r => regTempMem f.rx r
 | _ => []
def rawMem (f : Frame) : Idx→List Sym
 | .flagTmp _ | .regTmp _ => []
 | k => mem f k
def state (q : Label) (f : Frame) : Cfg := ⟨some q,blankVars,mem f⟩
def initialState (f : Frame) : Cfg := ⟨some .init,blankVars,rawMem f⟩

theorem prep_prog (check : Bool) (q : SwapPrepTM2.Label) :
    program check (.prep q)=liftStmt prepMap Label.prep (SwapPrepTM2.program q) ∨ SwapPrepTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem header_prog (check : Bool) (q : HeaderSerializeTM2.Label) :
    program check (.header q)=liftStmt headerMap Label.header (HeaderSerializeTM2.program q) ∨ HeaderSerializeTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem flags_prog (check : Bool) (q : FlagSerializeTM2.Label) :
    program check (.flags q)=liftStmt flagMap Label.flags (FlagSerializeTM2.program q) ∨ FlagSerializeTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem regs_prog (check : Bool) (q : RegSerializeTM2.Label) :
    program check (.regs q)=liftStmt regMap Label.regs (RegSerializeTM2.program check q) ∨ RegSerializeTM2.program check q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem reverse_prog (check : Bool) (q : StackCopyTM2.Label) :
    program check (.reverse q)=liftStmt reverseMap Label.reverse (StackCopyTM2.program q) ∨ StackCopyTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem init_stage (check : Bool) (f : Frame) (hw : f.fw=0) (hk : f.fk=0) (hi : f.fi=0) (hr : f.rx=zeroRow) :
    Steps (Turing.TM2.step (program check)) 1 (initialState f) (state (.prep (.copy false .copy)) f) := by
  apply Steps.cons ?_ (Steps.nil _)
  simp [program,initialState,state,rawMem,jump,blankVars]
  funext k
  cases k with
  | flagTmp r => cases r with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> simp [rawMem,mem,flagTempMem,FlagSerializeTM2.values,hw,hk,hi]
      | _ => rfl
  | regTmp r => cases r with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> simp [rawMem,mem,regTempMem,RegSerializeTM2.values,hr,zeroRow]
      | _ => rfl
  | _ => rfl

theorem prep_embed (q : SwapPrepTM2.Label) (f : Frame) (s : List Sym) :
    embed prepMap Label.prep (mem f) (SwapPrepTM2.state q f.ann [] [] s)=state (.prep q) {f with swap:=s} := by
  unfold embed state SwapPrepTM2.state
  congr 1; funext k
  cases k with
  | prepTmp r => cases r <;> rfl
  | _ => rfl
theorem header_embed (q : HeaderSerializeTM2.Label) (f : Frame) (out : List Sym) :
    embed headerMap Label.header (mem f) (HeaderSerializeTM2.cfg q f.vs f.fs [] out)=state (.header q) {f with acc:=out} := by
  unfold embed state HeaderSerializeTM2.cfg
  congr 1; funext k
  cases k with
  | headerTmp r => cases r <;> rfl
  | _ => rfl
theorem flags_embed (q : FlagSerializeTM2.Label) (f : Frame) (inp out : List Sym) (w k i : Nat) :
    embed flagMap Label.flags (mem f) (FlagSerializeTM2.state q inp w k i f.vs out)=
      state (.flags q) {f with fs:=inp,acc:=out,fw:=w,fk:=k,fi:=i} := by
  unfold embed state FlagSerializeTM2.state
  congr 1; funext g
  cases g with
  | flagTmp r => cases r with
    | input => rfl
    | core r => cases r <;> rfl
  | _ => rfl
def regFrame (f : Frame) : EndpointResolveTM2.Frame := ⟨f.ann,f.swap,f.vs,[],[],[],f.acc,0,0⟩
theorem regs_embed (q : RegSerializeTM2.Label) (f : Frame) (inp out : List Sym) (x : RegSerializeTM2.Row) :
    embed regMap Label.regs (mem f) (RegSerializeTM2.state q inp x (regFrame {f with acc:=out}))=
      state (.regs q) {f with rs:=inp,acc:=out,rx:=x} := by
  unfold embed state RegSerializeTM2.state
  congr 1; funext k
  cases k with
  | regTmp r => cases r with
    | input => rfl
    | core r => cases r with
      | core r => cases r with
        | reg r => cases r <;> rfl
        | _ => rfl
      | _ => rfl
  | _ => rfl
theorem reverse_embed (q : StackCopyTM2.Label) (f : Frame) (inp out : List Sym) :
    embed reverseMap Label.reverse (mem f) (StackCopyTM2.cfg q inp [] out)=
      state (.reverse q) {f with acc:=inp,result:=out} := by
  unfold embed state StackCopyTM2.cfg
  congr 1; funext k
  cases k <;> rfl
#print axioms init_stage
#print axioms regs_embed
end ViramelisII.SerializeAllTM2
