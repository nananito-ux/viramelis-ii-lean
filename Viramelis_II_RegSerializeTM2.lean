module
public import Viramelis_II_RegSerializeSpec
public import Viramelis_II_RecordReadTM2

@[expose] public section
namespace ViramelisII.RegSerializeTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA records word)
open MachineFrame
open NumericRegistry (Code)
open NumericPhysical (VertexCode placeCode)
open RecordEncoding (key vertexFields registryFields endpointFields bitField)
open DataRealization (Endpoint logicalVertex terminals)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)
open EndpointResolveSpec (swapped)
open GateEmitTM2 (rfield)
open RegSerializeSpec
local instance : Inhabited Sym := ⟨.blank⟩

inductive R | tag | va | vb | vc | vd | copy | zero | one
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
structure Row where
 tag : Nat
 a : Nat
 b : Nat
 c : Nat
 d : Nat
 copy : Nat
def raw : Code→Row
 | .control => ⟨0,0,0,0,0,0⟩
 | .relation ((a,b),(c,d)) copy => ⟨1,a,b,c,d,bitField copy⟩
 | .mark none => ⟨2,0,0,0,0,0⟩
 | .mark (some (i,b)) => ⟨3,i,bitField b,0,0,0⟩
def values (x : Row) : R→Nat
 | .tag => x.tag
 | .va => x.a
 | .vb => x.b
 | .vc => x.c
 | .vd => x.d
 | .copy => x.copy
 | .zero => 0
 | .one => 1
def rowSchema : List R := [.tag,.va,.vb,.vc,.vd,.copy]
def rowData (x : Row) : List (R×Nat) := rowSchema.map (fun r=>(r,values x r))
def schema (edge last : Bool) : List R := rowSchema++[if edge then .one else .zero,if last then .one else .zero]
theorem row_fields (r : Code) : (rowData (raw r)).map Prod.snd=registryFields r := by
  cases r with
  | control => rfl
  | relation p copy => rcases p with ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  | mark o => cases o with
    | none => rfl
    | some p => obtain ⟨i,b⟩ := p; rfl
theorem row_schema (x : Row) : (rowData x).map Prod.fst=rowSchema := rfl
theorem assign_row (x y : Row) : RecordReadTM2.assign (rowData y) (values x)=values y := by
  funext r; cases r <;> rfl
theorem schema_fields (r : Code) (edge last : Bool) :
    (schema edge last).map (values (raw r))=endpointFields (ep r edge last) := by
  have H : rowSchema.map (values (raw r))=registryFields r := row_fields r
  simp only [schema,List.map_append,H,endpointFields,ep]
  cases edge <;> cases last <;> rfl
theorem row_values_bound (r : Code) (B : Nat) (hb : 1≤B) (h : ∀ n∈registryFields r,n≤B) :
    ∀ x,values (raw r) x≤B := by
  intro x
  have H := h
  rw [← row_fields r] at H
  cases x with
  | zero => exact Nat.zero_le _
  | one => exact hb
  | _ => exact H _ (by simp [rowData,rowSchema,values])
theorem zeroed_bound (x : Row) (B : Nat) (h : ∀ a,values x a≤B) :
    ∀ a,values {x with tag:=0} a≤B := by
  intro a; cases a with
  | tag | zero => exact Nat.zero_le _
  | va => exact h .va
  | vb => exact h .vb
  | vc => exact h .vc
  | vd => exact h .vd
  | copy => exact h .copy
  | one => exact h .one
theorem endpoint_fields_bound (r : Code) (edge last : Bool) (B : Nat) (h : ∀ x,values (raw r) x≤B) :
    ∀ n∈endpointFields (ep r edge last),n≤B := by
  rw [← schema_fields]
  intro n hn
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hn
  exact h a

inductive Idx | input | core (r : EndpointKeyEmitTM2.Idx R)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def keyMap : StackMap (EndpointKeyEmitTM2.Idx R) Idx :=
 ⟨Idx.core,fun | .core i => some i | _=>none,by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def readPlace : ReverseFieldTM2.Idx R→Idx
 | .input => .input
 | .reg r => .core (.reg r)
def readBack : Idx→Option (ReverseFieldTM2.Idx R)
 | .input => some .input
 | .core (.reg r) => some (.reg r)
 | _ => none
def readMap : StackMap (ReverseFieldTM2.Idx R) Idx :=
 ⟨readPlace,readBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | input => simp [readBack] at h; subst i; rfl
     | core r => cases r <;> simp [readBack] at h; subst i; rfl⟩
inductive Label
 | start | read (q : RecordReadTM2.Label R rowSchema.length)
 | look (edge last : Bool) (q : EndpointKeyEmitTM2.Label R (schema edge last).reverse.length)
 | tag0 | tag1 | tag2 | tag3 | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def lookStart (edge last : Bool) : Label := .look edge last (EndpointKeyEmitTM2.start (schema edge last))
def afterLook : Bool→Bool→Label
 | false,false => lookStart false true
 | false,true => lookStart true false
 | true,false => lookStart true true
 | true,true => .tag0
def outputIdx : Idx := .core (.core .output)
def tagIdx : Idx := .core (.reg .tag)
def emitBit (b : Bool) : Stmt :=
 if b then .push outputIdx (fun _=>.one) (.push outputIdx (fun _=>.zero) (jump .start))
 else .push outputIdx (fun _=>.zero) (jump .start)
def emitReg (check : Bool) (r : R) : Stmt :=
 if check then .peek (.core (.reg r)) setA (.branch emptyA (emitBit false) (emitBit true))
 else emitBit false
def program (check : Bool) : Label→Stmt
 | .start => .peek .input setA (.branch emptyA (jump .done) (jump (.read (RecordReadTM2.start rowSchema))))
 | .read .done => jump (lookStart false false)
 | .read q => liftStmt readMap Label.read (RecordReadTM2.program rowSchema q)
 | .look edge last .done => jump (afterLook edge last)
 | .look edge last q => liftStmt keyMap (Label.look edge last) (EndpointKeyEmitTM2.program (schema edge last) q)
 | .tag0 => .peek tagIdx setA (.branch emptyA (emitBit false) (.pop tagIdx setA (jump .tag1)))
 | .tag1 => .peek tagIdx setA (.branch emptyA (emitReg check .copy) (.pop tagIdx setA (jump .tag2)))
 | .tag2 => .peek tagIdx setA (.branch emptyA (emitBit false) (.pop tagIdx setA (jump .tag3)))
 | .tag3 => .peek tagIdx setA (.branch emptyA (emitReg check .vb) (jump .bad))
 | .done | .bad => .halt
def state (q : Label) (inp : List Sym) (x : Row) (f : EndpointResolveTM2.Frame) : Cfg :=
 ⟨some q,blankVars,fun | .input => inp | .core r => EndpointKeyEmitTM2.mem (values x) f r⟩
def readFrame (f : EndpointResolveTM2.Frame) : Idx→List Sym
 | .core (.core r) => EndpointResolveTM2.mem f r
 | _ => []
def keyFrame (inp : List Sym) : Idx→List Sym
 | .input => inp
 | _ => []
def frame (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode) (out : List Sym) : EndpointResolveTM2.Frame :=
 ⟨rows (annotated q all),rows (swapped q all),records (vs.map (key vertexFields)),[],[],[],out,0,0⟩

theorem read_prog (check : Bool) (q : RecordReadTM2.Label R rowSchema.length) :
    program check (.read q)=liftStmt readMap Label.read (RecordReadTM2.program rowSchema q) ∨ RecordReadTM2.program rowSchema q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem look_prog (check edge last : Bool) (q : EndpointKeyEmitTM2.Label R (schema edge last).reverse.length) :
    program check (.look edge last q)=liftStmt keyMap (Label.look edge last) (EndpointKeyEmitTM2.program (schema edge last) q) ∨
      EndpointKeyEmitTM2.program (schema edge last) q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem read_embed (q : RecordReadTM2.Label R rowSchema.length) (inp : List Sym) (x : Row) (f : EndpointResolveTM2.Frame) :
    embed readMap Label.read (readFrame f) (RecordReadTM2.cfg q inp (values x))=state (.read q) inp x f := by
  unfold embed RecordReadTM2.cfg state
  congr 1
  funext k
  cases k with
  | input => rfl
  | core r => cases r <;> rfl
theorem look_embed (edge last : Bool) (q : EndpointKeyEmitTM2.Label R (schema edge last).reverse.length)
    (inp : List Sym) (x : Row) (f : EndpointResolveTM2.Frame) :
    embed keyMap (Label.look edge last) (keyFrame inp) (EndpointKeyEmitTM2.state q (values x) f)=state (.look edge last q) inp x f := by
  unfold embed EndpointKeyEmitTM2.state state
  congr 1
  funext k; cases k <;> rfl

theorem read_stage (check : Bool) (r : Code) (x : Row) (B : Nat) (tail : List Sym) (f : EndpointResolveTM2.Frame)
    (hx : ∀ a,values x a≤B) (hr : ∀ a,values (raw r) a≤B) :
    ∃ t≤12*B+27, Steps (Turing.TM2.step (program check)) t
      (state .start (word (key registryFields r)++.fence::tail) x f)
      (state (lookStart false false) tail (raw r) f) := by
  obtain ⟨t,ht,H⟩ := RecordReadTM2.read_record (rowData (raw r)) (values x) tail B hx
    (by intro pair hp; obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp; exact hr a)
  rw [row_schema,row_fields,assign_row] at H
  have E := lift_trace readMap Label.read (readFrame f) (RecordReadTM2.program rowSchema) (program check) (read_prog check) H rfl
  rw [read_embed,read_embed] at E
  have A : Turing.TM2.step (program check) (state .start (word (key registryFields r)++.fence::tail) x f)=
    some (state (.read (RecordReadTM2.start rowSchema)) (word (key registryFields r)++.fence::tail) x f) := by
    cases r with
    | control => rfl
    | relation p b => rcases p with ⟨⟨a,b'⟩,⟨c,d⟩⟩; rfl
    | mark o => cases o with
      | none => rfl
      | some p => obtain ⟨i,b⟩ := p; rfl
  have J : Turing.TM2.step (program check) (state (.read .done) tail (raw r) f)=
    some (state (lookStart false false) tail (raw r) f) := rfl
  have hs : (rowData (raw r)).length=6 := rfl
  rw [hs] at ht
  exact ⟨t+2,by omega,(Steps.cons A E).thenDo (Steps.cons J (Steps.nil _))⟩

def endpointBudget (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode) (B O : Nat) :=
  8*(2*B+5)+5*(rows (swapped q all)).length+8*(rows (annotated q all)).length+
        12*B+5*(records (vs.map (key vertexFields))).length+5*(bound q all vs B O+1)+66
theorem lookup_stage (check edge last : Bool) (q : Code→EdgePair Nat) (all : List (Endpoint Code))
    (vs : List VertexCode) (r : Code) (inp out : List Sym) (B O : Nat)
    (hr : ∀ a,values (raw r) a≤B)
    (he : ep r edge last∈all) (hw : logicalVertex q (ep r edge last)≤B)
    (ht : (terminals q all (logicalVertex q (ep r edge last))).length≤B)
    (hc : ClearSlotsTM2.clean out) (ho : out.length≤O) :
    ∃ t≤endpointBudget q all vs B O, Steps (Turing.TM2.step (program check)) t
      (state (lookStart edge last) inp (raw r) (frame q all vs out))
      (state (afterLook edge last) inp (raw r) (frame q all vs (rfield (vs.idxOf (placeCode q (ep r edge last) all)) out))) := by
  let e := ep r edge last
  have hb := endpoint_key_bound e B (endpoint_fields_bound r edge last B hr)
  obtain ⟨t,ht',H⟩ := EndpointKeyEmitTM2.endpoint_run (schema edge last) (values (raw r)) q all e vs out B (bound q all vs B O)
    (schema_fields r edge last) (fun a _=>hr a) he hw ht (final_bound q all e vs out B O hw ht hb ho) (final_clean q all e vs out hc)
  have E := lift_trace keyMap (Label.look edge last) (keyFrame inp) (EndpointKeyEmitTM2.program (schema edge last)) (program check) (look_prog check edge last) H rfl
  rw [look_embed,look_embed] at E
  have J : Turing.TM2.step (program check) (state (.look edge last .done) inp (raw r)
      (frame q all vs (rfield (vs.idxOf (placeCode q e all)) out))) =
    some (state (afterLook edge last) inp (raw r) (frame q all vs (rfield (vs.idxOf (placeCode q e all)) out))) := by cases edge <;> cases last <;> rfl
  have hs : (schema edge last).length=8 := rfl
  rw [hs] at ht'
  exact ⟨t+1,by unfold endpointBudget; omega,E.thenDo (Steps.cons J (Steps.nil _))⟩


theorem pop_tag0 (check : Bool) (x : Row) (n : Nat) (inp : List Sym) (f : EndpointResolveTM2.Frame) :
    Turing.TM2.step (program check) (state .tag0 inp {x with tag:=n+1} f)=
      some (state .tag1 inp {x with tag:=n} f) := by
  simp [program,state,EndpointKeyEmitTM2.mem,values,tagIdx,jump,setA,emptyA,blankVars]
  funext k
  cases k with
  | input => rfl
  | core r => cases r with
    | reg r => cases r <;> rfl
    | _ => rfl
theorem pop_tag1 (check : Bool) (x : Row) (n : Nat) (inp : List Sym) (f : EndpointResolveTM2.Frame) :
    Turing.TM2.step (program check) (state .tag1 inp {x with tag:=n+1} f)=
      some (state .tag2 inp {x with tag:=n} f) := by
  simp [program,state,EndpointKeyEmitTM2.mem,values,tagIdx,jump,setA,emptyA,blankVars]
  funext k
  cases k with
  | input => rfl
  | core r => cases r with
    | reg r => cases r <;> rfl
    | _ => rfl
theorem pop_tag2 (check : Bool) (x : Row) (n : Nat) (inp : List Sym) (f : EndpointResolveTM2.Frame) :
    Turing.TM2.step (program check) (state .tag2 inp {x with tag:=n+1} f)=
      some (state .tag3 inp {x with tag:=n} f) := by
  simp [program,state,EndpointKeyEmitTM2.mem,values,tagIdx,jump,setA,emptyA,blankVars]
  funext k
  cases k with
  | input => rfl
  | core r => cases r with
    | reg r => cases r <;> rfl
    | _ => rfl

theorem emit_zero0 (check : Bool) (x : Row) (inp : List Sym) (f : EndpointResolveTM2.Frame) :
    Turing.TM2.step (program check) (state .tag0 inp {x with tag:=0} f)=
      some (state .start inp {x with tag:=0} {f with out:=rfield 0 f.out}) := by
  simp [program,state,EndpointKeyEmitTM2.mem,EndpointResolveTM2.mem,values,tagIdx,emitBit,outputIdx,jump,setA,emptyA,blankVars,rfield]
  funext k; cases k with
  | input => rfl
  | core r => cases r with
    | core r => cases r <;> rfl
    | _ => rfl
theorem emit_zero2 (check : Bool) (x : Row) (inp : List Sym) (f : EndpointResolveTM2.Frame) :
    Turing.TM2.step (program check) (state .tag2 inp {x with tag:=0} f)=
      some (state .start inp {x with tag:=0} {f with out:=rfield 0 f.out}) := by
  simp [program,state,EndpointKeyEmitTM2.mem,EndpointResolveTM2.mem,values,tagIdx,emitBit,outputIdx,jump,setA,emptyA,blankVars,rfield]
  funext k; cases k with
  | input => rfl
  | core r => cases r with
    | core r => cases r <;> rfl
    | _ => rfl
theorem emit_copy1 (check b : Bool) (x : Row) (inp : List Sym) (f : EndpointResolveTM2.Frame) :
    Turing.TM2.step (program check) (state .tag1 inp {x with tag:=0,copy:=bitField b} f)=
      some (state .start inp {x with tag:=0,copy:=bitField b}
        {f with out:=rfield (BitLanguage.bitToken (check && b)) f.out}) := by
  cases check <;> cases b <;>
    simp [program,state,EndpointKeyEmitTM2.mem,EndpointResolveTM2.mem,values,tagIdx,emitBit,emitReg,outputIdx,jump,setA,emptyA,blankVars,rfield,bitField,BitLanguage.bitToken] <;>
    funext k <;> cases k with
    | input => rfl
    | core r => cases r with
      | core r => cases r <;> rfl
      | _ => rfl
theorem emit_mark3 (check b : Bool) (x : Row) (inp : List Sym) (f : EndpointResolveTM2.Frame) :
    Turing.TM2.step (program check) (state .tag3 inp {x with tag:=0,b:=bitField b} f)=
      some (state .start inp {x with tag:=0,b:=bitField b}
        {f with out:=rfield (BitLanguage.bitToken (check && b)) f.out}) := by
  cases check <;> cases b <;>
    simp [program,state,EndpointKeyEmitTM2.mem,EndpointResolveTM2.mem,values,tagIdx,emitBit,emitReg,outputIdx,jump,setA,emptyA,blankVars,rfield,bitField,BitLanguage.bitToken] <;>
    funext k <;> cases k with
    | input => rfl
    | core r => cases r with
      | core r => cases r <;> rfl
      | _ => rfl

theorem setting_stage (check : Bool) (r : Code) (inp : List Sym) (f : EndpointResolveTM2.Frame) :
    Steps (Turing.TM2.step (program check)) ((raw r).tag+1)
      (state .tag0 inp (raw r) f)
      (state .start inp {(raw r) with tag:=0} {f with out:=rfield (BitLanguage.bitToken (NumericGraph.stored check r)) f.out}) := by
  cases r with
  | control => exact Steps.cons (emit_zero0 check (raw .control) inp f) (Steps.nil _)
  | relation p b =>
    rcases p with ⟨⟨a,c⟩,⟨d,e⟩⟩
    let x := raw (.relation ((a,c),(d,e)) b)
    exact Steps.cons (pop_tag0 check x 0 inp f) (Steps.cons (emit_copy1 check b x inp f) (Steps.nil _))
  | mark o =>
    cases o with
    | none =>
      let x := raw (.mark none)
      exact Steps.cons (pop_tag0 check x 1 inp f)
        (Steps.cons (pop_tag1 check x 0 inp f) (Steps.cons (emit_zero2 check x inp f) (Steps.nil _)))
    | some p =>
      obtain ⟨i,b⟩ := p
      let x := raw (.mark (some (i,b)))
      exact Steps.cons (pop_tag0 check x 2 inp f)
        (Steps.cons (pop_tag1 check x 1 inp f)
          (Steps.cons (pop_tag2 check x 0 inp f) (Steps.cons (emit_mark3 check b x inp f) (Steps.nil _))))
theorem raw_tag_bound (r : Code) : (raw r).tag≤3 := by
  cases r with
  | control => decide
  | relation p b => rcases p with ⟨⟨a,b'⟩,⟨c,d⟩⟩; change 1≤3; decide
  | mark o => cases o with
    | none => decide
    | some p => obtain ⟨i,b⟩ := p; change 3≤3; decide

#print axioms read_stage
#print axioms lookup_stage
#print axioms setting_stage
end ViramelisII.RegSerializeTM2
