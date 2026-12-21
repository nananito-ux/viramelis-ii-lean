module
public import Viramelis_II_EndpointResolveSpec
public import Viramelis_II_VertexKeyLookupTM2
public import Viramelis_II_ForwardFieldTM2

@[expose] public section
namespace ViramelisII.EndpointResolveTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA records word)
open MachineFrame
open NumericRegistry (Code)
open NumericPhysical (VertexCode)
open RecordEncoding (key vertexFields endpointFields)
open RecordFilterTM2 (rows filtered)
open TerminalFilterTM2 (annotated wireKey)
open DataRealization (Endpoint logicalVertex terminals)
open GateEmitTM2 (rfield)
local instance : Inhabited Sym := ⟨.blank⟩
inductive R | wire | zero | index
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
def values (w i : Nat) : R→Nat
 | .wire => w
 | .zero => 0
 | .index => i
def schema : List R := [.wire,.zero,.index]

inductive Idx
 | reg (r : R) | annotation | swapped | vertices | endpointKey | wireKey | payload
 | dataScratch | keyScratch | revOut | scratch | vertexKey | vertexCount | output
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def filterPlace (b : Bool) : RecordFilterTM2.Idx → Idx
 | .data => if b then .swapped else .annotation
 | .key => if b then .endpointKey else .wireKey
 | .dataScratch => .dataScratch
 | .keyScratch => .keyScratch
 | .outRev => .revOut
 | .result => .payload
def filterBack (b : Bool) : Idx → Option RecordFilterTM2.Idx
 | .annotation => if b then none else some .data
 | .swapped => if b then some .data else none
 | .endpointKey => if b then some .key else none
 | .wireKey => if b then none else some .key
 | .dataScratch => some .dataScratch
 | .keyScratch => some .keyScratch
 | .revOut => some .outRev
 | .payload => some .result
 | _ => none
def filterMap (b : Bool) : StackMap RecordFilterTM2.Idx Idx :=
 ⟨filterPlace b,filterBack b,by intro i; cases b <;> cases i <;> rfl,
  by intro g i h; cases b <;> cases g <;> simp [filterBack] at h <;> subst i <;> rfl⟩
def readPlace : ReverseFieldTM2.Idx R → Idx
 | .input => .payload
 | .reg r => .reg r
def readBack : Idx → Option (ReverseFieldTM2.Idx R)
 | .payload => some .input
 | .reg r => some (.reg r)
 | _ => none
def readMap : StackMap (ReverseFieldTM2.Idx R) Idx :=
 ⟨readPlace,readBack,by intro i; cases i <;> rfl,
 by intro g i h; cases g <;> simp [readBack] at h <;> subst i <;> rfl⟩
def emitPlace : UnaryProgramTM2.Idx R → Idx
 | .reg r => .reg r
 | .scratch => .scratch
 | .output => .wireKey
def emitBack : Idx → Option (UnaryProgramTM2.Idx R)
 | .reg r => some (.reg r)
 | .scratch => some .scratch
 | .wireKey => some .output
 | _ => none
def emitMap : StackMap (UnaryProgramTM2.Idx R) Idx :=
 ⟨emitPlace,emitBack,by intro i; cases i <;> rfl,
 by intro g i h; cases g <;> simp [emitBack] at h <;> subst i <;> rfl⟩
def terminalPlace : RecordLookupTM2.Idx→Idx
 | .data => .payload
 | .key => .endpointKey
 | .dataScratch => .dataScratch
 | .keyScratch => .keyScratch
 | .counter => .reg .index
def terminalBack : Idx→Option RecordLookupTM2.Idx
 | .payload => some .data
 | .endpointKey => some .key
 | .dataScratch => some .dataScratch
 | .keyScratch => some .keyScratch
 | .reg .index => some .counter
 | _=>none
def terminalMap : StackMap RecordLookupTM2.Idx Idx :=
 ⟨terminalPlace,terminalBack,by intro i; cases i <;> rfl,
 by intro g i h; cases g with
   | reg r => cases r <;> simp [terminalBack] at h; subst i; rfl
   | endpointKey | payload | dataScratch | keyScratch => simp [terminalBack] at h; subst i; rfl
   | _ => simp [terminalBack] at h⟩
def vertexPlace : VertexKeyLookupTM2.Idx R→Idx
 | .reg r => .reg r
 | .scratch => .scratch
 | .table => .vertices
 | .key => .vertexKey
 | .dataScratch => .dataScratch
 | .keyScratch => .keyScratch
 | .counter => .vertexCount
 | .output => .output
def vertexBack : Idx→Option (VertexKeyLookupTM2.Idx R)
 | .reg r => some (.reg r)
 | .scratch => some .scratch
 | .vertices => some .table
 | .vertexKey => some .key
 | .dataScratch => some .dataScratch
 | .keyScratch => some .keyScratch
 | .vertexCount => some .counter
 | .output => some .output
 | _=>none
def vertexMap : StackMap (VertexKeyLookupTM2.Idx R) Idx :=
 ⟨vertexPlace,vertexBack,by intro i; cases i <;> rfl,
 by intro g i h; cases g <;> simp [vertexBack] at h <;> subst i <;> rfl⟩

inductive Label
 | filter (b : Bool) (q : RecordFilterTM2.Label)
 | read (q : ForwardFieldTM2.Label R) | clearRest
 | emitWire (q : ForwardEmitTM2.Label R)
 | terminal (q : RecordLookupTM2.Label)
 | vertex (q : VertexKeyLookupTM2.Label R schema.reverse.length)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program : Label → Stmt
 | .filter true .done => jump (.read (.clear .wire))
 | .filter false .done => jump (.terminal .start)
 | .filter b q => liftStmt (filterMap b) (Label.filter b) (RecordFilterTM2.program q)
 | .read (.done _) => jump .clearRest
 | .read q => liftStmt readMap Label.read (ForwardFieldTM2.program q)
 | .clearRest => .peek .payload setA (.branch emptyA (jump (.emitWire (.start .wire)))
       (.pop .payload setA (jump .clearRest)))
 | .emitWire (.done _) => jump (.filter false .start)
 | .emitWire q => liftStmt emitMap Label.emitWire (ForwardEmitTM2.program q)
 | .terminal (.done _) => jump (.vertex (VertexKeyLookupTM2.start schema))
 | .terminal q => liftStmt terminalMap Label.terminal (RecordLookupTM2.program q)
 | .vertex .done => jump .done
 | .vertex q => liftStmt vertexMap Label.vertex (VertexKeyLookupTM2.program schema q)
 | .done => .halt
structure Frame where
 ann : List Sym
 swap : List Sym
 vs : List Sym
 endpoint : List Sym
 wireQuery : List Sym
 payload : List Sym
 out : List Sym
 w : Nat
 i : Nat
def mem (f : Frame) : Idx→List Sym
 | .reg r => List.replicate (values f.w f.i r) .one
 | .annotation => f.ann
 | .swapped => f.swap
 | .vertices => f.vs
 | .endpointKey => f.endpoint
 | .wireKey => f.wireQuery
 | .payload => f.payload
 | .output => f.out
 | _ => []
def state (q : Label) (f : Frame) : Cfg := ⟨some q,blankVars,mem f⟩

theorem filter_prog (b : Bool) (q : RecordFilterTM2.Label) :
    program (.filter b q)=liftStmt (filterMap b) (Label.filter b) (RecordFilterTM2.program q) ∨ RecordFilterTM2.program q=.halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem read_prog (q : ForwardFieldTM2.Label R) :
    program (.read q)=liftStmt readMap Label.read (ForwardFieldTM2.program q) ∨ ForwardFieldTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem emit_prog (q : ForwardEmitTM2.Label R) :
    program (.emitWire q)=liftStmt emitMap Label.emitWire (ForwardEmitTM2.program q) ∨ ForwardEmitTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem terminal_prog (q : RecordLookupTM2.Label) :
    program (.terminal q)=liftStmt terminalMap Label.terminal (RecordLookupTM2.program q) ∨ RecordLookupTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem vertex_prog (q : VertexKeyLookupTM2.Label R schema.reverse.length) :
    program (.vertex q)=liftStmt vertexMap Label.vertex (VertexKeyLookupTM2.program schema q) ∨ VertexKeyLookupTM2.program schema q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem filter_embed (b : Bool) (q : RecordFilterTM2.Label) (f : Frame) (payload : List Sym) :
    embed (filterMap b) (Label.filter b) (mem f)
      (RecordFilterTM2.cfg q (if b then f.swap else f.ann) (if b then f.endpoint else f.wireQuery) [] [] [] payload) =
      state (.filter b q) {f with payload:=payload} := by
  unfold embed state mem RecordFilterTM2.cfg
  congr 1; funext k; cases b <;> cases k <;> rfl
theorem read_embed (q : ForwardFieldTM2.Label R) (f : Frame) (p : List Sym) (w i : Nat) :
    embed readMap Label.read (mem f) (ForwardFieldTM2.cfg q p (values w i)) =
      state (.read q) {f with payload:=p,w:=w,i:=i} := by
  unfold embed state mem ForwardFieldTM2.cfg
  congr 1; funext k; cases k <;> rfl
theorem emit_embed (q : ForwardEmitTM2.Label R) (f : Frame) (k : List Sym) :
    embed emitMap Label.emitWire (mem f) (ForwardEmitTM2.cfg q (values f.w f.i) 0 k) =
      state (.emitWire q) {f with wireQuery:=k} := by
  unfold embed state mem ForwardEmitTM2.cfg
  congr 1; funext k; cases k <;> rfl
theorem terminal_embed (q : RecordLookupTM2.Label) (f : Frame) (i : Nat) :
    embed terminalMap Label.terminal (mem f) (RecordLookupTM2.cfg q f.payload f.endpoint [] [] i) =
      state (.terminal q) {f with i:=i} := by
  unfold embed state mem RecordLookupTM2.cfg
  congr 1; funext k; cases k with
  | reg r => cases r <;> rfl
  | _ => rfl
theorem vertex_embed (q : VertexKeyLookupTM2.Label R schema.reverse.length) (f : Frame) (out : List Sym) :
    embed vertexMap Label.vertex (mem f) (VertexKeyLookupTM2.cfg q (values f.w f.i) f.vs [] out) =
      state (.vertex q) {f with out:=out} := by
  unfold embed state mem VertexKeyLookupTM2.cfg
  congr 1; funext k; cases k <;> rfl

def afterFilter (b : Bool) : Label := if b then .read (.clear .wire) else .terminal .start
theorem filter_stage (b : Bool) (f : Frame) (xs : List (List Bool×List Bool)) (k : List Bool)
    (hd : (if b then f.swap else f.ann)=rows xs) (hk : (if b then f.endpoint else f.wireQuery)=word k) (hp : f.payload=[]) :
    ∃ t≤4*(rows xs).length+4, Steps (Turing.TM2.step program) t
      (state (.filter b .start) f)
      (state (afterFilter b) {f with payload:=records (filtered k xs)}) := by
  obtain ⟨t,ht,H⟩ := RecordFilterTM2.filter_run xs k
  rw [← hd,← hk] at H
  have E := lift_trace (filterMap b) (Label.filter b) (mem f) RecordFilterTM2.program program (filter_prog b) H rfl
  rw [filter_embed,filter_embed] at E
  have id : {f with payload:=[]} = f := by cases f; simp_all
  rw [id] at E
  let g := {f with payload:=records (filtered k xs)}
  have J : Turing.TM2.step program (state (.filter b .done) g)=some (state (afterFilter b) g) := by cases b <;> rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem upd_wire (w i x : Nat) : Function.update (values w i) .wire x=values x i := by funext r; cases r <;> rfl
theorem read_stage (f : Frame) (w : Nat) (tail : List Sym) (h : f.payload=FieldExtractTM2.field w tail) :
    Steps (Turing.TM2.step program) (f.w+w+3)
      (state (.read (.clear .wire)) f)
      (state .clearRest {f with w:=w,payload:=tail}) := by
  have H := ForwardFieldTM2.field_run R.wire tail (values f.w f.i) w
  rw [upd_wire] at H
  have E := lift_trace readMap Label.read (mem f) ForwardFieldTM2.program program read_prog H rfl
  rw [read_embed,read_embed,← h] at E
  let g := {f with w:=w,payload:=tail}
  have J : Turing.TM2.step program (state (.read (.done .wire)) g)=some (state .clearRest g) := rfl
  have F := E.thenDo (Steps.cons J (Steps.nil _))
  convert F using 1
  rfl
theorem clear_stage (f : Frame) (xs : List Sym) (h : StackCopyTM2.clean xs) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (state .clearRest {f with payload:=xs}) (state (.emitWire (.start .wire)) {f with payload:=[]}) := by
  induction xs with
  | nil => exact Steps.cons (by simp [program,state,mem,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a xs ih =>
    have E : Turing.TM2.step program (state .clearRest {f with payload:=a::xs}) =
      some (state .clearRest {f with payload:=xs}) := by
      simp [program,state,mem,jump,setA,emptyA,blankVars,h a (by simp)]
      funext k; cases k <;> rfl
    exact Steps.cons E (ih (fun b hb=>h b (by simp [hb])))
theorem emit_stage (f : Frame) (h : f.wireQuery=[]) :
    Steps (Turing.TM2.step program) (2*f.w+4)
      (state (.emitWire (.start .wire)) f)
      (state (.filter false .start) {f with wireQuery:=FieldExtractTM2.field f.w []}) := by
  have H := ForwardEmitTM2.field_run R.wire (values f.w f.i) []
  have E := lift_trace emitMap Label.emitWire (mem f) ForwardEmitTM2.program program emit_prog H rfl
  rw [emit_embed,emit_embed] at E
  have id : {f with wireQuery:=[]} = f := by cases f; simp_all
  rw [id] at E
  let g := {f with wireQuery:=FieldExtractTM2.field f.w []}
  have J : Turing.TM2.step program (state (.emitWire (.done .wire)) g)=some (state (.filter false .start) g) := rfl
  have F := E.thenDo (Steps.cons J (Steps.nil _))
  convert F using 1
  rfl
theorem terminal_stage (f : Frame) (xs : List (Endpoint Code)) (e : Endpoint Code)
    (hdata : f.payload=records (xs.map (key endpointFields))) (hkey : f.endpoint=word (key endpointFields e)) (hi : f.i=0) :
    ∃ t≤4*f.payload.length+3, Steps (Turing.TM2.step program) t
      (state (.terminal .start) f)
      (state (.vertex (VertexKeyLookupTM2.start schema)) {f with i:=xs.idxOf e}) := by
  obtain ⟨t,ht,H⟩ := RecordIndexTM2.index_run endpointFields RecordEncoding.endpointFields_inj xs e 0
  rw [← hdata,← hkey] at H
  simp only [Nat.zero_add] at H
  have E := lift_trace terminalMap Label.terminal (mem f) RecordLookupTM2.program program terminal_prog H rfl
  rw [terminal_embed,terminal_embed] at E
  have id : {f with i:=0} = f := by cases f; simp_all
  rw [id] at E
  have J : Turing.TM2.step program (state (.terminal (.done (xs.contains e))) {f with i:=xs.idxOf e}) =
      some (state (.vertex (VertexKeyLookupTM2.start schema)) {f with i:=xs.idxOf e}) := rfl
  exact ⟨t+1,by rw [hdata]; omega,E.thenDo (Steps.cons J (Steps.nil _))⟩
theorem vertex_stage (f : Frame) (vs : List VertexCode) (B : Nat)
    (hv : f.vs=records (vs.map (key vertexFields))) (hw : f.w≤B) (hi : f.i≤B) :
    let v : VertexCode := ⟨f.w,.terminal,f.i⟩
    ∃ t≤9*B+5*f.vs.length+27, Steps (Turing.TM2.step program) t
      (state (.vertex (VertexKeyLookupTM2.start schema)) f)
      (state .done {f with out:=rfield (vs.idxOf v) f.out}) := by
  let v : VertexCode := ⟨f.w,.terminal,f.i⟩
  have h : schema.map (values f.w f.i)=vertexFields v := rfl
  have Hbound : ∀ r∈schema,values f.w f.i r≤B := by intro r _; cases r <;> simp [values] <;> omega
  obtain ⟨t,ht,H⟩ := VertexKeyLookupTM2.vertex_run schema (values f.w f.i) vs v f.out B h Hbound
  rw [← hv] at H
  have E := lift_trace vertexMap Label.vertex (mem f) (VertexKeyLookupTM2.program schema) program vertex_prog H rfl
  rw [vertex_embed,vertex_embed] at E
  have J : Turing.TM2.step program (state (.vertex .done) {f with out:=rfield (vs.idxOf v) f.out}) =
     some (state .done {f with out:=rfield (vs.idxOf v) f.out}) := rfl
  have hlen : (key vertexFields v).length≤3*(B+1) := by
    simp [v,key,vertexFields,RecordEncoding.vertexTag,BitLanguage.toBits,BitLanguage.token]; omega
  have hs : schema.length=3 := rfl
  rw [hs] at ht
  exact ⟨t+1,by rw [hv]; omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

#print axioms filter_stage
#print axioms read_stage
#print axioms clear_stage
#print axioms emit_stage
#print axioms terminal_stage
#print axioms vertex_stage
end ViramelisII.EndpointResolveTM2
