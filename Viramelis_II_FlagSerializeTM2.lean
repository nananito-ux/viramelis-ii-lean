module
public import Viramelis_II_RecordReadTM2
public import Viramelis_II_VertexKeyLookupTM2
public import Viramelis_II_HeaderSerializeTM2

@[expose] public section
namespace ViramelisII.FlagSerializeTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA records word)
open MachineFrame
open NumericPhysical (VertexCode FlagCode FlagKind flagEnds)
open RecordEncoding (key vertexFields flagFields flagTag)
open GateEmitTM2 (rfield)
local instance : Inhabited Sym := ⟨.blank⟩
noncomputable local instance : Fintype FlagKind := derive_fintype% FlagKind

inductive R | wire | kind | index | zero | one | two
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
def values (w k i : Nat) : R→Nat
 | .wire => w
 | .kind => k
 | .index => i
 | .zero => 0
 | .one => 1
 | .two => 2
def rowSchema : List R := [.wire,.kind,.index]
def rowData (f : FlagCode) : List (R×Nat) := [(.wire,f.wire),(.kind,flagTag f.kind),(.index,f.index)]
def keyTag : FlagKind → Bool → R
 | .left,false => .zero
 | .left,true => .one
 | .direct,false => .one
 | .direct,true => .zero
 | .cross,false => .one
 | .cross,true => .two
 | .right,false => .two
 | .right,true => .zero
def schema (k : FlagKind) (b : Bool) : List R := [.wire,keyTag k b,.index]
def usesNext : FlagKind → Bool
 | .direct | .right => true
 | _ => false
def nextIndex (k : FlagKind) (i : Nat) := if usesNext k then i+1 else i

inductive Idx | input | core (r : VertexKeyLookupTM2.Idx R)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def keyMap : StackMap (VertexKeyLookupTM2.Idx R) Idx :=
 ⟨Idx.core,fun | .core i => some i | _=>none,by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def readPlace : ReverseFieldTM2.Idx R → Idx
 | .input => .input
 | .reg r => .core (.reg r)
def readBack : Idx → Option (ReverseFieldTM2.Idx R)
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
 | tag0 | tag1 | tag2 | tag3
 | look (k : FlagKind) (b : Bool) (q : VertexKeyLookupTM2.Label R (schema k b).reverse.length)
 | inc (k : FlagKind) | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def lookStart (k : FlagKind) (b : Bool) : Label := .look k b (VertexKeyLookupTM2.start (schema k b))
def program : Label → Stmt
 | .start => .peek .input setA (.branch emptyA (jump .done) (jump (.read (RecordReadTM2.start rowSchema))))
 | .read .done => jump .tag0
 | .read q => liftStmt readMap Label.read (RecordReadTM2.program rowSchema q)
 | .tag0 => .peek (.core (.reg .kind)) setA (.branch emptyA (jump (lookStart .left false))
       (.pop (.core (.reg .kind)) setA (jump .tag1)))
 | .tag1 => .peek (.core (.reg .kind)) setA (.branch emptyA (jump (lookStart .direct false))
       (.pop (.core (.reg .kind)) setA (jump .tag2)))
 | .tag2 => .peek (.core (.reg .kind)) setA (.branch emptyA (jump (lookStart .cross false))
       (.pop (.core (.reg .kind)) setA (jump .tag3)))
 | .tag3 => .peek (.core (.reg .kind)) setA (.branch emptyA (jump (lookStart .right false)) (jump .bad))
 | .look k false .done => jump (if usesNext k then .inc k else lookStart k true)
 | .look _ true .done => jump .start
 | .look k b q => liftStmt keyMap (Label.look k b) (VertexKeyLookupTM2.program (schema k b) q)
 | .inc k => .push (.core (.reg .index)) (fun _=>.one) (jump (lookStart k true))
 | .done | .bad => .halt
def state (q : Label) (inp : List Sym) (w k i : Nat) (table out : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
   | .input => inp
   | .core r => VertexKeyLookupTM2.mem (values w k i) table [] out r⟩
def readFrame (table out : List Sym) : Idx→List Sym
 | .core .table => table
 | .core .output => out
 | _ => []
def keyFrame (inp : List Sym) : Idx→List Sym
 | .input => inp
 | _ => []
theorem read_prog (q : RecordReadTM2.Label R rowSchema.length) :
    program (.read q)=liftStmt readMap Label.read (RecordReadTM2.program rowSchema q) ∨ RecordReadTM2.program rowSchema q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem look_prog (k : FlagKind) (b : Bool) (q : VertexKeyLookupTM2.Label R (schema k b).reverse.length) :
    program (.look k b q)=liftStmt keyMap (Label.look k b) (VertexKeyLookupTM2.program (schema k b) q) ∨
      VertexKeyLookupTM2.program (schema k b) q=.halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem read_embed (q : RecordReadTM2.Label R rowSchema.length) (inp : List Sym) (w k i : Nat) (table out : List Sym) :
    embed readMap Label.read (readFrame table out) (RecordReadTM2.cfg q inp (values w k i))=state (.read q) inp w k i table out := by
  unfold embed RecordReadTM2.cfg state
  congr 1
  funext k
  cases k with
  | input => rfl
  | core r => cases r <;> rfl
theorem look_embed (k : FlagKind) (b : Bool) (q : VertexKeyLookupTM2.Label R (schema k b).reverse.length)
    (inp : List Sym) (w i : Nat) (table out : List Sym) :
    embed keyMap (Label.look k b) (keyFrame inp) (VertexKeyLookupTM2.cfg q (values w 0 i) table [] out)=state (.look k b q) inp w 0 i table out := by
  unfold embed VertexKeyLookupTM2.cfg state
  congr 1
  funext k; cases k <;> rfl

theorem values_bound (w k i B : Nat) (hw : w≤B) (hk : k≤B) (hi : i≤B) (hb : 2≤B) : ∀ r,values w k i r≤B := by
  intro r; cases r <;> simp [values] <;> omega
theorem assign_row (f : FlagCode) (w k i : Nat) :
    RecordReadTM2.assign (rowData f) (values w k i)=values f.wire (flagTag f.kind) f.index := by
  funext r; cases r <;> rfl
theorem row_fields (f : FlagCode) : (rowData f).map Prod.snd=flagFields f := rfl
theorem row_schema (f : FlagCode) : (rowData f).map Prod.fst=rowSchema := rfl

theorem read_stage (f : FlagCode) (w k i B : Nat) (tail table out : List Sym)
    (hw : w≤B) (hk : k≤B) (hi : i≤B) (hf : f.wire≤B) (ht : flagTag f.kind≤B) (hj : f.index≤B) (hb : 2≤B) :
    ∃ t≤6*B+15, Steps (Turing.TM2.step program) t
      (state .start (word (key flagFields f)++.fence::tail) w k i table out)
      (state .tag0 tail f.wire (flagTag f.kind) f.index table out) := by
  obtain ⟨t,ht',H⟩ := RecordReadTM2.read_record (rowData f) (values w k i) tail B (values_bound w k i B hw hk hi hb)
    (by intro pair hp; simp [rowData] at hp; rcases hp with rfl|rfl|rfl <;> assumption)
  rw [row_schema,row_fields,assign_row] at H
  have E := lift_trace readMap Label.read (readFrame table out) (RecordReadTM2.program rowSchema) program read_prog H rfl
  rw [read_embed,read_embed] at E
  have A : Turing.TM2.step program (state .start (word (key flagFields f)++.fence::tail) w k i table out) =
    some (state (.read (RecordReadTM2.start rowSchema)) (word (key flagFields f)++.fence::tail) w k i table out) := by
    rcases f with ⟨a,b,c⟩
    cases a <;> rfl
  have J : Turing.TM2.step program (state (.read .done) tail f.wire (flagTag f.kind) f.index table out)=
    some (state .tag0 tail f.wire (flagTag f.kind) f.index table out) := rfl
  refine ⟨t+2,?_,(Steps.cons A E).thenDo (Steps.cons J (Steps.nil _))⟩
  simp [rowData] at ht'; omega

theorem decode_stage (k : FlagKind) (w i : Nat) (inp table out : List Sym) :
    Steps (Turing.TM2.step program) (flagTag k+1)
      (state .tag0 inp w (flagTag k) i table out)
      (state (lookStart k false) inp w 0 i table out) := by
  have A : ∀ n, Turing.TM2.step program (state .tag0 inp w (n+1) i table out)=some (state .tag1 inp w n i table out) := by
    intro n; simp [program,state,VertexKeyLookupTM2.mem,values,jump,setA,emptyA,blankVars]
    funext k; cases k with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> rfl
      | _ => rfl
  have B : ∀ n,Turing.TM2.step program (state .tag1 inp w (n+1) i table out)=some (state .tag2 inp w n i table out) := by
    intro n; simp [program,state,VertexKeyLookupTM2.mem,values,jump,setA,emptyA,blankVars]
    funext k; cases k with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> rfl
      | _ => rfl
  have C : ∀ n,Turing.TM2.step program (state .tag2 inp w (n+1) i table out)=some (state .tag3 inp w n i table out) := by
    intro n; simp [program,state,VertexKeyLookupTM2.mem,values,jump,setA,emptyA,blankVars]
    funext k; cases k with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> rfl
      | _ => rfl
  cases k with
  | left => exact Steps.cons rfl (Steps.nil _)
  | direct => exact Steps.cons (A 0) (Steps.cons rfl (Steps.nil _))
  | cross => exact Steps.cons (A 1) (Steps.cons (B 0) (Steps.cons rfl (Steps.nil _)))
  | right => exact Steps.cons (A 2) (Steps.cons (B 1) (Steps.cons (C 0) (Steps.cons rfl (Steps.nil _))))

theorem schema_first (f : FlagCode) : (schema f.kind false).map (values f.wire 0 f.index)=vertexFields (flagEnds f).1 := by
  rcases f with ⟨w,k,i⟩
  cases k <;> rfl
theorem schema_second (f : FlagCode) : (schema f.kind true).map (values f.wire 0 (nextIndex f.kind f.index))=vertexFields (flagEnds f).2 := by
  rcases f with ⟨w,k,i⟩
  cases k <;> rfl

theorem look_stage (k : FlagKind) (b : Bool) (inp : List Sym) (w i : Nat) (vs : List VertexCode)
    (v : VertexCode) (out : List Sym) (B : Nat) (he : (schema k b).map (values w 0 i)=vertexFields v)
    (hw : w≤B) (hi : i≤B) (hb : 2≤B) :
    let data := records (vs.map (key vertexFields))
    ∃ t≤9*B+5*data.length+27,
      Steps (Turing.TM2.step program) t
        (state (lookStart k b) inp w 0 i data out)
        (state (if b then .start else if usesNext k then .inc k else lookStart k true) inp w 0 i data (rfield (vs.idxOf v) out)) := by
  let data := records (vs.map (key vertexFields))
  have hv := values_bound w 0 i B hw (by omega) hi hb
  obtain ⟨t,ht,H⟩ := VertexKeyLookupTM2.vertex_run (schema k b) (values w 0 i) vs v out B he (fun r _=>hv r)
  have E := lift_trace keyMap (Label.look k b) (keyFrame inp) (VertexKeyLookupTM2.program (schema k b)) program (look_prog k b) H rfl
  rw [look_embed,look_embed] at E
  have J : Turing.TM2.step program (state (.look k b .done) inp w 0 i data (rfield (vs.idxOf v) out)) =
      some (state (if b then .start else if usesNext k then .inc k else lookStart k true) inp w 0 i data (rfield (vs.idxOf v) out)) := by cases b <;> rfl
  have hlen : (key vertexFields v).length≤3*(B+1) := by
    rw [← show (BitLanguage.toBits ((schema k b).map (values w 0 i))) = key vertexFields v by rw [he]; rfl]
    cases k <;> cases b <;> simp [schema,keyTag,values,BitLanguage.toBits,BitLanguage.token] <;> omega
  have hs : (schema k b).length=3 := rfl
  rw [hs] at ht
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem inc_stage (k : FlagKind) (inp : List Sym) (w i : Nat) (table out : List Sym) :
    ∃ t≤1, Steps (Turing.TM2.step program) t
      (state (if usesNext k then .inc k else lookStart k true) inp w 0 i table out)
      (state (lookStart k true) inp w 0 (nextIndex k i) table out) := by
  by_cases h : usesNext k=true
  · simp only [h,ite_true,nextIndex]
    have J : Turing.TM2.step program (state (.inc k) inp w 0 i table out)=
      some (state (lookStart k true) inp w 0 (i+1) table out) := by
      simp [program,state,VertexKeyLookupTM2.mem,values,jump]
      funext k; cases k with
      | input => rfl
      | core r => cases r with
        | reg r => cases r <;> rfl
        | _ => rfl
    exact ⟨1,by omega,Steps.cons J (Steps.nil _)⟩
  · have h' : usesNext k=false := by cases e:usesNext k <;> simp_all
    simp [h',nextIndex]
    exact ⟨0,by omega,Steps.nil _⟩

theorem one_flag (f : FlagCode) (w k i B : Nat) (vs : List VertexCode) (tail out : List Sym)
    (hw : w≤B) (hk : k≤B) (hi : i≤B) (hf : f.wire≤B) (hj : f.index+1≤B) (hb : 3≤B) :
    let data := records (vs.map (key vertexFields))
    ∃ t≤40*B+10*data.length+100,
      Steps (Turing.TM2.step program) t
        (state .start (word (key flagFields f)++.fence::tail) w k i data out)
        (state .start tail f.wire 0 (nextIndex f.kind f.index) data
          (rfield (vs.idxOf (flagEnds f).2) (rfield (vs.idxOf (flagEnds f).1) out))) := by
  let data := records (vs.map (key vertexFields))
  have htag : flagTag f.kind≤3 := by cases f.kind <;> decide
  obtain ⟨a,ha,A⟩ := read_stage f w k i B tail data out hw hk hi hf (by omega) (by omega) (by omega)
  have D := decode_stage f.kind f.wire f.index tail data out
  obtain ⟨b,hb',H⟩ := look_stage f.kind false tail f.wire f.index vs (flagEnds f).1 out B (schema_first f) hf (by omega) (by omega)
  let out1 := rfield (vs.idxOf (flagEnds f).1) out
  obtain ⟨c,hc,C⟩ := inc_stage f.kind tail f.wire f.index data out1
  have hnext : nextIndex f.kind f.index≤B := by unfold nextIndex; split <;> omega
  obtain ⟨d,hd,E⟩ := look_stage f.kind true tail f.wire (nextIndex f.kind f.index) vs (flagEnds f).2 out1 B
    (schema_second f) hf hnext (by omega)
  refine ⟨a+(flagTag f.kind+1)+b+c+d,?_,?_⟩
  · omega
  · exact ((((A.thenDo D).thenDo H).thenDo C).thenDo E)

def outAcc (vs : List VertexCode) : List FlagCode → List Sym → List Sym
 | [],out => out
 | f::fs,out => outAcc vs fs (rfield (vs.idxOf (flagEnds f).2) (rfield (vs.idxOf (flagEnds f).1) out))

theorem flags_run (vs : List VertexCode) (fs : List FlagCode) (w k i B : Nat) (out : List Sym)
    (hw : w≤B) (hk : k≤B) (hi : i≤B) (hb : 3≤B) (hfs : ∀ f∈fs,f.wire≤B ∧ f.index+1≤B) :
    let data := records (vs.map (key vertexFields))
    ∃ t w' k' i', t≤fs.length*(40*B+10*data.length+100)+1 ∧ w'≤B ∧ k'≤B ∧ i'≤B ∧
      Steps (Turing.TM2.step program) t
        (state .start (records (fs.map (key flagFields))) w k i data out)
        (state .done [] w' k' i' data (outAcc vs fs out)) := by
  induction fs generalizing w k i out with
  | nil =>
    have J : Turing.TM2.step program (state .start [] w k i (records (vs.map (key vertexFields))) out) =
      some (state .done [] w k i (records (vs.map (key vertexFields))) out) := rfl
    exact ⟨1,w,k,i,by simp,hw,hk,hi,Steps.cons J (Steps.nil _)⟩
  | cons f fs ih =>
    obtain ⟨hf,hj⟩ := hfs f (by simp)
    obtain ⟨a,ha,A⟩ := one_flag f w k i B vs (records (fs.map (key flagFields))) out hw hk hi hf hj hb
    have Hn : nextIndex f.kind f.index≤B := by unfold nextIndex; split <;> omega
    obtain ⟨b,w',k',i',hb',hw',hk',hi',H⟩ := ih f.wire 0 (nextIndex f.kind f.index)
      (rfield (vs.idxOf (flagEnds f).2) (rfield (vs.idxOf (flagEnds f).1) out))
      hf (by omega) Hn (by intro g hg; exact hfs g (by simp [hg]))
    refine ⟨a+b,w',k',i',?_,hw',hk',hi',?_⟩
    · simp [Nat.add_mul]; omega
    · simpa [RecordLookupTM2.records_cons,outAcc] using A.thenDo H

#print axioms flags_run
end ViramelisII.FlagSerializeTM2
