module
public import Viramelis_II_CountEmitTM2

@[expose] public section
namespace ViramelisII.HeaderSerializeTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars records word)
open MachineFrame
open GateEmitTM2 (rfield)
open NumericPhysical (VertexCode FlagCode)
open RecordEncoding (key vertexFields flagFields)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx | vertices | flags | scratch | cnt | lookupKey | dataScratch | keyScratch | counter | output
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def countPlace (b : Bool) : CountEmitTM2.Idx → Idx
 | .core .input => if b then .flags else .vertices
 | .core .scratch => .scratch
 | .core .revOut => .dataScratch
 | .core .output => .cnt
 | .output => .output
def countBack (b : Bool) : Idx → Option CountEmitTM2.Idx
 | .vertices => if b then none else some (.core .input)
 | .flags => if b then some (.core .input) else none
 | .scratch => some (.core .scratch)
 | .dataScratch => some (.core .revOut)
 | .cnt => some (.core .output)
 | .output => some .output
 | _ => none
def countMap (b : Bool) : StackMap CountEmitTM2.Idx Idx :=
 ⟨countPlace b,countBack b,by intro i; cases b <;> cases i with
    | core r => cases r <;> rfl
    | _ => rfl,
  by intro g i h; cases b <;> cases g <;> simp [countBack] at h <;> subst i <;> rfl⟩
def lookPlace : LookupEmitTM2.Idx → Idx
 | .core .data => .vertices
 | .core .key => .lookupKey
 | .core .dataScratch => .dataScratch
 | .core .keyScratch => .keyScratch
 | .core .counter => .counter
 | .output => .output
def lookBack : Idx → Option LookupEmitTM2.Idx
 | .vertices => some (.core .data)
 | .lookupKey => some (.core .key)
 | .dataScratch => some (.core .dataScratch)
 | .keyScratch => some (.core .keyScratch)
 | .counter => some (.core .counter)
 | .output => some .output
 | _ => none
def lookupMap : StackMap LookupEmitTM2.Idx Idx :=
 ⟨lookPlace,lookBack,by intro i; cases i with
   | core r => cases r <;> rfl
   | _ => rfl,
  by intro g i h; cases g <;> simp [lookBack] at h <;> subst i <;> rfl⟩

inductive Label | count (b : Bool) (q : CountEmitTM2.Label) | rootInit | lookup (q : LookupEmitTM2.Label) | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program : Label → Stmt
 | .count false .done => jump .rootInit
 | .count true .done => jump .done
 | .count b q => liftStmt (countMap b) (Label.count b) (CountEmitTM2.program q)
 | .rootInit => .push .lookupKey (fun _=>.zero) (.push .lookupKey (fun _=>.zero)
      (.push .lookupKey (fun _=>.zero) (jump (.lookup (.lookup .start)))))
 | .lookup .done => jump (.count true (.count .start))
 | .lookup q => liftStmt lookupMap Label.lookup (LookupEmitTM2.program q)
 | .done => .halt
def mem (vs fs k out : List Sym) : Idx→List Sym
 | .vertices => vs
 | .flags => fs
 | .lookupKey => k
 | .output => out
 | _ => []
def cfg (q : Label) (vs fs k out : List Sym) : Cfg := ⟨some q,blankVars,mem vs fs k out⟩

theorem count_prog (b : Bool) (q : CountEmitTM2.Label) :
    program (.count b q)=liftStmt (countMap b) (Label.count b) (CountEmitTM2.program q) ∨ CountEmitTM2.program q=.halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem lookup_prog (q : LookupEmitTM2.Label) :
    program (.lookup q)=liftStmt lookupMap Label.lookup (LookupEmitTM2.program q) ∨ LookupEmitTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
def countFrame (b : Bool) (vs fs : List Sym) : Idx→List Sym
 | .vertices => if b then vs else []
 | .flags => if b then [] else fs
 | _ => []
def lookFrame (fs : List Sym) : Idx→List Sym
 | .flags => fs
 | _ => []

theorem count_embed (b : Bool) (q : CountEmitTM2.Label) (vs fs out : List Sym) :
    embed (countMap b) (Label.count b) (countFrame b vs fs) (CountEmitTM2.cfg q (if b then fs else vs) [] out)
       = cfg (.count b q) vs fs [] out := by
  unfold embed cfg CountEmitTM2.cfg
  congr 1
  funext k
  cases b <;> cases k <;> rfl
theorem look_embed (q : LookupEmitTM2.Label) (vs fs k out : List Sym) :
    embed lookupMap Label.lookup (lookFrame fs) (LookupEmitTM2.cfg q vs k 0 out)
      = cfg (.lookup q) vs fs k out := by
  unfold embed cfg LookupEmitTM2.cfg
  congr 1
  funext k; cases k <;> rfl

theorem count_stage (b : Bool) (xs : List (List Bool)) (vs fs out : List Sym) (h : (if b then fs else vs)=records xs) :
    Steps (Turing.TM2.step program) (2*(records xs).length+xs.length+6)
      (cfg (.count b (.count .start)) vs fs [] out) (cfg (if b then .done else .rootInit) vs fs [] (rfield xs.length out)) := by
  have H := CountEmitTM2.count_emit xs out
  rw [← h] at H
  have E := lift_trace (countMap b) (Label.count b) (countFrame b vs fs) CountEmitTM2.program program (count_prog b) H rfl
  rw [count_embed,count_embed] at E
  have J : Turing.TM2.step program (cfg (.count b .done) vs fs [] (rfield xs.length out)) =
    some (cfg (if b then .done else .rootInit) vs fs [] (rfield xs.length out)) := by cases b <;> rfl
  rw [h] at E
  exact E.thenDo (Steps.cons J (Steps.nil _))

def root : VertexCode := ⟨0,.terminal,0⟩
theorem root_stage (vs : List VertexCode) (fs out : List Sym) :
    let data := records (vs.map (key vertexFields))
    ∃ t≤5*data.length+10, Steps (Turing.TM2.step program) t
      (cfg .rootInit data fs [] out) (cfg (.count true (.count .start)) data fs [] (rfield (vs.idxOf root) out)) := by
  let data := records (vs.map (key vertexFields))
  obtain ⟨t,ht,H⟩ := LookupEmitTM2.encoded_run vertexFields RecordEncoding.vertexFields_inj vs root out
  have E := lift_trace lookupMap Label.lookup (lookFrame fs) LookupEmitTM2.program program lookup_prog H rfl
  rw [look_embed,look_embed] at E
  have A : Turing.TM2.step program (cfg .rootInit data fs [] out)=
     some (cfg (.lookup (.lookup .start)) data fs (word (key vertexFields root)) out) := by
    simp [program,cfg,mem,jump,root,key,vertexFields,RecordEncoding.vertexTag,BitLanguage.toBits,BitLanguage.token,word,RecordLookupTM2.bit]
    funext k; cases k <;> rfl
  have J : Turing.TM2.step program (cfg (.lookup .done) data fs [] (rfield (vs.idxOf root) out)) =
     some (cfg (.count true (.count .start)) data fs [] (rfield (vs.idxOf root) out)) := rfl
  have hK : (key vertexFields root).length=3 := rfl
  rw [hK] at ht
  exact ⟨t+2,by omega,(Steps.cons A E).thenDo (Steps.cons J (Steps.nil _))⟩

theorem header_run (vs : List VertexCode) (fs : List FlagCode) (out : List Sym) :
    let vd := records (vs.map (key vertexFields))
    let fd := records (fs.map (key flagFields))
    ∃ t≤7*vd.length+2*fd.length+vs.length+fs.length+22,
      Steps (Turing.TM2.step program) t
        (cfg (.count false (.count .start)) vd fd [] out)
        (cfg .done vd fd [] (rfield fs.length (rfield (vs.idxOf root) (rfield vs.length out)))) := by
  let vd := records (vs.map (key vertexFields))
  let fd := records (fs.map (key flagFields))
  have A := count_stage false (vs.map (key vertexFields)) vd fd out rfl
  obtain ⟨t,ht,H⟩ := root_stage vs fd (rfield vs.length out)
  have E := count_stage true (fs.map (key flagFields)) vd fd (rfield (vs.idxOf root) (rfield vs.length out)) rfl
  simp only [List.length_map] at A E
  exact ⟨2*vd.length+vs.length+6+t+(2*fd.length+fs.length+6),by dsimp [vd,fd] at *; omega,(A.thenDo H).thenDo E⟩
#print axioms header_run
end ViramelisII.HeaderSerializeTM2
