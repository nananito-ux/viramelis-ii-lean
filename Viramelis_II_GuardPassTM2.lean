module
public import Viramelis_II_RegistryRowMachineTM2

@[expose] public section
namespace ViramelisII.GuardPassTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA records)
open MachineFrame
open RegistryRowEmitTM2 (R values codes)
open RegistryRowMachineTM2 (registryData annData)
open FieldExtractTM2 (field)
open RecordEncoding (key registryFields)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | input | core (r : RegistryRowMachineTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def rowMap : StackMap RegistryRowMachineTM2.Idx Idx :=
 ⟨Idx.core,fun | .core i => some i | _ => none,
 by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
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
 | start | read (q : ForwardFieldTM2.Label R) | testZero | testOne
 | row (q : RegistryRowMachineTM2.Label) | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def program : Label → Stmt
 | .start => .peek .input setA (.branch emptyA (jump .done) (jump (.read (.clear .wire))))
 | .read (.done _) => jump .testZero
 | .read q => liftStmt readMap Label.read (ForwardFieldTM2.program q)
 | .testZero => .peek (.core (.reg .wire)) setA (.branch emptyA (jump .start)
       (.pop (.core (.reg .wire)) setA (jump .testOne)))
 | .testOne => .peek (.core (.reg .wire)) setA (.branch emptyA
       (.push (.core (.reg .wire)) (fun _ => .one) (jump .start))
       (.push (.core (.reg .wire)) (fun _ => .one) (jump (.row (RegistryRowMachineTM2.start .guard false)))))
 | .row .done => jump .start
 | .row q => liftStmt rowMap Label.row (RegistryRowMachineTM2.program q)
 | .done => .halt

def state (q : Label) (inp : List Sym) (w i : Nat) (rs es : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
  | .input => inp
  | .core r => (RegistryRowMachineTM2.state .done w i rs es).stk r⟩
def readFrame (rs es : List Sym) : Idx → List Sym
 | .core .registry => rs
 | .core .annotation => es
 | _ => []
def rowFrame (input : List Sym) : Idx → List Sym
 | .input => input
 | _ => []

theorem read_prog (q : ForwardFieldTM2.Label R) :
    program (.read q) = liftStmt readMap Label.read (ForwardFieldTM2.program q) ∨ ForwardFieldTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem row_prog (q : RegistryRowMachineTM2.Label) :
    program (.row q) = liftStmt rowMap Label.row (RegistryRowMachineTM2.program q) ∨ RegistryRowMachineTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem read_embed (q : ForwardFieldTM2.Label R) (inp : List Sym) (w i : Nat) (rs es : List Sym) :
    embed readMap Label.read (readFrame rs es) (ForwardFieldTM2.cfg q inp (values w i)) = state (.read q) inp w i rs es := by
  unfold embed ForwardFieldTM2.cfg state RegistryRowMachineTM2.state
  congr 1
  funext k
  cases k with
  | input => rfl
  | core r => cases r <;> rfl
theorem row_embed (q : RegistryRowMachineTM2.Label) (inp : List Sym) (w i : Nat) (rs es : List Sym) :
    embed rowMap Label.row (rowFrame inp) (RegistryRowMachineTM2.state q w i rs es) = state (.row q) inp w i rs es := by
  unfold embed state RegistryRowMachineTM2.state
  congr 1
  funext k; cases k <;> rfl
theorem upd_wire (v i w : Nat) : Function.update (values v i) .wire w = values w i := by
  funext r; cases r <;> rfl

theorem read_stage (v w i : Nat) (tail rs es : List Sym) :
    Steps (Turing.TM2.step program) (v+w+4)
      (state .start (field w tail) v i rs es)
      (state .testZero tail w i rs es) := by
  have H := ForwardFieldTM2.field_run R.wire tail (values v i) w
  rw [upd_wire] at H
  have E := lift_trace readMap Label.read (readFrame rs es) ForwardFieldTM2.program program read_prog H rfl
  rw [read_embed,read_embed] at E
  have A : Turing.TM2.step program (state .start (field w tail) v i rs es) =
      some (state (.read (.clear .wire)) (field w tail) v i rs es) := by
    cases w <;> rfl
  have J : Turing.TM2.step program (state (.read (.done .wire)) tail w i rs es) =
      some (state .testZero tail w i rs es) := rfl
  have F := (Steps.cons A E).thenDo (Steps.cons J (Steps.nil _))
  convert F using 1
  simp [values]

theorem zero_skip (i : Nat) (tail rs es : List Sym) :
    Steps (Turing.TM2.step program) 1 (state .testZero tail 0 i rs es) (state .start tail 0 i rs es) :=
  Steps.cons rfl (Steps.nil _)
theorem one_skip (i : Nat) (tail rs es : List Sym) :
    Steps (Turing.TM2.step program) 2 (state .testZero tail 1 i rs es) (state .start tail 1 i rs es) := by
  have A : Turing.TM2.step program (state .testZero tail 1 i rs es) =
    some (state .testOne tail 0 i rs es) := by
    simp [program,state,RegistryRowMachineTM2.state,values,jump,setA,emptyA,blankVars]
    funext k; cases k with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> rfl
      | _ => rfl
  have B : Turing.TM2.step program (state .testOne tail 0 i rs es) =
    some (state .start tail 1 i rs es) := by
    simp [program,state,RegistryRowMachineTM2.state,values,jump,setA,emptyA,blankVars]
    funext k; cases k with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> rfl
      | _ => rfl
  exact Steps.cons A (Steps.cons B (Steps.nil _))

theorem guard_start (w i : Nat) (tail rs es : List Sym) :
    Steps (Turing.TM2.step program) 2 (state .testZero tail (w+2) i rs es)
      (state (.row (RegistryRowMachineTM2.start .guard false)) tail (w+2) i rs es) := by
  have A : Turing.TM2.step program (state .testZero tail (w+2) i rs es) =
    some (state .testOne tail (w+1) i rs es) := by
    simp [program,state,RegistryRowMachineTM2.state,values,jump,setA,emptyA,blankVars,List.replicate_succ]
    funext k; cases k with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> rfl
      | _ => rfl
  have B : Turing.TM2.step program (state .testOne tail (w+1) i rs es) =
    some (state (.row (RegistryRowMachineTM2.start .guard false)) tail (w+2) i rs es) := by
    simp [program,state,RegistryRowMachineTM2.state,values,jump,setA,emptyA,blankVars,List.replicate_succ]
    funext k; cases k with
    | input => rfl
    | core r => cases r with
      | reg r => cases r <;> rfl
      | _ => rfl
  exact Steps.cons A (Steps.cons B (Steps.nil _))

def guardCodes (w : Nat) : List NumericRegistry.Code :=
 if w=0 ∨ w=1 then [] else codes .guard w 0
def guardRegistry (w : Nat) : List Sym := records ((guardCodes w).map (key registryFields))
def guardAnn (m : Option (Nat × Bool) → Nat) (w : Nat) : List Sym :=
 rows (annotated (NumericRegistry.pair 0 2 m) (NumericGraph.endpoints (guardCodes w)))

theorem one_wire (v w i B : Nat) (tail rs es : List Sym) (m : Option (Nat × Bool) → Nat)
    (hv : v≤B) (hw : w≤B) (hi : i≤B) (hb : 3≤B) :
    ∃ t≤220*B+450, Steps (Turing.TM2.step program) t
      (state .start (field w tail) v i rs es)
      (state .start tail w i ((guardRegistry w).reverse++rs) ((guardAnn m w).reverse++es)) := by
  have A := read_stage v w i tail rs es
  cases w with
  | zero =>
    have H := A.thenDo (zero_skip i tail rs es)
    exact ⟨v+5,by omega,by simpa [guardRegistry,guardAnn,guardCodes,records,rows,annotated,NumericGraph.endpoints,listProduct] using H⟩
  | succ w =>
    cases w with
    | zero =>
      have H := A.thenDo (one_skip i tail rs es)
      exact ⟨v+7,by omega,by simpa [guardRegistry,guardAnn,guardCodes,records,rows,annotated,NumericGraph.endpoints,listProduct] using H⟩
    | succ w =>
      let z := w+2
      have H := guard_start w i tail rs es
      obtain ⟨t,ht,E⟩ := RegistryRowMachineTM2.row_run .guard z i m trivial rs es B
        (RegistryRowEmitTM2.value_bound z i B hw hi hb)
      have F := lift_trace rowMap Label.row (rowFrame tail) RegistryRowMachineTM2.program program row_prog E rfl
      rw [row_embed,row_embed] at F
      have J : Turing.TM2.step program
        (state (.row .done) tail z i ((registryData .guard z i).reverse++rs) ((annData .guard z i m).reverse++es)) =
        some (state .start tail z i ((registryData .guard z i).reverse++rs) ((annData .guard z i m).reverse++es)) := rfl
      have G := ((A.thenDo H).thenDo F).thenDo (Steps.cons J (Steps.nil _))
      refine ⟨v+z+4+2+t+1,?_,?_⟩
      · dsimp [z]; omega
      · simpa [z,guardRegistry,guardAnn,guardCodes,registryData,annData,codes] using G

def allCodes (ws : List Nat) := ws.flatMap guardCodes
def allRegistry (ws : List Nat) := records ((allCodes ws).map (key registryFields))
def allAnn (m : Option (Nat × Bool) → Nat) (ws : List Nat) :=
 rows (annotated (NumericRegistry.pair 0 2 m) (NumericGraph.endpoints (allCodes ws)))
theorem allRegistry_cons (w : Nat) (ws : List Nat) :
    allRegistry (w::ws)=guardRegistry w++allRegistry ws := by simp [allRegistry,guardRegistry,allCodes,records,List.flatMap_append]
theorem allAnn_cons (m : Option (Nat × Bool) → Nat) (w : Nat) (ws : List Nat) :
    allAnn m (w::ws)=guardAnn m w++allAnn m ws := by
  simp [allAnn,guardAnn,allCodes,NumericGraph.endpoints,listProduct,annotated,rows,List.flatMap_append]

theorem codes_guards (ws : List Nat) :
    allCodes ws = (listProduct (NumericRegistry.guards ws 0 1) boolList).map (fun q => NumericRegistry.Code.relation q.1 q.2) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    cases w with
    | zero => simpa [allCodes,guardCodes,NumericRegistry.guards,listProduct] using ih
    | succ w =>
      cases w with
      | zero => simpa [allCodes,guardCodes,NumericRegistry.guards,listProduct] using ih
      | succ w =>
        simp [allCodes,guardCodes,NumericRegistry.guards,listProduct,codes,boolList] at *
        exact ih

theorem pass_run (ws : List Nat) (v i B : Nat) (rs es : List Sym) (m : Option (Nat × Bool) → Nat)
    (hv : v≤B) (hw : ∀ w∈ws,w≤B) (hi : i≤B) (hb : 3≤B) :
    ∃ t z, t≤ws.length*(220*B+450)+1 ∧ z≤B ∧
      Steps (Turing.TM2.step program) t
        (state .start (AllPhysicalTM2.wireInputs ws) v i rs es)
        (state .done [] z i ((allRegistry ws).reverse++rs) ((allAnn m ws).reverse++es)) := by
  induction ws generalizing v rs es with
  | nil =>
    have J : Turing.TM2.step program (state .start [] v i rs es) = some (state .done [] v i rs es) := rfl
    exact ⟨1,v,by simp,hv,Steps.cons J (Steps.nil _)⟩
  | cons w ws ih =>
    have hW := hw w (by simp)
    obtain ⟨a,ha,A⟩ := one_wire v w i B (AllPhysicalTM2.wireInputs ws) rs es m hv hW hi hb
    obtain ⟨b,z,hb',hz,H⟩ := ih w ((guardRegistry w).reverse++rs) ((guardAnn m w).reverse++es) hW (by intro x hx; exact hw x (by simp [hx]))
    refine ⟨a+b,z,?_,hz,?_⟩
    · simp [Nat.add_mul]; omega
    · simpa [AllPhysicalTM2.wireInputs,AllPhysicalTM2.field,field,allRegistry_cons,allAnn_cons,List.reverse_append,List.append_assoc] using A.thenDo H

#print axioms pass_run
#print axioms codes_guards
end ViramelisII.GuardPassTM2
