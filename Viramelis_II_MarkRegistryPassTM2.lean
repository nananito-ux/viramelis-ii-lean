module
public import Viramelis_II_GuardPassTM2

@[expose] public section
namespace ViramelisII.MarkRegistryPassTM2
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
 | input (b : Bool) | core (r : RegistryRowMachineTM2.Idx)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def rowMap : StackMap RegistryRowMachineTM2.Idx Idx :=
 ⟨Idx.core,fun | .core i => some i | _ => none,
 by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def readPlace (b : Bool) : ReverseFieldTM2.Idx R → Idx
 | .input => .input b
 | .reg r => .core (.reg r)
def readBack (b : Bool) : Idx → Option (ReverseFieldTM2.Idx R)
 | .input c => if b=c then some .input else none
 | .core (.reg r) => some (.reg r)
 | _ => none
def readMap (b : Bool) : StackMap (ReverseFieldTM2.Idx R) Idx :=
 ⟨readPlace b,readBack b,by intro i; cases i <;> simp [readPlace,readBack],
  by intro g i h; cases g with
     | input c => by_cases e:b=c
                  · subst c; simp [readBack] at h; subst i; rfl
                  · simp [readBack,e] at h
     | core r => cases r <;> simp [readBack] at h; subst i; rfl⟩

inductive Label
 | start | read (b : Bool) (q : ForwardFieldTM2.Label R)
 | row (b : Bool) (q : RegistryRowMachineTM2.Label) | incIndex | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def program : Label → Stmt
 | .start => .peek (.input false) setA (.branch emptyA (jump .done) (jump (.read false (.clear .wire))))
 | .read b (.done _) => jump (.row b (RegistryRowMachineTM2.start (.mark b) false))
 | .read b q => liftStmt (readMap b) (Label.read b) (ForwardFieldTM2.program q)
 | .row false .done => jump (.read true (.clear .wire))
 | .row true .done => jump .incIndex
 | .row b q => liftStmt rowMap (Label.row b) (RegistryRowMachineTM2.program q)
 | .incIndex => .push (.core (.reg .index)) (fun _ => .one) (jump .start)
 | .done => .halt
def state (q : Label) (zs os : List Sym) (w i : Nat) (rs es : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
  | .input b => if b then os else zs
  | .core r => (RegistryRowMachineTM2.state .done w i rs es).stk r⟩
def readFrame (b : Bool) (zs os rs es : List Sym) : Idx → List Sym
 | .input c => if c=b then [] else if c then os else zs
 | .core .registry => rs
 | .core .annotation => es
 | _ => []
def rowFrame (zs os : List Sym) : Idx → List Sym
 | .input b => if b then os else zs
 | _ => []

theorem read_prog (b : Bool) (q : ForwardFieldTM2.Label R) :
    program (.read b q) = liftStmt (readMap b) (Label.read b) (ForwardFieldTM2.program q) ∨ ForwardFieldTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem row_prog (b : Bool) (q : RegistryRowMachineTM2.Label) :
    program (.row b q) = liftStmt rowMap (Label.row b) (RegistryRowMachineTM2.program q) ∨ RegistryRowMachineTM2.program q = .halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem read_embed (b : Bool) (q : ForwardFieldTM2.Label R) (zs os : List Sym) (w i : Nat) (rs es : List Sym) :
    embed (readMap b) (Label.read b) (readFrame b zs os rs es)
      (ForwardFieldTM2.cfg q (if b then os else zs) (values w i)) = state (.read b q) zs os w i rs es := by
  unfold embed ForwardFieldTM2.cfg state RegistryRowMachineTM2.state
  congr 1
  funext k
  cases b <;> cases k with
  | input c => cases c <;> rfl
  | core r => cases r <;> rfl
theorem row_embed (b : Bool) (q : RegistryRowMachineTM2.Label) (zs os : List Sym) (w i : Nat) (rs es : List Sym) :
    embed rowMap (Label.row b) (rowFrame zs os) (RegistryRowMachineTM2.state q w i rs es) = state (.row b q) zs os w i rs es := by
  unfold embed state RegistryRowMachineTM2.state
  congr 1
  funext k; cases k <;> rfl
theorem readFrame_zero (a z o rs es : List Sym) :
    readFrame false a o rs es = readFrame false z o rs es := by
  funext k; cases k with
  | input b => cases b <;> rfl
  | core r => cases r <;> rfl
theorem readFrame_one (z a o rs es : List Sym) :
    readFrame true z a rs es = readFrame true z o rs es := by
  funext k; cases k with
  | input b => cases b <;> rfl
  | core r => cases r <;> rfl

theorem read_zero (v w i : Nat) (zs os rs es : List Sym) :
    Steps (Turing.TM2.step program) (v+w+4)
      (state .start (field w zs) os v i rs es)
      (state (.row false (RegistryRowMachineTM2.start (.mark false) false)) zs os w i rs es) := by
  have H := ForwardFieldTM2.field_run R.wire zs (values v i) w
  rw [GuardPassTM2.upd_wire] at H
  have E := lift_trace (readMap false) (Label.read false) (readFrame false (field w zs) os rs es)
    ForwardFieldTM2.program program (read_prog false) H rfl
  have A := read_embed false (.clear .wire) (field w zs) os v i rs es
  have C := read_embed false (.done .wire) zs os w i rs es
  simp only [Bool.false_eq_true,ite_false] at A C
  rw [A,readFrame_zero _ zs,C] at E
  have J : Turing.TM2.step program (state .start (field w zs) os v i rs es) =
      some (state (.read false (.clear .wire)) (field w zs) os v i rs es) := by cases w <;> rfl
  have K : Turing.TM2.step program (state (.read false (.done .wire)) zs os w i rs es) =
      some (state (.row false (RegistryRowMachineTM2.start (.mark false) false)) zs os w i rs es) := rfl
  exact (Steps.cons J E).thenDo (Steps.cons K (Steps.nil _))
theorem read_one (v w i : Nat) (zs os rs es : List Sym) :
    Steps (Turing.TM2.step program) (v+w+3)
      (state (.read true (.clear .wire)) zs (field w os) v i rs es)
      (state (.row true (RegistryRowMachineTM2.start (.mark true) false)) zs os w i rs es) := by
  have H := ForwardFieldTM2.field_run R.wire os (values v i) w
  rw [GuardPassTM2.upd_wire] at H
  have E := lift_trace (readMap true) (Label.read true) (readFrame true zs (field w os) rs es)
    ForwardFieldTM2.program program (read_prog true) H rfl
  have A := read_embed true (.clear .wire) zs (field w os) v i rs es
  have C := read_embed true (.done .wire) zs os w i rs es
  simp only [ite_true] at A C
  rw [A,readFrame_one _ _ os,C] at E
  have K : Turing.TM2.step program (state (.read true (.done .wire)) zs os w i rs es) =
      some (state (.row true (RegistryRowMachineTM2.start (.mark true) false)) zs os w i rs es) := rfl
  exact E.thenDo (Steps.cons K (Steps.nil _))

theorem mark_stage (b : Bool) (w i B : Nat) (zs os rs es : List Sym) (m : Option (Nat × Bool) → Nat)
    (hm : m (some (i,b))=w) (hw : w≤B) (hi : i≤B) (hb : 3≤B) :
    ∃ t≤102*(2*B+4)+3, Steps (Turing.TM2.step program) t
      (state (.row b (RegistryRowMachineTM2.start (.mark b) false)) zs os w i rs es)
      (state (if b then .incIndex else .read true (.clear .wire)) zs os w i
        ((registryData (.mark b) w i).reverse++rs) ((annData (.mark b) w i m).reverse++es)) := by
  obtain ⟨t,ht,H⟩ := RegistryRowMachineTM2.row_run (.mark b) w i m hm rs es B
    (RegistryRowEmitTM2.value_bound w i B hw hi hb)
  have E := lift_trace rowMap (Label.row b) (rowFrame zs os) RegistryRowMachineTM2.program program (row_prog b) H rfl
  rw [row_embed,row_embed] at E
  have J : Turing.TM2.step program
    (state (.row b .done) zs os w i ((registryData (.mark b) w i).reverse++rs) ((annData (.mark b) w i m).reverse++es)) =
    some (state (if b then .incIndex else .read true (.clear .wire)) zs os w i
       ((registryData (.mark b) w i).reverse++rs) ((annData (.mark b) w i m).reverse++es)) := by cases b <;> rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem inc_index (w i : Nat) (zs os rs es : List Sym) :
    Turing.TM2.step program (state .incIndex zs os w i rs es) = some (state .start zs os w (i+1) rs es) := by
  simp [program,state,RegistryRowMachineTM2.state,values,jump]
  funext k; cases k with
  | input b => rfl
  | core r => cases r with
    | reg r => cases r <;> rfl
    | _ => rfl

theorem one_pair (v z o i B : Nat) (zs os rs es : List Sym) (m : Option (Nat × Bool) → Nat)
    (hmz : m (some (i,false))=z) (hmo : m (some (i,true))=o)
    (hv : v≤B) (hz : z≤B) (ho : o≤B) (hi : i≤B) (hb : 3≤B) :
    ∃ t≤420*B+850, Steps (Turing.TM2.step program) t
      (state .start (field z zs) (field o os) v i rs es)
      (state .start zs os o (i+1)
        ((registryData (.mark true) o i).reverse++(registryData (.mark false) z i).reverse++rs)
        ((annData (.mark true) o i m).reverse++(annData (.mark false) z i m).reverse++es)) := by
  let r0 := (registryData (.mark false) z i).reverse++rs
  let e0 := (annData (.mark false) z i m).reverse++es
  have A := read_zero v z i zs (field o os) rs es
  obtain ⟨a,ha,H⟩ := mark_stage false z i B zs (field o os) rs es m hmz hz hi hb
  have C := read_one z o i zs os r0 e0
  obtain ⟨b,hb',F⟩ := mark_stage true o i B zs os r0 e0 m hmo ho hi hb
  have J := inc_index o i zs os ((registryData (.mark true) o i).reverse++r0)
    ((annData (.mark true) o i m).reverse++e0)
  have G := ((((A.thenDo H).thenDo C).thenDo F).thenDo (Steps.cons J (Steps.nil _)))
  refine ⟨v+z+4+a+(z+o+3)+b+1,?_,?_⟩
  · omega
  · simpa [r0,e0,List.append_assoc] using G

def markedCodes (i : Nat) (zs : List Nat) : List NumericRegistry.Code :=
 (listProduct (List.range' i zs.length) boolList).map (fun q => .mark (some q))
def allRegistry (i : Nat) (zs : List Nat) := records ((markedCodes i zs).map (key registryFields))
def allAnn (m : Option (Nat × Bool) → Nat) (i : Nat) (zs : List Nat) :=
 rows (annotated (NumericRegistry.pair 0 2 m) (NumericGraph.endpoints (markedCodes i zs)))

theorem codes_cons (i z : Nat) (zs : List Nat) :
    markedCodes i (z::zs)=codes (.mark false) z i++codes (.mark true) z i++markedCodes (i+1) zs := by
  simp [markedCodes,List.range'_succ,listProduct,boolList,codes]
theorem registry_cons (i z o : Nat) (zs : List Nat) :
    allRegistry i (z::zs)=registryData (.mark false) z i++registryData (.mark true) o i++allRegistry (i+1) zs := by
  simp [allRegistry,codes_cons,registryData,records,List.append_assoc,codes]
theorem ann_cons (m : Option (Nat × Bool) → Nat) (i z o : Nat) (zs : List Nat) :
    allAnn m i (z::zs)=annData (.mark false) z i m++annData (.mark true) o i m++allAnn m (i+1) zs := by
  simp [allAnn,codes_cons,annData,codes,NumericGraph.endpoints,listProduct,annotated,rows,List.flatMap_append,List.append_assoc]

theorem same_length (zs os : List Nat) (i v B : Nat) (rs es : List Sym) (m : Option (Nat × Bool) → Nat)
    (hl : zs.length=os.length)
    (hz : ∀ x∈zs,x≤B) (ho : ∀ x∈os,x≤B)
    (hmz : ∀ j (hj:j<zs.length),m (some (i+j,false))=zs[j])
    (hmo : ∀ j (hj:j<os.length),m (some (i+j,true))=os[j])
    (hv : v≤B) (hi : i+zs.length≤B) (hb : 3≤B) :
    ∃ t w, t≤zs.length*(420*B+850)+1 ∧ w≤B ∧
      Steps (Turing.TM2.step program) t (state .start (AllPhysicalTM2.wireInputs zs) (AllPhysicalTM2.wireInputs os) v i rs es)
        (state .done [] [] w (i+zs.length) ((allRegistry i zs).reverse++rs) ((allAnn m i zs).reverse++es)) := by
  induction zs generalizing os i v rs es with
  | nil =>
    have e : os=[] := List.length_eq_zero_iff.mp (by simpa using hl.symm)
    subst os
    have J : Turing.TM2.step program (state .start [] [] v i rs es) = some (state .done [] [] v i rs es) := rfl
    exact ⟨1,v,by simp,hv,Steps.cons J (Steps.nil _)⟩
  | cons z zs ih =>
    cases os with
    | nil => simp at hl
    | cons o os =>
      have hz0 := hz z (by simp)
      have ho0 := ho o (by simp)
      have Mz : m (some (i,false))=z := by exact hmz 0 (by simp)
      have Mo : m (some (i,true))=o := by exact hmo 0 (by simp)
      obtain ⟨a,ha,A⟩ := one_pair v z o i B (AllPhysicalTM2.wireInputs zs) (AllPhysicalTM2.wireInputs os) rs es m Mz Mo hv hz0 ho0 (by simp at hi; omega) hb
      obtain ⟨b,w,hB,hw,H⟩ := ih os (i+1) o
        ((registryData (.mark true) o i).reverse++(registryData (.mark false) z i).reverse++rs)
        ((annData (.mark true) o i m).reverse++(annData (.mark false) z i m).reverse++es)
        (by simpa using hl) (by intro x hx; exact hz x (by simp [hx])) (by intro x hx; exact ho x (by simp [hx]))
        (by intro j hj; have E := hmz (j+1) (by simp; omega); change m (some (i+(j+1),false))=zs[j] at E; simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using E)
        (by intro j hj; have E := hmo (j+1) (by simp; omega); change m (some (i+(j+1),true))=os[j] at E; simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using E)
        ho0 (by simp at hi; omega)
      refine ⟨a+b,w,?_,hw,?_⟩
      · simp [Nat.add_mul]; omega
      · simpa [AllPhysicalTM2.wireInputs,AllPhysicalTM2.field,field,registry_cons i z o,ann_cons m i z o,List.reverse_append,List.append_assoc,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using A.thenDo H

#print axioms same_length
end ViramelisII.MarkRegistryPassTM2
