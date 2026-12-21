module
public import Viramelis_II_PhysicalSerializeTM2

@[expose] public section
namespace ViramelisII.PhysicalSerializeBounds
open FieldMachine (Sym)
open NumericRegistry (Code)
open NumericPhysical (VertexCode FlagCode numericVertices numericFlags)
open DataRealization (Endpoint logicalVertex)
open RecordEncoding (key vertexFields flagFields registryFields)
open RecordLookupTM2 (records word)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)
open EndpointResolveSpec (swapped)
open LayoutSizeSpec EncodedLayoutBounds
open RegSerializeSpec
open SerializeAllTM2 (headerOut flagOut fullOut)
open GateEmitTM2 (rfield)
open Controller (Steps)

def V (B : Nat) := B*(3*B+1)
def F (B : Nat) := B*(4*B)
def A (B : Nat) := B*(9*(B+1)+2)
def Renc (B : Nat) := B*(6*(B+1)+1)
def Venc (B : Nat) := V B*(3*(B+1)+1)
def Fenc (B : Nat) := F B*(3*(B+1)+1)
def Hout (B : Nat) := 2*V B+F B+3
def Fout (B : Nat) := Hout B+F B*(2*(V B+1))
def Rout (B : Nat) := Fout B+B*(4*(V B+1)+2)
def C (B : Nat) := 2*A B+Venc B+9*(B+1)+Rout B+V B+2
def E (B : Nat) := 8*(2*B+5)+13*A B+12*B+5*Venc B+5*(C B+1)+66
def rowB (B : Nat) := 12*B+31+4*E B
def norm (L : Nat) := L*(9*L+14)+7
def physicalB (B : Nat) :=
  A B+4+B*AllPhysicalTM2.wireBudget B (A B)+norm (Renc B)+norm (Venc B)+norm (Fenc B)
def serialB (B : Nat) :=
  1+(7*A B+9)+(7*Venc B+2*Fenc B+V B+F B+23)+
  (F B*(40*B+10*Venc B+100)+2)+(B*rowB B+2)+Rout B+2

theorem unique_records_le {X : Type} [DecidableEq X] (xs : List X) (f : X→List Bool) :
    (records ((Indexed.unique xs).map f)).length≤(records (xs.map f)).length := by
  induction xs with
  | nil => simp [Indexed.unique]
  | cons x xs ih =>
    by_cases h : x∈xs
    · simp only [Indexed.unique,ite_eq_left h,List.map_cons,RecordLookupTM2.records_cons,List.length_append,List.length_cons]
      omega
    · simp only [Indexed.unique,ite_eq_right h,List.map_cons,RecordLookupTM2.records_cons,List.length_append,List.length_cons]
      omega
theorem header_length (vs : List VertexCode) (fs : List FlagCode) :
    (headerOut vs fs).length≤2*vs.length+fs.length+3 := by
  have H : vs.idxOf ⟨0,.terminal,0⟩≤vs.length := List.idxOf_le_length
  change (rfield fs.length (rfield (vs.idxOf ⟨0,.terminal,0⟩) (rfield vs.length []))).length≤_
  simp only [rfield_length,List.length_nil]
  omega
theorem flag_loop_length (vs : List VertexCode) (fs : List FlagCode) (out : List Sym) :
    (FlagSerializeTM2.outAcc vs fs out).length≤out.length+fs.length*(2*(vs.length+1)) := by
  induction fs generalizing out with
  | nil => simp [FlagSerializeTM2.outAcc]
  | cons f fs ih =>
    have H : vs.idxOf (NumericPhysical.flagEnds f).1≤vs.length := List.idxOf_le_length
    have I : vs.idxOf (NumericPhysical.flagEnds f).2≤vs.length := List.idxOf_le_length
    have J := ih (rfield (vs.idxOf (NumericPhysical.flagEnds f).2) (rfield (vs.idxOf (NumericPhysical.flagEnds f).1) out))
    simp only [rfield_length] at J
    simp only [FlagSerializeTM2.outAcc,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
theorem reg_loop_length (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (rs : List Code) (check : Bool) (out : List Sym) :
    (RegSerializeTM2.outAcc q all vs check rs out).length≤out.length+rs.length*(4*(vs.length+1)+2) := by
  induction rs generalizing out with
  | nil => simp [RegSerializeTM2.outAcc]
  | cons r rs ih =>
    have H := rowOut_length q all vs check r out
    have I := ih (rowOut q all vs check r out)
    simp only [RegSerializeTM2.outAcc,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem norm_records_mono (xs : List (List Bool)) (y : Nat) (h : (records xs).length≤y) :
    PhysicalTablesTM2.normBudget xs≤norm y := by
  unfold PhysicalTablesTM2.normBudget norm
  have H := Nat.mul_le_mul h (show 9*(records xs).length+14≤9*y+14 by omega)
  omega
theorem wire_mono (B L L' : Nat) (h : L≤L') :
    AllPhysicalTM2.wireBudget B L≤AllPhysicalTM2.wireBudget B L' := by
  unfold AllPhysicalTM2.wireBudget PathEmitTM2.passBound
  have H := Nat.mul_le_mul (show L+1≤L'+1 by omega) (show 2*B+2*L+8≤2*B+2*L'+8 by omega)
  omega

theorem combined_budget (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (rs : List Code)
    (check : Bool) (B : Nat) (hb : 3≤B) (hwcount : ws.length≤B) (hrcount : rs.length≤B) (hacount : all.length≤B)
    (hw : ∀ w∈ws,w≤B) (hr : ∀ r∈rs,∀ a∈registryFields r,a≤B)
    (he : ∀ e∈all,e.1.1∈rs) (hq : ∀ e∈all,logicalVertex q e≤B) :
    PhysicalTablesTM2.tableBudget q all ws rs B+
      SerializeAllTM2.budget q all (Indexed.unique (numericVertices q all ws))
        (Indexed.unique (numericFlags q all ws)) (Indexed.unique rs) check B+2≤physicalB B+serialB B+2 := by
  let vr := numericVertices q all ws
  let fr := numericFlags q all ws
  let vs := Indexed.unique vr
  let fs := Indexed.unique fr
  let rr := Indexed.unique rs
  let ad := (rows (annotated q all)).length
  let vd := (records (vs.map (key vertexFields))).length
  let fd := (records (fs.map (key flagFields))).length
  have had : ad≤A B := by
    have H := ann_bound q all B (by omega) hq (fun e h=>hr _ (he e h))
    exact Nat.le_trans H (Nat.mul_le_mul_right _ hacount)
  have hv : vr.length≤V B := by
    unfold V
    exact Nat.le_trans (vertex_count q all ws) (Nat.mul_le_mul hwcount (by omega))
  have hf : fr.length≤F B := by
    unfold F
    exact Nat.le_trans (flag_count q all ws) (Nat.mul_le_mul hwcount (by omega))
  have hv' : vs.length≤V B := Nat.le_trans (Indexed.unique_length_le _) hv
  have hf' : fs.length≤F B := Nat.le_trans (Indexed.unique_length_le _) hf
  have hr' : rr.length≤B := Nat.le_trans (Indexed.unique_length_le _) hrcount
  have hvraw : (records (vr.map (key vertexFields))).length≤Venc B := by
    have H := vertex_table_bound q all ws B (by omega) hw hacount
    exact Nat.le_trans H (Nat.mul_le_mul_right _ (Nat.mul_le_mul hwcount (by omega)))
  have hfraw : (records (fr.map (key flagFields))).length≤Fenc B := by
    have H := flag_table_bound q all ws B hb hw hacount
    exact Nat.le_trans H (Nat.mul_le_mul_right _ (Nat.mul_le_mul hwcount (by omega)))
  have hrraw : (records (rs.map (key registryFields))).length≤Renc B :=
    Nat.le_trans (reg_table_bound rs B hr) (Nat.mul_le_mul_right _ hrcount)
  have hvd : vd≤Venc B := Nat.le_trans (unique_records_le vr (key vertexFields)) hvraw
  have hfd : fd≤Fenc B := Nat.le_trans (unique_records_le fr (key flagFields)) hfraw
  have hH : (headerOut vs fs).length≤Hout B := by
    have H := header_length vs fs
    unfold Hout
    omega
  have hF : (flagOut vs fs).length≤Fout B := by
    have H := flag_loop_length vs fs (headerOut vs fs)
    rw [SerializeAllTM2.flagAcc_eq] at H
    change (flagOut vs fs).length≤_ at H
    have I := Nat.mul_le_mul hf' (show 2*(vs.length+1)≤2*(V B+1) by omega)
    unfold Fout
    omega
  have hO : (flagOut vs fs).length+rr.length*(4*(vs.length+1)+2)≤Rout B := by
    have H := Nat.mul_le_mul hr' (show 4*(vs.length+1)+2≤4*(V B+1)+2 by omega)
    unfold Rout; omega
  have hfull : (fullOut q all vs fs rr check).length≤Rout B := by
    have H := reg_loop_length q all vs rr check (flagOut vs fs)
    rw [RegSerializeTM2.outAcc_eq] at H
    exact Nat.le_trans H hO
  have hswap : (rows (swapped q all)).length=ad := PairSwapTM2.swap_length _
  have hC : bound q all vs B ((flagOut vs fs).length+rr.length*(4*(vs.length+1)+2))≤C B := by
    unfold bound C
    change ad+_+vd+_+_+_+_≤_
    rw [hswap]
    omega
  have hE : RegSerializeTM2.endpointBudget q all vs B ((flagOut vs fs).length+rr.length*(4*(vs.length+1)+2))≤E B := by
    unfold RegSerializeTM2.endpointBudget E
    rw [hswap]
    change _+5*ad+8*ad+_+5*vd+_+_≤_
    omega
  have hrow : RegSerializeTM2.rowBudget q all vs B ((flagOut vs fs).length+rr.length*(4*(vs.length+1)+2))≤rowB B := by
    unfold RegSerializeTM2.rowBudget rowB
    omega
  have hrLoop := Nat.mul_le_mul hr' hrow
  have hfLoop := Nat.mul_le_mul hf' (show 40*B+10*vd+100≤40*B+10*Venc B+100 by omega)
  change fs.length*(40*B+10*(records (vs.map (key vertexFields))).length+100)≤F B*(40*B+10*Venc B+100) at hfLoop
  have hs : SerializeAllTM2.budget q all vs fs rr check B≤serialB B := by
    unfold SerializeAllTM2.budget serialB
    change 1+(7*ad+9)+(7*vd+2*fd+vs.length+fs.length+23)+_+_+_+2≤_
    omega
  have hN1 := norm_records_mono (PhysicalTablesTM2.regRecords rs) (Renc B) hrraw
  have hN2 := norm_records_mono (PhysicalTablesTM2.vertexRecords q all ws) (Venc B) hvraw
  have hN3 := norm_records_mono (PhysicalTablesTM2.flagRecords q all ws) (Fenc B) hfraw
  have hW := Nat.mul_le_mul hwcount (wire_mono B ad (A B) had)
  have hp : PhysicalTablesTM2.tableBudget q all ws rs B≤physicalB B := by
    unfold PhysicalTablesTM2.tableBudget physicalB
    change ad+4+ws.length*AllPhysicalTM2.wireBudget B ad+_+_+_≤_
    omega
  change PhysicalTablesTM2.tableBudget q all ws rs B+SerializeAllTM2.budget q all vs fs rr check B+2≤_
  omega

#print axioms combined_budget
end ViramelisII.PhysicalSerializeBounds
