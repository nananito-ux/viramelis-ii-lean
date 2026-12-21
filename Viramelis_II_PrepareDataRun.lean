module
public import Viramelis_II_PrepareDataStages
public import Viramelis_II_RegistryPreparedCompose

@[expose] public section
namespace ViramelisII.PrepareDataTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceWireRanks (refRanks NumericGate genBase)
open NumericMarksDirect (bank directBanks bank_budget bank_length)
open GateEmitTM2 (accumulation)
open MarkBankPrepTM2 (counters)
open MarkBankLoopTM2 (idAcc)
open MarkValueBounds (bank_bound direct_budget)
open SourceValueBounds (sourceWireB)
open RegistryValueBounds (gateBound)

def prepBudget (N : Nat) :=
  2*(5+4*N)+6+1+markBudget N (5+4*N)+rankBudget (sourceWireB N)+
    2*((N+1)*(sourceWireB N+1))+5

theorem marks_budget_mono (n N next cap : Nat) (hn : n≤N) (ht : next≤cap) :
    markBudget n next≤markBudget N cap := by
  have P := Nat.mul_le_mul (show n+1≤N+1 by omega) (show n+2≤N+2 by omega)
  have B : AllMarksTM2.B n next≤AllMarksTM2.B N cap := by unfold AllMarksTM2.B; omega
  have h1 := Nat.mul_le_mul (show n+2≤N+2 by omega)
    (show 12*AllMarksTM2.B n next+30≤12*AllMarksTM2.B N cap+30 by omega)
  have h2 : MarkBankLoopTM2.perMark n (AllMarksTM2.B n next)≤MarkBankLoopTM2.perMark N (AllMarksTM2.B N cap) := by
    unfold MarkBankLoopTM2.perMark; omega
  have H := Nat.mul_le_mul (show n+1≤N+1 by omega) h2
  unfold markBudget AllMarksTM2.markBudget
  omega
theorem rank_budget_mono (h H : Nat) (hh : h≤H) : rankBudget h≤rankBudget H := by
  have R := Nat.mul_le_mul hh (show 2*h+5≤2*H+5 by omega)
  have C := Nat.mul_le_mul hh (show h+1≤H+1 by omega)
  unfold rankBudget; omega

def prepared (n base count out : Nat) (gs : List NumericGate) (S : MarkSingleTM2.R→Nat) : Frame :=
  let f := markReady n base count out (accumulation gs [])
  let z := bank n false (n+1) 0 (base+count)
  let o := bank n true (n+1) 0 z.2.2
  let m := marked f S (counters n n) (accumulation (z.1++o.1) (accumulation gs []))
              (idAcc z.2.1 []) (idAcc o.2.1 [])
  let ws := AllPhysicalTM2.wireInputs (refRanks base (o.2.2-base))
  ordered (ranked m ws) (AllPhysicalTM2.wireInputs z.2.1) (AllPhysicalTM2.wireInputs o.2.1)

theorem prepare_run (n j count N : Nat) (gs : List NumericGate) (out : Nat)
    (hn : n≤N) (hj : j≤N) (hk : count≤N) :
    let b := genBase n j
    let z := bank n false (n+1) 0 (b+count)
    let o := bank n true (n+1) 0 z.2.2
    ∃ t S,t≤prepBudget N ∧ S (.work .next)=o.2.2 ∧
      Steps (Turing.TM2.step program) t
        (state (.copy false .copy) (initial n b count out (accumulation gs [])))
        (state .done (prepared n b count out gs S)) := by
  let b := genBase n j
  let next := b+count
  let gates := accumulation gs []
  let z := bank n false (n+1) 0 next
  let o := bank n true (n+1) 0 z.2.2
  have hbase : b≤5+3*N := by unfold b genBase; omega
  have hnxt : next≤5+4*N := by unfold next; omega
  have hstart : 5+2*n≤next := by unfold next b genBase; omega
  have h1 := copy_both n b count out gates
  have h2 := init_mode n b count out gates
  obtain ⟨a,S,ha,hS,A⟩ := marks_stage n b count out gates
  have hS' : S (.work .next)=o.2.2 := hS
  let f := markReady n b count out gates
  let m := marked f S (counters n n) (accumulation (z.1++o.1) gates)
              (idAcc z.2.1 []) (idAcc o.2.1 [])
  have hZ := bank_budget n false (n+1) 0 next
  have hO := bank_budget n true (n+1) 0 z.2.2
  change z.1.length≤_ ∧ z.2.2=next+z.1.length at hZ
  change o.1.length≤_ ∧ o.2.2=z.2.2+o.1.length at hO
  have hmhigh : m.high=o.2.2 := hS'
  have hmbase : m.base=b := rfl
  have hp : (n+1)*(n+2)≤(N+1)*(N+2) := Nat.mul_le_mul (by omega) (by omega)
  have hoend : o.2.2≤sourceWireB N := by unfold sourceWireB; omega
  have hmB : m.base≤m.high := by rw [hmbase,hmhigh]; unfold next at *; omega
  obtain ⟨c,hc,C⟩ := ranks_stage m hmB rfl rfl rfl rfl
  let ws := AllPhysicalTM2.wireInputs (refRanks b (o.2.2-b))
  have C' : Steps (Turing.TM2.step program) c (state (.ranks (.prep (.run .copyHigh))) m)
      (state (.order (.run false .reverse)) (ranked m ws)) := by
    have e : AllPhysicalTM2.wireInputs (refRanks m.base (m.high-m.base))=ws := by unfold ws; rw [hmbase,hmhigh]
    rw [e] at C
    exact C
  let g := ranked m ws
  have D := order_stage g z.2.1 o.2.1 rfl rfl rfl rfl
  have hB := marks_budget_mono n N next (5+4*N) hn hnxt
  have hM : rankBudget m.high≤rankBudget (sourceWireB N) := rank_budget_mono _ _ (by rwa [hmhigh])
  obtain ⟨_,hz,hz'⟩ := bank_bound n false (n+1) 0 next (by omega) hstart
  have hc' : 5+2*n≤z.2.2 := by change next≤z.2.2 at hz'; omega
  obtain ⟨_,hO',ho'⟩ := bank_bound n true (n+1) 0 z.2.2 (by omega) hc'
  have hzLen : z.2.1.length=n+1 := bank_length _ _ _ _ _
  have hoLen : o.2.1.length=n+1 := bank_length _ _ _ _ _
  have hzsize := WireRanksMachineTM2.len_wires z.2.1 (sourceWireB N) (fun x hx=>Nat.le_trans (hz x hx) (Nat.le_trans ho' hoend))
  have hosize := WireRanksMachineTM2.len_wires o.2.1 (sourceWireB N) (fun x hx=>Nat.le_trans (hO' x hx) hoend)
  rw [hzLen] at hzsize; rw [hoLen] at hosize
  have L := Nat.mul_le_mul_right (sourceWireB N+1) (show n+1≤N+1 by omega)
  let t := (2*b+2*count+6)+1+a+c+((AllPhysicalTM2.wireInputs z.2.1).length+(AllPhysicalTM2.wireInputs o.2.1).length+5)
  refine ⟨t,S,?_,hS',?_⟩
  · unfold t prepBudget
    change a≤markBudget n next at ha
    unfold next at hnxt
    omega
  · exact ((((h1.thenDo h2).thenDo A).thenDo C').thenDo D)

theorem prepared_out (n b k out : Nat) (gs : List NumericGate) (S : MarkSingleTM2.R→Nat) :
    let f := prepared n b k out gs S
    let z := bank n false (n+1) 0 (b+k)
    let o := bank n true (n+1) 0 z.2.2
    let m := directBanks n (b+k)
    let ws := AllPhysicalTM2.wireInputs (refRanks b (m.next-b))
    f.gates=accumulation (gs++m.gates) [] ∧ f.outID=out ∧
    f.wireZ=ws ∧ f.wireO=ws ∧ f.idsZ=AllPhysicalTM2.wireInputs z.2.1 ∧ f.idsO=AllPhysicalTM2.wireInputs o.2.1 := by
  constructor
  · unfold prepared
    dsimp only [ordered,ranked,marked,directBanks]
    exact (MarkSingleTM2.accumulation_append gs _ []).symm
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms prepare_run
#print axioms prepared_out
end ViramelisII.PrepareDataTM2
