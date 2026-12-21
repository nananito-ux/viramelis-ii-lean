module
public import Viramelis_II_FlagCost

@[expose] public section
namespace ViramelisII.IntegratedCompiler

def countedTable {A : Type} [DecidableEq A] (xs : List A) (h : ∀ a, a ∈ xs) :
    Indexed.Table A × Nat :=
  let u := CountedList.unique xs
  (⟨u.1, by rw [CountedList.unique_spec]; exact (Indexed.Table.ofList xs h).complete,
    by rw [CountedList.unique_spec]; exact (Indexed.Table.ofList xs h).nodup⟩,u.2)

theorem table_agrees {A : Type} [DecidableEq A] (xs : List A) (h : ∀ a, a ∈ xs) :
    (countedTable xs h).1 = Indexed.Table.ofList xs h := by
  unfold countedTable
  dsimp only
  cases hh : (Indexed.Table.ofList xs h) with
  | mk ys hy hn =>
    have he : Indexed.unique xs = ys := congrArg Indexed.Table.entries hh
    simp [CountedList.unique_spec,he]

theorem table_budget {A : Type} [DecidableEq A] (xs : List A) (h : ∀ a, a ∈ xs) :
    (countedTable xs h).2 ≤ xs.length*xs.length := CountedList.unique_tests_le xs

section Batch
open DataRealization TerminalCost FlagCost
variable {V R : Type} [DecidableEq V]
variable (pair : R → EdgePair V) (all : List (Endpoint R))

def rawBatch (vs : List V) :=
  NumberingCost.meterMap
    (fun v =>
      let q := cached pair all v
      ((q.1.1.map (Sigma.mk v),q.1.2.map (Sigma.mk v)),q.2)) vs

def rawVertices (vs : List V) := ((rawBatch pair all vs).1.map Prod.fst).flatten
def rawFlags (vs : List V) := ((rawBatch pair all vs).1.map Prod.snd).flatten

theorem rawVertices_agrees (vs : List V) :
    rawVertices pair all vs = DataRealization.vertexList pair all vs := by
  simp [rawVertices,rawBatch,NumberingCost.map_agrees,cached_agrees,DataRealization.vertexList,
    FlagPaths.vertexList,List.flatMap,Function.comp_def]

theorem rawFlags_agrees (vs : List V) :
    rawFlags pair all vs = FlagPaths.flagList (chainLength pair all) (terminalColour pair all) vs := by
  simp [rawFlags,rawBatch,NumberingCost.map_agrees,cached_agrees,FlagPaths.flagList,List.flatMap,Function.comp_def]

theorem rawBatch_budget (vs : List V) :
    (rawBatch pair all vs).2 ≤ vs.length*(2*all.length+all.length*(2*all.length+2)) :=
  NumberingCost.map_budget _ _ _ (fun v _ => cached_budget pair all v)
end Batch

section
variable {P F R : Type} [DecidableEq P]
variable (vs : Indexed.Table P)

def rowsNumbered (fs : List F) (ds : List (EdgePair P × Bool)) (root : P)
    (ends : F → P × P) : NumberedGraph × Nat :=
  let rt := NumberingCost.number vs root
  let fl := NumberingCost.meterMap (fun f => NumberingCost.pair vs (ends f)) fs
  let rows := NumberingCost.meterMap (fun d => NumberingCost.reg vs d.1 d.2) ds
  (⟨vs.entries.length,rt.1,fl.1,rows.1⟩,rt.2+fl.2+rows.2)

theorem rowsNumbered_agrees (fs : List F) (rs : List R) (root : P) (ends : F → P × P)
    (reg : R → EdgePair P) (b : R → Bool) :
    (rowsNumbered vs fs (rs.map (fun r => (reg r,b r))) root ends).1 =
      GraphNumbering.serialize vs fs rs root ends reg b := by
  simp [rowsNumbered,GraphNumbering.serialize,NumberingCost.map_agrees,NumberingCost.number_agrees,
    NumberingCost.pair_agrees,NumberingCost.reg_agrees,Function.comp_def]

theorem rowsNumbered_budget (fs : List F) (ds : List (EdgePair P × Bool)) (root : P)
    (ends : F → P × P) :
    (rowsNumbered vs fs ds root ends).2 ≤ (1+2*fs.length+4*ds.length)*vs.entries.length := by
  have hr := NumberingCost.number_budget vs root
  have hf := NumberingCost.map_budget (fun f => NumberingCost.pair vs (ends f)) fs
    (2*vs.entries.length) (fun f _ => NumberingCost.pair_budget vs (ends f))
  have hd := NumberingCost.map_budget (fun d => NumberingCost.reg vs d.1 d.2) ds
    (4*vs.entries.length) (fun d _ => NumberingCost.reg_budget vs d.1 d.2)
  unfold rowsNumbered
  dsimp only
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [← Nat.mul_assoc,Nat.mul_comm fs.length 2] at hf
  rw [← Nat.mul_assoc,Nat.mul_comm ds.length 4] at hd
  omega
end

section Mark
open DataRealization
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V]
variable (js : List J) (hj : ∀ j, j ∈ js)

def graph (setting : p.Registry → Bool) : NumberedGraph × Nat :=
  let ws := p.wireList js
  let es := p.endpointList js hj
  let batch := rawBatch p.pair es ws
  let vs := (batch.1.map Prod.fst).flatten
  let fs := (batch.1.map Prod.snd).flatten
  let vt := countedTable vs (by
    change ∀ a, a ∈ rawVertices p.pair es ws
    rw [rawVertices_agrees]
    exact p.mem_graphVertices js hj)
  let ft := countedTable fs (by
    change ∀ a, a ∈ rawFlags p.pair es ws
    rw [rawFlags_agrees]
    exact FlagPaths.mem_flagList _ _ _ (p.mem_wireList js hj))
  let rt := countedTable (p.registryList ws (p.mem_wireList js hj))
    (p.mem_registryList ws (p.mem_wireList js hj))
  let dt := TerminalCost.registerTable p.pair es (p.mem_endpointList js hj) rt.1.entries setting
  let g := rowsNumbered vt.1 ft.1.entries dt.1
    ((p.enumeratedCover js hj).rep p.a) (p.enumeratedCover js hj).flags
  (g.1,batch.2+vt.2+ft.2+rt.2+dt.2+g.2)

theorem graph_agrees (setting : p.Registry → Bool) :
    (graph p js hj setting).1 = p.numberedGraph js hj setting := by
  unfold graph
  dsimp only
  simp only [table_agrees,TerminalCost.registerTable_agrees, rowsNumbered_agrees]
  simp only [← rawVertices.eq_1,← rawFlags.eq_1,rawVertices_agrees,rawFlags_agrees]
  rfl

def eventBound (W E : Nat) : Nat :=
  let v := W*(3*E+1)
  let f := W*(4*E)
  W*(2*E+E*(2*E+2)) + v*v + f*f + E*E + E*(4*E) +
    (1+2*f+4*E)*v

theorem graph_budget (setting : p.Registry → Bool) (W E : Nat)
    (hw : (p.wireList js).length ≤ W) (he : (p.endpointList js hj).length ≤ E) :
    (graph p js hj setting).2 ≤ eventBound W E := by
  let ws := p.wireList js
  let es := p.endpointList js hj
  let vs := rawVertices p.pair es ws
  let fs := rawFlags p.pair es ws
  let rs := p.registryList ws (p.mem_wireList js hj)
  have hv : vs.length ≤ W*(3*E+1) := by
    change (rawVertices p.pair es ws).length ≤ _
    rw [rawVertices_agrees]
    apply Nat.le_trans (DataRealization.vertexList_length_le _ _ _)
    exact Nat.mul_le_mul hw (by change es.length ≤ E at he; omega)
  have hf : fs.length ≤ W*(4*E) := by
    change (rawFlags p.pair es ws).length ≤ _
    rw [rawFlags_agrees]
    apply Nat.le_trans (FlagPaths.flagList_length_le _ _ _ _ (DataRealization.chainLength_le p.pair es))
    exact Nat.mul_le_mul hw (by change es.length ≤ E at he; omega)
  have hr : rs.length ≤ E := by
    rw [MarkProgram.endpointList,MarkProgram.endpoints_length] at he
    change 4*rs.length ≤ E at he
    omega
  have hb : (rawBatch p.pair es ws).2 ≤ W*(2*E+E*(2*E+2)) := by
    apply Nat.le_trans (rawBatch_budget _ _ _)
    change es.length ≤ E at he
    exact Nat.mul_le_mul hw (Nat.add_le_add (by omega) (Nat.mul_le_mul he (by omega)))
  unfold graph
  dsimp only
  simp only [← rawVertices.eq_1,← rawFlags.eq_1]
  change (rawBatch p.pair es ws).2 +
    (countedTable vs _).2 + (countedTable fs _).2 + (countedTable rs _).2 +
    (TerminalCost.registerTable p.pair es _ (countedTable rs _).1.entries setting).2 +
    (rowsNumbered (countedTable vs _).1 (countedTable fs _).1.entries
      (TerminalCost.registerTable p.pair es _ (countedTable rs _).1.entries setting).1
      ((p.enumeratedCover js hj).rep p.a) (p.enumeratedCover js hj).flags).2 ≤ _
  have tableLen {A : Type} [DecidableEq A] (l : List A) (h : ∀ a, a ∈ l) :
      (countedTable l h).1.entries.length ≤ l.length := by
    rw [table_agrees]
    exact Indexed.unique_length_le l
  let vt := countedTable vs (by
    change ∀ a, a ∈ rawVertices p.pair es ws
    rw [rawVertices_agrees]
    exact p.mem_graphVertices js hj)
  let ft := countedTable fs (by
    change ∀ a, a ∈ rawFlags p.pair es ws
    rw [rawFlags_agrees]
    exact FlagPaths.mem_flagList _ _ _ (p.mem_wireList js hj))
  let rt := countedTable rs (p.mem_registryList ws (p.mem_wireList js hj))
  let dt := TerminalCost.registerTable p.pair es (p.mem_endpointList js hj) rt.1.entries setting
  have hva : vt.1.entries.length ≤ W*(3*E+1) := Nat.le_trans (tableLen _ _) hv
  have hfa : ft.1.entries.length ≤ W*(4*E) := Nat.le_trans (tableLen _ _) hf
  have hra : rt.1.entries.length ≤ E := Nat.le_trans (tableLen _ _) hr
  have hda : dt.1.length ≤ E := by
    change (TerminalCost.registerTable _ _ _ _ _).1.length ≤ _
    rw [TerminalCost.registerTable_agrees, List.length_map]
    exact hra
  have hvt : vt.2 ≤ (W*(3*E+1))*(W*(3*E+1)) :=
    Nat.le_trans (table_budget _ _) (Nat.mul_le_mul hv hv)
  have hft : ft.2 ≤ (W*(4*E))*(W*(4*E)) :=
    Nat.le_trans (table_budget _ _) (Nat.mul_le_mul hf hf)
  have hrt : rt.2 ≤ E*E := Nat.le_trans (table_budget _ _) (Nat.mul_le_mul hr hr)
  have hdt : dt.2 ≤ E*(4*E) := by
    change es.length ≤ E at he
    exact Nat.le_trans (TerminalCost.registerTable_budget _ _ _ _ _) (Nat.mul_le_mul hra (by omega))
  let gn := rowsNumbered vt.1 ft.1.entries dt.1
    ((p.enumeratedCover js hj).rep p.a) (p.enumeratedCover js hj).flags
  have hg : gn.2 ≤ (1+2*(W*(4*E))+4*E)*(W*(3*E+1)) :=
    Nat.le_trans (rowsNumbered_budget _ _ _ _ _) (Nat.mul_le_mul (by omega) hva)
  change (rawBatch p.pair es ws).2 + vt.2 + ft.2 + rt.2 + dt.2 + gn.2 ≤ _
  unfold eventBound
  dsimp only
  omega

theorem graph_source_budget (setting : p.Registry → Bool) (s : Nat)
    (hs : p.circuit.gateCount ≤ s+2*((n+1)*(n+2))) :
    (graph p js hj setting).2 ≤ eventBound (SourceCompiler.wireBudget n js.length s)
      (SourceCompiler.termBudget n js.length s) := by
  apply graph_budget
  · rw [p.wireList_length]
    unfold SourceCompiler.wireBudget
    omega
  · have h := p.endpointList_length_le js hj
    unfold SourceCompiler.termBudget
    omega

def bits (b : p.Registry → Bool) : List Bool × Nat :=
  let g := graph p js hj b
  let out := NumberingCost.emitTokens (BitLanguage.graphTokens g.1)
  (out.1, g.2 + out.2)

theorem bits_agrees (b : p.Registry → Bool) :
    (bits p js hj b).1 = BitLanguage.encode (p.numberedGraph js hj b) := by
  unfold bits
  dsimp only
  rw [NumberingCost.emitTokens_agrees,graph_agrees]
  rfl

theorem bits_budget [DecidableEq J] (b : p.Registry → Bool) (s N : Nat)
    (hs : p.circuit.gateCount ≤ s+2*((n+1)*(n+2))) (hn : n ≤ N)
    (hjN : js.length ≤ N) (hsN : s ≤ N) :
    (bits p js hj b).2 ≤ eventBound (SourceCompiler.wireBudget n js.length s)
      (SourceCompiler.termBudget n js.length s) + 2*SourceBits.outputBound N := by
  have ha := graph_source_budget p js hj b s hs
  have hb := NumberingCost.emitGraph_budget (graph p js hj b).1
  have hc := SourceBits.encodedTableBound (SourceCompiler.markTableBounds p js hj b s hs) hn hjN hsN
  exact Nat.add_le_add ha (Nat.le_trans hb (Nat.mul_le_mul_left 2 (by simpa only [graph_agrees] using hc)))
end Mark

end ViramelisII.IntegratedCompiler
