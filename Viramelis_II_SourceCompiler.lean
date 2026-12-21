module
public import Viramelis_II_CompiledVerifier

@[expose] public section
namespace ViramelisII

deriving instance DecidableEq for GenInput

def MuxCircuit.wireDecEq {I V : Type} [DecidableEq I] : MuxCircuit I V → DecidableEq V
  | .inputs => inferInstance
  | .gate q _ _ _ =>
    letI := q.wireDecEq
    inferInstance

instance {n : Nat} {J V : Type} [DecidableEq V]
    {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J V phi) : DecidableEq p.Registry := by
  letI : DecidableEq p.Rel := by
    unfold MarkProgram.Rel
    exact Subtype.instDecidableEq
  letI : DecidableEq Unit := fun a b => isTrue (by cases a; cases b; rfl)
  unfold MarkProgram.Registry
  infer_instance

def MuxExpr.muxCount {I : Type} : MuxExpr I → Nat
  | .read _ => 0
  | .mux w a b => w.muxCount + a.muxCount + b.muxCount + 1

theorem MuxExpr.compile_gateCount {I : Type} (e : MuxExpr I) {V : Type} (p : MuxCircuit I V) :
    (e.compile p).ext.circuit.gateCount = p.gateCount + e.muxCount := by
  induction e generalizing V with
  | read i => rfl
  | mux w a b iw ia ib =>
    change ((b.compile (a.compile (w.compile p).ext.circuit).ext.circuit).ext.circuit.gateCount + 1) = _
    rw [ib,ia,iw]
    simp only [MuxExpr.muxCount]
    omega

theorem selector_muxCount_le {I : Type} (zero one : I) (n : Nat) (sel : Fin n → I)
    (i : Fin (n+1)) : (selectorExpr zero one n sel i).muxCount ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [selectorExpr, MuxExpr.muxCount]
    · have h := ih (fun k => sel k.succ) j
      simp only [selectorExpr, Fin.cases_succ, MuxExpr.muxCount, Nat.zero_add]
      omega

theorem mark_muxCount_le {n : Nat} {J : Type} (l : MarkLabel n) :
    (markExpr (J := J) l).muxCount ≤ n+2 := by
  cases l with
  | none => exact Nat.zero_le _
  | some l =>
    obtain ⟨i,b⟩ := l
    have h := selector_muxCount_le (GenInput.a : GenInput n J) GenInput.s n GenInput.selector i
    cases b <;> simp only [markExpr, Bool.false_eq_true, ite_false, ite_true,
      MuxExpr.muxCount, Nat.zero_add, Nat.add_zero] <;> omega

theorem compileBank_gateCount_le {I V : Type} (n : Nat) (p : MuxCircuit I V)
    (e : Fin n → MuxExpr I) (bound : Nat) (h : ∀ i, (e i).muxCount ≤ bound) :
    (compileBank n p e).ext.circuit.gateCount ≤ p.gateCount+n*bound := by
  induction n generalizing V with
  | zero => simp [compileBank,MuxExtension.identity]
  | succ n ih =>
    change (compileBank n ((e 0).compile p).ext.circuit (fun j => e j.succ)).ext.circuit.gateCount ≤ _
    have ht := ih ((e 0).compile p).ext.circuit (fun j => e j.succ) (fun j => h j.succ)
    rw [MuxExpr.compile_gateCount] at ht
    have hh := h 0
    rw [Nat.succ_mul]
    omega

theorem MuxCircuit.rebase_gateCount {I K V : Type} (p : MuxCircuit I V) (f : I → K) :
    (p.rebase f).circuit.gateCount = p.gateCount := by
  induction p with
  | inputs => rfl
  | gate q w a b ih =>
    change (q.rebase f).circuit.gateCount + 1 = q.gateCount + 1
    rw [ih]

theorem buildMarkProgram_gateCount_le {n : Nat} {J V : Type} (p : MuxCircuit (GenInput n J) V)
    (out : V) (independent : ∀ m sel x y, p.extend (GenInput.assignment m sel x y) out = phiFrom p out x y) :
    (buildMarkProgram p out independent).2.circuit.gateCount ≤ p.gateCount + 2*((n+1)*(n+2)) := by
  let z := compileBank (n+1) p (fun i => markExpr (some (i,false)))
  let o := compileBank (n+1) z.ext.circuit (fun i => markExpr (some (i,true)))
  have hz : z.ext.circuit.gateCount ≤ p.gateCount+(n+1)*(n+2) :=
    compileBank_gateCount_le _ _ _ _ (fun i => mark_muxCount_le (some (i,false)))
  have ho : o.ext.circuit.gateCount ≤ z.ext.circuit.gateCount+(n+1)*(n+2) :=
    compileBank_gateCount_le _ _ _ _ (fun i => mark_muxCount_le (some (i,true)))
  change o.ext.circuit.gateCount ≤ _
  omega


namespace SourceCompiler
variable {n : Nat} {J V : Type} [DecidableEq J]

def output {W : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J W phi) (js : List J) (hj : ∀ j, j ∈ js) :
    (p.Registry → Bool) → NumberedGraph :=
  letI : DecidableEq W := p.circuit.wireDecEq
  p.numberedGraph js hj

def FixYes (g : NumberedGraph) : Prop :=
  ∃ b : Vector Bool g.data.length, ∀ u h : Vector Bool g.count, g.verify b u h = false

def CheckNo (g : NumberedGraph) : Prop :=
  ∃ u h : Vector Bool g.count, g.verify (Vector.ofFn g.prescribed) u h = true

def sizeBound (n j s : Nat) :=
  (5+2*n+j+s+2*((n+1)*(n+2))) *
    (3*(64+24*n+8*j+24*(s+2*((n+1)*(n+2))))+1)

structure FixReduction (n : Nat) (J : Type) (target : (Fin (n+1) → Bool) → (J → Bool) → Bool)
    (bound : Nat) where
  graph : NumberedGraph
  equivalence : FixYes graph ↔ ∃ x, ∀ y, target x y = true
  vertexBound : graph.count ≤ bound

/-- Inputs are an explicitly ordered mux circuit and an enumeration of
universal variables. Constants are explicit input wires. The returned graph
is computable with the equality test on universal input labels. -/
def compileFix (p : MuxCircuit (Sum (Fin (n+1)) J ⊕ Bool) V) (out : V)
    (js : List J) (hj : ∀ j, j ∈ js) :
    FixReduction n J (fun x y => p.extend (sourceBits x y) out)
      (sizeBound n js.length p.gateCount) := by
  let r := p.rebase embedSourceInput
  have hc : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out)
      = p.extend (sourceBits x y) out := by
    intro m sel x y
    rw [r.correct, assignment_restrict]
  let hi : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out)
      = phiFrom r.circuit (r.wire out) x y := fun m sel x y =>
    (hc m sel x y).trans (hc false (fun _ => false) x y).symm
  let q := buildMarkProgram r.circuit (r.wire out) hi
  letI : DecidableEq q.1 := q.2.circuit.wireDecEq
  refine ⟨q.2.numberedGraph js hj (fun _ => false), ?_, ?_⟩
  · have hh := q.2.compiled_fix_iff js hj
    simpa only [FixYes, phiFrom, hc] using hh
  · have hg := buildMarkProgram_gateCount_le r.circuit (r.wire out) hi
    have hr : r.circuit.gateCount = p.gateCount := p.rebase_gateCount embedSourceInput
    rw [hr] at hg
    refine Nat.le_trans (q.2.numberedGraph_vertices_bound js hj _) ?_
    unfold sizeBound MarkProgram.endpointBudget
    apply Nat.mul_le_mul
    · change 5+2*n+js.length+q.2.circuit.gateCount ≤ _
      change q.2.circuit.gateCount ≤ _ at hg
      omega
    · change 3*(64+24*n+8*js.length+24*q.2.circuit.gateCount)+1 ≤ _
      change q.2.circuit.gateCount ≤ _ at hg
      omega

structure CheckReduction (J : Type) (target : (J → Bool) → Bool) where
  graph : NumberedGraph
  equivalence : CheckNo graph ↔ ¬ ∀ y, target y = true

def compileCheck (p : MuxCircuit (J ⊕ Bool) V) (out : V)
    (js : List J) (hj : ∀ j, j ∈ js) :
    CheckReduction J (fun y => p.extend (checkInput y) out) := by
  let q := buildCheckProgram p out
  letI : DecidableEq q.1 := q.2.circuit.wireDecEq
  exact ⟨q.2.numberedCheck js hj, q.2.compiled_check_iff js hj⟩

end SourceCompiler

namespace MarkProgram
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V] [DecidableEq p.Registry]
variable (js : List J) (hj : ∀ j, j ∈ js)

theorem numbered_flag_count_le (b : p.Registry → Bool) :
    (p.numberedGraph js hj b).flags.length ≤
      (5+2*n+js.length+p.circuit.gateCount)*(4*p.endpointBudget js) := by
  let all := p.endpointList js hj
  let xs := FlagPaths.flagList (DataRealization.chainLength p.pair all)
    (DataRealization.terminalColour p.pair all) (p.wireList js)
  have he := FlagPaths.flagList_length_le (DataRealization.chainLength p.pair all)
    (DataRealization.terminalColour p.pair all) (p.wireList js) all.length
    (DataRealization.chainLength_le p.pair all)
  rw [p.wireList_length] at he
  change (List.map _ (Indexed.unique xs)).length ≤ _
  refine Nat.le_trans (Nat.le_of_eq (List.length_map _)) ?_
  refine Nat.le_trans (Indexed.unique_length_le xs) (Nat.le_trans he ?_)
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (p.endpointList_length_le js hj))

theorem numbered_pair_count_le (b : p.Registry → Bool) :
    4*(p.numberedGraph js hj b).data.length ≤ p.endpointBudget js := by
  rw [p.numberedGraph_data_length]
  have h := p.endpointList_length_le js hj
  rw [MarkProgram.endpointList, MarkProgram.endpoints_length] at h
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Indexed.unique_length_le _)) ?_
  unfold MarkProgram.endpointBudget
  omega

end MarkProgram

namespace SourceCompiler
def checkSmoke : NumberedGraph :=
  (compileCheck (J := Empty) .inputs (.inr false) [] (fun j => j.elim)).graph

def fixSmoke : NumberedGraph :=
  (compileFix (n := 0) (J := Empty) .inputs (.inr true) [] (fun j => j.elim)).graph
end SourceCompiler

end ViramelisII
