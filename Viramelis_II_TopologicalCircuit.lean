module
public import Viramelis_II_GeneratedFamily

@[expose] public section

namespace ViramelisII

/-- Each constructor adds one fresh output and refers only to earlier wires.
The input wire type includes the constant and mode wires. -/
inductive MuxCircuit (Input : Type) : Type → Type 1
  | inputs : MuxCircuit Input Input
  | gate {V : Type} : MuxCircuit Input V → V → V → V → MuxCircuit Input (Option V)

def MuxCircuit.extend {Input V : Type} (p : MuxCircuit Input V) (x : Bits Input) : Bits V :=
  match p with
  | .inputs => x
  | .gate q w a b => fun
    | none => if q.extend x w then q.extend x a else q.extend x b
    | some i => q.extend x i

def MuxCircuit.inputRef {Input V : Type} (p : MuxCircuit Input V) (i : Input) : V :=
  match p with
  | .inputs => i
  | .gate q .. => some (q.inputRef i)

def MuxCircuit.constraints {Input V : Type} (p : MuxCircuit Input V)
    (A S : Input) : List (EdgePair V) :=
  match p with
  | .inputs => []
  | .gate q w a b =>
    ((some w, some (q.inputRef A)), (none, some a)) ::
    ((some w, some (q.inputRef S)), (none, some b)) ::
    (q.constraints A S).map (fun r =>
      ((some r.1.1, some r.1.2), (some r.2.1, some r.2.2)))

theorem MuxCircuit.inputRef_injective {Input V : Type} (p : MuxCircuit Input V) :
    ∀ {i j : Input}, p.inputRef i = p.inputRef j → i = j := by
  induction p with
  | inputs => exact fun h => h
  | gate q w a b ih =>
    intro i j h
    exact ih (Option.some.inj h)

theorem MuxCircuit.extend_input {Input V : Type} (p : MuxCircuit Input V)
    (x : Bits Input) (i : Input) : p.extend x (p.inputRef i) = x i := by
  induction p with
  | inputs => rfl
  | gate p w a b ih => exact ih

theorem MuxCircuit.satisfies_iff {Input V : Type} (p : MuxCircuit Input V)
    (A S : Input) (h : Bits V)
    (ha : h (p.inputRef A) = false) (hs : h (p.inputRef S) = true) :
    (∀ r ∈ p.constraints A S, relationHolds r h) ↔
      h = p.extend (h ∘ p.inputRef) := by
  induction p with
  | inputs => simp [MuxCircuit.constraints, MuxCircuit.extend, MuxCircuit.inputRef, Function.comp_def]
  | gate q w a b ih =>
    let g : Bits _ := h ∘ some
    have H := ih g ha hs
    have same : ∀ (r : EdgePair _) , relationHolds
        ((some r.1.1,some r.1.2),(some r.2.1,some r.2.2)) h ↔ relationHolds r g := by
      intro r
      rfl
    simp only [constraints, List.forall_mem_cons, List.forall_mem_map] 
    simp only [same, H]
    rw [← and_assoc]
    rw [mux_constraints h (some (q.inputRef A)) (some (q.inputRef S)) (some w) none (some a) (some b) ha hs]
    change (h none = (if g w then g a else g b) ∧ g = q.extend (g ∘ q.inputRef)) ↔ _
    constructor
    · rintro ⟨hm,hg⟩
      funext i
      cases i with
      | none =>
        change h none = (if q.extend (g ∘ q.inputRef) w then q.extend (g ∘ q.inputRef) a else q.extend (g ∘ q.inputRef) b)
        rw [← hg]
        exact hm
      | some i => exact congrFun hg i
    · intro he
      have hg : g = q.extend (g ∘ q.inputRef) := by
        funext i
        exact congrFun he (some i)
      refine ⟨?_, hg⟩
      have hm := congrFun he none
      change h none = (if q.extend (g ∘ q.inputRef) w then q.extend (g ∘ q.inputRef) a else q.extend (g ∘ q.inputRef) b) at hm
      simpa only [← hg] using hm

/-- Legal initial values always admit a full satisfying wire assignment. -/
theorem MuxCircuit.extend_satisfies {Input V : Type} (p : MuxCircuit Input V)
    (A S : Input) (x : Bits Input) (ha : x A = false) (hs : x S = true) :
    ∀ r ∈ p.constraints A S, relationHolds r (p.extend x) := by
  apply (p.satisfies_iff A S (p.extend x)
    ((p.extend_input x A).trans ha) ((p.extend_input x S).trans hs)).mpr
  congr 1
  funext i
  exact (p.extend_input x i).symm

/-- Mode relation used to reject a branch with mode 1 and circuit output 1. -/
theorem mode_constraint {V : Type} (h : Bits V) (A v output : V)
    (ha : h A = false) : relationHolds ((v,A),(output,A)) h ↔
      h v = false ∨ h output = false := by
  rw [relationHolds_iff, ha]

end ViramelisII
