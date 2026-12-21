module
public import Viramelis_II_MarkExpressions

@[expose] public section
namespace ViramelisII

/-- A circuit extension and its preservation law on all previous wires. -/
structure MuxExtension {I V : Type} (p : MuxCircuit I V) where
  W : Type
  circuit : MuxCircuit I W
  liftWire : V → W
  preserves : ∀ bits v, circuit.extend bits (liftWire v) = p.extend bits v

namespace MuxExtension
def identity {I V : Type} (p : MuxCircuit I V) : MuxExtension p :=
  ⟨V,p,id,fun _ _ => rfl⟩

def thenDo {I V : Type} {p : MuxCircuit I V} (a : MuxExtension p)
    (b : MuxExtension a.circuit) : MuxExtension p :=
  ⟨b.W,b.circuit,b.liftWire ∘ a.liftWire,
    fun x v => (b.preserves x (a.liftWire v)).trans (a.preserves x v)⟩

def addGate {I V : Type} (p : MuxCircuit I V) (w a b : V) : MuxExtension p :=
  ⟨Option V, p.gate w a b, some, fun _ _ => rfl⟩

def addGateOut {I V : Type} (p : MuxCircuit I V) (w a b : V) :
    (addGate p w a b).W := none

theorem addGate_eval {I V : Type} (p : MuxCircuit I V) (w a b : V) (bits : Bits I) :
    (addGate p w a b).circuit.extend bits (addGateOut p w a b) =
      if p.extend bits w then p.extend bits a else p.extend bits b := rfl
end MuxExtension

structure Compiled {I V : Type} (p : MuxCircuit I V) (e : MuxExpr I) where
  ext : MuxExtension p
  out : ext.W
  correct : ∀ x, ext.circuit.extend x out = e.eval x

def MuxExpr.compileCore {I : Type} (e : MuxExpr I) :
    (V : Type) → (p : MuxCircuit I V) → Compiled p e :=
  match e with
  | .read i => fun _ p => ⟨MuxExtension.identity p, p.inputRef i, fun x => p.extend_input x i⟩
  | .mux w a b => fun _ p =>
    let cw := w.compileCore _ p
    let ca := a.compileCore _ cw.ext.circuit
    let cb := b.compileCore _ ca.ext.circuit
    let w' := cb.ext.liftWire (ca.ext.liftWire cw.out)
    let a' := cb.ext.liftWire ca.out
    let g := MuxExtension.addGate cb.ext.circuit w' a' cb.out
    ⟨cw.ext.thenDo (ca.ext.thenDo (cb.ext.thenDo g)), MuxExtension.addGateOut cb.ext.circuit w' a' cb.out,
      fun x => by
        change g.circuit.extend x (MuxExtension.addGateOut cb.ext.circuit w' a' cb.out) = _
        rw [MuxExtension.addGate_eval]
        simp only [w', a', cb.ext.preserves, ca.ext.preserves, cw.correct, ca.correct, cb.correct, MuxExpr.eval]⟩
termination_by structural e
def MuxExpr.compile {I V : Type} (e : MuxExpr I) (p : MuxCircuit I V) : Compiled p e :=
  e.compileCore V p

structure CompiledFamily {I V F : Type} (p : MuxCircuit I V) (expr : F → MuxExpr I) where
  ext : MuxExtension p
  out : F → ext.W
  correct : ∀ x i, ext.circuit.extend x (out i) = (expr i).eval x

def compileBank {I : Type} (n : Nat) {V : Type} (p : MuxCircuit I V)
    (e : Fin n → MuxExpr I) : CompiledFamily p e :=
  match n with
  | 0 => ⟨MuxExtension.identity p, Fin.elim0, fun _ i => i.elim0⟩
  | n+1 =>
    let head := (e 0).compile p
    let tail := compileBank n head.ext.circuit (fun j => e j.succ)
    ⟨head.ext.thenDo tail.ext, Fin.cases (tail.ext.liftWire head.out) tail.out,
      fun x i => Fin.cases
        ((tail.ext.preserves x head.out).trans (head.correct x))
        (fun j => tail.correct x j) i⟩

/-- The output of an arbitrary preexisting circuit on inputs x and y.
Helper inputs are not needed by this circuit. -/
def phiFrom {n : Nat} {J V : Type} (p : MuxCircuit (GenInput n J) V) (out : V) :
    (Fin (n+1) → Bool) → (J → Bool) → Bool :=
  fun x y => p.extend (GenInput.assignment false (fun _ => false) x y) out

/-- Keep the source circuit, append both banks, and certify the outputs.
Only the supplied source output's independence of auxiliary inputs is
required; the marked-output specification is proved by compilation. -/
def buildMarkProgram {n : Nat} {J V : Type} (p : MuxCircuit (GenInput n J) V)
    (out : V)
    (inputOnly : ∀ mode sel x y, p.extend (GenInput.assignment mode sel x y) out = phiFrom p out x y) :
    Σ W : Type, MarkProgram n J W (phiFrom p out) :=
  let zeros := compileBank (n+1) p (fun i => markExpr (some (i,false)))
  let ones := compileBank (n+1) zeros.ext.circuit (fun i => markExpr (some (i,true)))
  ⟨ones.ext.W, {
    circuit := ones.ext.circuit
    out := ones.ext.liftWire (zeros.ext.liftWire out)
    mark := fun
      | none => ones.ext.circuit.inputRef .mode
      | some (i,false) => ones.ext.liftWire (zeros.out i)
      | some (i,true) => ones.out i
    phi_correct := by
      intro m sel x y
      rw [ones.ext.preserves, zeros.ext.preserves, inputOnly]
    marks_correct := by
      intro m sel x y l
      cases l with
      | none => exact ones.ext.circuit.extend_input _ .mode
      | some ib =>
        obtain ⟨i,b⟩ := ib
        cases b
        · exact ((ones.ext.preserves _ _).trans (zeros.correct _ i)).trans
            (markExpr_correct m sel x y _)
        · exact (ones.correct _ i).trans (markExpr_correct m sel x y _)
    }⟩

/-- Embed a source circuit into a larger input alphabet, preserving every
wire value when the source assignment is the restriction of the new one. -/
structure Rebased {I K V : Type} (p : MuxCircuit I V) (encode : I → K) where
  W : Type
  circuit : MuxCircuit K W
  wire : V → W
  correct : ∀ bits v, circuit.extend bits (wire v) = p.extend (bits ∘ encode) v

def MuxCircuit.rebase {I K : Type} (f : I → K) {V : Type} (p : MuxCircuit I V) :
    Rebased p f :=
  match p with
  | .inputs => ⟨K,.inputs,f,fun _ _ => rfl⟩
  | .gate q w a b =>
    let r := q.rebase f
    ⟨Option r.W, r.circuit.gate (r.wire w) (r.wire a) (r.wire b),
      Option.map r.wire, fun bits v => by
        cases v with
        | some i => exact r.correct bits i
        | none =>
          change (if r.circuit.extend bits (r.wire w) then
            r.circuit.extend bits (r.wire a) else r.circuit.extend bits (r.wire b)) =
              (if q.extend (bits ∘ f) w then q.extend (bits ∘ f) a else q.extend (bits ∘ f) b)
          rw [r.correct, r.correct, r.correct]⟩

def embedSourceInput {n : Nat} {J : Type} :
    Sum (Fin (n+1)) J ⊕ Bool → GenInput n J
  | .inl (.inl i) => .x i
  | .inl (.inr j) => .y j
  | .inr false => .a
  | .inr true => .s

def sourceBits {n : Nat} {J : Type} (x : Fin (n+1) → Bool) (y : J → Bool) :
    Sum (Fin (n+1)) J ⊕ Bool → Bool
  | .inl (.inl i) => x i
  | .inl (.inr j) => y j
  | .inr v => v

theorem assignment_restrict {n : Nat} {J : Type} (m : Bool)
    (sel : Fin n → Bool) (x : Fin (n+1) → Bool) (y : J → Bool) :
    GenInput.assignment m sel x y ∘ embedSourceInput = sourceBits x y := by
  funext i
  rcases i with (i | j) | (v | v) <;> rfl

theorem actual_circuit_fix_iff {n : Nat} {J V : Type}
    (p : MuxCircuit (Sum (Fin (n+1)) J ⊕ Bool) V) (out : V) :
    let r := p.rebase embedSourceInput
    ∃ (W : Type) (q : MarkProgram n J W (phiFrom r.circuit (r.wire out))),
      (∃ (colour : MarkLabel n → Bool) (b : Bool) (r₀ r₁ : q.Rel → Bool),
        Accepted q.a q.b (fun e : q.Rel => e.val) q.mark b r₀ r₁ colour) ↔
        ∃ x, ∀ y, p.extend (sourceBits x y) out = true := by
  dsimp only
  let r := p.rebase embedSourceInput
  have hc : ∀ m sel x y, r.circuit.extend (GenInput.assignment m sel x y) (r.wire out)
      = p.extend (sourceBits x y) out := by
    intro m sel x y
    rw [r.correct, assignment_restrict]
  let q := buildMarkProgram r.circuit (r.wire out) (by
    intro m sel x y
    exact (hc m sel x y).trans (hc false (fun _ => false) x y).symm)
  refine ⟨q.1,q.2,?_⟩
  rw [q.2.logical_fix_iff]
  simp only [phiFrom, hc]

end ViramelisII
