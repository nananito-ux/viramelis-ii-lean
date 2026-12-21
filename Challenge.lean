module
public import Mathlib.Computability.TuringMachine.Computable

/-!
# VIRAMELIS II: polynomial verifier and reduction statements
Viktor Diakin, *The Complexity of Choosing Local Bases for Zero-Error Quantum Readout*,
Hexagon 2611.01068v1, Theorem 1. This standalone statement file reproduces
the explicit encodings and predicates used in the tested development.
Its four intentional proof holes are proved in Solution.lean. The source
languages are explicit quantified MUX truth and MUX circuit tautology;
the conventional completeness of these source languages is a literature
premise, not a result being compared.
-/
@[expose] public section
namespace ViramelisII
abbrev Bits (V : Type) := V → Bool

abbrev EdgePair (V : Type) := (V × V) × (V × V)

def edgeParity {V : Type} (x : V → Bool) (e : V × V) : Bool :=
  Bool.xor (x e.1) (x e.2)

def fiList (n : Nat) : List (Fin n) := List.ofFn id

structure NumberedGraph where
  count : Nat
  root : Fin count
  flags : List (Fin count × Fin count)
  data : List (EdgePair (Fin count) × Bool)

def sourceBits {n : Nat} {J : Type} (x : Fin (n+1) → Bool) (y : J → Bool) :
    Sum (Fin (n+1)) J ⊕ Bool → Bool
  | .inl (.inl i) => x i
  | .inl (.inr j) => y j
  | .inr v => v

def checkInput {J : Type} (y : J → Bool) : J ⊕ Bool → Bool
  | .inl j => y j
  | .inr v => v

namespace NumberedGraph
abbrev Word (g : NumberedGraph) := Fin g.count → Bool

abbrev Setting (g : NumberedGraph) := Fin g.data.length → Bool

def flag (g : NumberedGraph) (i : Fin g.flags.length) := g.flags.get i

def pair (g : NumberedGraph) (i : Fin g.data.length) := (g.data.get i).1

def prescribed (g : NumberedGraph) : g.Setting := fun i => (g.data.get i).2

def validPair (g : NumberedGraph) (u h : g.Word) : Bool :=
  !u g.root && !h g.root &&
  g.flags.all (fun e => !edgeParity u e && !edgeParity h e) &&
  (fiList g.count).any h

def separatesB {P : Type} (p : EdgePair P) (b : Bool) (u h : Bits P) : Bool :=
  edgeParity h p.1 && edgeParity h p.2 &&
    (b == Bool.xor (edgeParity u p.1) (edgeParity u p.2))

def badCase (g : NumberedGraph) (b : g.Setting) (u h : g.Word) : Bool :=
  g.validPair u h && !(fiList g.data.length).any (fun i => separatesB (g.pair i) (b i) u h)

def verify (g : NumberedGraph) (b : Vector Bool g.data.length)
    (u h : Vector Bool g.count) : Bool := g.badCase b.get u.get h.get
end NumberedGraph

namespace SourceCompiler
def FixYes (g : NumberedGraph) : Prop :=
  ∃ b : Vector Bool g.data.length, ∀ u h : Vector Bool g.count, g.verify b u h = false

def CheckNo (g : NumberedGraph) : Prop :=
  ∃ u h : Vector Bool g.count, g.verify (Vector.ofFn g.prescribed) u h = true
end SourceCompiler

namespace BitLanguage
def scanTokens : List Bool → Nat → Option (List Nat)
  | [], n => if n = 0 then some [] else none
  | true :: xs, n => scanTokens xs (n+1)
  | false :: xs, n => (scanTokens xs 0).map (n :: ·)

def vertex (n x : Nat) : Option (Fin n) := if h : x < n then some ⟨x,h⟩ else none

def bit (x : Nat) : Option Bool :=
  match x with | 0 => some false | 1 => some true | _ => none

def readFlags (n : Nat) : Nat → List Nat → Option (List (Fin n × Fin n) × List Nat)
  | 0, xs => some ([],xs)
  | k+1, x::y::xs => do
    let a ← vertex n x
    let b ← vertex n y
    let (es, rest) ← readFlags n k xs
    pure ((a,b)::es,rest)
  | _, _ => none

def readRows (n : Nat) : List Nat → Option (List (EdgePair (Fin n) × Bool))
  | [] => some []
  | a::b::c::d::s::xs => do
    let aa ← vertex n a
    let bb ← vertex n b
    let cc ← vertex n c
    let dd ← vertex n d
    let ss ← bit s
    let es ← readRows n xs
    pure ((((aa,bb),(cc,dd)),ss)::es)
  | _ => none

def readGraph : List Nat → Option NumberedGraph
  | n::r::k::xs => do
    let root ← vertex n r
    let (fs,rest) ← readFlags n k xs
    let ds ← readRows n rest
    pure ⟨n,root,fs,ds⟩
  | _ => none

def decode (s : List Bool) : Option NumberedGraph :=
  (scanTokens s 0).bind readGraph

def FixLanguage (s : List Bool) : Prop :=
  ∃ g, decode s = some g ∧ SourceCompiler.FixYes g

def CheckLanguage (s : List Bool) : Prop :=
  ∃ g, decode s = some g ∧ ¬ SourceCompiler.CheckNo g
end BitLanguage

namespace SourceBits
open BitLanguage SourceCompiler
structure Gate where
  cond : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Repr

structure Code where
  exMinusOne : Nat
  universals : Nat
  output : Nat
  gates : List Gate
  deriving DecidableEq, Repr

def universalWires (j : Nat) : List (Fin j) := List.finRange j

def fixRefs (n j : Nat) : List ((Fin (n+1) ⊕ Fin j) ⊕ Bool) :=
  [Sum.inr false, Sum.inr true] ++
    ((List.finRange (n+1)).map fun i => Sum.inl (Sum.inl i)) ++
    ((universalWires j).map fun i => Sum.inl (Sum.inr i))

def checkRefs (j : Nat) : List (Fin j ⊕ Bool) :=
  [Sum.inr false, Sum.inr true] ++ (universalWires j).map Sum.inl

end SourceBits

namespace TotalSource
open SourceBits BitLanguage
def valid : List Gate → Nat → Nat → Prop
  | [], live, out => out < live
  | g::gs, live, out => g.cond < live ∧ g.yes < live ∧ g.no < live ∧ valid gs (live+1) out

def fixRefsCount (c : Code) := 2+(c.exMinusOne+1)+c.universals

def checkRefsCount (c : Code) := 2+c.universals

end TotalSource

namespace FieldMachine
inductive Sym where
  | blank | zero | one | fence
  deriving DecidableEq, Repr
end FieldMachine

namespace TM2Bridge
open FieldMachine (Sym)
def bitSym (b : Bool) : Sym := if b then .one else .zero

def tripleEncoding (s u h : List Bool) : List Sym :=
  s.reverse.map bitSym ++ .fence :: (u.reverse.map bitSym ++ .fence :: (h.reverse.map bitSym ++ [.fence]))

def checkInput (x : List Bool × List Bool × List Bool) : List Sym := tripleEncoding x.1 x.2.1 x.2.2

def checkOutput (b : Bool) : List Sym := [bitSym b]

def CoNPViaTwoWords (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool × List Bool → Bool) (bound : Polynomial Nat),
    Nonempty (Turing.TM2ComputableInPolyTime checkInput checkOutput V) ∧
    ∀ s, (¬ L s) ↔ ∃ u h : List Bool, u.length+h.length ≤ bound.eval s.length ∧ V (s,u,h) = true
end TM2Bridge

namespace FixTM2
open FieldMachine (Sym)
open TM2Bridge (bitSym)
def fixEncoding (s b u h : List Bool) : List Sym :=
  b.reverse.map bitSym ++ .fence::(s.map bitSym ++ .fence::
    (u.reverse.map bitSym ++ .fence::(h.reverse.map bitSym ++ [.fence])))

def fixInput (x : List Bool × List Bool × List Bool × List Bool) : List Sym :=
  fixEncoding x.1 x.2.1 x.2.2.1 x.2.2.2

def Sigma2PViaThreeWords (L : List Bool → Prop) : Prop :=
  ∃ (V : List Bool × List Bool × List Bool × List Bool → Bool) (boundEx boundAll : Polynomial Nat),
    Nonempty (Turing.TM2ComputableInPolyTime fixInput TM2Bridge.checkOutput V) ∧
    ∀ s, L s ↔ ∃ b : List Bool, b.length ≤ boundEx.eval s.length ∧
      ∀ u h : List Bool, u.length+h.length ≤ boundAll.eval s.length → V (s,b,u,h) = true
end FixTM2

namespace RecordLookupTM2
open FieldMachine (Sym)
def bit (b : Bool) : Sym := if b then .one else .zero

def word (w : List Bool) : List Sym := w.map bit
end RecordLookupTM2

namespace ComplexityCertificate
open RecordLookupTM2 (word)
structure PolyReduction (A B : List Bool → Prop) where
  transform : List Bool → List Bool
  computation : Turing.TM2ComputableInPolyTime word word transform
  preserves : ∀ s, A s ↔ B (transform s)
end ComplexityCertificate

end ViramelisII

namespace PalomarII
open ViramelisII SourceBits TotalSource

/-- Accumulate complete gate triples, from right to left. -/
def gateStep (a : Nat) (st : List Nat × List Gate) : List Nat × List Gate :=
  if st.1.length = 2 then
    ([], ⟨a, st.1[0]?.getD 0, st.1[1]?.getD 0⟩ :: st.2)
  else (a :: st.1, st.2)

def parseGates (xs : List Nat) : Option (List Gate) :=
  let st := xs.foldr gateStep ([],[])
  if st.1.isEmpty then some st.2 else none

/-- Read the three header fields and a list of MUX gate triples. -/
def parseCode (xs : List Nat) : Option Code := do
  let n ← xs[0]?
  let j ← xs[1]?
  let out ← xs[2]?
  let gs ← parseGates (xs.drop 3)
  pure ⟨n,j,out,gs⟩

def parseSource (s : List Bool) : Option Code :=
  (BitLanguage.scanTokens s 0).bind parseCode

/-- Evaluate one MUX gate and prepend its output to the live wire list. -/
def evalGate (values : List Bool) (g : Gate) : Option (List Bool) := do
  let a ← values[g.cond]?
  let b ← values[g.yes]?
  let c ← values[g.no]?
  pure ((if a then b else c)::values)

/-- Sequential evaluation; references point backwards into the live list. -/
def eval (gs : List Gate) (out : Nat) (values : List Bool) : Option Bool := do
  let vs ← gs.foldlM evalGate values
  vs[out]?

def sourceFix (s : List Bool) : Prop :=
  ∃ c, parseSource s = some c ∧ valid c.gates (fixRefsCount c) c.output ∧
    ∃ (x : Fin (c.exMinusOne+1) → Bool), ∀ (y : Fin c.universals → Bool),
      eval c.gates c.output ((fixRefs c.exMinusOne c.universals).map (sourceBits x y)) = some true

def sourceCheck (s : List Bool) : Prop :=
  ∃ c, parseSource s = some c ∧ c.exMinusOne = 0 ∧ valid c.gates (checkRefsCount c) c.output ∧
    ∀ (y : Fin c.universals → Bool),
      eval c.gates c.output ((checkRefs c.universals).map (checkInput y)) = some true

/-- The target FIX language has a polynomial existential-universal verifier. -/
theorem fix_membership :
    FixTM2.Sigma2PViaThreeWords BitLanguage.FixLanguage := by sorry

/-- The complement of CHECK has a polynomially bounded certificate verifier. -/
theorem check_membership :
    TM2Bridge.CoNPViaTwoWords BitLanguage.CheckLanguage := by sorry

/-- Explicit existential-universal circuit truth reduces to FIX in polynomial time. -/
theorem fix_reduction :
    Nonempty (ComplexityCertificate.PolyReduction sourceFix BitLanguage.FixLanguage) := by sorry

/-- Explicit circuit tautology reduces to CHECK in polynomial time. -/
theorem check_reduction :
    Nonempty (ComplexityCertificate.PolyReduction sourceCheck BitLanguage.CheckLanguage) := by sorry

end PalomarII
