module
public import Viramelis_II_BitLanguage
public import Viramelis_II_CompilerBudget

@[expose] public section
namespace ViramelisII.SourceBits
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

def gateTokens (g : Gate) : List Nat := [g.cond,g.yes,g.no]

def tokens (c : Code) : List Nat :=
  c.exMinusOne :: c.universals :: c.output :: c.gates.flatMap gateTokens

def encodeSource (c : Code) : List Bool := toBits (tokens c)

def readGates : List Nat → Option (List Gate)
  | [] => some []
  | a::b::c::xs => (readGates xs).map (fun gs => ⟨a,b,c⟩ :: gs)
  | _ => none

def readCode : List Nat → Option Code
  | n::j::out::xs => (readGates xs).map (fun gs => ⟨n,j,out,gs⟩)
  | _ => none

def decodeSource (bs : List Bool) : Option Code := (scanTokens bs 0).bind readCode

theorem readGates_tokens (gs : List Gate) :
    readGates (gs.flatMap gateTokens) = some gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [gateTokens,readGates,ih]

theorem decodeSource_encode (c : Code) : decodeSource (encodeSource c) = some c := by
  cases c
  simp [decodeSource,encodeSource,scan_encode,tokens,readCode,readGates_tokens]

theorem readGates_sound (xs : List Nat) (gs : List Gate)
    (h : readGates xs = some gs) : gs.flatMap gateTokens = xs := by
  induction xs using readGates.induct generalizing gs with
  | case1 => simp [readGates] at h; simp [h]
  | case2 a b c xs ih =>
    cases he : readGates xs with
    | none => simp [readGates, he] at h
    | some tail =>
      simp [readGates, he] at h
      rw [← h]
      simp [gateTokens, ih tail he]
  | case3 => simp_all [readGates]

theorem bitsLower (ns : List Nat) :
    (∀ n ∈ ns, n ≤ (toBits ns).length) := by
  induction ns with
  | nil => simp
  | cons a ns ih =>
    intro n hn
    change n ≤ (token a ++ toBits ns).length
    simp only [token,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    rcases List.mem_cons.mp hn with rfl | h
    · omega
    · have := ih n h
      omega

theorem gates_length (gs : List Gate) : (gs.flatMap gateTokens).length = 3*gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [gateTokens,ih,Nat.mul_succ]

theorem source_size (c : Code) :
    c.exMinusOne ≤ (encodeSource c).length ∧
    c.universals ≤ (encodeSource c).length ∧ c.gates.length ≤ (encodeSource c).length := by
  have h := code_tokens_lower (tokens c)
  have he : (tokens c).length = 3+3*c.gates.length := by simp only [tokens,List.length_cons,gates_length]; omega
  rw [he] at h
  exact ⟨bitsLower _ _ (by simp [tokens]),bitsLower _ _ (by simp [tokens]),by unfold encodeSource; omega⟩

/-- The gate list references the live wires in newest-first order.
    Malformed references or outputs give no circuit. -/
def build {I V : Type} (gs : List Gate) (out : Nat) (p : MuxCircuit I V)
    (refs : List V) : Option ((W : Type) × (MuxCircuit I W × W)) :=
  match gs with
  | [] => refs[out]?.map (fun w => ⟨V,p,w⟩)
  | g::gs =>
    match refs[g.cond]?, refs[g.yes]?, refs[g.no]? with
    | some a, some b, some c => build gs out (.gate p a b c) (none :: refs.map some)
    | _, _, _ => none

theorem build_count {I V : Type} (gs : List Gate) (out : Nat) (p : MuxCircuit I V)
    (refs : List V) (q : (W : Type) × (MuxCircuit I W × W))
    (h : build gs out p refs = some q) : q.2.1.gateCount = p.gateCount + gs.length := by
  induction gs generalizing V with
  | nil =>
    cases he : refs[out]? with
    | none => simp [build,he] at h
    | some w =>
      simp [build,he] at h
      cases h
      simp
  | cons g gs ih =>
    cases ha : (refs[g.cond]? : Option V) with
    | none => simp [build,ha] at h
    | some a =>
      cases hb : (refs[g.yes]? : Option V) with
      | none => simp [build,ha,hb] at h
      | some b =>
        cases hc : (refs[g.no]? : Option V) with
        | none => simp [build,ha,hb,hc] at h
        | some c =>
          simp [build,ha,hb,hc] at h
          rw [ih _ _ h]
          simp [MuxCircuit.gateCount]
          omega


theorem readCode_sound (xs : List Nat) (c : Code) (h : readCode xs = some c) :
    tokens c = xs := by
  match xs with
  | n::j::p::rest =>
    cases hg : readGates rest with
    | none => simp [readCode,hg] at h
    | some gs =>
      simp [readCode,hg] at h
      rw [← h]
      simp [tokens,readGates_sound _ _ hg]
  | [] | [_] | [_,_] => simp [readCode] at h

theorem encodeSource_decode (bs : List Bool) (c : Code) (h : decodeSource bs = some c) :
    encodeSource c = bs := by
  cases hs : scanTokens bs 0 with
  | none => simp [decodeSource,hs] at h
  | some xs =>
    simp [decodeSource,hs] at h
    have hh := scan_sound bs 0 xs hs
    simpa [encodeSource,readCode_sound _ _ h] using hh

def outputBound (N : Nat) : Nat :=
  let w := wireBudget N N N
  let t := termBudget N N N
  let f := w * (4*t)
  let v := w * (3*t+1)
  (3+2*f+5*t)*(v+f+t+2)

theorem encodedTableBound {g : NumberedGraph} {n j s N : Nat}
    (h : TableBounds g n j s) (hn : n ≤ N) (hj : j ≤ N) (hs : s ≤ N) :
    (encode g).length ≤ outputBound N := by
  have pq : (n+1)*(n+2) ≤ (N+1)*(N+2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hw : wireBudget n j s ≤ wireBudget N N N := by unfold wireBudget; omega
  have ht : termBudget n j s ≤ termBudget N N N := by unfold termBudget; omega
  obtain ⟨hnv,hnf,hnd⟩ := h
  have hv := Nat.le_trans hnv (Nat.mul_le_mul hw (show 3*termBudget n j s+1 ≤ 3*termBudget N N N+1 by omega))
  have hf := Nat.le_trans hnf (Nat.mul_le_mul hw (show 4*termBudget n j s ≤ 4*termBudget N N N by omega))
  have hd : g.data.length ≤ termBudget N N N := by omega
  apply Nat.le_trans (graph_length_bound g)
  unfold outputBound magnitude
  exact Nat.mul_le_mul (by omega) (by omega)

def universalWires (j : Nat) : List (Fin j) := List.finRange j

theorem universalWires_mem {j : Nat} (i : Fin j) : i ∈ universalWires j := by
  simp [universalWires]

theorem universalWires_length (j : Nat) : (universalWires j).length = j := by
  simp [universalWires]

def fixRefs (n j : Nat) : List ((Fin (n+1) ⊕ Fin j) ⊕ Bool) :=
  [Sum.inr false, Sum.inr true] ++
    ((List.finRange (n+1)).map fun i => Sum.inl (Sum.inl i)) ++
    ((universalWires j).map fun i => Sum.inl (Sum.inr i))

def checkRefs (j : Nat) : List (Fin j ⊕ Bool) :=
  [Sum.inr false, Sum.inr true] ++ (universalWires j).map Sum.inl

def fixBuild (c : Code) :=
  build c.gates c.output .inputs (fixRefs c.exMinusOne c.universals)

def checkBuild (c : Code) :=
  if c.exMinusOne = 0 then build c.gates c.output .inputs (checkRefs c.universals) else none

def fixGraph (c : Code) := (fixBuild c).map fun q =>
  (compileFix q.2.1 q.2.2 (universalWires c.universals) universalWires_mem).graph

def checkGraph (c : Code) := (checkBuild c).map fun q =>
  (compileCheck q.2.1 q.2.2 (universalWires c.universals) universalWires_mem).graph

def fixReduce (bs : List Bool) : Option (List Bool) :=
  match decodeSource bs with
  | none => none
  | some c => (fixGraph c).map encode

def checkReduce (bs : List Bool) : Option (List Bool) :=
  match decodeSource bs with
  | none => none
  | some c => (checkGraph c).map encode

theorem fix_output_length {c : Code} {s : List Bool} (hd : decodeSource s = some c)
    {g : NumberedGraph} (hg : fixGraph c = some g) : (encode g).length ≤ outputBound s.length := by
  have sz := source_size c
  rw [encodeSource_decode _ _ hd] at sz
  unfold fixGraph at hg
  cases hb : fixBuild c with
  | none => simp [hb] at hg
  | some q =>
    simp [hb] at hg
    rw [← hg]
    have h := compileFix_tableBounds q.2.1 q.2.2 (universalWires c.universals) universalWires_mem
    have hc := build_count _ _ _ _ q hb
    simp only [MuxCircuit.gateCount,Nat.zero_add] at hc
    simp only [universalWires_length,hc] at h
    exact encodedTableBound h sz.1 sz.2.1 sz.2.2

theorem check_output_length {c : Code} {s : List Bool} (hd : decodeSource s = some c)
    {g : NumberedGraph} (hg : checkGraph c = some g) : (encode g).length ≤ outputBound s.length := by
  have sz := source_size c
  rw [encodeSource_decode _ _ hd] at sz
  unfold checkGraph at hg
  cases hb : checkBuild c with
  | none => simp [hb] at hg
  | some q =>
    simp [hb] at hg
    rw [← hg]
    have h := compileCheck_tableBounds q.2.1 q.2.2 (universalWires c.universals) universalWires_mem
    unfold checkBuild at hb
    split at hb
    · have hc := build_count _ _ _ _ q hb
      simp only [MuxCircuit.gateCount,Nat.zero_add] at hc
      simp only [universalWires_length,hc] at h
      exact encodedTableBound h (Nat.zero_le _) sz.2.1 sz.2.2
    · simp at hb


def evaluate (gs : List Gate) (out : Nat) (values : List Bool) : Option Bool :=
  match gs with
  | [] => values[out]?
  | g::gs =>
    match values[g.cond]?, values[g.yes]?, values[g.no]? with
    | some a, some b, some c => evaluate gs out ((if a then b else c)::values)
    | _, _, _ => none

theorem build_evaluate {I V : Type} (gs : List Gate) (out : Nat) (p : MuxCircuit I V)
    (refs : List V) (x : I → Bool) :
    evaluate gs out (refs.map (p.extend x)) =
      (build gs out p refs).map (fun q => q.2.1.extend x q.2.2) := by
  induction gs generalizing V with
  | nil => cases he : refs[out]? <;> simp [evaluate,build,List.getElem?_map,he]
  | cons g gs ih =>
    cases ha : refs[g.cond]? <;> cases hb : refs[g.yes]? <;> cases hc : refs[g.no]? <;>
      simp only [evaluate,build,List.getElem?_map,ha,hb,hc,Option.map_some,Option.map_none]
    rename_i a b d
    simpa [MuxCircuit.extend,List.map_map,Function.comp_def] using
      ih (.gate p a b d) (none :: refs.map some)

theorem fix_correct {c : Code}
    {g : NumberedGraph} (hg : fixGraph c = some g) :
    FixLanguage (encode g) ↔
      ∃ (x : Fin (c.exMinusOne+1) → Bool), ∀ (y : Fin c.universals → Bool),
        evaluate c.gates c.output ((fixRefs c.exMinusOne c.universals).map (sourceBits x y)) = some true := by
  unfold fixGraph at hg
  cases hb : fixBuild c with
  | none => simp [hb] at hg
  | some q =>
    simp [hb] at hg
    rw [← hg,compiler_fix_encoded]
    have he (x : Fin (c.exMinusOne+1) → Bool) (y : Fin c.universals → Bool) :
        evaluate c.gates c.output ((fixRefs c.exMinusOne c.universals).map (sourceBits x y)) =
          some (q.2.1.extend (sourceBits x y) q.2.2) := by
      have hh := build_evaluate c.gates c.output .inputs (fixRefs c.exMinusOne c.universals) (sourceBits x y)
      change _ = (fixBuild c).map _ at hh
      simpa only [hb,Option.map_some,MuxCircuit.extend] using hh
    simp only [he,Option.some.injEq]

theorem check_correct {c : Code} {g : NumberedGraph} (hg : checkGraph c = some g) :
    CheckLanguage (encode g) ↔
      ∀ (y : Fin c.universals → Bool),
        evaluate c.gates c.output ((checkRefs c.universals).map (checkInput y)) = some true := by
  unfold checkGraph at hg
  cases hb : checkBuild c with
  | none => simp [hb] at hg
  | some q =>
    simp [hb] at hg
    rw [← hg,compiler_check_encoded]
    have hb' : build c.gates c.output .inputs (checkRefs c.universals) = some q := by
      unfold checkBuild at hb
      split at hb
      · exact hb
      · simp at hb
    have he (y : Fin c.universals → Bool) :
        evaluate c.gates c.output ((checkRefs c.universals).map (checkInput y)) =
          some (q.2.1.extend (checkInput y) q.2.2) := by
      have hh := build_evaluate c.gates c.output .inputs (checkRefs c.universals) (checkInput y)
      simpa only [hb',Option.map_some,MuxCircuit.extend] using hh
    simp only [he,Option.some.injEq]

theorem fix_reduce_bound {s t : List Bool} (h : fixReduce s = some t) : t.length ≤ outputBound s.length := by
  unfold fixReduce at h
  cases hd : decodeSource s with
  | none => simp [hd] at h
  | some c =>
    cases hg : fixGraph c with
    | none => simp [hd,hg] at h
    | some g =>
      simp [hd,hg] at h
      rw [← h]
      exact fix_output_length hd hg

theorem check_reduce_bound {s t : List Bool} (h : checkReduce s = some t) : t.length ≤ outputBound s.length := by
  unfold checkReduce at h
  cases hd : decodeSource s with
  | none => simp [hd] at h
  | some c =>
    cases hg : checkGraph c with
    | none => simp [hd,hg] at h
    | some g =>
      simp [hd,hg] at h
      rw [← h]
      exact check_output_length hd hg


theorem fix_reduce_correct {s t : List Bool} (h : fixReduce s = some t) :
    ∃ c, decodeSource s = some c ∧
      (FixLanguage t ↔
        ∃ (x : Fin (c.exMinusOne+1) → Bool), ∀ (y : Fin c.universals → Bool),
          evaluate c.gates c.output ((fixRefs c.exMinusOne c.universals).map (sourceBits x y)) = some true) := by
  unfold fixReduce at h
  cases hd : decodeSource s with
  | none => simp [hd] at h
  | some c =>
    cases hg : fixGraph c with
    | none => simp [hd,hg] at h
    | some g =>
      simp [hd,hg] at h
      rw [← h]
      exact ⟨c,rfl,fix_correct hg⟩

theorem check_reduce_correct {s t : List Bool} (h : checkReduce s = some t) :
    ∃ c, decodeSource s = some c ∧
      (CheckLanguage t ↔ ∀ (y : Fin c.universals → Bool),
        evaluate c.gates c.output ((checkRefs c.universals).map (checkInput y)) = some true) := by
  unfold checkReduce at h
  cases hd : decodeSource s with
  | none => simp [hd] at h
  | some c =>
    cases hg : checkGraph c with
    | none => simp [hd,hg] at h
    | some g =>
      simp [hd,hg] at h
      rw [← h]
      exact ⟨c,rfl,check_correct hg⟩

end ViramelisII.SourceBits
