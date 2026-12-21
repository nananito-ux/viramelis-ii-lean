module
public import Viramelis_II_TerminalCost

@[expose] public section
namespace ViramelisII.FlagCost
open FlagPaths

section
variable {V : Type} (length : V → Nat) (colour : ∀ v, Fin (length v+1) → Bool)
variable (v : V)

abbrev Agree := {j : Fin (length v) // colour v j.castSucc = colour v j.succ}

def onAgree (classify : (j : Fin (length v)) → Decidable (colour v j.castSucc = colour v j.succ))
    (j : Fin (length v)) : Option (Agree length colour v) :=
  @dite _ _ (classify j) (fun h => some ⟨j,h⟩) (fun _ => none)

def onDiffer (classify : (j : Fin (length v)) → Decidable (colour v j.castSucc = colour v j.succ))
    (j : Fin (length v)) : Option (Opp length colour v) :=
  @dite _ _ (classify j) (fun _ => none) (fun h => some ⟨j,h⟩)

/-- One dependent classification per adjacent pair, with the original
ordering retained separately in each of the two stable buckets. -/
def split (classify : (j : Fin (length v)) → Decidable (colour v j.castSucc = colour v j.succ)) :
    List (Fin (length v)) → (List (Agree length colour v) × List (Opp length colour v)) × Nat
  | [] => (([],[]),0)
  | j::js =>
    let t := split classify js
    match classify j with
    | .isTrue h => ((⟨j,h⟩::t.1.1,t.1.2),t.2+1)
    | .isFalse h => ((t.1.1,⟨j,h⟩::t.1.2),t.2+1)

theorem split_agrees (classify : (j : Fin (length v)) → Decidable (colour v j.castSucc = colour v j.succ))
    (js : List (Fin (length v))) :
    (split length colour v classify js).1 =
      (js.filterMap (onAgree length colour v classify),js.filterMap (onDiffer length colour v classify)) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases h : classify j with
    | isTrue hy => simp only [split,h,ih,List.filterMap_cons,onAgree,onDiffer,dite_eq_left,hy]
    | isFalse hn => simp only [split,h,ih,List.filterMap_cons,onAgree,onDiffer,hn] <;> rfl

theorem split_count (classify : (j : Fin (length v)) → Decidable (colour v j.castSucc = colour v j.succ))
    (js : List (Fin (length v))) :
    (split length colour v classify js).2 = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih => cases h : classify j <;> simp [split,h,ih]

def assemble (chain : List (Fin (length v)))
    (same : List (Agree length colour v)) (diff : List (Opp length colour v)) :
    List (LocalVertex length colour v) × List (LocalFlag length colour v) :=
  ((((fiList (length v+1)).map LocalVertex.terminal) ++ (chain.map LocalVertex.middle)) ++
      (diff.map LocalVertex.extra),
    (((chain.map LocalFlag.left) ++ (same.map (fun x => LocalFlag.direct x.1 x.2))) ++
      (diff.map LocalFlag.cross)) ++ (diff.map LocalFlag.right))

def build (chain : List (Fin (length v)))
    (classify : (j : Fin (length v)) → Decidable (colour v j.castSucc = colour v j.succ)) :=
  let t := split length colour v classify chain
  (assemble length colour v chain t.1.1 t.1.2, t.2)

theorem map_filterMap {A B C : Type} (f : A → Option B) (g : B → C) (xs : List A) :
    (xs.filterMap f).map g = xs.filterMap (fun x => (f x).map g) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h,ih]

theorem build_agrees (classify : (j : Fin (length v)) → Decidable (colour v j.castSucc = colour v j.succ)) :
    (build length colour v (fiList (length v)) classify).1 =
      (localVertices length colour v,localFlags length colour v) := by
  have hc : classify = fun (j : Fin (length v)) => (inferInstance : Decidable (colour v j.castSucc = colour v j.succ)) := by
    funext j
    exact Subsingleton.elim _ _
  rw [hc]
  simp only [build,split_agrees,assemble,map_filterMap,localVertices,localFlags]
  congr 1 <;> congr 1 <;> try congr 1 <;> try congr 1 <;> try congr 1 <;> funext j <;>
    (by_cases h : colour v j.castSucc = colour v j.succ <;> simp only [onAgree,onDiffer,dite_eq_left,h,Option.map_some,Option.map_none] <;> rfl)

end

section Cached
open DataRealization TerminalCost
variable {V R : Type} [DecidableEq V]
variable (pair : R → EdgePair V) (all : List (Endpoint R))

def readColour (cache : List Bool) (i : Nat) : Bool := (cache[i]?).getD false

def classifyCache (v : V) (cache : List Bool)
    (h : ∀ i : Fin (chainLength pair all v+1),
      readColour cache i.val = terminalColour pair all v i)
    (j : Fin (chainLength pair all v)) :
    Decidable (terminalColour pair all v j.castSucc = terminalColour pair all v j.succ) :=
  if b : readColour cache j.castSucc.val = readColour cache j.succ.val then
    .isTrue ((h j.castSucc).symm.trans (b.trans (h j.succ)))
  else
    .isFalse (fun e => b ((h j.castSucc).trans (e.trans (h j.succ).symm)))

def castChain {a b : Nat} (h : a = b) : List (Fin b) :=
  (fiList a).map (Fin.cast h)

theorem castChain_eq {a b : Nat} (h : a = b) : castChain h = fiList b := by
  subst b
  simp [castChain]

/-- Classify with the shared colour list and explicitly count the charged
prefix scans. Each comparison reserves two cache lengths plus two. -/
def cached (v : V) :=
  let cache := colourCache pair all v
  let k := cache.1.length
  have he : k-1 = chainLength pair all v := by
    change (colourCache pair all v).1.length - 1 = _
    rw [colourCache_length]
    rfl
  let cls := classifyCache pair all v cache.1 (colourCache_agrees pair all v)
  let r := build (chainLength pair all) (terminalColour pair all) v (castChain he) cls
  (r.1,cache.2+r.2*(2*k+2))

theorem cached_agrees (v : V) : (cached pair all v).1 =
    (localVertices (chainLength pair all) (terminalColour pair all) v,
     localFlags (chainLength pair all) (terminalColour pair all) v) := by
  unfold cached
  dsimp only
  rw [castChain_eq]
  exact build_agrees _ _ _ _

theorem cached_budget (v : V) :
    (cached pair all v).2 ≤ 2*all.length+all.length*(2*all.length+2) := by
  unfold cached
  dsimp only
  unfold build
  simp only [castChain_eq,split_count]
  have hl : (fiList (chainLength pair all v)).length = chainLength pair all v := List.length_ofFn
  have hc := colourCache_budget pair all v
  have ht := List.length_filter_le (fun e => logicalVertex pair e == v) all
  have hk : (colourCache pair all v).1.length ≤ all.length := by
    rw [colourCache_length]
    exact ht
  rw [hl]
  exact Nat.add_le_add hc (Nat.mul_le_mul (chainLength_le pair all v) (by omega))

def flagBatch (vs : List V) :=
  NumberingCost.meterMap
    (fun v =>
      let q := cached pair all v
      (q.1.2.map (Sigma.mk v), q.2))
    vs

theorem flagBatch_agrees (vs : List V) :
    (flagBatch pair all vs).1.flatten =
      flagList (chainLength pair all) (terminalColour pair all) vs := by
  simp [flagBatch,NumberingCost.map_agrees,cached_agrees,flagList,List.flatMap]

theorem flagBatch_budget (vs : List V) :
    (flagBatch pair all vs).2 ≤ vs.length*(2*all.length+all.length*(2*all.length+2)) :=
  NumberingCost.map_budget _ _ _ (fun v _ => cached_budget pair all v)

end Cached

section Mark
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V]
variable (js : List J) (hj : ∀ j, j ∈ js)

theorem markFlags_agrees :
    (flagBatch p.pair (p.endpointList js hj) (p.wireList js)).1.flatten =
      FlagPaths.flagList (DataRealization.chainLength p.pair (p.endpointList js hj))
        (DataRealization.terminalColour p.pair (p.endpointList js hj)) (p.wireList js) :=
  flagBatch_agrees _ _ _

theorem markFlags_budget (s : Nat) (hs : p.circuit.gateCount ≤ s+2*((n+1)*(n+2))) :
    (flagBatch p.pair (p.endpointList js hj) (p.wireList js)).2 ≤
      let w := SourceCompiler.wireBudget n js.length s
      let e := SourceCompiler.termBudget n js.length s
      w*(2*e+e*(2*e+2)) := by
  have he := p.endpointList_length_le js hj
  have he' : (p.endpointList js hj).length ≤ SourceCompiler.termBudget n js.length s := by
    unfold SourceCompiler.termBudget
    omega
  have hw : (p.wireList js).length ≤ SourceCompiler.wireBudget n js.length s := by
    rw [p.wireList_length]
    unfold SourceCompiler.wireBudget
    omega
  exact Nat.le_trans (flagBatch_budget _ _ _)
    (Nat.mul_le_mul hw (Nat.add_le_add (by omega) (Nat.mul_le_mul he' (by omega))))
end Mark

end ViramelisII.FlagCost
