module
public import Viramelis_II_FiniteRegisters

@[expose] public section
namespace ViramelisII

namespace FlagPaths
variable {V : Type} (length : V → Nat) (colour : ∀ v, Fin (length v + 1) → Bool)

def localVertices (v : V) : List (LocalVertex length colour v) :=
  ((fiList (length v+1)).map LocalVertex.terminal) ++
  ((fiList (length v)).map LocalVertex.middle) ++
  ((fiList (length v)).filterMap fun j =>
    if h : colour v j.castSucc = colour v j.succ then none else some (.extra ⟨j,h⟩))

theorem mem_localVertices {v : V} (u : LocalVertex length colour v) :
    u ∈ localVertices length colour v := by
  cases u with
  | terminal i =>
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (mem_fiList i)))
  | middle j =>
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (mem_fiList j)))
  | extra j =>
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨j.val, mem_fiList j.val, by simp [j.property]; rfl⟩)

theorem localVertices_length_le (v : V) :
    (localVertices length colour v).length ≤ 3 * length v + 1 := by
  have h := List.length_filterMap_le (f := fun (j : Fin (length v)) =>
    if h : colour v j.castSucc = colour v j.succ then none
    else some (LocalVertex.extra (length := length) (colour := colour) (v := v) ⟨j,h⟩))
    (l := fiList (length v))
  have hlen : (fiList (length v)).length = length v := List.length_ofFn
  simp only [localVertices, List.length_append, List.length_map]
  have hs : (fiList (length v+1)).length = length v+1 := List.length_ofFn
  omega

def localFlags (v : V) : List (LocalFlag length colour v) :=
  ((fiList (length v)).map LocalFlag.left) ++
  ((fiList (length v)).filterMap fun j =>
    if h : colour v j.castSucc = colour v j.succ then some (.direct j h) else none) ++
  ((fiList (length v)).filterMap fun j =>
    if h : colour v j.castSucc = colour v j.succ then none else some (.cross ⟨j,h⟩)) ++
  ((fiList (length v)).filterMap fun j =>
    if h : colour v j.castSucc = colour v j.succ then none else some (.right ⟨j,h⟩))

theorem mem_localFlags {v : V} (e : LocalFlag length colour v) :
    e ∈ localFlags length colour v := by
  unfold localFlags
  simp only [List.mem_append]
  cases e with
  | left j => exact Or.inl (Or.inl (Or.inl (List.mem_map_of_mem (mem_fiList j))))
  | direct j h =>
    exact Or.inl (Or.inl (Or.inr (List.mem_filterMap.mpr ⟨j, mem_fiList j, by simp [h]⟩)))
  | cross j =>
    exact Or.inl (Or.inr (List.mem_filterMap.mpr ⟨j.val, mem_fiList j.val, by simp [j.property]; rfl⟩))
  | right j =>
    exact Or.inr (List.mem_filterMap.mpr ⟨j.val, mem_fiList j.val, by simp [j.property]; rfl⟩)

theorem localFlags_length_le (v : V) :
    (localFlags length colour v).length ≤ 4 * length v := by
  unfold localFlags
  simp only [List.length_append, List.length_map]
  have h (f : Fin (length v) → Option (LocalFlag length colour v)) :=
    List.length_filterMap_le (f := f) (l := fiList (length v))
  have hlen : (fiList (length v)).length = length v := List.length_ofFn
  have h1 := h (fun j => if e : colour v j.castSucc = colour v j.succ then some (.direct j e) else none)
  have h2 := h (fun j => if e : colour v j.castSucc = colour v j.succ then none else some (.cross ⟨j,e⟩))
  have h3 := h (fun j => if e : colour v j.castSucc = colour v j.succ then none else some (.right ⟨j,e⟩))
  omega

def vertexList (vs : List V) : List (Physical length colour) :=
  vs.flatMap fun v => (localVertices length colour v).map (Sigma.mk v)

def flagList (vs : List V) : List (Flags length colour) :=
  vs.flatMap fun v => (localFlags length colour v).map (Sigma.mk v)

theorem mem_vertexList (vs : List V) (hv : ∀ v, v ∈ vs) (u : Physical length colour) :
    u ∈ vertexList length colour vs := by
  obtain ⟨v,u⟩ := u
  exact List.mem_flatMap.mpr ⟨v,hv v,List.mem_map_of_mem (mem_localVertices length colour u)⟩

theorem mem_flagList (vs : List V) (hv : ∀ v, v ∈ vs) (e : Flags length colour) :
    e ∈ flagList length colour vs := by
  obtain ⟨v,e⟩ := e
  exact List.mem_flatMap.mpr ⟨v,hv v,List.mem_map_of_mem (mem_localFlags length colour e)⟩

theorem vertexList_length_le (vs : List V) (bound : Nat) (h : ∀ v, length v ≤ bound) :
    (vertexList length colour vs).length ≤ vs.length * (3*bound+1) := by
  induction vs with
  | nil => simp [vertexList]
  | cons v vs ih =>
    simp only [vertexList, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul] at *
    have hv := localVertices_length_le length colour v
    have hh := h v
    omega

theorem flagList_length_le (vs : List V) (bound : Nat) (h : ∀ v, length v ≤ bound) :
    (flagList length colour vs).length ≤ vs.length * (4*bound) := by
  induction vs with
  | nil => simp [flagList]
  | cons v vs ih =>
    simp only [flagList, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.add_mul, Nat.one_mul] at *
    have hv := localFlags_length_le length colour v
    have hh := h v
    omega
end FlagPaths

namespace DataRealization
variable {V R : Type} [DecidableEq V]
variable (pair : R → EdgePair V) (all : List (Endpoint R))

theorem chainLength_le (v : V) : chainLength pair all v ≤ all.length :=
  Nat.le_trans (Nat.sub_le ..) (List.length_filter_le _ _)

def vertexList (vs : List V) : List (Phys pair all) :=
  FlagPaths.vertexList (chainLength pair all) (terminalColour pair all) vs

def edgeList (vs : List V) (rs : List R) : List (Edge pair all) :=
  ((FlagPaths.flagList (chainLength pair all) (terminalColour pair all) vs).map Sum.inl) ++
  ((listProduct rs boolList).map Sum.inr)

theorem mem_vertexList (vs : List V) (hv : ∀ v, v ∈ vs) (u : Phys pair all) :
    u ∈ vertexList pair all vs := FlagPaths.mem_vertexList _ _ vs hv u

theorem mem_edgeList (vs : List V) (rs : List R) (hv : ∀ v, v ∈ vs) (hr : ∀ r, r ∈ rs)
    (e : Edge pair all) : e ∈ edgeList pair all vs rs := by
  cases e with
  | inl e =>
    exact List.mem_append_left _ (List.mem_map_of_mem (FlagPaths.mem_flagList _ _ vs hv e))
  | inr e =>
    exact List.mem_append_right _ (List.mem_map_of_mem
      ((mem_listProduct rs boolList e.1 e.2).mpr ⟨hr e.1,mem_boolList e.2⟩))

theorem vertexList_length_le (vs : List V) :
    (vertexList pair all vs).length ≤ vs.length * (3*all.length+1) :=
  FlagPaths.vertexList_length_le _ _ vs _ (chainLength_le pair all)

theorem edgeList_length_le (vs : List V) (rs : List R) :
    (edgeList pair all vs rs).length ≤ vs.length * (4*all.length) + 2*rs.length := by
  have hf := FlagPaths.flagList_length_le (chainLength pair all) (terminalColour pair all)
    vs all.length (chainLength_le pair all)
  simp only [edgeList, List.length_append, List.length_map, listProduct_length]
  have hb : boolList.length = 2 := rfl
  rw [hb]
  omega

end DataRealization

namespace MarkProgram
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V]
variable (js : List J) (hj : ∀ j, j ∈ js)

def graphVertices :=
  DataRealization.vertexList p.pair (p.endpointList js hj) (p.wireList js)

def graphEdges :=
  DataRealization.edgeList p.pair (p.endpointList js hj) (p.wireList js)
    (p.registryList (p.wireList js) (p.mem_wireList js hj))

theorem mem_graphVertices (v : DataRealization.Phys p.pair (p.endpointList js hj)) :
    v ∈ p.graphVertices js hj :=
  DataRealization.mem_vertexList _ _ _ (p.mem_wireList js hj) v

theorem mem_graphEdges (e : DataRealization.Edge p.pair (p.endpointList js hj)) :
    e ∈ p.graphEdges js hj :=
  DataRealization.mem_edgeList _ _ _ _ (p.mem_wireList js hj) (p.mem_registryList _ _) e

def endpointBudget := 64 + 24*n + 8*js.length + 24*p.circuit.gateCount

theorem graphVertices_length_le :
    (p.graphVertices js hj).length ≤ (5+2*n+js.length+p.circuit.gateCount) *
      (3 * p.endpointBudget js + 1) := by
  refine Nat.le_trans (DataRealization.vertexList_length_le _ _ _) ?_
  rw [p.wireList_length]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (p.endpointList_length_le js hj)) 1)

theorem graphEdges_length_le :
    (p.graphEdges js hj).length ≤ (5+2*n+js.length+p.circuit.gateCount) *
      (4 * p.endpointBudget js) + p.endpointBudget js := by
  refine Nat.le_trans (DataRealization.edgeList_length_le _ _ _ _) ?_
  rw [p.wireList_length]
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (p.endpointList_length_le js hj))
  · have h := p.endpointList_length_le js hj
    rw [endpointList, endpoints_length] at h
    unfold endpointBudget
    omega
end MarkProgram
end ViramelisII
