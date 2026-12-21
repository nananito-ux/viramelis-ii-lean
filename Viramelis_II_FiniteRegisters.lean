module
public import Viramelis_II_OneBroadcast

@[expose] public section
namespace ViramelisII

def boolList : List Bool := [false,true]

theorem mem_boolList (b : Bool) : b ∈ boolList := by cases b <;> decide

def listProduct {α β : Type} (as : List α) (bs : List β) : List (α × β) :=
  as.flatMap (fun a => bs.map (Prod.mk a))

theorem mem_listProduct {α β : Type} (as : List α) (bs : List β) (a : α) (b : β) :
    (a,b) ∈ listProduct as bs ↔ a ∈ as ∧ b ∈ bs := by
  simp [listProduct, and_left_comm]

theorem listProduct_length {α β : Type} (as : List α) (bs : List β) :
    (listProduct as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [listProduct]
  | cons a t ih =>
    simp only [listProduct, List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
    rw [ih, Nat.add_comm]

def labelList (n : Nat) : List (MarkLabel n) :=
  none :: (listProduct (List.ofFn (id : Fin (n+1) → Fin (n+1))) boolList).map some

theorem mem_labelList {n : Nat} (l : MarkLabel n) : l ∈ labelList n := by
  cases l with
  | none => exact List.mem_cons_self
  | some p =>
    obtain ⟨i,b⟩ := p
    have hi : i ∈ List.ofFn (id : Fin (n+1) → Fin (n+1)) := List.mem_ofFn.mpr ⟨i,rfl⟩
    have hm := (mem_listProduct _ _ i b).mpr ⟨hi,mem_boolList b⟩
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem hm)

theorem labelList_length (n : Nat) : (labelList n).length = 1+2*(n+1) := by
  simp [labelList, listProduct_length, boolList]; omega

namespace MarkProgram
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V]

def guardList (vs : List V) : List (EdgePair V) :=
  (vs.filter fun z => decide (z ≠ p.a ∧ z ≠ p.s)).map
    (fun z => ((z,p.a),(z,p.s)))

def rawRelations (vs : List V) : List (EdgePair V) :=
  p.guardList vs ++ p.circuit.constraints .a .s ++ [((p.mode,p.a),(p.out,p.a))]

theorem mem_rawRelations (vs : List V) (hv : ∀ v, v ∈ vs) (r : EdgePair V) :
    r ∈ p.rawRelations vs ↔
      (∃ z, z ≠ p.a ∧ z ≠ p.s ∧ r = ((z,p.a),(z,p.s))) ∨
      r ∈ p.circuit.constraints .a .s ∨ r = ((p.mode,p.a),(p.out,p.a)) := by
  have hg : r ∈ p.guardList vs ↔ ∃ z, z ≠ p.a ∧ z ≠ p.s ∧ r = ((z,p.a),(z,p.s)) := by
    simp only [guardList, List.mem_map, List.mem_filter, hv, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨z,⟨ha,hs⟩,he⟩
      exact ⟨z,ha,hs,he.symm⟩
    · rintro ⟨z,ha,hs,he⟩
      exact ⟨z,⟨ha,hs⟩,he.symm⟩
  simp only [rawRelations,List.mem_append,List.mem_singleton,hg,or_assoc]

def relationList (vs : List V) (hv : ∀ v, v ∈ vs) : List p.Rel :=
  (p.rawRelations vs).attach.map
    (fun r => ⟨r.val,(p.mem_rawRelations vs hv r.val).mp r.property⟩)

theorem mem_relationList (vs : List V) (hv : ∀ v, v ∈ vs) (r : p.Rel) :
    r ∈ p.relationList vs hv := by
  let w : {r // r ∈ p.rawRelations vs} :=
    ⟨r.val,(p.mem_rawRelations vs hv r.val).mpr r.property⟩
  apply List.mem_map.mpr
  exact ⟨w,List.mem_attach _ _,Subtype.ext rfl⟩

theorem relationList_length_le (vs : List V) (hv : ∀ v, v ∈ vs) :
    (p.relationList vs hv).length ≤ vs.length + (p.circuit.constraints .a .s).length + 1 := by
  rw [relationList,List.length_map,List.length_attach]
  simp only [rawRelations,guardList,List.length_append,List.length_map,List.length_cons,List.length_nil]
  have h := List.length_filter_le (fun z => decide (z ≠ p.a ∧ z ≠ p.s)) vs
  omega

def registryList (vs : List V) (hv : ∀ v, v ∈ vs) : List p.Registry :=
  p.cSite :: ((listProduct (p.relationList vs hv) boolList).map (fun r => .inr (.inl r)) ++
    (labelList n).map (fun l => .inr (.inr l)))

theorem mem_registryList (vs : List V) (hv : ∀ v, v ∈ vs) (r : p.Registry) :
    r ∈ p.registryList vs hv := by
  rcases r with ⟨⟩ | (⟨r,b⟩ | l)
  · exact List.mem_cons_self
  · have hm := (mem_listProduct _ _ r b).mpr ⟨p.mem_relationList vs hv r,mem_boolList b⟩
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hm))
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map_of_mem (mem_labelList l)))

theorem registryList_length_le (vs : List V) (hv : ∀ v, v ∈ vs) :
    (p.registryList vs hv).length ≤ 1 + 2*(vs.length + (p.circuit.constraints .a .s).length + 1) + (1+2*(n+1)) := by
  simp only [registryList,List.length_cons,List.length_append,List.length_map,listProduct_length,labelList_length,
    boolList,List.length_nil]
  have h := p.relationList_length_le vs hv
  omega

def endpoints (vs : List V) (hv : ∀ v, v ∈ vs) : List (DataRealization.Endpoint p.Registry) :=
  listProduct (listProduct (p.registryList vs hv) boolList) boolList

theorem mem_endpoints (vs : List V) (hv : ∀ v, v ∈ vs) (e : DataRealization.Endpoint p.Registry) :
    e ∈ p.endpoints vs hv := by
  obtain ⟨⟨r,b⟩,c⟩ := e
  apply (mem_listProduct _ _ _ _).mpr
  exact ⟨(mem_listProduct _ _ _ _).mpr ⟨p.mem_registryList vs hv r,mem_boolList b⟩,mem_boolList c⟩

theorem endpoints_length (vs : List V) (hv : ∀ v, v ∈ vs) :
    (p.endpoints vs hv).length = 4*(p.registryList vs hv).length := by
  simp only [endpoints,listProduct_length,boolList,List.length_cons,List.length_nil]; omega

end MarkProgram
end ViramelisII

@[expose] public section
namespace ViramelisII

def fiList (n : Nat) : List (Fin n) := List.ofFn id

theorem mem_fiList {n : Nat} (i : Fin n) : i ∈ fiList n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

namespace GenInput
def inputs (n : Nat) {J : Type} (js : List J) : List (GenInput n J) :=
  [.a,.s,.b,.mode] ++ (fiList n).map .selector ++ (fiList (n+1)).map .x ++ js.map .y

theorem mem_inputs {n : Nat} {J : Type} (js : List J) (hj : ∀ j, j ∈ js) (i : GenInput n J) :
    i ∈ inputs n js := by
  cases i <;> simp [inputs,mem_fiList,hj]

theorem inputs_length (n : Nat) {J : Type} (js : List J) :
    (inputs n js).length = 5 + 2*n + js.length := by
  simp [inputs,fiList]; omega
end GenInput

namespace MuxCircuit
def gateCount {I V : Type} : MuxCircuit I V → Nat
  | .inputs => 0
  | .gate q .. => q.gateCount+1

def wires {I V : Type} (q : MuxCircuit I V) (is : List I) : List V :=
  match q with
  | .inputs => is
  | .gate p .. => none :: (p.wires is).map some

theorem mem_wires {I V : Type} (q : MuxCircuit I V) (is : List I) (hi : ∀ i, i ∈ is) :
    ∀ v, v ∈ q.wires is := by
  induction q with
  | inputs => exact hi
  | gate q w a b ih =>
    intro v
    cases v with
    | none => exact List.mem_cons_self
    | some t => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (ih t))

theorem wires_length {I V : Type} (q : MuxCircuit I V) (is : List I) :
    (q.wires is).length = is.length + q.gateCount := by
  induction q with
  | inputs => simp [wires,gateCount]
  | gate q w a b ih => simp [wires,gateCount,ih]; omega

theorem constraints_length {I V : Type} (q : MuxCircuit I V) (a s : I) :
    (q.constraints a s).length = 2*q.gateCount := by
  induction q with
  | inputs => rfl
  | gate q w u v ih => simp [constraints,gateCount,ih]; omega
end MuxCircuit

namespace MarkProgram
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V]

def wireList (js : List J) : List V := p.circuit.wires (GenInput.inputs n js)

omit [DecidableEq V] in
theorem mem_wireList (js : List J) (hj : ∀ j, j ∈ js) : ∀ v, v ∈ p.wireList js :=
  p.circuit.mem_wires _ (GenInput.mem_inputs js hj)

omit [DecidableEq V] in
theorem wireList_length (js : List J) :
    (p.wireList js).length = 5 + 2*n + js.length + p.circuit.gateCount := by
  rw [wireList,MuxCircuit.wires_length,GenInput.inputs_length]

def endpointList (js : List J) (hj : ∀ j, j ∈ js) : List (DataRealization.Endpoint p.Registry) :=
  p.endpoints (p.wireList js) (p.mem_wireList js hj)

theorem mem_endpointList (js : List J) (hj : ∀ j, j ∈ js) (e : DataRealization.Endpoint p.Registry) :
    e ∈ p.endpointList js hj :=
  p.mem_endpoints _ _ e

/-- Linear count of the produced endpoint list in source gate count,
universal input list length, and the number of existential bits. -/
theorem endpointList_length_le (js : List J) (hj : ∀ j, j ∈ js) :
    (p.endpointList js hj).length ≤ 64 + 24*n + 8*js.length + 24*p.circuit.gateCount := by
  rw [endpointList,p.endpoints_length]
  have h := p.registryList_length_le (p.wireList js) (p.mem_wireList js hj)
  rw [p.wireList_length,p.circuit.constraints_length] at h
  omega

section
variable [DecidableEq p.Registry]
variable (js : List J) (hj : ∀ j, j ∈ js)

abbrev enumeratedCover := p.physCover (p.endpointList js hj)
abbrev enumeratedPair := p.physPair (p.endpointList js hj) (p.mem_endpointList js hj)

theorem enumerated_graph_synthesis_iff :
    (∀ x₀, x₀ ((p.enumeratedCover js hj).rep p.a) = false → ∃ b,
      FlagCover.LayerAccepted (p.enumeratedCover js hj).flags ((p.enumeratedCover js hj).rep p.a)
        (p.enumeratedPair js hj) x₀ b) ↔ ∃ x, ∀ y, phi x y = true :=
  p.graph_synthesis_iff (p.endpointList js hj) (p.mem_endpointList js hj)

theorem enumerated_one_broadcast_decoder
    (x : p.PhysicalWord (p.endpointList js hj)) (hx : x ((p.enumeratedCover js hj).rep p.a) = false) :
    let M := {u : p.PhysicalWord (p.endpointList js hj) //
      u ((p.enumeratedCover js hj).rep p.a) = false ∧ SameFlags (p.enumeratedCover js hj).flags x u}
    let b := transcriptBasis (p.enumeratedPair js hj) p.cSite p.adaptiveBasis x
    (∀ m : M, ∃ out, branchAllows (p.enumeratedPair js hj) p.cSite b m.val out) ∧
    ∃ decode : Bits p.Registry → M, ∀ m out,
      branchAllows (p.enumeratedPair js hj) p.cSite b m.val out → decode out = m :=
  p.one_broadcast_decoder (p.endpointList js hj) (p.mem_endpointList js hj) x hx

end

end MarkProgram
end ViramelisII
