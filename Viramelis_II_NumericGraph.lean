module
public import Viramelis_II_NumericPhysical
public import Viramelis_II_NumericExpression

@[expose] public section
namespace ViramelisII.NumericGraph
open SourceWireRanks NumericPhysical
open DataRealization

def endpoints (rs : List NumericRegistry.Code) : List (Endpoint NumericRegistry.Code) :=
  listProduct (listProduct rs boolList) boolList

theorem endpoints_map {R S : Type} (rs : List R) (f : R → S) :
    (listProduct (listProduct rs boolList) boolList).map (encodeEndpoint f) =
      listProduct (listProduct (rs.map f) boolList) boolList := by
  rw [← NumericRegistry.map_product rs boolList f,
    ← NumericRegistry.map_product (listProduct rs boolList) boolList (fun q => (f q.1,q.2))]
  simp [encodeEndpoint]

def physicalRegister (p : NumericRegistry.Code → EdgePair Nat)
    (all : List (Endpoint NumericRegistry.Code)) (r : NumericRegistry.Code) : EdgePair VertexCode :=
  ((placeCode p ((r,false),false) all,placeCode p ((r,false),true) all),
   (placeCode p ((r,true),false) all,placeCode p ((r,true),true) all))

theorem physicalRegister_agree {V R : Type} [DecidableEq V] [DecidableEq R]
    (r : V → Nat) (f : R → NumericRegistry.Code)
    (vi : Function.Injective r) (ri : Function.Injective f)
    (p : R → EdgePair V) (q : NumericRegistry.Code → EdgePair Nat)
    (agree : ∀ a, q (f a) = rankPair r (p a))
    (all : List (Endpoint R)) (hall : ∀ e, e ∈ all) (a : R) :
    physicalRegister q (all.map (encodeEndpoint f)) (f a) =
      ((encodeVertex r (DataRealization.physicalRegister p all hall a).1.1,
        encodeVertex r (DataRealization.physicalRegister p all hall a).1.2),
       (encodeVertex r (DataRealization.physicalRegister p all hall a).2.1,
        encodeVertex r (DataRealization.physicalRegister p all hall a).2.2)) := by
  simp only [physicalRegister,DataRealization.physicalRegister,DataRealization.physicalEdge]
  have h (b c : Bool) := place_agree r f vi ri p q agree all hall ((a,b),c)
  simp only [encodeEndpoint] at h
  rw [h,h,h,h]

/-- The CHECK setting bit attached to each distinct register code.
For FIX the prescribed settings are all false. -/
def stored (check : Bool) : NumericRegistry.Code → Bool
  | .control => false
  | .relation _ b => check && b
  | .mark none => false
  | .mark (some (_,b)) => check && b

def tokens (n : Nat) (vs : List Nat) (gs : List NumericGate) (out : Nat)
    (marks : Option (Nat × Bool) → Nat) (check : Bool) : List Nat :=
  let rs := NumericRegistry.registry n (NumericRegistry.rawRelations vs gs 0 1 3 out)
  let all := endpoints rs
  let pair := NumericRegistry.pair 0 2 marks
  serializeTokens (Indexed.unique (numericVertices pair all vs))
    (Indexed.unique (numericFlags pair all vs)) (Indexed.unique rs)
    ⟨0,.terminal,0⟩ flagEnds (physicalRegister pair all) (stored check)

theorem graph_tokens_agree {n j : Nat} {V : Type}
    {phi : (Fin (n+1) → Bool) → (Fin j → Bool) → Bool}
    (p : MarkProgram n (Fin j) V phi) [DecidableEq V] [DecidableEq p.Registry]
    (marks : Option (Nat × Bool) → Nat)
    (hm : ∀ l, marks (NumericRegistry.markCode l) = wireRank (genBase n j) genRank p.circuit (p.mark l))
    (setting : p.Registry → Bool) (check : Bool)
    (hs : ∀ a, stored check (NumericRegistry.encode p (wireRank (genBase n j) genRank p.circuit) a) = setting a) :
    BitLanguage.graphTokens (p.numberedGraph (SourceBits.universalWires j) SourceBits.universalWires_mem setting) =
      tokens n (refRanks (genBase n j) p.circuit.gateCount)
        (gateTable (genBase n j) genRank p.circuit)
        (wireRank (genBase n j) genRank p.circuit p.out) marks check := by
  let r := wireRank (genBase n j) genRank p.circuit
  let f := NumericRegistry.encode p r
  let js := SourceBits.universalWires j
  let hj : ∀ i, i ∈ js := SourceBits.universalWires_mem
  let vs := p.wireList js
  let hv := p.mem_wireList js hj
  let rs := p.registryList vs hv
  let all := p.endpointList js hj
  let q := NumericRegistry.pair 0 2 marks
  have vi : Function.Injective r := rank_injective _ _ _ genRank_bound (genRank_injective n j)
  have ri : Function.Injective f := NumericRegistry.encode_injective p r vi
  have ha : r p.a = 0 := input_rank _ _ _ _
  have hb : r p.b = 2 := input_rank _ _ _ _
  have hr : ∀ a, q (f a) = rankPair r (p.pair a) := by
    intro a
    dsimp [q,f]
    rw [← ha,← hb]
    exact NumericRegistry.pair_agrees p r marks hm a
  have hw : vs.map r = refRanks (genBase n j) p.circuit.gateCount :=
    wires_rank _ _ _ _ (gen_inputs_ranks n j)
  let rs' := NumericRegistry.registry n (NumericRegistry.rawRelations (vs.map r)
    (gateTable (genBase n j) genRank p.circuit) 0 1 3 (r p.out))
  have hrs : rs.map f = rs' := by
    dsimp [rs,f,rs']
    rw [NumericRegistry.registry_agrees p vs hv r]
    rw [NumericRegistry.rawRelations_agrees p (genBase n j) genRank vi vs]
    rfl
  have hall : all.map (encodeEndpoint f) = endpoints rs' := by
    change (listProduct (listProduct rs boolList) boolList).map (encodeEndpoint f) = _
    rw [endpoints_map,hrs]
    rfl
  have hvs : (p.vertexNumbers js hj).entries.map (encodeVertex r) =
      Indexed.unique (numericVertices q (endpoints rs') (vs.map r)) := by
    change (Indexed.unique (FlagPaths.vertexList (chainLength p.pair all)
      (terminalColour p.pair all) vs)).map (encodeVertex r) = _
    rw [← unique_map _ (vertex_injective r vi), vertices_agree r f vi p.pair q hr all vs,hall]
  have hfs : (p.flagNumbers js hj).entries.map (encodeFlag r) =
      Indexed.unique (numericFlags q (endpoints rs') (vs.map r)) := by
    change (Indexed.unique (FlagPaths.flagList (chainLength p.pair all)
      (terminalColour p.pair all) vs)).map (encodeFlag r) = _
    rw [← unique_map _ (flag_injective r vi),flags_agree r f vi p.pair q hr all vs,hall]
  have hregs : (p.registerNumbers js hj).entries.map f = Indexed.unique rs' := by
    change (Indexed.unique rs).map f = _
    rw [← unique_map f ri,hrs]
  have hroot : encodeVertex r ((p.enumeratedCover js hj).rep p.a) = ⟨0,.terminal,0⟩ := by
    change VertexCode.mk (r p.a) .terminal 0 = _
    rw [ha]
  have hp (a : p.Registry) : physicalRegister q (endpoints rs') (f a) =
      ((encodeVertex r (p.enumeratedPair js hj a).1.1,encodeVertex r (p.enumeratedPair js hj a).1.2),
       (encodeVertex r (p.enumeratedPair js hj a).2.1,encodeVertex r (p.enumeratedPair js hj a).2.2)) := by
    rw [← hall]
    exact physicalRegister_agree r f vi ri p.pair q hr all (p.mem_endpointList js hj) a
  have H := serializeTokens_agree (p.vertexNumbers js hj) (p.flagNumbers js hj).entries
    (p.registerNumbers js hj).entries ((p.enumeratedCover js hj).rep p.a)
    (p.enumeratedCover js hj).flags (p.enumeratedPair js hj) setting
    (encodeVertex r) (encodeFlag r) f (vertex_injective r vi)
    flagEnds (physicalRegister q (endpoints rs')) (stored check)
    (flagEnds_agrees r) hp hs
  rw [hvs,hfs,hregs,hroot] at H
  change _ = _ at H
  unfold tokens
  change _ = serializeTokens (Indexed.unique (numericVertices q (endpoints rs') _))
    (Indexed.unique (numericFlags q (endpoints rs') _)) (Indexed.unique rs')
    ⟨0,.terminal,0⟩ flagEnds (physicalRegister q (endpoints rs')) (stored check) at H
  rw [hw] at H
  -- unfold the local abbreviations to express the same lists in the goal
  simpa only [MarkProgram.numberedGraph,rs',hw] using H

#print axioms graph_tokens_agree
end ViramelisII.NumericGraph
