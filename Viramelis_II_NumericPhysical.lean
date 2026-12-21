module
public import Viramelis_II_NumericRegistry

@[expose] public section
namespace ViramelisII.NumericPhysical
open SourceWireRanks
open DataRealization

/-- Fixed numeric names for physical vertices and flag edges, avoiding
dependent Fin/Sigma values during concrete generation. -/
inductive VertexKind | terminal | middle | extra
  deriving DecidableEq, Repr
inductive FlagKind | left | direct | cross | right
  deriving DecidableEq, Repr

structure VertexCode where
  wire : Nat
  kind : VertexKind
  index : Nat
  deriving DecidableEq, Repr

structure FlagCode where
  wire : Nat
  kind : FlagKind
  index : Nat
  deriving DecidableEq, Repr

def encodeVertex {V : Type} {length : V → Nat} {colour : ∀ v, Fin (length v+1) → Bool}
    (r : V → Nat) : FlagPaths.Physical length colour → VertexCode
  | ⟨v,.terminal i⟩ => ⟨r v,.terminal,i.val⟩
  | ⟨v,.middle i⟩ => ⟨r v,.middle,i.val⟩
  | ⟨v,.extra i⟩ => ⟨r v,.extra,i.val.val⟩

def encodeFlag {V : Type} {length : V → Nat} {colour : ∀ v, Fin (length v+1) → Bool}
    (r : V → Nat) : FlagPaths.Flags length colour → FlagCode
  | ⟨v,.left i⟩ => ⟨r v,.left,i.val⟩
  | ⟨v,.direct i _⟩ => ⟨r v,.direct,i.val⟩
  | ⟨v,.cross i⟩ => ⟨r v,.cross,i.val.val⟩
  | ⟨v,.right i⟩ => ⟨r v,.right,i.val.val⟩

theorem vertex_wire {V : Type} {length : V → Nat} {colour : ∀ v, Fin (length v+1) → Bool}
    (r : V → Nat) (p : FlagPaths.Physical length colour) : (encodeVertex r p).wire = r p.1 := by
  obtain ⟨v,p⟩ := p
  cases p <;> rfl

theorem flag_wire {V : Type} {length : V → Nat} {colour : ∀ v, Fin (length v+1) → Bool}
    (r : V → Nat) (p : FlagPaths.Flags length colour) : (encodeFlag r p).wire = r p.1 := by
  obtain ⟨v,p⟩ := p
  cases p <;> rfl

theorem vertex_injective {V : Type} {length : V → Nat} {colour : ∀ v, Fin (length v+1) → Bool}
    (r : V → Nat) (inj : Function.Injective r) :
    Function.Injective (@encodeVertex V length colour r) := by
  intro p q eq
  have hw := congrArg VertexCode.wire eq
  simp only [vertex_wire] at hw
  obtain ⟨v,p⟩ := p
  obtain ⟨w,q⟩ := q
  have e : v = w := inj hw
  subst w
  congr 1
  cases p <;> cases q <;> simp [encodeVertex] at eq
  all_goals first
    | congr 1; exact Fin.ext eq
    | congr 1; apply Subtype.ext; exact Fin.ext eq

theorem flag_injective {V : Type} {length : V → Nat} {colour : ∀ v, Fin (length v+1) → Bool}
    (r : V → Nat) (inj : Function.Injective r) :
    Function.Injective (@encodeFlag V length colour r) := by
  intro p q eq
  have hw := congrArg FlagCode.wire eq
  simp only [flag_wire] at hw
  obtain ⟨v,p⟩ := p
  obtain ⟨w,q⟩ := q
  have e : v = w := inj hw
  subst w
  congr 1
  cases p <;> cases q <;> simp [encodeFlag] at eq
  all_goals first
    | congr 1; exact Fin.ext eq
    | congr 1; apply Subtype.ext; exact Fin.ext eq

def flagEnds (f : FlagCode) : VertexCode × VertexCode :=
  match f.kind with
  | .left => (⟨f.wire,.terminal,f.index⟩,⟨f.wire,.middle,f.index⟩)
  | .direct => (⟨f.wire,.middle,f.index⟩,⟨f.wire,.terminal,f.index+1⟩)
  | .cross => (⟨f.wire,.middle,f.index⟩,⟨f.wire,.extra,f.index⟩)
  | .right => (⟨f.wire,.extra,f.index⟩,⟨f.wire,.terminal,f.index+1⟩)

theorem flagEnds_agrees {V : Type} {length : V → Nat} {colour : ∀ v, Fin (length v+1) → Bool}
    (r : V → Nat) (f : FlagPaths.Flags length colour) :
    flagEnds (encodeFlag r f) =
      (encodeVertex r (FlagPaths.ends length colour f).1,encodeVertex r (FlagPaths.ends length colour f).2) := by
  obtain ⟨v,f⟩ := f
  cases f <;> rfl

/-- Repeated keys are kept until the old algorithm explicitly deduplicates
them. The injective numeric coding commutes with index lookup and dedup. -/
theorem idxOf_map {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (inj : Function.Injective f) (xs : List A) (a : A) :
    (xs.map f).idxOf (f a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst x; simp
    · have h' : f x ≠ f a := fun e => h (inj e)
      simp [List.idxOf_cons,h,h',ih]

theorem unique_map {A B : Type} [DecidableEq A] [DecidableEq B]
    (f : A → B) (inj : Function.Injective f) (xs : List A) :
    Indexed.unique (xs.map f) = (Indexed.unique xs).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have e : f x ∈ xs.map f ↔ x ∈ xs := by
      simp only [List.mem_map]
      constructor
      · rintro ⟨a,ha,eq⟩; exact inj eq ▸ ha
      · intro h; exact ⟨x,h,rfl⟩
    by_cases h : x ∈ xs <;> simp [Indexed.unique,e,h,ih]

def encodeEndpoint {R S : Type} (f : R → S) (e : Endpoint R) : Endpoint S :=
    ((f e.1.1,e.1.2),e.2)

theorem endpoint_injective {R S : Type} (f : R → S) (inj : Function.Injective f) :
    Function.Injective (encodeEndpoint f) := by
  intro e d eq
  rcases e with ⟨⟨r,b⟩,c⟩
  rcases d with ⟨⟨s,t⟩,u⟩
  simp [encodeEndpoint] at eq
  obtain ⟨⟨hr,hb⟩,hc⟩ := eq
  rw [inj hr,hb,hc]

section Endpoints
variable {V R S : Type} [DecidableEq V] [DecidableEq R] [DecidableEq S]
variable (r : V → Nat) (f : R → S) (vr : Function.Injective r) (rr : Function.Injective f)
variable (p : R → EdgePair V) (q : S → EdgePair Nat)
variable (agree : ∀ x, q (f x) = rankPair r (p x))
variable (all : List (Endpoint R))

include agree in
omit [DecidableEq V] [DecidableEq R] [DecidableEq S] in
theorem logicalVertex_agrees (e : Endpoint R) :
    logicalVertex q (encodeEndpoint f e) = r (logicalVertex p e) := by
  rcases e with ⟨⟨x,b⟩,c⟩
  cases b <;> cases c <;> simp [logicalVertex,logicalEdge,encodeEndpoint,agree,rankPair]

include vr agree in
omit [DecidableEq R] [DecidableEq S] in
theorem terminals_agree (v : V) :
    terminals q (all.map (encodeEndpoint f)) (r v) =
      (terminals p all v).map (encodeEndpoint f) := by
  induction all with
  | nil => rfl
  | cons e es ih =>
    have h := logicalVertex_agrees r f p q agree e
    simp only [terminals] at ih
    by_cases eq : logicalVertex p e = v
    · have eq' : logicalVertex q (encodeEndpoint f e) = r v := by rw [h,eq]
      simp [terminals,eq,eq',ih]
    · have eq' : logicalVertex q (encodeEndpoint f e) ≠ r v := fun z => eq (vr (h.symm.trans z))
      simp [terminals,eq,eq',ih]

include vr agree in
omit [DecidableEq R] [DecidableEq S] in
theorem length_agree (v : V) :
    chainLength q (all.map (encodeEndpoint f)) (r v) = chainLength p all v := by
  simp [chainLength,terminals_agree r f vr p q agree all v]

include vr agree in
omit [DecidableEq R] [DecidableEq S] in
theorem colour_agree (v : V) (i : Nat) :
    ((terminals q (all.map (encodeEndpoint f)) (r v))[i]?).elim false Prod.snd =
      ((terminals p all v)[i]?).elim false Prod.snd := by
  rw [terminals_agree r f vr p q agree all v,List.getElem?_map]
  cases e : (terminals p all v)[i]? <;> simp [encodeEndpoint]

/-- Computable numeric location of a data endpoint: its logical wire
rank and the first occurrence index in that wire's terminal list. -/
def placeCode (e : Endpoint S) (numAll : List (Endpoint S)) : VertexCode :=
  let v := logicalVertex q e
  ⟨v,.terminal,(terminals q numAll v).idxOf e⟩

include vr rr agree in
theorem place_agree (hall : ∀ e, e ∈ all) (e : Endpoint R) :
    placeCode q (encodeEndpoint f e) (all.map (encodeEndpoint f)) =
      encodeVertex r (place p all hall e) := by
  simp only [placeCode,logicalVertex_agrees r f p q agree e,place,encodeVertex]
  rw [terminals_agree r f vr p q agree all (logicalVertex p e)]
  rw [idxOf_map _ (endpoint_injective f rr)]

end Endpoints

theorem map_fiList_rank {A : Type} (n : Nat) (f : Nat → A) :
    (fiList n).map (fun i => f i.val) = (List.range n).map f := by
  have E : (fiList n).map Fin.val = List.range n := by
    simpa [fiList,List.finRange,List.range_eq_range',Function.comp_def] using shiftedFinRange 0 n
  rw [← E,List.map_map]
  rfl

theorem filterMap_transport {A B C D : Type} (xs : List A) (f : A → Option B)
    (enc : B → C) (k : A → D) (g : D → Option C)
    (h : ∀ a, (f a).map enc = g (k a)) :
    (xs.filterMap f).map enc = (xs.map k).filterMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have e := h a
    cases ea : f a <;> simp [ea] at e <;> simp [ea,← e,ih]

theorem filterMap_finRank {A C : Type} (n : Nat) (f : Fin n → Option A)
    (enc : A → C) (g : Nat → Option C)
    (h : ∀ i, (f i).map enc = g i.val) :
    ((fiList n).filterMap f).map enc = (List.range n).filterMap g := by
  rw [filterMap_transport (fiList n) f enc Fin.val g h]
  have E : (fiList n).map Fin.val = List.range n := by
    simpa [fiList,List.finRange,List.range_eq_range',Function.comp_def] using shiftedFinRange 0 n
  rw [E]

def localVertexCodes (wire len : Nat) (colour : Nat → Bool) : List VertexCode :=
  ((List.range (len+1)).map fun i => ⟨wire,.terminal,i⟩) ++
  ((List.range len).map fun i => ⟨wire,.middle,i⟩) ++
  ((List.range len).filterMap fun i =>
    if colour i = colour (i+1) then none else some ⟨wire,.extra,i⟩)

def localFlagCodes (wire len : Nat) (colour : Nat → Bool) : List FlagCode :=
  ((List.range len).map fun i => ⟨wire,.left,i⟩) ++
  ((List.range len).filterMap fun i =>
    if colour i = colour (i+1) then some ⟨wire,.direct,i⟩ else none) ++
  ((List.range len).filterMap fun i =>
    if colour i = colour (i+1) then none else some ⟨wire,.cross,i⟩) ++
  ((List.range len).filterMap fun i =>
    if colour i = colour (i+1) then none else some ⟨wire,.right,i⟩)

theorem local_vertices_agree {V : Type} (len : V → Nat) (shade : ∀ v, Fin (len v+1) → Bool)
    (r : V → Nat) (v : V) (col : Nat → Bool) (hc : ∀ i, shade v i = col i.val) :
    (FlagPaths.localVertices len shade v).map (fun p => encodeVertex r ⟨v,p⟩) =
      localVertexCodes (r v) (len v) col := by
  simp only [FlagPaths.localVertices,localVertexCodes,List.map_append,List.map_map,Function.comp_def,encodeVertex]
  rw [map_fiList_rank, map_fiList_rank]
  congr 1
  apply filterMap_finRank
  intro i
  have h₁ := hc i.castSucc
  have h₂ := hc i.succ
  by_cases e : shade v i.castSucc = shade v i.succ
  · have eq : col i.val = col (i.val+1) := h₁.symm.trans (e.trans h₂)
    simp [e,eq]
  · have eq : col i.val ≠ col (i.val+1) := fun z => e (h₁.trans (z.trans h₂.symm))
    simp [e,eq]

theorem local_flags_agree {V : Type} (len : V → Nat) (shade : ∀ v, Fin (len v+1) → Bool)
    (r : V → Nat) (v : V) (col : Nat → Bool) (hc : ∀ i, shade v i = col i.val) :
    (FlagPaths.localFlags len shade v).map (fun p => encodeFlag r ⟨v,p⟩) =
      localFlagCodes (r v) (len v) col := by
  simp only [FlagPaths.localFlags,localFlagCodes,List.map_append,List.map_map,Function.comp_def,encodeFlag]
  rw [map_fiList_rank]
  -- Each dependent flag variant is exactly one filtered numeric index.
  have hd : ((fiList (len v)).filterMap fun i =>
        if h : shade v i.castSucc = shade v i.succ then some (FlagPaths.LocalFlag.direct i h) else none).map
        (fun p => encodeFlag r ⟨v,p⟩) =
      (List.range (len v)).filterMap (fun i =>
        if col i = col (i+1) then some ⟨r v,.direct,i⟩ else none) := by
    apply filterMap_finRank
    intro i
    have h₁ := hc i.castSucc
    have h₂ := hc i.succ
    by_cases e : shade v i.castSucc = shade v i.succ
    · have eq : col i.val = col (i.val+1) := h₁.symm.trans (e.trans h₂)
      simp [e,eq,encodeFlag]
    · have eq : col i.val ≠ col (i.val+1) := fun z => e (h₁.trans (z.trans h₂.symm))
      simp [e,eq]
  have hx : ((fiList (len v)).filterMap fun i =>
        if h : shade v i.castSucc = shade v i.succ then none else some (FlagPaths.LocalFlag.cross ⟨i,h⟩)).map
        (fun p => encodeFlag r ⟨v,p⟩) =
      (List.range (len v)).filterMap (fun i =>
        if col i = col (i+1) then none else some ⟨r v,.cross,i⟩) := by
    apply filterMap_finRank
    intro i
    have h₁ := hc i.castSucc
    have h₂ := hc i.succ
    by_cases e : shade v i.castSucc = shade v i.succ
    · have eq : col i.val = col (i.val+1) := h₁.symm.trans (e.trans h₂)
      simp [e,eq]
    · have eq : col i.val ≠ col (i.val+1) := fun z => e (h₁.trans (z.trans h₂.symm))
      simp [e,eq,encodeFlag]
  have hy : ((fiList (len v)).filterMap fun i =>
        if h : shade v i.castSucc = shade v i.succ then none else some (FlagPaths.LocalFlag.right ⟨i,h⟩)).map
        (fun p => encodeFlag r ⟨v,p⟩) =
      (List.range (len v)).filterMap (fun i =>
        if col i = col (i+1) then none else some ⟨r v,.right,i⟩) := by
    apply filterMap_finRank
    intro i
    have h₁ := hc i.castSucc
    have h₂ := hc i.succ
    by_cases e : shade v i.castSucc = shade v i.succ
    · have eq : col i.val = col (i.val+1) := h₁.symm.trans (e.trans h₂)
      simp [e,eq]
    · have eq : col i.val ≠ col (i.val+1) := fun z => e (h₁.trans (z.trans h₂.symm))
      simp [e,eq,encodeFlag]
  simp only [encodeFlag,FlagPaths.Opp] at hd hx hy ⊢
  rw [hd,hx,hy]

def numericColour {S : Type} (q : S → EdgePair Nat) (all : List (Endpoint S)) (v i : Nat) : Bool :=
    ((terminals q all v)[i]?).elim false Prod.snd

def numericVertices {S : Type} (q : S → EdgePair Nat) (all : List (Endpoint S)) (vs : List Nat) :
    List VertexCode :=
  vs.flatMap fun v => localVertexCodes v (chainLength q all v) (numericColour q all v)

def numericFlags {S : Type} (q : S → EdgePair Nat) (all : List (Endpoint S)) (vs : List Nat) :
    List FlagCode :=
  vs.flatMap fun v => localFlagCodes v (chainLength q all v) (numericColour q all v)

section Lists
variable {V R S : Type} [DecidableEq V]
variable (r : V → Nat) (f : R → S) (vr : Function.Injective r)
variable (p : R → EdgePair V) (q : S → EdgePair Nat)
variable (agree : ∀ x, q (f x) = rankPair r (p x))
variable (all : List (Endpoint R))

include vr agree in
theorem vertices_agree (vs : List V) :
    (FlagPaths.vertexList (chainLength p all) (terminalColour p all) vs).map (encodeVertex r) =
    numericVertices q (all.map (encodeEndpoint f)) (vs.map r) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [FlagPaths.vertexList,numericVertices,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,List.map_cons] at *
    rw [ih]
    congr 1
    rw [length_agree r f vr p q agree all v]
    apply local_vertices_agree
    intro i
    exact (colour_agree r f vr p q agree all v i.val).symm

include vr agree in
theorem flags_agree (vs : List V) :
    (FlagPaths.flagList (chainLength p all) (terminalColour p all) vs).map (encodeFlag r) =
    numericFlags q (all.map (encodeEndpoint f)) (vs.map r) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [FlagPaths.flagList,numericFlags,List.flatMap_cons,List.map_append,List.map_map,Function.comp_def,List.map_cons] at *
    rw [ih]
    congr 1
    rw [length_agree r f vr p q agree all v]
    apply local_flags_agree
    intro i
    exact (colour_agree r f vr p q agree all v i.val).symm
end Lists

/-- The nondependent final serialization: rank physical vertices by
their positions in the deduplicated numeric vertex list, then emit the
unary graph tokens in the original row order. -/
def serializeTokens {P F R : Type} [DecidableEq P]
    (vs : List P) (fs : List F) (rs : List R) (root : P)
    (ends : F → P × P) (reg : R → EdgePair P) (setting : R → Bool) : List Nat :=
  [vs.length,vs.idxOf root,fs.length] ++
    fs.flatMap (fun f => [vs.idxOf (ends f).1,vs.idxOf (ends f).2]) ++
    rs.flatMap (fun r => [vs.idxOf (reg r).1.1,vs.idxOf (reg r).1.2,
      vs.idxOf (reg r).2.1,vs.idxOf (reg r).2.2,BitLanguage.bitToken (setting r)])

theorem serializeTokens_agree {P F R P' F' R' : Type} [DecidableEq P] [DecidableEq P']
    (vt : Indexed.Table P) (fs : List F) (rs : List R) (root : P)
    (ends : F → P × P) (reg : R → EdgePair P) (setting : R → Bool)
    (vp : P → P') (vf : F → F') (vr : R → R') (inj : Function.Injective vp)
    (ends' : F' → P' × P') (reg' : R' → EdgePair P') (setting' : R' → Bool)
    (he : ∀ f, ends' (vf f) = (vp (ends f).1,vp (ends f).2))
    (hr : ∀ r, reg' (vr r) = ((vp (reg r).1.1,vp (reg r).1.2),(vp (reg r).2.1,vp (reg r).2.2)))
    (hs : ∀ r, setting' (vr r) = setting r) :
    BitLanguage.graphTokens (GraphNumbering.serialize vt fs rs root ends reg setting) =
      serializeTokens (vt.entries.map vp) (fs.map vf) (rs.map vr) (vp root) ends' reg' setting' := by
  simp [BitLanguage.graphTokens,GraphNumbering.serialize,BitLanguage.flagTokens,BitLanguage.rowTokens,
    GraphNumbering.pair,GraphNumbering.edgePair,Indexed.Table.write,Indexed.encode,
    serializeTokens,List.flatMap_map,Function.comp_def,he,hr,hs,idxOf_map vp inj]

#print axioms vertices_agree
#print axioms flags_agree
#print axioms serializeTokens_agree
#print axioms local_vertices_agree
#print axioms local_flags_agree
#print axioms vertex_injective
#print axioms flag_injective
#print axioms unique_map
#print axioms terminals_agree
#print axioms place_agree
end ViramelisII.NumericPhysical
