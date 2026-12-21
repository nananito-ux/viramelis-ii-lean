module
public import Viramelis_II_TotalSource

@[expose] public section
namespace ViramelisII.SourceWireRanks
open SourceBits TotalSource

/-- Stable chronological wire identifier. The initial input ranks are
0,...,base-1 and gate outputs are base,base+1,... in chronological order. -/
def wireRank {I V : Type} (base : Nat) (rankInput : I → Nat) (p : MuxCircuit I V) : V → Nat :=
  match p with
  | .inputs => rankInput
  | .gate q _ _ _ => fun
    | none => base+q.gateCount
    | some w => wireRank base rankInput q w

theorem input_rank {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V) (i : I) :
    wireRank base r p (p.inputRef i) = r i := by
  induction p with
  | inputs => rfl
  | gate q w a b ih => exact ih

theorem rank_bound {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V)
    (hi : ∀ i, r i < base) : ∀ w, wireRank base r p w < base+p.gateCount := by
  induction p with
  | inputs => simpa [wireRank,MuxCircuit.gateCount] using hi
  | gate q u a b ih =>
    intro w
    cases w with
    | none => simp [wireRank,MuxCircuit.gateCount]
    | some w =>
      have h := ih w
      simp [wireRank,MuxCircuit.gateCount]
      omega

theorem rank_injective {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V)
    (hi : ∀ i, r i < base) (inj : Function.Injective r) :
    Function.Injective (wireRank base r p) := by
  induction p with
  | inputs => exact inj
  | gate q w a b ih =>
    intro v z h
    cases v <;> cases z
    · rfl
    · rename_i z
      have hz := rank_bound base r q hi z
      simp [wireRank] at h
      omega
    · rename_i v
      have hv := rank_bound base r q hi v
      simp [wireRank] at h
      omega
    · exact congrArg some (ih h)

structure NumericGate where
  output : Nat
  cond : Nat
  yes : Nat
  no : Nat
  deriving DecidableEq, Repr

def gateTable {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V) : List NumericGate :=
  match p with
  | .inputs => []
  | .gate q w a b => gateTable base r q ++
      [⟨base+q.gateCount,wireRank base r q w,wireRank base r q a,wireRank base r q b⟩]

theorem gateTable_length {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V) :
    (gateTable base r p).length = p.gateCount := by
  induction p with
  | inputs => rfl
  | gate q w a b ih => simp [gateTable,MuxCircuit.gateCount,ih]

def refRanks (base : Nat) : Nat → List Nat
  | 0 => List.range base
  | k+1 => (base+k)::refRanks base k

theorem refRanks_length (base k : Nat) : (refRanks base k).length = base+k := by
  induction k with
  | zero => simp [refRanks]
  | succ k ih => simp [refRanks,ih,Nat.add_assoc]

/-- Conversion from newest-first source reference to stable ID.
The arithmetic only uses bounded unary addition/subtraction and comparison. -/
def numericRef (base k i : Nat) : Nat :=
  if i < k then base+(k-1-i) else i-k

theorem refRanks_get (base k i : Nat) (h : i < base+k) :
    (refRanks base k)[i]? = some (numericRef base k i) := by
  induction k generalizing i with
  | zero =>
    simp [refRanks,numericRef]
    exact List.getElem?_range (by omega)
  | succ k ih =>
    cases i with
    | zero => simp [refRanks,numericRef]
    | succ i =>
      have hh : i < base+k := by omega
      rw [refRanks]
      change (refRanks base k)[i]? = _
      rw [ih i hh]
      congr 1
      unfold numericRef
      by_cases e : i < k
      · simp [e,show i+1 < k+1 by omega]; omega
      · simp [e,show ¬ i+1 < k+1 by omega]

theorem numericRef_bound (base k i : Nat) (h : i < base+k) :
    numericRef base k i < base+k := by
  unfold numericRef
  split <;> omega

theorem rank_lookup {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V)
    (refs : List V) (h : refs.map (wireRank base r p) = refRanks base p.gateCount)
    (i : Nat) (w : V) (e : refs[i]? = some w) :
    wireRank base r p w = numericRef base p.gateCount i := by
  have hh : i < refs.length := (List.getElem?_eq_some_iff.mp e).choose
  have hl := congrArg List.length h
  simp only [List.length_map,refRanks_length] at hl
  have hb : i < base+p.gateCount := by omega
  have z := congrArg (fun ws : List Nat => ws[i]?) h
  simpa [List.getElem?_map,e,refRanks_get base p.gateCount i hb] using z

def translateGates (base k : Nat) : List Gate → List NumericGate
  | [] => []
  | g::gs =>
      ⟨base+k,numericRef base k g.cond,numericRef base k g.yes,numericRef base k g.no⟩ ::
        translateGates base (k+1) gs

theorem rank_extend_refs {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V)
    (refs : List V) (h : refs.map (wireRank base r p) = refRanks base p.gateCount) (w a b : V) :
    (none::refs.map some).map (wireRank base r (.gate p w a b)) =
      refRanks base (MuxCircuit.gate p w a b).gateCount := by
  simp [wireRank,List.map_map,Function.comp_def,h,refRanks,MuxCircuit.gateCount]

/-- The numeric table describes exactly the dependent circuit produced by
the existing verified source parser. No dynamic dependent wire datatype
is needed in the eventual machine implementation. -/
theorem build_numeric {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V)
    (refs : List V) (gs : List Gate) (out : Nat)
    (hr : refs.map (wireRank base r p) = refRanks base p.gateCount)
    (q : (W : Type) × (MuxCircuit I W × W)) (h : build gs out p refs = some q) :
    gateTable base r q.2.1 = gateTable base r p ++ translateGates base p.gateCount gs ∧
    wireRank base r q.2.1 q.2.2 = numericRef base (p.gateCount+gs.length) out := by
  induction gs generalizing V with
  | nil =>
    cases e : refs[out]? with
    | none => simp [build,e] at h
    | some w =>
      simp [build,e] at h
      subst q
      simp [translateGates,rank_lookup base r p refs hr out w e]
  | cons g gs ih =>
    cases hc : refs[g.cond]? with
    | none => simp [build,hc] at h
    | some c =>
      cases ha : refs[g.yes]? with
      | none => simp [build,hc,ha] at h
      | some a =>
        cases hb : refs[g.no]? with
        | none => simp [build,hc,ha,hb] at h
        | some b =>
          have e : build gs out (.gate p c a b) (none::refs.map some) = some q := by
            simpa [build,hc,ha,hb] using h
          obtain ⟨hg,ho⟩ := ih (.gate p c a b) (none::refs.map some)
            (rank_extend_refs base r p refs hr c a b) e
          have rc := rank_lookup base r p refs hr _ _ hc
          have ra := rank_lookup base r p refs hr _ _ ha
          have rb := rank_lookup base r p refs hr _ _ hb
          constructor
          · simpa [gateTable,translateGates,MuxCircuit.gateCount,rc,ra,rb,List.append_assoc] using hg
          · simpa [MuxCircuit.gateCount,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ho

/-- Converting gate constraints to numeric endpoint pairs. -/
def rankPair {V : Type} (r : V → Nat) (x : EdgePair V) : EdgePair Nat :=
  ((r x.1.1,r x.1.2),(r x.2.1,r x.2.2))

def gateRelations (A S : Nat) (g : NumericGate) : List (EdgePair Nat) :=
  [((g.cond,A),(g.output,g.yes)), ((g.cond,S),(g.output,g.no))]

def constraintTable (A S : Nat) (gs : List NumericGate) : List (EdgePair Nat) :=
  gs.reverse.flatMap (gateRelations A S)

theorem constraintTable_agrees {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V)
    (A S : I) :
    (p.constraints A S).map (rankPair (wireRank base r p)) =
      constraintTable (r A) (r S) (gateTable base r p) := by
  induction p with
  | inputs => rfl
  | gate q w a b ih =>
    simp [MuxCircuit.constraints,wireRank,rankPair,gateTable,constraintTable,gateRelations,
      List.reverse_append,List.map_map,Function.comp_def,input_rank] at *
    exact ih

theorem shiftedFinRange (a n : Nat) :
    (List.finRange n).map (fun i => a+i.val) = List.range' a n := by
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp [List.getElem_range']

def checkInputRank {j : Nat} : Fin j ⊕ Bool → Nat
  | .inr false => 0
  | .inr true => 1
  | .inl i => 2+i.val

def fixInputRank {n j : Nat} : (Fin (n+1) ⊕ Fin j) ⊕ Bool → Nat
  | .inr false => 0
  | .inr true => 1
  | .inl (.inl i) => 2+i.val
  | .inl (.inr i) => 2+(n+1)+i.val

theorem check_refs_ranks (j : Nat) :
    (checkRefs j).map checkInputRank = List.range (2+j) := by
  simp only [checkRefs,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
    checkInputRank,universalWires]
  rw [shiftedFinRange 2 j]
  change List.range' 0 2 ++ List.range' (0+2) j = _
  rw [List.range'_append_1,List.range_eq_range']

theorem fix_refs_ranks (n j : Nat) :
    (fixRefs n j).map fixInputRank = List.range (2+(n+1)+j) := by
  simp only [fixRefs,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
    fixInputRank,universalWires]
  rw [shiftedFinRange 2 (n+1),shiftedFinRange (2+(n+1)) j]
  change List.range' 0 2 ++ (List.range' 2 (n+1) ++ List.range' (2+(n+1)) j) = _
  rw [List.range'_append_1,List.range'_append_1,List.range_eq_range']
  congr 1 <;> omega

def genRank {n j : Nat} : GenInput n (Fin j) → Nat
  | .a => 0
  | .s => 1
  | .b => 2
  | .mode => 3
  | .selector i => 4+i.val
  | .x i => 4+n+i.val
  | .y i => 4+n+(n+1)+i.val

def genBase (n j : Nat) : Nat := 4+n+(n+1)+j

theorem genRank_bound {n j : Nat} (i : GenInput n (Fin j)) : genRank i < genBase n j := by
  cases i <;> simp [genRank,genBase] <;> omega

theorem genRank_injective (n j : Nat) : Function.Injective (@genRank n j) := by
  intro v w h
  cases v <;> cases w <;> simp [genRank] at h <;> try rfl
  all_goals first | omega | congr; apply Fin.ext; omega

theorem gen_inputs_ranks (n j : Nat) :
    (GenInput.inputs n (universalWires j)).map genRank = List.range (genBase n j) := by
  simp only [GenInput.inputs,List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def,
    genRank,universalWires,genBase]
  change (([0,1,2,3] ++ (List.finRange n).map (fun i => 4+i.val)) ++
      (List.finRange (n+1)).map (fun i => 4+n+i.val)) ++
      (List.finRange j).map (fun i => 4+n+(n+1)+i.val) = _
  rw [shiftedFinRange 4 n,shiftedFinRange (4+n) (n+1),shiftedFinRange (4+n+(n+1)) j]
  rw [show [0,1,2,3] = List.range' 0 4 by rfl]
  have h1 : List.range' 0 4 ++ List.range' 4 n = List.range' 0 (4+n) := List.range'_append_1
  have h2 : List.range' 0 (4+n) ++ List.range' (4+n) (n+1) = List.range' 0 (4+n+(n+1)) := by
    simpa only [Nat.zero_add] using (List.range'_append_1 (s:=0) (m:=4+n) (n:=n+1))
  have h3 : List.range' 0 (4+n+(n+1)) ++ List.range' (4+n+(n+1)) j =
      List.range' 0 (4+n+(n+1)+j) := by
    simpa only [Nat.zero_add] using (List.range'_append_1 (s:=0) (m:=4+n+(n+1)) (n:=j))
  rw [h1,h2,h3,List.range_eq_range']

theorem wires_rank {I V : Type} (base : Nat) (r : I → Nat) (p : MuxCircuit I V)
    (xs : List I) (h : xs.map r = List.range base) :
    (p.wires xs).map (wireRank base r p) = refRanks base p.gateCount := by
  induction p with
  | inputs => exact h
  | gate q w a b ih =>
    exact rank_extend_refs base r q (q.wires xs) ih w a b

#print axioms build_numeric
#print axioms constraintTable_agrees
end ViramelisII.SourceWireRanks
