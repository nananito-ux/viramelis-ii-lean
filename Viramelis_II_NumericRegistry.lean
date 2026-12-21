module
public import Viramelis_II_SourceWireRanks

@[expose] public section
namespace ViramelisII.NumericRegistry
open SourceWireRanks

/-- Distinguish the control site, both copies of each relation, and
marked labels even when their endpoint pairs happen to coincide. -/
inductive Code
  | control
  | relation (r : EdgePair Nat) (copy : Bool)
  | mark (l : Option (Nat × Bool))
  deriving DecidableEq, Repr

def markCode {n : Nat} : MarkLabel n → Option (Nat × Bool)
  | none => none
  | some (i,b) => some (i.val,b)

theorem markCode_injective (n : Nat) : Function.Injective (@markCode n) := by
  intro u v e
  cases u with
  | none => cases v <;> simp_all [markCode]
  | some u =>
    cases v with
    | none => simp [markCode] at e
    | some v =>
      obtain ⟨i,b⟩ := u
      obtain ⟨j,c⟩ := v
      simp [markCode] at e
      obtain ⟨hi,hb⟩ := e
      subst c
      have h : i = j := Fin.ext hi
      subst j
      rfl

theorem rankPair_injective {V : Type} (r : V → Nat) (inj : Function.Injective r) :
    Function.Injective (rankPair r) := by
  intro u v e
  rcases u with ⟨⟨a,b⟩,⟨c,d⟩⟩
  rcases v with ⟨⟨w,x⟩,⟨y,z⟩⟩
  simp [rankPair] at e
  obtain ⟨⟨ha,hb⟩,hc,hd⟩ := e
  rw [inj ha,inj hb,inj hc,inj hd]

def encode {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J V phi) (r : V → Nat) : p.Registry → Code
  | .inl _ => .control
  | .inr (.inl (rel,b)) => .relation (rankPair r rel.val) b
  | .inr (.inr l) => .mark (markCode l)

theorem encode_injective {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J V phi) (r : V → Nat) (inj : Function.Injective r) :
    Function.Injective (encode p r) := by
  intro a b e
  rcases a with ⟨⟩ | (⟨u,i⟩ | u) <;> rcases b with ⟨⟩ | (⟨v,j⟩ | v) <;>
    simp [encode] at e ⊢
  · obtain ⟨h,hb⟩ := e
    exact ⟨Subtype.ext (rankPair_injective r inj h),hb⟩
  · exact markCode_injective n e

def guards (vs : List Nat) (A S : Nat) : List (EdgePair Nat) :=
  (vs.filter fun z => decide (z ≠ A ∧ z ≠ S)).map
    (fun z => ((z,A),(z,S)))

def rawRelations (vs : List Nat) (gs : List NumericGate) (A S M out : Nat) : List (EdgePair Nat) :=
  guards vs A S ++ constraintTable A S gs ++ [((M,A),(out,A))]

def labels (n : Nat) : List (Option (Nat × Bool)) :=
  none :: (listProduct (List.range (n+1)) boolList).map some

def registry (n : Nat) (rels : List (EdgePair Nat)) : List Code :=
  .control :: ((listProduct rels boolList).map (fun q => .relation q.1 q.2) ++
    (labels n).map Code.mark)

theorem guardList_agrees {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J V phi) [DecidableEq V] (r : V → Nat) (inj : Function.Injective r)
    (vs : List V) :
    (p.guardList vs).map (rankPair r) = guards (vs.map r) (r p.a) (r p.s) := by
  induction vs with
  | nil => rfl
  | cons z zs ih =>
    have e₁ : r z ≠ r p.a ↔ z ≠ p.a := by
      exact not_congr ⟨fun h => inj h,congrArg r⟩
    have e₂ : r z ≠ r p.s ↔ z ≠ p.s := by
      exact not_congr ⟨fun h => inj h,congrArg r⟩
    simp only [MarkProgram.guardList,guards,List.map_cons,List.filter_cons,decide_eq_true_eq,e₁,e₂]
    split <;> simp_all [rankPair,MarkProgram.guardList,guards]

theorem rawRelations_agrees {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J V phi) [DecidableEq V] (base : Nat) (r : GenInput n J → Nat)
    (inj : Function.Injective (wireRank base r p.circuit)) (vs : List V) :
    (p.rawRelations vs).map (rankPair (wireRank base r p.circuit)) =
    rawRelations (vs.map (wireRank base r p.circuit)) (gateTable base r p.circuit)
      (r .a) (r .s) (r .mode) (wireRank base r p.circuit p.out) := by
  simp only [MarkProgram.rawRelations,rawRelations,List.map_append,List.map_cons,List.map_nil]
  rw [guardList_agrees p _ inj, constraintTable_agrees base r p.circuit]
  simp [MarkProgram.a,MarkProgram.s,MarkProgram.mode,input_rank,rankPair]

theorem relationList_map {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J V phi) [DecidableEq V] (vs : List V) (hv : ∀ v, v ∈ vs)
    (r : V → Nat) :
    (p.relationList vs hv).map (fun q => rankPair r q.val) = (p.rawRelations vs).map (rankPair r) := by
  simp [MarkProgram.relationList,List.map_map,Function.comp_def]

theorem map_product {A B C : Type} (xs : List A) (ys : List B) (f : A → C) :
    (listProduct xs ys).map (fun q => (f q.1,q.2)) = listProduct (xs.map f) ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [listProduct,List.map_append,List.map_map,Function.comp_def] at *
    exact ih

theorem labels_agree (n : Nat) : (labelList n).map markCode = labels n := by
  have E := map_product (fiList (n+1)) boolList (fun i => i.val)
  have f : (fiList (n+1)).map Fin.val = List.range (n+1) := by
    have h := shiftedFinRange 0 (n+1)
    simpa [fiList,List.finRange,List.range_eq_range'] using h
  simp only [labelList,labels,List.map_cons,markCode,List.map_map,Function.comp_def]
  change none :: ((listProduct (fiList (n+1)) boolList).map (fun q => some (q.1.val,q.2))) = _
  rw [show (listProduct (fiList (n+1)) boolList).map (fun q => some (q.1.val,q.2)) =
      ((listProduct (fiList (n+1)) boolList).map (fun q => (q.1.val,q.2))).map some by
        simp [List.map_map,Function.comp_def], E,f]

theorem registry_agrees {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J V phi) [DecidableEq V] (vs : List V) (hv : ∀ v, v ∈ vs)
    (r : V → Nat) :
    (p.registryList vs hv).map (encode p r) =
      registry n ((p.rawRelations vs).map (rankPair r)) := by
  simp only [MarkProgram.registryList,registry,List.map_cons,List.map_append,List.map_map,
    Function.comp_def,MarkProgram.cSite,encode]
  have E := map_product (p.relationList vs hv) boolList (fun q => rankPair r q.val)
  have e₁ : ((listProduct (p.relationList vs hv) boolList).map
      (fun q => Code.relation (rankPair r q.1.val) q.2)) =
      (listProduct ((p.rawRelations vs).map (rankPair r)) boolList).map (fun q => Code.relation q.1 q.2) := by
    rw [← relationList_map p vs hv r,← E,List.map_map]
    rfl
  have e₂ : (labelList n).map (fun l => Code.mark (markCode l)) = (labels n).map Code.mark := by
    rw [← labels_agree,List.map_map]
    rfl
  rw [e₁,e₂]

def pair (A B : Nat) (marks : Option (Nat × Bool) → Nat) : Code → EdgePair Nat
  | .control => ((A,B),(A,B))
  | .relation r _ => r
  | .mark l => ((A,marks l),(B,marks l))

theorem pair_agrees {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
    (p : MarkProgram n J V phi) (r : V → Nat) (marks : Option (Nat × Bool) → Nat)
    (h : ∀ l, marks (markCode l) = r (p.mark l)) (q : p.Registry) :
    pair (r p.a) (r p.b) marks (encode p r q) = rankPair r (p.pair q) := by
  rcases q with ⟨⟩ | (⟨rel,b⟩ | l)
  · rfl
  · rfl
  · simp [pair,encode,MarkProgram.pair,labelReg,rankPair,h]

#print axioms encode_injective
#print axioms rawRelations_agrees
#print axioms registry_agrees
#print axioms pair_agrees
end ViramelisII.NumericRegistry
