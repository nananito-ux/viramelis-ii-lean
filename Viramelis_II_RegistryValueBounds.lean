module
public import Viramelis_II_LayoutSizeSpec

@[expose] public section
namespace ViramelisII.RegistryValueBounds
open NumericRegistry NumericPhysical RecordEncoding LayoutSizeSpec
open SourceWireRanks
open DataRealization (Endpoint logicalVertex logicalEdge)

def pairBound (B : Nat) (p : EdgePair Nat) : Prop :=
  p.1.1≤B ∧ p.1.2≤B ∧ p.2.1≤B ∧ p.2.2≤B
def gateBound (B : Nat) (g : NumericGate) : Prop :=
  g.output≤B ∧ g.cond≤B ∧ g.yes≤B ∧ g.no≤B

theorem raw_bound (ws : List Nat) (gs : List NumericGate) (A S M out B : Nat)
    (hw : ∀ w∈ws,w≤B) (hg : ∀ g∈gs,gateBound B g)
    (ha : A≤B) (hs : S≤B) (hm : M≤B) (ho : out≤B)
    (p : EdgePair Nat) (hp : p∈rawRelations ws gs A S M out) : pairBound B p := by
  simp only [rawRelations,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with (hp|hp)|rfl
  · obtain ⟨w,hw',rfl⟩ := List.mem_map.mp hp
    have H := hw w (List.mem_filter.mp hw').1
    exact ⟨H,ha,H,hs⟩
  · obtain ⟨g,hg',hp⟩ := List.mem_flatMap.mp hp
    have H := hg g (by simpa using hg')
    simp [gateRelations] at hp
    rcases hp with rfl|rfl
    · exact ⟨H.2.1,ha,H.1,H.2.2.1⟩
    · exact ⟨H.2.1,hs,H.1,H.2.2.2⟩
  · exact ⟨hm,ha,ho,ha⟩
theorem label_bound (n : Nat) (l : Option (Nat×Bool)) (hl : l∈labels n) :
    ∀ i b,l=some (i,b)→i≤n := by
  intro i b he
  subst l
  simp only [labels,List.mem_cons,Option.some_ne_none,false_or,List.mem_map] at hl
  obtain ⟨⟨j,c⟩,hj,e⟩ := hl
  have H := (mem_listProduct _ _ _ _).mp hj
  have hi := List.mem_range.mp H.1
  simp at e
  omega

theorem registry_field_bound (n : Nat) (rels : List (EdgePair Nat)) (B : Nat)
    (hb : 3≤B) (hn : n≤B) (hr : ∀ r∈rels,pairBound B r)
    (r : Code) (h : r∈registry n rels) :
    ∀ a∈registryFields r,a≤B := by
  simp only [registry,List.mem_cons,List.mem_append,List.mem_map] at h
  rcases h with rfl|⟨⟨p,b⟩,hp,rfl⟩|⟨l,hl,rfl⟩
  · intro a ha; simp [registryFields] at ha; subst a; omega
  · rcases p with ⟨⟨a,c⟩,⟨d,e⟩⟩
    have H := hr _ ((mem_listProduct _ _ _ _).mp hp).1
    rcases H with ⟨ha,hc,hd,he⟩
    intro x hx
    simp [registryFields] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · exact ha
    · exact hc
    · exact hd
    · exact he
    · cases b <;> simp [bitField] <;> omega
  · cases l with
    | none => intro a ha; simp [registryFields] at ha; rcases ha with rfl|rfl <;> omega
    | some l =>
      obtain ⟨i,b⟩ := l
      have H := label_bound n (some (i,b)) hl i b rfl
      intro a ha; simp [registryFields] at ha
      rcases ha with rfl|rfl|rfl|rfl
      · omega
      · omega
      · cases b <;> simp [bitField] <;> omega
      · omega

theorem registry_pair_bound (n : Nat) (rels : List (EdgePair Nat)) (A C B : Nat)
    (marks : Option (Nat×Bool)→Nat) (ha : A≤B) (hc : C≤B)
    (hr : ∀ r∈rels,pairBound B r) (hm : ∀ l∈labels n,marks l≤B)
    (r : Code) (h : r∈registry n rels) : pairBound B (pair A C marks r) := by
  simp only [registry,List.mem_cons,List.mem_append,List.mem_map] at h
  rcases h with rfl|⟨⟨p,b⟩,hp,rfl⟩|⟨l,hl,rfl⟩
  · exact ⟨ha,hc,ha,hc⟩
  · exact hr p ((mem_listProduct _ _ _ _).mp hp).1
  · exact ⟨ha,hm l hl,hc,hm l hl⟩

theorem endpoint_logical_bound (rs : List Code) (q : Code→EdgePair Nat) (B : Nat)
    (hr : ∀ r∈rs,pairBound B (q r)) (e : Endpoint Code) (he : e∈NumericGraph.endpoints rs) :
    logicalVertex q e≤B := by
  rcases e with ⟨⟨r,b⟩,c⟩
  have H := hr r ((mem_listProduct _ _ _ _).mp ((mem_listProduct _ _ _ _).mp he).1).1
  cases b <;> cases c <;> first | exact H.1 | exact H.2.1 | exact H.2.2.1 | exact H.2.2.2

theorem endpoint_fields_origin (rs : List Code) (e : Endpoint Code) (he : e∈NumericGraph.endpoints rs) :
    e.1.1∈rs := by
  rcases e with ⟨⟨r,b⟩,c⟩
  exact ((mem_listProduct _ _ _ _).mp ((mem_listProduct _ _ _ _).mp he).1).1

theorem ref_rank_bound (base k w : Nat) (h : w∈refRanks base k) : w<base+k := by
  induction k with
  | zero => simpa [refRanks] using h
  | succ k ih =>
    simp [refRanks] at h
    rcases h with rfl|h
    · omega
    · have H := ih h
      omega

#print axioms raw_bound
#print axioms registry_field_bound
#print axioms registry_pair_bound
#print axioms endpoint_logical_bound
#print axioms endpoint_fields_origin
#print axioms ref_rank_bound
end ViramelisII.RegistryValueBounds
