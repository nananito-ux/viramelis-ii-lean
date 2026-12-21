module
public import Viramelis_II_NumericMarksDirect
public import Viramelis_II_RegistryValueBounds

@[expose] public section
namespace ViramelisII.MarkValueBounds
open NumericMarksDirect SourceWireRanks NumericExpression RegistryValueBounds

theorem gate_mono {B C : Nat} (h : B≤C) (g : NumericGate) (hg : gateBound B g) : gateBound C g := by
  rcases hg with ⟨a,b,c,d⟩
  exact ⟨Nat.le_trans a h,Nat.le_trans b h,Nat.le_trans c h,Nat.le_trans d h⟩

theorem selector_bound (n start i next : Nat) (h : start+n≤next) (h1 : 1≤next) :
    (∀ g∈(selector n start i next).gates,gateBound (selector n start i next).next g) ∧
    (selector n start i next).out≤(selector n start i next).next := by
  have hd : depth n i≤n := Nat.min_le_right _ _
  constructor
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    have H := List.mem_range.mp hj
    by_cases hz : j=0
    · subst j; by_cases hi : i<n <;> simp [selectorRow,gateBound,selector,hi] <;> omega
    · simp [selectorRow,gateBound,selector,hz]; omega
  · unfold selector
    dsimp
    split <;> omega

theorem mark_bound (n i : Nat) (b : Bool) (next : Nat)
    (hi : i≤n) (hn : 5+2*n≤next) :
    (∀ g∈(mark n i b next).gates,gateBound (mark n i b next).next g) ∧
    (mark n i b next).out≤(mark n i b next).next ∧ next≤(mark n i b next).next := by
  have H := selector_bound n 4 i next (by omega) (by omega)
  have I := selector_bound n 4 i (next+1) (by omega) (by omega)
  have D := mark_count n i b next
  constructor
  · intro g hg
    cases b
    · simp [mark,List.mem_append] at hg
      rcases hg with rfl|hg|rfl
      · unfold gateBound mark selector; simp; omega
      · have E := I.1 g hg
        apply gate_mono _ g E
        simp [mark]
      · simp [mark,gateBound]
        have e := I.2
        simp only [selector] at e
        by_cases hz : depth n i=0 <;> simp [selector,hz] at e ⊢ <;> omega
    · simp [mark,List.mem_append] at hg
      rcases hg with hg|rfl
      · have E := H.1 g hg
        apply gate_mono _ g E
        simp [mark]
      · simp [mark,gateBound]
        have e := H.2
        simp only [selector] at e
        by_cases hz : depth n i=0 <;> simp [selector,hz] at e ⊢ <;> omega
  · constructor
    · cases b <;> simp [mark]
    · omega

theorem bank_bound (n : Nat) (b : Bool) (count i next : Nat)
    (hi : i+count≤n+1) (hn : 5+2*n≤next) :
    (∀ g∈(bank n b count i next).1,gateBound (bank n b count i next).2.2 g) ∧
    (∀ w∈(bank n b count i next).2.1,w≤(bank n b count i next).2.2) ∧
    next≤(bank n b count i next).2.2 := by
  induction count generalizing i next with
  | zero => simp [bank]
  | succ k ih =>
    let m := mark n i b next
    obtain ⟨hm,hmout,hmnext⟩ := mark_bound n i b next (by omega) hn
    obtain ⟨ht,hout,hn'⟩ := ih (i+1) m.next (by omega) (by unfold m; omega)
    simp only [bank]
    constructor
    · intro g hg
      rcases List.mem_append.mp hg with hg|hg
      · exact gate_mono hn' g (hm g hg)
      · exact ht g hg
    · constructor
      · intro w hw
        rcases List.mem_cons.mp hw with rfl|hw
        · exact Nat.le_trans hmout hn'
        · exact hout w hw
      · exact Nat.le_trans hmnext hn'

theorem direct_budget (n next : Nat) (hn : 5+2*n≤next) :
    (directBanks n next).gates.length≤2*((n+1)*(n+2)) ∧
    (directBanks n next).next=next+(directBanks n next).gates.length ∧
    (∀ g∈(directBanks n next).gates,gateBound (directBanks n next).next g) ∧
    (∀ l,(directBanks n next).marks l≤(directBanks n next).next) := by
  let z := bank n false (n+1) 0 next
  let o := bank n true (n+1) 0 z.2.2
  obtain ⟨hz,hz'⟩ := bank_budget n false (n+1) 0 next
  obtain ⟨ho,ho'⟩ := bank_budget n true (n+1) 0 z.2.2
  obtain ⟨gz,wz,nz⟩ := bank_bound n false (n+1) 0 next (by omega) hn
  obtain ⟨go,wo,no⟩ := bank_bound n true (n+1) 0 z.2.2 (by omega) (by unfold z; omega)
  change (z.1++o.1).length≤_ ∧ o.2.2=next+(z.1++o.1).length ∧ _ ∧ _
  change z.1.length≤_ at hz
  change z.2.2=next+z.1.length at hz'
  change o.1.length≤_ at ho
  change o.2.2=z.2.2+o.1.length at ho'
  refine ⟨by simp only [List.length_append]; omega,by simp only [List.length_append]; omega,?_,?_⟩
  · intro g hg
    change g∈z.1++o.1 at hg
    rcases List.mem_append.mp hg with h|h
    · exact gate_mono no g (gz g h)
    · exact go g h
  · intro l
    cases l with
    | none => change 3≤o.2.2; omega
    | some p =>
      obtain ⟨i,b⟩ := p
      cases b
      · change z.2.1[i.val]'_ ≤ o.2.2
        exact Nat.le_trans (wz _ (List.getElem_mem _)) no
      · change o.2.1[i.val]'_ ≤ o.2.2
        exact wo _ (List.getElem_mem _)

#print axioms selector_bound
#print axioms mark_bound
#print axioms bank_bound
#print axioms direct_budget
end ViramelisII.MarkValueBounds
