module
public import Viramelis_II_TapeCycle
public import Viramelis_II_TapeGraphShape

@[expose] public section
namespace ViramelisII.TapeCheck

open TapeCycle TapeParser BitLanguage
open LinkedVerifier (address)

def lengthOK (n : Nat) (bs : List Bool) : Bool :=
  match cycle .sameLength (n+1) (n+1) ⟨[],address n⟩ ⟨[],bs⟩ with
  | some (b,_,_) => b
  | none => false

theorem lengthOK_eq (n : Nat) (bs : List Bool) :
    lengthOK n bs = (n == bs.length) := by
  simp [lengthOK,length_restores]

def fetch {n : Nat} (bs : List Bool) (i : Fin n) : Bool :=
  match cycle .fetch (i.val+1) (i.val+1) ⟨[],address i.val⟩ ⟨[],bs⟩ with
  | some (b,_,_) => b
  | none => false

theorem fetch_eq {n : Nat} (bs : List Bool) (i : Fin n) :
    fetch bs i = LinkedVerifier.view bs i := by
  unfold fetch LinkedVerifier.view
  rw [cycle_agrees _ _ _ _ _ rfl (by simp)]
  have hc := (LinkedVerifier.lookup_cost (address i.val) bs).2
  rw [TapeLookup.fetch_sufficient _ _ _ (by simpa [address] using hc)]
  rfl

/-- Settings come from the row itself; this avoids enumerating register
indices and then looking up the same row again. -/
def oneScan (g : NumberedGraph) (u h : g.Word) : Bool :=
  g.validPair u h &&
    !(g.data.any (fun row => NumberedGraph.separatesB row.1 row.2 u h))

theorem any_index {α : Type} (xs : List α) (p : α → Bool) :
    ((fiList xs.length).any (fun i => p (xs.get i))) = xs.any p := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, mem_fiList, true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨xs.get i,List.getElem_mem i.isLt,hi⟩
  · rintro ⟨x,hx,hp⟩
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp hx
    exact ⟨i,by rw [hi]; exact hp⟩

theorem oneScan_eq (g : NumberedGraph) (u h : g.Word) :
    oneScan g u h = g.badCase g.prescribed u h := by
  unfold oneScan NumberedGraph.badCase NumberedGraph.pair NumberedGraph.prescribed
  rw [any_index g.data (fun row => NumberedGraph.separatesB row.1 row.2 u h)]

def acceptGraph (g : NumberedGraph) (u h : List Bool) : Bool :=
  if lengthOK g.count u && lengthOK g.count h then
    oneScan g (fetch u) (fetch h)
  else false

theorem acceptGraph_eq (g : NumberedGraph) (u h : List Bool) :
    acceptGraph g u h =
      if u.length = g.count ∧ h.length = g.count then
        LinkedVerifier.linkedBad g (Vector.ofFn g.prescribed).toList u h
      else false := by
  unfold acceptGraph LinkedVerifier.linkedBad
  simp only [lengthOK_eq]
  by_cases hu : u.length = g.count <;> by_cases hh : h.length = g.count
  · simp only [hu,hh,beq_self_eq_true,Bool.and_self,true_and,ite_true,oneScan_eq]
    rw [show (fetch u : g.Word) = LinkedVerifier.view u from funext (fetch_eq u),
      show (fetch h : g.Word) = LinkedVerifier.view h from funext (fetch_eq h)]
    congr 1
    funext i
    rw [LinkedVerifier.view_vector,NumberedGraph.vector_get_ofFn]
  · have hhh := Ne.symm hh
    simp [hu,hh,hhh]
  · have huu := Ne.symm hu
    simp [hu,huu]
  · have huu := Ne.symm hu
    simp [hu,huu]

/-- End-to-end Boolean implementation on raw input. The lexed unary
blocks are converted to the existing dependent graph representation.
This conversion and overall machine costs are separate obligations. -/
def check (s u h : List Bool) : Bool :=
  match ((lex (s.length+1) s [] []).map (fun xs => xs.reverse.map List.length)).bind readGraph with
  | none => true
  | some g => acceptGraph g u h

theorem check_eq (s u h : List Bool) : check s u h = Certificates.checkReject s u h := by
  rw [← LinkedVerifier.linked_check_agrees]
  unfold check LinkedVerifier.linkedCheckReject
  rw [lex_decode_equivalent]
  cases decode s with
  | none => rfl
  | some g => exact acceptGraph_eq g u h

theorem check_certifies (s : List Bool) :
    (¬ CheckLanguage s) ↔ ∃ u h : List Bool, u.length+h.length ≤ 2*s.length ∧
        check s u h = true := by
  simpa only [check_eq] using Certificates.check_reject_iff s

#print axioms check_eq
#print axioms check_certifies

end ViramelisII.TapeCheck
