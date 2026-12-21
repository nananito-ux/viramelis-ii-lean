module
public import Viramelis_II_NumericRebase

@[expose] public section
namespace ViramelisII.RebasedRef
open SourceWireRanks NumericRebase SourceBits

/-- Translate source references directly into the generator alphabet:
newest gate refs use the destination base; original input refs are remapped. -/
def reference (base k : Nat) (remap : Nat → Nat) (i : Nat) : Nat :=
  if i < k then base+(k-1-i) else remap (i-k)

theorem reference_agrees (oldBase base k : Nat) (remap : Nat → Nat) (i : Nat)
    (hi : i < oldBase+k) :
    reference base k remap i = shiftRank oldBase base remap (numericRef oldBase k i) := by
  by_cases h : i < k
  · have h' : ¬ oldBase+(k-1-i) < oldBase := by omega
    simp [reference,shiftRank,numericRef,h,h']
  · have h' : i-k < oldBase := by omega
    simp [reference,shiftRank,numericRef,h,h']

def gates (base k : Nat) (remap : Nat → Nat) : List Gate → List NumericGate
  | [] => []
  | g::gs =>
      ⟨base+k,reference base k remap g.cond,reference base k remap g.yes,reference base k remap g.no⟩ ::
        gates base (k+1) remap gs

theorem gates_agree (oldBase base k : Nat) (remap : Nat → Nat) (gs : List Gate) (out : Nat)
    (valid : TotalSource.valid gs (oldBase+k) out) :
    gates base k remap gs = (translateGates oldBase k gs).map (shiftGate oldBase base remap) := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hc,hy,hn,hv⟩ := valid
    have H := ih (k+1) (by rwa [← Nat.add_assoc])
    simp [gates,translateGates,shiftGate,H,shiftRank,show ¬ oldBase+k < oldBase by omega,
      reference_agrees oldBase base k remap g.cond hc,
      reference_agrees oldBase base k remap g.yes hy,
      reference_agrees oldBase base k remap g.no hn]

theorem reference_bound (base k offset i : Nat) (hi : i < base+k)
    (hr : ∀ a, a < base → (if a < 2 then a else a+offset) < base) :
    reference base k (fun a => if a < 2 then a else a+offset) i < base+k := by
  unfold reference
  split
  · omega
  · have z := hr (i-k) (by omega)
    change (if i-k < 2 then i-k else i-k+offset) < base+k
    omega

#print axioms gates_agree
#print axioms reference_agrees
end ViramelisII.RebasedRef
