module
public import Viramelis_II_TotalSource

@[expose] public section
namespace ViramelisII.SourceEncodingBound
open SourceBits TotalSource BitLanguage

theorem gate_tokens_le (gs : List Gate) (live out : Nat) (hv : valid gs live out) :
    ∀ x ∈ gs.flatMap gateTokens, x ≤ live+gs.length := by
  induction gs generalizing live with
  | nil => simp
  | cons g gs ih =>
    intro x hx
    rcases List.mem_append.mp (show x ∈ gateTokens g ++ gs.flatMap gateTokens from hx) with h|h
    · simp [gateTokens] at h
      rcases h with rfl|rfl|rfl <;> simp only [valid] at hv <;> omega
    · have h' := ih (live+1) hv.2.2.2 x h
      simp only [List.length_cons]; omega

theorem output_le (gs : List Gate) (live out : Nat) (hv : valid gs live out) :
    out ≤ live+gs.length := by
  induction gs generalizing live with
  | nil => simp only [valid] at hv; simp; omega
  | cons g gs ih =>
    have H := ih (live+1) hv.2.2.2
    simp only [List.length_cons]; omega

/-- The unary source encoding has polynomial length in the explicitly
listed input wires and gates. This bounds the change of representation,
not the external completeness theorem for quantified circuit languages. -/
theorem source_upper (c : Code) (live : Nat) (hv : valid c.gates live c.output)
    (hl : live ≤ 3+c.exMinusOne+c.universals) :
    (encodeSource c).length ≤ (3+3*c.gates.length)*
      (4+c.exMinusOne+c.universals+c.gates.length) := by
  let B := 3+c.exMinusOne+c.universals+c.gates.length
  have hb : ∀ x ∈ tokens c, x ≤ B := by
    intro x hx
    simp only [tokens,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|h
    · dsimp [B]; omega
    · dsimp [B]; omega
    · have H := output_le _ _ _ hv
      dsimp [B]; omega
    · have H := gate_tokens_le _ _ _ hv _ h
      dsimp [B]; omega
  have H := encoded_length_bound (tokens c) B hb
  have T : (tokens c).length=3+3*c.gates.length := by simp only [tokens,List.length_cons,gates_length]; omega
  rw [T] at H
  have E : B+1=4+c.exMinusOne+c.universals+c.gates.length := by dsimp [B]; omega
  rw [E] at H
  exact H

theorem fix_encoding_upper (c : Code) (hv : valid c.gates (fixRefsCount c) c.output) :
    (encodeSource c).length ≤ (3+3*c.gates.length)*(4+c.exMinusOne+c.universals+c.gates.length) :=
  source_upper c _ hv (by simp [fixRefsCount]; omega)

theorem check_encoding_upper (c : Code) (hv : valid c.gates (checkRefsCount c) c.output) :
    (encodeSource c).length ≤ (3+3*c.gates.length)*(4+c.exMinusOne+c.universals+c.gates.length) :=
  source_upper c _ hv (by simp [checkRefsCount]; omega)

#print axioms fix_encoding_upper
#print axioms check_encoding_upper
end ViramelisII.SourceEncodingBound
