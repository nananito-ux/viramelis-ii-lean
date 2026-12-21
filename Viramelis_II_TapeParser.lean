module
public import Viramelis_II_LinkedVerifier

@[expose] public section
namespace ViramelisII.TapeParser

open BitLanguage

/-- One tick consumes one input symbol or observes the end. On a
marker, append one unary cell to the output address tape (its written
prefix is stored nearest first). On a delimiter, return the unread
input suffix. Seeing a blank before a delimiter rejects the field. -/
def readField : Nat → List Bool → List Unit → Option (List Unit × List Bool)
  | 0, _, _ => none
  | _+1, [], _ => none
  | _+1, false :: tail, addr => some (addr, tail)
  | f+1, true :: tail, addr => readField f tail (() :: addr)

theorem read_field_token (k : Nat) (tail : List Bool) (addr : List Unit)
    (fuel : Nat) (hf : k+1 ≤ fuel) :
    readField fuel (token k ++ tail) addr =
      some (List.replicate k () ++ addr, tail) := by
  induction k generalizing fuel addr with
  | zero =>
    cases fuel with
    | zero => omega
    | succ f => rfl
  | succ k ih =>
    cases fuel with
    | zero => omega
    | succ f =>
      simp only [token, List.replicate_succ, List.cons_append, readField]
      change readField f (token k ++ tail) (() :: addr) = _
      rw [ih (() :: addr) f (by omega)]
      change some (List.replicate k () ++ (() :: addr), tail) =
        some (List.replicate (k+1) () ++ addr, tail)
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]

theorem read_field_sound (fuel : Nat) (s : List Bool) (addr dst : List Unit) (r : List Bool)
    (h : readField fuel s addr = some (dst, r)) :
    ∃ k, s = token k ++ r ∧ dst.length = k + addr.length ∧ k + 1 ≤ fuel := by
  induction fuel generalizing s addr with
  | zero => simp [readField] at h
  | succ f ih =>
    cases s with
    | nil => simp [readField] at h
    | cons b s =>
      cases b
      · simp only [readField, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨0,rfl,by simp,by omega⟩
      · obtain ⟨k, hk, ha, hf⟩ := ih s (() :: addr) h
        refine ⟨k+1, ?_, ?_, by omega⟩
        · rw [hk]
          simp [token,List.replicate_succ]
        · simp at ha
          omega

theorem rejects_unterminated (fuel k : Nat) (addr : List Unit) :
    readField fuel (List.replicate k true) addr = none := by
  induction fuel generalizing k addr with
  | zero => rfl
  | succ f ih =>
    cases k with
    | zero => rfl
    | succ k => simpa [List.replicate_succ,readField] using ih k (() :: addr)

/-- Whole lexical pass. The already written blocks are held in reverse
order; each transition emits one marker or closes one block. The
closed-block representation models delimiter-separated unary tape cells.
There are no forward rescans; reversal appears only in the specification. -/
def lex : Nat → List Bool → List Unit → List (List Unit) → Option (List (List Unit))
  | 0, _, _, _ => none
  | _+1, [], [], out => some out
  | _+1, [], _ :: _, _ => none
  | f+1, true :: tail, cur, out => lex f tail (() :: cur) out
  | f+1, false :: tail, cur, out => lex f tail [] (cur :: out)

theorem lex_matches (s : List Bool) (cur : List Unit) (out : List (List Unit))
    (fuel : Nat) (hf : s.length+1 ≤ fuel) :
    (lex fuel s cur out).map (fun xs => xs.reverse.map List.length) =
      (scanTokens s cur.length).map (fun xs => out.reverse.map List.length ++ xs) := by
  induction s generalizing fuel cur out with
  | nil =>
    cases fuel with
    | zero => simp at hf
    | succ f => cases cur <;> simp [lex,scanTokens]
  | cons b s ih =>
    cases fuel with
    | zero => simp at hf
    | succ f =>
      have hnext : s.length+1 ≤ f := by simp at hf; omega
      cases b
      · rw [show lex (f+1) (false :: s) cur out = lex f s [] (cur :: out) from rfl, ih _ _ _ hnext]
        cases hs : scanTokens s 0 <;>
          simp [scanTokens, hs, List.reverse_cons, List.map_append, List.append_assoc]
      · exact ih (() :: cur) out f hnext

theorem lex_graph_tokens (s : List Bool) :
    (lex (s.length+1) s [] []).map (fun xs => xs.reverse.map List.length) =
      scanTokens s 0 := by
  simpa using lex_matches s [] [] (s.length+1) (Nat.le_refl _)

theorem lex_decode_equivalent (s : List Bool) :
    ((lex (s.length+1) s [] []).map (fun xs => xs.reverse.map List.length)).bind readGraph =
      decode s := by
  rw [lex_graph_tokens]
  rfl

#print axioms lex_decode_equivalent
#print axioms read_field_token
#print axioms read_field_sound
#print axioms rejects_unterminated
#print axioms lex_graph_tokens

end ViramelisII.TapeParser
