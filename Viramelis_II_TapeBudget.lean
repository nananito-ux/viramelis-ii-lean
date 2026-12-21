module
public import Viramelis_II_TapeCheck

@[expose] public section
namespace ViramelisII.TapeBudget
open BitLanguage TapeCheck

/-- All scans are eager once the witness has the right size.
For each address, copying and clearing the unary field cost at most
two traversals; the forward and backward cycle costs two more.
The extra delimiter/control allowance is included in each charge. -/
def both (u h : List Bool) {n : Nat} (i : Fin n) : (Bool × Bool) × Nat :=
  ((fetch u i, fetch h i), 8 * (i.val+1))

def flagStep (u h : List Bool) {n : Nat} (e : Fin n × Fin n) : Bool × Nat :=
  let (a,ca) := both u h e.1
  let (b,cb) := both u h e.2
  (!(Bool.xor a.1 b.1) && !(Bool.xor a.2 b.2), ca+cb)

def rowStep (u h : List Bool) {n : Nat} (row : EdgePair (Fin n) × Bool) : Bool × Nat :=
  let (a,ca) := both u h row.1.1.1
  let (b,cb) := both u h row.1.1.2
  let (c,cc) := both u h row.1.2.1
  let (d,cd) := both u h row.1.2.2
  (Bool.xor a.2 b.2 && Bool.xor c.2 d.2 &&
     (row.2 == Bool.xor (Bool.xor a.1 b.1) (Bool.xor c.1 d.1)), ca+cb+cc+cd+1)

def scan {α : Type} (p : α → Bool × Nat) : List α → Bool × Nat
  | [] => (false,0)
  | a::as =>
    let (b,c) := p a
    let (d,e) := scan p as
    (b || d,c+e)

theorem scan_answer {α : Type} (p : α → Bool × Nat) (xs : List α) :
    (scan p xs).1 = xs.any (fun x => (p x).1) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases ha : p a with
    | mk b c =>
      cases hs : scan p xs with
      | mk d e => simp [scan,ha,hs] at ih ⊢; rw [ih]

theorem scan_cost {α : Type} (p : α → Bool × Nat) (q : α → List Nat)
    (xs : List α) (hq : ∀ x, (p x).2 ≤ 8*(toBits (q x)).length) :
    (scan p xs).2 ≤ 8*(toBits (xs.flatMap q)).length := by
  have app (a b : List Nat) : toBits (a++b) = toBits a ++ toBits b := by
    exact List.flatMap_append
  induction xs with
  | nil => simp [scan,toBits]
  | cons a xs ih =>
    cases ha : p a with
    | mk b c =>
      cases hs : scan p xs with
      | mk d e =>
        have hc := hq a
        simp only [ha] at hc
        simp only [hs] at ih
        simp only [scan,ha,hs,List.flatMap_cons,app,List.length_append]
        omega

def anyBit : List Bool → Bool × Nat
  | [] => (false,1)
  | b::bs =>
    let (v,c) := anyBit bs
    (b || v,c+1)

theorem anyBit_spec (bs : List Bool) :
    anyBit bs = (bs.any id, bs.length+1) := by
  induction bs with
  | nil => rfl
  | cons a bs ih => simp [anyBit,ih]

theorem any_fetch_eq (g : NumberedGraph) (h : List Bool) (hh : h.length = g.count) :
    (fiList g.count).any (fetch h) = h.any id := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, mem_fiList, true_and, id_eq]
  have getFetch (j : Fin g.count) :
      fetch h j = h.get ⟨j.val, by rw [hh]; exact j.isLt⟩ := by
    rw [fetch_eq]
    exact LinkedVerifier.lookup_get (bs := h) ⟨j.val, by rw [hh]; exact j.isLt⟩
  constructor
  · rintro ⟨j,hj⟩
    rw [getFetch] at hj
    exact ⟨true,hj ▸ List.getElem_mem (show j.val < h.length by rw [hh]; exact j.isLt),rfl⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
    let k : Fin g.count := ⟨j.val, by rw [← hh]; exact j.isLt⟩
    exact ⟨k,by rw [getFetch]; exact hj⟩

def evalGraph (g : NumberedGraph) (u h : List Bool) : Bool × Nat :=
  let lengthCost := 8*(g.count+1)
  if lengthOK g.count u && lengthOK g.count h then
    let (r,rc) := both u h g.root
    let (fs,fc) := scan (fun e => (!(flagStep u h e).1,(flagStep u h e).2)) g.flags
    let (rs,sc) := scan (rowStep u h) g.data
    let (nz,nc) := anyBit h
    (!r.1 && !r.2 && !fs && nz && !rs, lengthCost+rc+fc+sc+nc+1)
  else (false,lengthCost)

theorem no_flag_scan {α : Type} (p : α → Bool) (xs : List α) :
    (!(xs.any (fun x => !p x))) = xs.all p := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.any_cons, List.all_cons, Bool.not_or, Bool.not_not, ih]

theorem eval_answer (g : NumberedGraph) (u h : List Bool) :
    (evalGraph g u h).1 = acceptGraph g u h := by
  unfold evalGraph acceptGraph
  split
  next ok =>
    have hh : h.length = g.count := by
      rw [Bool.and_eq_true, lengthOK_eq, lengthOK_eq] at ok
      exact (beq_iff_eq.mp ok.2).symm
    simp only [both,scan_answer,anyBit_spec,oneScan,NumberedGraph.validPair,
      any_fetch_eq g h hh, flagStep,rowStep, NumberedGraph.separatesB,edgeParity]
    rw [no_flag_scan]
  next => rfl

theorem flag_charge (u h : List Bool) {n : Nat} (e : Fin n × Fin n) :
    ((fun x => (!(flagStep u h x).1,(flagStep u h x).2)) e).2
      ≤ 8*(toBits (flagTokens e)).length := by
  simp [flagStep,both,toBits,flagTokens,token]
  omega

theorem row_charge (u h : List Bool) {n : Nat} (r : EdgePair (Fin n) × Bool) :
    (rowStep u h r).2 ≤ 8*(toBits (rowTokens r)).length := by
  simp [rowStep,both,toBits,rowTokens,token]
  omega

theorem graph_charge (g : NumberedGraph) (u h : List Bool) :
    (evalGraph g u h).2 ≤ 9*(encode g).length+2 := by
  have hf := scan_cost
    (fun e => (!(flagStep u h e).1,(flagStep u h e).2)) flagTokens g.flags (flag_charge u h)
  have hr := scan_cost (rowStep u h) rowTokens g.data (row_charge u h)
  have he : (encode g).length = g.count+1 + (g.root.val+1) + (g.flags.length+1) +
      (toBits (g.flags.flatMap flagTokens)).length + (toBits (g.data.flatMap rowTokens)).length := by
    simp [encode,graphTokens,toBits,List.flatMap_append,token]
    omega
  unfold evalGraph
  split
  next ok =>
    have hh : h.length = g.count := by
      rw [Bool.and_eq_true, lengthOK_eq, lengthOK_eq] at ok
      exact (beq_iff_eq.mp ok.2).symm
    simp only [both, anyBit_spec,hh]
    omega
  next => simp; omega

/-- Total cost bound in the charged-phase model: lexical time and the
eager witness phase. The lexed fields' dependent graph conversion is
intentionally not included in this number. -/
def eval (s u h : List Bool) : Bool × Nat :=
  match ((TapeParser.lex (s.length+1) s [] []).map (fun xs => xs.reverse.map List.length)).bind readGraph with
  | none => (true,s.length+1)
  | some g =>
    let (b,c) := evalGraph g u h
    (b,s.length+1+c)

theorem eval_spec (s u h : List Bool) :
    (eval s u h).1 = Certificates.checkReject s u h ∧
    (eval s u h).2 ≤ 10*s.length+3 := by
  rw [← check_eq]
  unfold eval check
  rw [TapeParser.lex_decode_equivalent]
  cases hd : decode s with
  | none => simp; omega
  | some g =>
    simp only [eval_answer, true_and]
    have hc := graph_charge g u h
    rw [encode_decode s g hd] at hc
    omega

#print axioms eval_spec
end ViramelisII.TapeBudget
