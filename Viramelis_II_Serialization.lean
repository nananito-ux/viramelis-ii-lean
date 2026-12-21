module
public import Viramelis_II_FiniteGraph

@[expose] public section
namespace ViramelisII

namespace FlagPaths
instance {V : Type} {length : V → Nat} {colour : ∀ v, Fin (length v+1) → Bool} {v : V} :
    DecidableEq (Opp length colour v) := by
  unfold Opp
  infer_instance
deriving instance DecidableEq for LocalVertex
deriving instance DecidableEq for LocalFlag

def sigmaDec {V : Type} {F : V → Type} [DecidableEq V]
    [∀ v, DecidableEq (F v)] : DecidableEq (Sigma F)
  | ⟨v,a⟩, ⟨w,b⟩ =>
    if h : v = w then by
      subst w
      exact if hh : a = b then isTrue (congrArg (Sigma.mk v) hh)
        else isFalse (fun eq => hh (eq_of_heq (Sigma.mk.inj eq).2))
    else isFalse (fun eq => h (congrArg Sigma.fst eq))

instance {V : Type} [DecidableEq V] {length : V → Nat}
    {colour : ∀ v, Fin (length v+1) → Bool} : DecidableEq (Physical length colour) :=
  sigmaDec
instance {V : Type} [DecidableEq V] {length : V → Nat}
    {colour : ∀ v, Fin (length v+1) → Bool} : DecidableEq (Flags length colour) :=
  sigmaDec
end FlagPaths

namespace Indexed
variable {A : Type} [DecidableEq A]

/-- Erase repetitions, retaining the last occurrence. -/
def unique : List A → List A
  | [] => []
  | a :: xs => if a ∈ xs then unique xs else a :: unique xs

@[simp] theorem mem_unique (a : A) (xs : List A) : a ∈ unique xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp only [unique, ite_eq_left h, ih, List.mem_cons]
      exact ⟨Or.inr, fun h' => h'.elim (fun ha => ha ▸ h) id⟩
    · simp [unique,h,ih]

theorem unique_nodup (xs : List A) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih => by_cases h : x ∈ xs <;> simp [unique,h,ih]

theorem unique_length_le (xs : List A) : (unique xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [unique,h] <;> omega

variable (xs : List A) (h : ∀ a, a ∈ xs)
def encode (a : A) : Fin xs.length := ⟨xs.idxOf a, List.idxOf_lt_length_iff.mpr (h a)⟩
def decode (i : Fin xs.length) : A := xs.get i

theorem get_idxOf (a : A) (hm : a ∈ xs) :
    xs.get ⟨xs.idxOf a, List.idxOf_lt_length_iff.mpr hm⟩ = a := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    by_cases he : x = a
    · subst x
      simp only [List.idxOf_cons, beq_self_eq_true]
      exact List.get_cons_zero
    · have htail : a ∈ xs := by simpa [Ne.symm he] using hm
      have hh : (x == a) = false := by cases hq : (x == a) <;> simp_all
      have t : (x :: xs).idxOf a = xs.idxOf a + 1 := by simp [List.idxOf_cons,hh]
      simpa only [t, List.get_cons_succ] using ih htail

theorem decode_encode (a : A) : decode xs (encode xs h a) = a := get_idxOf xs a (h a)

theorem idxOf_get (nd : xs.Nodup) (i : Fin xs.length) : xs.idxOf (xs.get i) = i.val := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp nd
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · change (x :: xs).idxOf ((x :: xs).get ⟨j.val+1, _⟩) = j.val+1
      rw [List.get_cons_succ]
      have hne : x ≠ xs.get j := fun eq => hn (eq ▸ List.getElem_mem j.isLt)
      have hh : (x == xs.get j) = false := by cases hq : (x == xs.get j) <;> simp_all
      rw [List.idxOf_cons, hh, ih hs j]; rfl

theorem encode_decode (nd : xs.Nodup) (i : Fin xs.length) :
    encode xs h (decode xs i) = i := Fin.ext (idxOf_get xs nd i)

end Indexed

namespace Indexed
variable {A : Type} [DecidableEq A]

structure Table (A : Type) where
  entries : List A
  complete : ∀ a, a ∈ entries
  nodup : entries.Nodup

def Table.ofList (xs : List A) (h : ∀ a, a ∈ xs) : Table A :=
  ⟨unique xs, fun a => (mem_unique a xs).mpr (h a), unique_nodup xs⟩

abbrev Table.read (t : Table A) := decode t.entries
abbrev Table.write (t : Table A) := encode t.entries t.complete

@[simp] theorem Table.read_write (t : Table A) (a : A) : t.read (t.write a) = a :=
  decode_encode t.entries t.complete a
@[simp] theorem Table.write_read (t : Table A) (i : Fin t.entries.length) : t.write (t.read i) = i :=
  encode_decode t.entries t.complete t.nodup i

end Indexed

/-- Serialized rooted graph, with flag and data edge occurrences in
separate tables. Each data row records both edges and its prescribed bit. -/
structure NumberedGraph where
  count : Nat
  root : Fin count
  flags : List (Fin count × Fin count)
  data : List (EdgePair (Fin count) × Bool)

namespace GraphNumbering
open Indexed
variable {P F R : Type} [DecidableEq P]
variable (vs : Table P)

def pair (e : P × P) : Fin vs.entries.length × Fin vs.entries.length :=
  (vs.write e.1,vs.write e.2)

def edgePair (e : EdgePair P) : EdgePair (Fin vs.entries.length) :=
  (pair vs e.1,pair vs e.2)

abbrev serialize (fs : List F) (rs : List R) (root : P)
    (ends : F → P × P) (reg : R → EdgePair P) (setting : R → Bool) : NumberedGraph :=
  ⟨vs.entries.length, vs.write root, fs.map (pair vs ∘ ends),
    rs.map (fun r => (edgePair vs (reg r),setting r))⟩

theorem flag_table (fs : List F) (rs : List R) (root : P)
    (ends : F → P × P) (reg : R → EdgePair P) (setting : R → Bool)
    (f : F) (hf : f ∈ fs) :
    pair vs (ends f) ∈ (serialize vs fs rs root ends reg setting).flags :=
  List.mem_map_of_mem hf

theorem register_table (fs : List F) (rs : List R) (root : P)
    (ends : F → P × P) (reg : R → EdgePair P) (setting : R → Bool)
    (r : R) (hr : r ∈ rs) :
    (edgePair vs (reg r),setting r) ∈ (serialize vs fs rs root ends reg setting).data :=
  List.mem_map_of_mem hr

@[simp] theorem parity_preserved (w : P → Bool) (e : P × P) :
    edgeParity (w ∘ vs.read) (pair vs e) = edgeParity w e := by
  simp [edgeParity,pair]

@[simp] theorem word_roundtrip (w : P → Bool) : (w ∘ vs.read) ∘ vs.write = w := by
  funext v
  simp [Function.comp_def]

@[simp] theorem numbered_word_roundtrip (w : Fin vs.entries.length → Bool) :
    (w ∘ vs.write) ∘ vs.read = w := by
  funext v
  simp [Function.comp_def]

theorem flag_agreement_iff (ends : F → P × P) (u w : P → Bool) :
    SameFlags (pair vs ∘ ends) (u ∘ vs.read) (w ∘ vs.read) ↔ SameFlags ends u w := by
  simp only [SameFlags, Function.comp_apply, parity_preserved]

theorem support_iff (reg : R → EdgePair P) (b : R → Bool) (w : P → Bool) (o : R → Bool) :
    allows b (fun r => edgeParity (w ∘ vs.read) (edgePair vs (reg r)).1)
      (fun r => edgeParity (w ∘ vs.read) (edgePair vs (reg r)).2) o ↔
    allows b (fun r => edgeParity w (reg r).1) (fun r => edgeParity w (reg r).2) o := by
  simp [edgePair]

theorem numbered_flag_exact [DecidableEq F] (fs : Table F) (rs : List R) (root : P)
    (ends : F → P × P) (reg : R → EdgePair P) (setting : R → Bool)
    (i : Fin fs.entries.length) :
    (serialize vs fs.entries rs root ends reg setting).flags[i.val]'(by
      simp [serialize, i.isLt]) = pair vs (ends (fs.read i)) := by
  simp [serialize, Indexed.Table.read, Indexed.decode, Function.comp_def]

theorem numbered_pair_exact [DecidableEq R] (fs : List F) (rs : Table R) (root : P)
    (ends : F → P × P) (reg : R → EdgePair P) (setting : R → Bool)
    (i : Fin rs.entries.length) :
    (serialize vs fs rs.entries root ends reg setting).data[i.val]'(by
      simp [serialize, i.isLt]) = (edgePair vs (reg (rs.read i)), setting (rs.read i)) := by
  simp [serialize, Indexed.Table.read, Indexed.decode]

end GraphNumbering

namespace MarkProgram
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V] [DecidableEq p.Registry]
variable (js : List J) (hj : ∀ j, j ∈ js)

def vertexNumbers := Indexed.Table.ofList (p.graphVertices js hj) (p.mem_graphVertices js hj)

def flagNumbers :=
  let all := p.endpointList js hj
  let xs := FlagPaths.flagList (DataRealization.chainLength p.pair all)
    (DataRealization.terminalColour p.pair all) (p.wireList js)
  Indexed.Table.ofList xs (FlagPaths.mem_flagList _ _ _ (p.mem_wireList js hj))

def registerNumbers :=
  Indexed.Table.ofList (p.registryList (p.wireList js) (p.mem_wireList js hj))
    (p.mem_registryList (p.wireList js) (p.mem_wireList js hj))

def numberedGraph (setting : p.Registry → Bool) : NumberedGraph :=
  GraphNumbering.serialize (p.vertexNumbers js hj) (p.flagNumbers js hj).entries
    (p.registerNumbers js hj).entries ((p.enumeratedCover js hj).rep p.a)
    (p.enumeratedCover js hj).flags (p.enumeratedPair js hj) setting

theorem numberedGraph_vertices_bound (setting : p.Registry → Bool) :
    (p.numberedGraph js hj setting).count ≤ (5+2*n+js.length+p.circuit.gateCount) *
      (3 * p.endpointBudget js + 1) :=
  Nat.le_trans (Indexed.unique_length_le _) (p.graphVertices_length_le js hj)

theorem numberedGraph_data_length (setting : p.Registry → Bool) :
    (p.numberedGraph js hj setting).data.length = (p.registerNumbers js hj).entries.length :=
  List.length_map _

end MarkProgram

namespace MarkProgram
variable {J V : Type} {psi : (J → Bool) → Bool}
variable (p : MarkProgram 0 J V (fun _ => psi)) [DecidableEq V] [DecidableEq p.Registry]
variable (js : List J) (hj : ∀ j, j ∈ js)

/-- The published CHECK construction stores the normalized settings in the
input table. The known public transcript shift is applied at readout. -/
def numberedCheck := p.numberedGraph js hj p.checkBasis

theorem numberedCheck_register (r : p.Registry) :
    (GraphNumbering.edgePair (p.vertexNumbers js hj) (p.enumeratedPair js hj r),
      p.checkBasis r) ∈ (p.numberedCheck js hj).data :=
  GraphNumbering.register_table _ _ _ _ _ _ _ r ((p.registerNumbers js hj).complete r)

end MarkProgram

-- Small executable input with a repeated vertex: root, edges and settings
-- are numbered using the de-duplicated list, not the original occurrences.
example :
    let t := Indexed.Table.ofList [true,false,true]
      (by intro b; cases b <;> decide)
    let g := GraphNumbering.serialize t [()] [()] true
      (fun _ => (false,true)) (fun _ => ((true,false),(false,true))) (fun _ => true)
    (g.count,g.root.val) = (2,1) ∧
    g.flags.map (fun (u,v) => (u.val,v.val)) = [(0,1)] ∧
    g.data.map (fun (((u,v),(x,y)),b) => (u.val,v.val,x.val,y.val,b)) = [(1,0,0,1,true)] := by
  decide

end ViramelisII
