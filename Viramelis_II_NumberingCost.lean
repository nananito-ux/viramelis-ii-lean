module
public import Viramelis_II_TotalSource

@[expose] public section
namespace ViramelisII.NumberingCost

variable {P F R : Type} [DecidableEq P]
variable (vs : Indexed.Table P)

def number (v : P) : Fin vs.entries.length × Nat :=
  let z := CountedList.firstIndex v vs.entries
  (⟨z.1, by
    change (CountedList.firstIndex v vs.entries).1 < _
    rw [CountedList.firstIndex_spec]
    exact List.idxOf_lt_length_iff.mpr (vs.complete v)⟩, z.2)

theorem number_agrees (v : P) : (number vs v).1 = vs.write v := by
  apply Fin.ext
  exact CountedList.firstIndex_spec v _

theorem number_budget (v : P) : (number vs v).2 ≤ vs.entries.length :=
  CountedList.firstIndex_tests_le v _

def pair (e : P × P) : (Fin vs.entries.length × Fin vs.entries.length) × Nat :=
  let a := number vs e.1
  let b := number vs e.2
  ((a.1,b.1),a.2+b.2)

theorem pair_agrees (e : P × P) : (pair vs e).1 = GraphNumbering.pair vs e := by
  simp [pair,GraphNumbering.pair,number_agrees]

theorem pair_budget (e : P × P) : (pair vs e).2 ≤ 2*vs.entries.length := by
  have a := number_budget vs e.1
  have b := number_budget vs e.2
  unfold pair
  dsimp only
  omega

def reg (e : EdgePair P) (b : Bool) : (EdgePair (Fin vs.entries.length) × Bool) × Nat :=
  let a := pair vs e.1
  let d := pair vs e.2
  (((a.1,d.1),b),a.2+d.2)

theorem reg_agrees (e : EdgePair P) (b : Bool) :
    (reg vs e b).1 = (GraphNumbering.edgePair vs e,b) := by
  simp [reg,GraphNumbering.edgePair,pair_agrees]

theorem reg_budget (e : EdgePair P) (b : Bool) : (reg vs e b).2 ≤ 4*vs.entries.length := by
  have a := pair_budget vs e.1
  have d := pair_budget vs e.2
  unfold reg
  dsimp only
  omega

def meterMap {A B : Type} (f : A → B × Nat) : List A → List B × Nat
  | [] => ([],0)
  | a::as =>
    let x := f a
    let tail := meterMap f as
    (x.1::tail.1,x.2+tail.2)

theorem map_agrees {A B : Type} (f : A → B × Nat) (as : List A) :
    (meterMap f as).1 = as.map (fun x => (f x).1) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [meterMap,ih]

theorem map_budget {A B : Type} (f : A → B × Nat) (as : List A) (B0 : Nat)
    (h : ∀ a ∈ as, (f a).2 ≤ B0) : (meterMap f as).2 ≤ as.length*B0 := by
  induction as with
  | nil => simp [meterMap]
  | cons a as ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    simp only [meterMap,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def serialize (fs : List F) (rs : List R) (root : P)
    (ends : F → P × P) (regs : R → EdgePair P) (basis : R → Bool) : NumberedGraph × Nat :=
  let rt := number vs root
  let fl := meterMap (fun f => pair vs (ends f)) fs
  let ds := meterMap (fun r => reg vs (regs r) (basis r)) rs
  (⟨vs.entries.length,rt.1,fl.1,ds.1⟩, rt.2+fl.2+ds.2)

theorem serialize_agrees (fs : List F) (rs : List R) (root : P)
    (ends : F → P × P) (regs : R → EdgePair P) (basis : R → Bool) :
    (serialize vs fs rs root ends regs basis).1 =
      GraphNumbering.serialize vs fs rs root ends regs basis := by
  simp [serialize,GraphNumbering.serialize,number_agrees,map_agrees,pair_agrees,reg_agrees,
    Function.comp_def]

theorem serialize_budget (fs : List F) (rs : List R) (root : P)
    (ends : F → P × P) (regs : R → EdgePair P) (basis : R → Bool) :
    (serialize vs fs rs root ends regs basis).2 ≤ (1+2*fs.length+4*rs.length)*vs.entries.length := by
  have hr := number_budget vs root
  have hf := map_budget (fun f => pair vs (ends f)) fs (2*vs.entries.length) (fun f _ => pair_budget vs (ends f))
  have hd := map_budget (fun r => reg vs (regs r) (basis r)) rs (4*vs.entries.length)
    (fun r _ => reg_budget vs (regs r) (basis r))
  unfold serialize
  dsimp only
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
  rw [← Nat.mul_assoc,Nat.mul_comm fs.length 2] at hf
  rw [← Nat.mul_assoc,Nat.mul_comm rs.length 4] at hd
  omega

/-- Only searches assigning endpoint identifiers. Generation of endpoints and
deduplication of input lists are separate passes. -/
theorem shape_budget {n j s : Nat} {g : NumberedGraph} {C : Nat}
    (h : SourceCompiler.TableBounds g n j s)
    (hC : C ≤ (1+2*g.flags.length+4*g.data.length)*g.count) :
    C ≤ (1+2*(SourceCompiler.wireBudget n j s*(4*SourceCompiler.termBudget n j s)) +
          SourceCompiler.termBudget n j s) *
          (SourceCompiler.wireBudget n j s*(3*SourceCompiler.termBudget n j s+1)) := by
  obtain ⟨hv,hf,hd⟩ := h
  exact Nat.le_trans hC (Nat.mul_le_mul (by omega) hv)


section Mark
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V] [DecidableEq J]
variable (js : List J) (hj : ∀ j, j ∈ js)

def mark (b : p.Registry → Bool) : NumberedGraph × Nat :=
  serialize (p.vertexNumbers js hj) (p.flagNumbers js hj).entries
    (p.registerNumbers js hj).entries ((p.enumeratedCover js hj).rep p.a)
    (p.enumeratedCover js hj).flags (p.enumeratedPair js hj) b

omit [DecidableEq J] in
theorem mark_agrees (b : p.Registry → Bool) : (mark p js hj b).1 = p.numberedGraph js hj b :=
  serialize_agrees _ _ _ _ _ _ _

theorem mark_budget (b : p.Registry → Bool) (s : Nat)
    (hs : p.circuit.gateCount ≤ s+2*((n+1)*(n+2))) :
    (mark p js hj b).2 ≤
      (1+2*(SourceCompiler.wireBudget n js.length s*(4*SourceCompiler.termBudget n js.length s)) +
          SourceCompiler.termBudget n js.length s) *
          (SourceCompiler.wireBudget n js.length s*(3*SourceCompiler.termBudget n js.length s+1)) := by
  refine shape_budget (SourceCompiler.markTableBounds p js hj b s hs) ?_
  rw [← mark_agrees p js hj b]
  unfold mark
  simpa only [serialize,List.length_map,map_agrees] using (serialize_budget (p.vertexNumbers js hj) (p.flagNumbers js hj).entries (p.registerNumbers js hj).entries ((p.enumeratedCover js hj).rep p.a) (p.enumeratedCover js hj).flags (p.enumeratedPair js hj) b)
end Mark

/-- Prepend an emitted unary field, sharing the existing suffix. Charge
one for each emitted bit and one for reading each source field. -/
def emitField : Nat → List Bool → List Bool
  | 0, tail => false :: tail
  | n+1, tail => true :: emitField n tail

theorem emitField_agrees (n : Nat) (tail : List Bool) :
    emitField n tail = BitLanguage.token n ++ tail := by
  induction n with
  | zero => rfl
  | succ n ih => simp [emitField,BitLanguage.token,List.replicate_succ] at *
                 exact ih

def emitTokens : List Nat → List Bool × Nat
  | [] => ([],0)
  | n::ns =>
    let tail := emitTokens ns
    (emitField n tail.1, n+2+tail.2)

theorem emitTokens_agrees (ns : List Nat) : (emitTokens ns).1 = BitLanguage.toBits ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [emitTokens,emitField_agrees,ih,BitLanguage.toBits]

theorem emitTokens_budget (ns : List Nat) :
    (emitTokens ns).2 = ns.length + (BitLanguage.toBits ns).length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp [emitTokens,ih,BitLanguage.toBits,BitLanguage.token]
    omega

theorem emitGraph_budget (g : NumberedGraph) :
    (emitTokens (BitLanguage.graphTokens g)).2 ≤ 2*(BitLanguage.encode g).length := by
  rw [emitTokens_budget]
  have h := BitLanguage.code_tokens_lower (BitLanguage.graphTokens g)
  change _ ≤ 2*(BitLanguage.toBits (BitLanguage.graphTokens g)).length
  omega

end ViramelisII.NumberingCost
