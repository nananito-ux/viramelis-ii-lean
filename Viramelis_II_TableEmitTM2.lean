module
public import Viramelis_II_GateReadTM2

@[expose] public section
namespace ViramelisII.TableEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open StraightLineTM2
open UnaryProgramTM2
open FieldExtractTM2 (fields field)
open GateEmitTM2 (rfield)

variable {R : Type} [DecidableEq R]
theorem execute_append (xs ys : List (Op R)) (S : R → Nat) (out : List Sym) :
    execute (xs++ys) S out =
      let a := execute xs S out
      let b := execute ys a.1 a.2.1
      (b.1,b.2.1,a.2.2+b.2.2) := by
  induction xs generalizing S out with
  | nil => simp [execute]
  | cons x xs ih =>
    simp only [List.cons_append,execute,ih]
    simp [Nat.add_assoc]

def emitFields (xs : List R) : List (Op R) := xs.map Op.emit
def fieldCost (S : R → Nat) (xs : List R) : Nat := (xs.map (fun r => 2*S r+3)).sum

theorem emitFields_exec (xs : List R) (S : R → Nat) (out : List Sym) :
    execute (emitFields xs) S out = (S,(fields (xs.map S)).reverse++out,fieldCost S xs) := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih =>
    change (let e := execute (emitFields xs) S (rfield (S x) out)
            (e.1,e.2.1,2*S x+3+e.2.2)) = (S,(fields (S x::xs.map S)).reverse++out,_)
    rw [ih]
    rw [FieldExtractTM2.fields_cons]
    simp [field,rfield,fieldCost,List.reverse_append,List.reverse_cons,List.reverse_replicate,List.append_assoc]

def blockOps (xs : List (List R)) : List (Op R) := xs.flatMap (fun x => emitFields x++[.fence])
def blockData (S : R → Nat) (xs : List (List R)) : List Sym :=
  xs.flatMap (fun x => fields (x.map S)++[.fence])
def blockCost (S : R → Nat) (xs : List (List R)) : Nat := (xs.map (fun x => fieldCost S x+1)).sum

theorem blocks_exec (xs : List (List R)) (S : R → Nat) (out : List Sym) :
    execute (blockOps xs) S out = (S,(blockData S xs).reverse++out,blockCost S xs) := by
  induction xs generalizing out with
  | nil => rfl
  | cons x xs ih =>
    simp only [blockOps,List.flatMap_cons,execute_append,emitFields_exec,execute,Op.exec]
    have H := ih (.fence::((fields (x.map S)).reverse++out))
    rw [show blockOps xs = xs.flatMap (fun x => emitFields x++[.fence]) by rfl] at H
    rw [H]
    simp [blockData,blockCost,List.reverse_append,List.append_assoc,Nat.add_assoc]

omit [DecidableEq R] in theorem fieldCost_bound (S : R → Nat) (xs : List R) (B : Nat) (h : ∀ r,S r≤B) :
    fieldCost S xs ≤ xs.length*(2*B+3) := by
  induction xs with
  | nil => simp [fieldCost]
  | cons x xs ih =>
    have H := h x
    simp only [fieldCost,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

omit [DecidableEq R] in theorem blockCost_bound (S : R → Nat) (xs : List (List R)) (B : Nat) (h : ∀ r,S r≤B) :
    blockCost S xs ≤ ((xs.map List.length).sum+xs.length)*(2*B+4) := by
  induction xs with
  | nil => simp [blockCost]
  | cons x xs ih =>
    have H := fieldCost_bound S x B h
    have H' := Nat.mul_le_mul_left x.length (show 2*B+3≤2*B+4 by omega)
    simp only [blockCost,List.map_cons,List.sum_cons,List.length_cons] at *
    rw [show x.length+(List.map List.length xs).sum+(xs.length+1) =
      ((List.map List.length xs).sum+xs.length)+x.length+1 by omega,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

omit [DecidableEq R] in theorem blocks_valid (xs : List (List R)) : ∀ o ∈ blockOps xs, Op.valid o := by
  intro o h
  simp [blockOps,emitFields] at h
  obtain ⟨xs,_,h⟩ := h
  rcases h with ⟨r,_,rfl⟩ | rfl <;> trivial

/-- Emits a fixed table schema, using any actual unary registers as its
fields, and retains them unchanged. A fence terminates every row before
global reversal. The time bound counts concrete TM2 steps. -/
theorem blocks_run (xs : List (List R)) (S : R → Nat) (out : List Sym) (B : Nat) (h : ∀ r,S r≤B) :
    ∃ t ≤ ((xs.map List.length).sum+xs.length)*(2*B+4),
      TR (code (blockOps xs)) t (cfg (.run ⟨0,by omega⟩) S 0 out)
        (cfg (.run (Fin.last (blockOps xs).length)) S 0 ((blockData S xs).reverse++out)) := by
  have H := StraightLineTM2.run (blockOps xs) (blocks_valid xs) S out
  dsimp only at H
  rw [blocks_exec] at H
  exact ⟨blockCost S xs,blockCost_bound S xs B h,H⟩

#print axioms blocks_run
end ViramelisII.TableEmitTM2
