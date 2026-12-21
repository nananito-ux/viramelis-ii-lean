module
public import Viramelis_II_RecordInsertTM2

@[expose] public section
namespace ViramelisII.RecordUniqueTM2
open FieldMachine (Sym)
open Controller (Steps)
open RecordLookupTM2 (Vars blankVars setA emptyA fenceA word records bit)
open Turing.TM2.Stmt

inductive Idx
  | core (i : RecordLookupTM2.Idx)
  | pending
  deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

inductive Label
  | start | read | reverseKey | run (q : RecordInsertTM2.Label) | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))

def liftStmt : RecordInsertTM2.Stmt → Stmt
  | .push k f t => .push (.core k) f (liftStmt t)
  | .peek k f t => .peek (.core k) f (liftStmt t)
  | .pop k f t => .pop (.core k) f (liftStmt t)
  | .load f t => .load f (liftStmt t)
  | .branch f t u => .branch f (liftStmt t) (liftStmt u)
  | .goto f => .goto fun v => .run (f v)
  | .halt => .halt

def program : Label → Stmt
  | .start => peek .pending setA (branch emptyA (jump .done) (jump .read))
  | .read => pop .pending setA (branch fenceA (jump .reverseKey)
      (push (.core .keyScratch) Vars.a (jump .read)))
  | .reverseKey => peek (.core .keyScratch) setA (branch emptyA
      (jump (.run (.lookup .start))) (move (.core .keyScratch) (.core .key) .reverseKey))
  | .run .done => jump .start
  | .run q => liftStmt (RecordInsertTM2.program q)
  | .done => .halt

def memFrame (tail : List Sym) (S : RecordLookupTM2.Idx → List Sym) : Idx → List Sym
  | .core i => S i
  | .pending => tail

@[simp] theorem frame_core (tail : List Sym) (S : RecordLookupTM2.Idx → List Sym) (i : RecordLookupTM2.Idx) :
    memFrame tail S (.core i) = S i := rfl
@[simp] theorem frame_pending (tail : List Sym) (S : RecordLookupTM2.Idx → List Sym) :
    memFrame tail S .pending = tail := rfl
@[simp] theorem frame_update_core (tail : List Sym) (S : RecordLookupTM2.Idx → List Sym)
    (i : RecordLookupTM2.Idx) (w : List Sym) :
    Function.update (memFrame tail S) (.core i) w = memFrame tail (Function.update S i w) := by
  funext k
  cases k with
  | core k => by_cases h : k = i <;> simp [Function.update,memFrame,h]
  | pending => rfl
@[simp] theorem frame_update_pending (tail next : List Sym) (S : RecordLookupTM2.Idx → List Sym) :
    Function.update (memFrame tail S) .pending next = memFrame next S := by
  funext k; cases k <;> rfl

def embed (tail : List Sym) (c : RecordInsertTM2.Cfg) : Cfg :=
    ⟨c.l.map Label.run,c.var,memFrame tail c.stk⟩

def cfg (q : Label) (tail ds key scratch : List Sym) (n : Nat) : Cfg :=
    ⟨some q,blankVars,memFrame tail (RecordLookupTM2.mem ds key [] scratch n)⟩

theorem lift_aux (tail : List Sym) (t : RecordInsertTM2.Stmt) (v : Vars) (S : RecordLookupTM2.Idx → List Sym) :
    Turing.TM2.stepAux (liftStmt t) v (memFrame tail S) = embed tail (Turing.TM2.stepAux t v S) := by
  induction t generalizing v S with
  | push k f t ih => simp [liftStmt,ih]
  | peek k f t ih => simp [liftStmt,ih]
  | pop k f t ih => simp [liftStmt,ih]
  | load f t ih => simp [liftStmt,ih]
  | branch f t u ih1 ih2 => cases e : f v <;> simp [liftStmt,e,ih1,ih2]
  | goto f => rfl
  | halt => rfl

theorem halt_preserved {a b : RecordInsertTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RecordInsertTM2.program) t a b) (h : a.l = none) :
    b.l = none := by
  cases tr with
  | nil => exact h
  | cons e _ =>
    rcases a with ⟨l,v,S⟩
    simp at h
    subst l
    simp at e

theorem lift_trace (frame : List Sym) {a b : RecordInsertTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RecordInsertTM2.program) t a b) (endLabel : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed frame a) (embed frame b) := by
  induction tr with
  | nil => exact .nil _
  | @cons n a b c e tail ih =>
    refine .cons ?_ (ih endLabel)
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp at e
    | some l =>
      cases l with
      | done =>
        have hb : b = ⟨none,v,S⟩ := (Option.some.inj e).symm
        have hc := halt_preserved tail (show b.l = none by rw [hb])
        simp [hc] at endLabel
      | lookup q =>
        have hb : b = Turing.TM2.stepAux (RecordInsertTM2.program (.lookup q)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | copy =>
        have hb : b = Turing.TM2.stepAux (RecordInsertTM2.program .copy) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | prepend =>
        have hb : b = Turing.TM2.stepAux (RecordInsertTM2.program .prepend) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | discard =>
        have hb : b = Turing.TM2.stepAux (RecordInsertTM2.program .discard) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | clear =>
        have hb : b = Turing.TM2.stepAux (RecordInsertTM2.program .clear) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]

theorem start_empty (ds : List Sym) :
    Turing.TM2.step program (cfg .start [] ds [] [] 0) = some (cfg .done [] ds [] [] 0) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem start_record (x : List Bool) (tail ds : List Sym) :
    Turing.TM2.step program (cfg .start (word x++.fence::tail) ds [] [] 0) =
      some (cfg .read (word x++.fence::tail) ds [] [] 0) := by
  cases x with
  | nil => simp [program,cfg,jump,setA,emptyA,blankVars,word]
  | cons b x => cases b <;> simp [program,cfg,jump,setA,emptyA,blankVars,word,bit]

theorem read_one (b : Bool) (tail ds ss : List Sym) :
    Turing.TM2.step program (cfg .read (bit b::tail) ds [] ss 0) =
      some (cfg .read tail ds [] (bit b::ss) 0) := by
  cases b <;> simp [program,cfg,jump,setA,fenceA,blankVars,bit]

theorem read_end (tail ds ss : List Sym) :
    Turing.TM2.step program (cfg .read (.fence::tail) ds [] ss 0) =
      some (cfg .reverseKey tail ds [] ss 0) := by
  simp [program,cfg,jump,setA,fenceA,blankVars]

theorem reversal_one (b : Bool) (tail ds ks ss : List Sym) :
    Turing.TM2.step program (cfg .reverseKey tail ds ks (bit b::ss) 0) =
      some (cfg .reverseKey tail ds (bit b::ks) ss 0) := by
  cases b <;> simp [program,cfg,jump,move,setA,emptyA,blankVars,bit]

theorem reversal_end (tail ds ks : List Sym) :
    Turing.TM2.step program (cfg .reverseKey tail ds ks [] 0) =
      some (cfg (.run (.lookup .start)) tail ds ks [] 0) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem read_run (x : List Bool) (tail ds ss : List Sym) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg .read (word x++.fence::tail) ds [] ss 0)
      (cfg .reverseKey tail ds [] ((word x).reverse++ss) 0) := by
  induction x generalizing ss with
  | nil => simpa [word] using Steps.cons (read_end tail ds ss) (Steps.nil _)
  | cons b xs ih =>
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (read_one b (word xs++.fence::tail) ds ss) (ih (bit b::ss))

theorem reversal_run (x : List Bool) (tail ds ks : List Sym) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg .reverseKey tail ds ks (word x) 0)
      (cfg (.run (.lookup .start)) tail ds ((word x).reverse++ks) [] 0) := by
  induction x generalizing ks with
  | nil => simpa [word] using Steps.cons (reversal_end tail ds ks) (Steps.nil _)
  | cons b xs ih =>
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (reversal_one b tail ds ks (word xs)) (ih (bit b::ks))

theorem load_run (x : List Bool) (tail ds : List Sym) :
    Steps (Turing.TM2.step program) (2*x.length+3)
      (cfg .start (word x++.fence::tail) ds [] [] 0)
      (cfg (.run (.lookup .start)) tail ds (word x) [] 0) := by
  have H := Steps.cons (start_record x tail ds) (read_run x tail ds [])
  simp only [List.append_nil] at H
  have E := reversal_run x.reverse tail ds []
  rw [RecordLookupTM2.word_reverse,List.reverse_reverse] at E
  simp only [List.length_reverse,List.append_nil] at E
  have F := H.thenDo E
  convert F using 1
  omega

theorem next_step (tail ds : List Sym) :
    Turing.TM2.step program (cfg (.run .done) tail ds [] [] 0) =
      some (cfg .start tail ds [] [] 0) := by simp [program,jump,cfg]

theorem insert_framed (x : List Bool) (xs : List (List Bool)) (tail : List Sym) :
    ∃ t ≤ 5*(records xs).length+2*x.length+6,
      Steps (Turing.TM2.step program) t
        (cfg (.run (.lookup .start)) tail (records xs) (word x) [] 0)
        (cfg (.run .done) tail (records (RecordInsertTM2.insert x xs)) [] [] 0) := by
  obtain ⟨t,ht,H⟩ := RecordInsertTM2.insert_run x xs
  have F := lift_trace tail H rfl
  exact ⟨t,ht,F⟩

theorem process_one (x : List Bool) (xs : List (List Bool)) (tail : List Sym) :
    ∃ t ≤ 5*(records xs).length+4*x.length+10,
      Steps (Turing.TM2.step program) t (cfg .start (word x++.fence::tail) (records xs) [] [] 0)
        (cfg .start tail (records (RecordInsertTM2.insert x xs)) [] [] 0) := by
  obtain ⟨t,ht,H⟩ := insert_framed x xs tail
  have E := (load_run x tail (records xs)).thenDo H
  have F := E.thenDo (Steps.cons (next_step tail (records (RecordInsertTM2.insert x xs))) (Steps.nil _))
  exact ⟨_,by omega,F⟩

def dedupInto (xs base : List (List Bool)) : List (List Bool) :=
    xs.foldr RecordInsertTM2.insert base

theorem dedupInto_cons (x : List Bool) (xs base : List (List Bool)) :
    dedupInto (x::xs) base = RecordInsertTM2.insert x (dedupInto xs base) := rfl

theorem dedupInto_length (xs base : List (List Bool)) :
    (records (dedupInto xs base)).length ≤ (records xs).length+(records base).length := by
  induction xs with
  | nil => simp [dedupInto,records]
  | cons x xs ih =>
    rw [dedupInto_cons,RecordLookupTM2.records_cons]
    by_cases h : x ∈ dedupInto xs base
    · simp [RecordInsertTM2.insert,h]; omega
    · simp only [RecordInsertTM2.insert,h,ite_false,RecordLookupTM2.records_cons]
      simp only [List.length_append,List.length_cons] at *
      omega

theorem records_append (xs ys : List (List Bool)) : records (xs++ys) = records xs++records ys := by
  simp [records,List.flatMap_append]

theorem process_prefix (xs base : List (List Bool)) (tail : List Sym) :
    ∃ t ≤ xs.length*(9*(records xs).length+5*(records base).length+10),
      Steps (Turing.TM2.step program) t
        (cfg .start (records xs.reverse++tail) (records base) [] [] 0)
        (cfg .start tail (records (dedupInto xs base)) [] [] 0) := by
  induction xs generalizing tail with
  | nil => exact ⟨0,by simp,.nil _⟩
  | cons x xs ih =>
    obtain ⟨t,ht,H⟩ := ih (word x++.fence::tail)
    obtain ⟨s,hs,S⟩ := process_one x (dedupInto xs base) tail
    have H' := H.thenDo S
    have hl := dedupInto_length xs base
    have he : records (x::xs).reverse++tail = records xs.reverse++(word x++.fence::tail) := by
      simp [List.reverse_cons,records,List.append_assoc]
    have hr : (records (x::xs)).length = x.length+1+(records xs).length := by
      rw [RecordLookupTM2.records_cons]
      simp [RecordLookupTM2.word_length]
      omega
    have hs' : s ≤ 9*(records (x::xs)).length+5*(records base).length+10 := by
      rw [hr]; omega
    have ht' : t ≤ xs.length*(9*(records (x::xs)).length+5*(records base).length+10) :=
      Nat.le_trans ht (Nat.mul_le_mul_left _ (by rw [hr]; omega))
    refine ⟨t+s,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    · rw [he,dedupInto_cons]; exact H'

theorem dedupInto_empty (xs : List (List Bool)) : dedupInto xs [] = Indexed.unique xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [dedupInto_cons,ih]
    simp only [RecordInsertTM2.insert,Indexed.unique,Indexed.mem_unique]
    by_cases h : x ∈ xs <;> simp [h]

/-- Complete exact deduplication on reversed record order, with a quadratic
standard-machine time bound in encoded length. The final table retains the
last occurrence, in the same order as Indexed.unique. -/
theorem unique_run (xs : List (List Bool)) :
    ∃ t ≤ (records xs).length*(9*(records xs).length+10)+1,
      Steps (Turing.TM2.step program) t (cfg .start (records xs.reverse) [] [] [] 0)
        (cfg .done [] (records (Indexed.unique xs)) [] [] 0) := by
  obtain ⟨t,ht,H⟩ := process_prefix xs [] []
  simp only [records,List.flatMap_nil,List.length_nil,Nat.mul_zero,Nat.add_zero,
    List.append_nil,dedupInto_empty] at ht H
  have F := H.thenDo (Steps.cons (start_empty (records (Indexed.unique xs))) (Steps.nil _))
  refine ⟨t+1,?_,?_⟩
  · have hl := RecordInsertTM2.records_length_ge xs
    exact Nat.add_le_add_right (Nat.le_trans ht (Nat.mul_le_mul_right _ hl)) 1
  · simpa [records] using F

theorem encoded_unique_run {A : Type} [DecidableEq A] (fields : A → List Nat)
    (inj : Function.Injective fields) (xs : List A) :
    let data := records (xs.map (RecordEncoding.key fields))
    ∃ t ≤ data.length*(9*data.length+10)+1,
      Steps (Turing.TM2.step program) t
        (cfg .start (records (xs.reverse.map (RecordEncoding.key fields))) [] [] [] 0)
        (cfg .done [] (records ((Indexed.unique xs).map (RecordEncoding.key fields))) [] [] 0) := by
  have H := unique_run (xs.map (RecordEncoding.key fields))
  rw [← List.map_reverse,RecordEncoding.key_unique fields inj] at H
  exact H

#print axioms encoded_unique_run
#print axioms process_one
#print axioms unique_run
end ViramelisII.RecordUniqueTM2
