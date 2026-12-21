module
public import Viramelis_II_RecordIndexTM2

@[expose] public section
namespace ViramelisII.RecordInsertTM2
open FieldMachine (Sym)
open Controller (Steps)
open RecordLookupTM2 (Idx Vars blankVars setA emptyA mem word records bit)
open Turing.TM2.Stmt

inductive Label
  | lookup (q : RecordLookupTM2.Label)
  | copy | prepend | discard | clear | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))

def liftStmt : RecordLookupTM2.Stmt → Stmt
  | .push k f t => .push k f (liftStmt t)
  | .peek k f t => .peek k f (liftStmt t)
  | .pop k f t => .pop k f (liftStmt t)
  | .load f t => .load f (liftStmt t)
  | .branch f t u => .branch f (liftStmt t) (liftStmt u)
  | .goto f => .goto fun v => .lookup (f v)
  | .halt => .halt

def program : Label → Stmt
  | .lookup (.done true) => jump .discard
  | .lookup (.done false) => push .data (fun _ => .fence) (jump .copy)
  | .lookup q => liftStmt (RecordLookupTM2.program q)
  | .copy => peek .key setA (branch emptyA (jump .prepend) (move .key .keyScratch .copy))
  | .prepend => peek .keyScratch setA (branch emptyA (jump .clear) (move .keyScratch .data .prepend))
  | .discard => peek .key setA (branch emptyA (jump .clear) (pop .key setA (jump .discard)))
  | .clear => peek .counter setA (branch emptyA (jump .done) (pop .counter setA (jump .clear)))
  | .done => .halt

def embed (c : RecordLookupTM2.Cfg) : Cfg := ⟨c.l.map Label.lookup,c.var,c.stk⟩
def cfg (q : Label) (ds key scratch : List Sym) (n : Nat) : Cfg :=
    ⟨some q,blankVars,mem ds key [] scratch n⟩

theorem lift_aux (t : RecordLookupTM2.Stmt) (v : Vars) (S : Idx → List Sym) :
    Turing.TM2.stepAux (liftStmt t) v S = embed (Turing.TM2.stepAux t v S) := by
  induction t generalizing v S with
  | push k f t ih => simp [liftStmt,ih]
  | peek k f t ih => simp [liftStmt,ih]
  | pop k f t ih => simp [liftStmt,ih]
  | load f t ih => simp [liftStmt,ih]
  | branch f t u ih1 ih2 => cases e : f v <;> simp [liftStmt,e,ih1,ih2]
  | goto f => rfl
  | halt => rfl

theorem halt_preserved {a b : RecordLookupTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RecordLookupTM2.program) t a b) (h : a.l = none) :
    b.l = none := by
  cases tr with
  | nil => exact h
  | cons e _ =>
    rcases a with ⟨l,v,S⟩
    simp at h
    subst l
    simp at e

theorem lift_trace {a b : RecordLookupTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RecordLookupTM2.program) t a b)
    (endLabel : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed a) (embed b) := by
  induction tr with
  | nil => exact .nil _
  | @cons n a b c e tail ih =>
    refine .cons ?_ (ih endLabel)
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp at e
    | some l =>
      cases l with
      | done val =>
        have hb : b = ⟨none,v,S⟩ := (Option.some.inj e).symm
        have hc := halt_preserved tail (show b.l = none by rw [hb])
        simp [hc] at endLabel
      | start =>
        have hb : b = Turing.TM2.stepAux (RecordLookupTM2.program .start) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | scan ok =>
        have hb : b = Turing.TM2.stepAux (RecordLookupTM2.program (.scan ok)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | restoreKey ok =>
        have hb : b = Turing.TM2.stepAux (RecordLookupTM2.program (.restoreKey ok)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | restoreData ok =>
        have hb : b = Turing.TM2.stepAux (RecordLookupTM2.program (.restoreData ok)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]

theorem lookup (xs : List (List Bool)) (key : List Bool) :
    ∃ t ≤ 4*(records xs).length+2,
      Steps (Turing.TM2.step program) t (cfg (.lookup .start) (records xs) (word key) [] 0)
        (cfg (.lookup (.done (xs.contains key))) (records xs) (word key) [] (xs.idxOf key)) := by
  obtain ⟨t,ht,H⟩ := RecordLookupTM2.lookup_run xs key 0
  have E := lift_trace H rfl
  refine ⟨t,ht,?_⟩
  simpa only [embed,RecordLookupTM2.cfg,Option.map_some,Nat.zero_add,cfg] using E

theorem found_step (ds ks : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg (.lookup (.done true)) ds ks [] n) =
      some (cfg .discard ds ks [] n) := by simp [program,jump,cfg]

theorem absent_step (ds ks : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg (.lookup (.done false)) ds ks [] n) =
      some (cfg .copy (.fence::ds) ks [] n) := by simp [program,jump,cfg]

theorem copy_one (ds ks ss : List Sym) (b : Bool) (n : Nat) :
    Turing.TM2.step program (cfg .copy ds (bit b::ks) ss n) =
      some (cfg .copy ds ks (bit b::ss) n) := by
  cases b <;> simp [program,jump,cfg,move,setA,emptyA,bit,blankVars]

theorem copy_end (ds ss : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg .copy ds [] ss n) =
      some (cfg .prepend ds [] ss n) := by simp [program,jump,cfg,setA,emptyA,blankVars]

theorem prepend_one (ds ss : List Sym) (b : Bool) (n : Nat) :
    Turing.TM2.step program (cfg .prepend ds [] (bit b::ss) n) =
      some (cfg .prepend (bit b::ds) [] ss n) := by
  cases b <;> simp [program,jump,cfg,move,setA,emptyA,bit,blankVars]

theorem prepend_end (ds : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg .prepend ds [] [] n) = some (cfg .clear ds [] [] n) := by
  simp [program,jump,cfg,setA,emptyA,blankVars]

theorem discard_one (ds ks : List Sym) (b : Bool) (n : Nat) :
    Turing.TM2.step program (cfg .discard ds (bit b::ks) [] n) = some (cfg .discard ds ks [] n) := by
  cases b <;> simp [program,jump,cfg,setA,emptyA,bit,blankVars]

theorem discard_end (ds : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg .discard ds [] [] n) = some (cfg .clear ds [] [] n) := by
  simp [program,jump,cfg,setA,emptyA,blankVars]

theorem clear_one (ds : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg .clear ds [] [] (n+1)) = some (cfg .clear ds [] [] n) := by
  simp [program,jump,cfg,setA,emptyA,blankVars,List.replicate_succ]

theorem clear_end (ds : List Sym) :
    Turing.TM2.step program (cfg .clear ds [] [] 0) = some (cfg .done ds [] [] 0) := by
  simp [program,jump,cfg,setA,emptyA,blankVars]

theorem copy_run (key : List Bool) (ds ss : List Sym) (n : Nat) :
    Steps (Turing.TM2.step program) (key.length+1) (cfg .copy ds (word key) ss n)
      (cfg .prepend ds [] ((word key).reverse++ss) n) := by
  induction key generalizing ss with
  | nil => simpa [word] using Steps.cons (copy_end ds ss n) (Steps.nil _)
  | cons b ks ih =>
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (copy_one ds (word ks) ss b n) (ih (bit b::ss))

theorem prepend_run (key : List Bool) (ds : List Sym) (n : Nat) :
    Steps (Turing.TM2.step program) (key.length+1) (cfg .prepend ds [] (word key) n)
      (cfg .clear ((word key).reverse++ds) [] [] n) := by
  induction key generalizing ds with
  | nil => simpa [word] using Steps.cons (prepend_end ds n) (Steps.nil _)
  | cons b ks ih =>
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (prepend_one ds (word ks) b n) (ih (bit b::ds))

theorem discard_run (key : List Bool) (ds : List Sym) (n : Nat) :
    Steps (Turing.TM2.step program) (key.length+1) (cfg .discard ds (word key) [] n)
      (cfg .clear ds [] [] n) := by
  induction key with
  | nil => simpa [word] using Steps.cons (discard_end ds n) (Steps.nil _)
  | cons b ks ih =>
    simpa [word,Nat.add_assoc] using Steps.cons (discard_one ds (word ks) b n) ih

theorem clear_run (ds : List Sym) (n : Nat) :
    Steps (Turing.TM2.step program) (n+1) (cfg .clear ds [] [] n) (cfg .done ds [] [] 0) := by
  induction n with
  | zero => exact Steps.cons (clear_end ds) (Steps.nil _)
  | succ n ih => exact Steps.cons (clear_one ds n) ih

def insert (key : List Bool) (xs : List (List Bool)) : List (List Bool) :=
  if key ∈ xs then xs else key::xs

theorem records_length_ge (xs : List (List Bool)) : xs.length ≤ (records xs).length := by
  induction xs with
  | nil => simp [records]
  | cons x xs ih =>
    rw [RecordLookupTM2.records_cons]
    simp only [List.length_cons,List.length_append,RecordLookupTM2.word_length]
    omega

theorem insert_run (key : List Bool) (xs : List (List Bool)) :
    ∃ t ≤ 5*(records xs).length+2*key.length+6,
      Steps (Turing.TM2.step program) t (cfg (.lookup .start) (records xs) (word key) [] 0)
        (cfg .done (records (insert key xs)) [] [] 0) := by
  obtain ⟨t,ht,H⟩ := lookup xs key
  have hn : xs.idxOf key ≤ xs.length := List.idxOf_le_length
  have hl := records_length_ge xs
  by_cases e : key ∈ xs
  · have eq : xs.contains key = true := List.contains_iff_mem.mpr e
    rw [eq] at H
    have H' := H.thenDo (Steps.cons (found_step (records xs) (word key) (xs.idxOf key))
      (discard_run key (records xs) (xs.idxOf key)))
    have F := H'.thenDo (clear_run (records xs) (xs.idxOf key))
    refine ⟨t+(key.length+1+1)+(xs.idxOf key+1),by omega,?_⟩
    simpa [insert,e] using F
  · have eq : xs.contains key = false := by simp [e]
    rw [eq] at H
    have C := copy_run key (.fence::records xs) [] (xs.idxOf key)
    have D := prepend_run key.reverse (.fence::records xs) (xs.idxOf key)
    rw [RecordLookupTM2.word_reverse,List.reverse_reverse] at D
    simp only [List.append_nil] at C
    have E := C.thenDo D
    have F := H.thenDo (Steps.cons (absent_step _ _ _) E)
    have G := F.thenDo (clear_run (word key++.fence::records xs) (xs.idxOf key))
    refine ⟨t+(key.length+1+(key.reverse.length+1)+1)+(xs.idxOf key+1),?_,?_⟩
    · simp only [List.length_reverse]; omega
    · simpa [insert,e,RecordLookupTM2.records_cons] using G

#print axioms insert_run
end ViramelisII.RecordInsertTM2
