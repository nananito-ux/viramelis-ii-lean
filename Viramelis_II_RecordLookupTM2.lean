module
public import Viramelis_II_TM2Bridge

@[expose] public section
namespace ViramelisII.RecordLookupTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt

/-- Fixed-alphabet record search. The source and key stacks are restored;
the counter is the first matching zero-based index (length if absent). -/
inductive Idx | data | key | dataScratch | keyScratch | counter
  deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

inductive Label
  | start | scan (ok : Bool) | restoreKey (ok : Bool) | restoreData (found : Bool) | done (found : Bool)
  deriving DecidableEq
noncomputable instance : Fintype Label := derive_fintype% Label

structure Vars where
  a : Sym
  b : Sym
noncomputable instance : Fintype Vars := derive_fintype% Vars

def blankVars : Vars := ⟨.blank,.blank⟩
def setA (v : Vars) (s : Option Sym) : Vars := { v with a := s.getD .blank }
def setB (v : Vars) (s : Option Sym) : Vars := { v with b := s.getD .blank }
def emptyA (v : Vars) : Bool := decide (v.a = .blank)
def emptyB (v : Vars) : Bool := decide (v.b = .blank)
def fenceA (v : Vars) : Bool := decide (v.a = .fence)
def same (v : Vars) : Bool := decide (v.a = v.b)

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))

def program : Label → Stmt
  | .start => peek .data setA (branch emptyA (jump (.restoreData false)) (jump (.scan true)))
  | .scan ok =>
    pop .data setA (push .dataScratch Vars.a (branch fenceA
      (peek .key setB (branch emptyB (jump (.restoreKey ok)) (jump (.restoreKey false))))
      (pop .key setB (branch emptyB (jump (.scan false))
        (push .keyScratch Vars.b (branch same (jump (.scan ok)) (jump (.scan false))))))))
  | .restoreKey ok => peek .keyScratch setA (branch emptyA
      (if ok then jump (.restoreData true) else push .counter (fun _ => .one) (jump .start))
      (move .keyScratch .key (.restoreKey ok)))
  | .restoreData found => peek .dataScratch setA (branch emptyA (jump (.done found)) (move .dataScratch .data (.restoreData found)))
  | .done _ => .halt

def mem (data key ds ks : List Sym) (count : Nat) : Idx → List Sym
  | .data => data
  | .key => key
  | .dataScratch => ds
  | .keyScratch => ks
  | .counter => List.replicate count .one

def cfg (q : Label) (data key ds ks : List Sym) (count : Nat) : Cfg :=
  ⟨some q,blankVars,mem data key ds ks count⟩

@[simp] theorem mem_data (a b c d : List Sym) (n : Nat) : mem a b c d n .data = a := rfl
@[simp] theorem mem_key (a b c d : List Sym) (n : Nat) : mem a b c d n .key = b := rfl
@[simp] theorem mem_ds (a b c d : List Sym) (n : Nat) : mem a b c d n .dataScratch = c := rfl
@[simp] theorem mem_ks (a b c d : List Sym) (n : Nat) : mem a b c d n .keyScratch = d := rfl
@[simp] theorem mem_count (a b c d : List Sym) (n : Nat) : mem a b c d n .counter = List.replicate n .one := rfl

@[simp] theorem update_data (a b c d x : List Sym) (n : Nat) :
    Function.update (mem a b c d n) .data x = mem x b c d n := by funext i; cases i <;> rfl
@[simp] theorem update_key (a b c d x : List Sym) (n : Nat) :
    Function.update (mem a b c d n) .key x = mem a x c d n := by funext i; cases i <;> rfl
@[simp] theorem update_ds (a b c d x : List Sym) (n : Nat) :
    Function.update (mem a b c d n) .dataScratch x = mem a b x d n := by funext i; cases i <;> rfl
@[simp] theorem update_ks (a b c d x : List Sym) (n : Nat) :
    Function.update (mem a b c d n) .keyScratch x = mem a b c x n := by funext i; cases i <;> rfl
@[simp] theorem update_counter (a b c d : List Sym) (n m : Nat) :
    Function.update (mem a b c d n) .counter (List.replicate m .one) = mem a b c d m := by funext i; cases i <;> rfl

def bit (b : Bool) : Sym := if b then .one else .zero
def word (w : List Bool) : List Sym := w.map bit
def records (xs : List (List Bool)) : List Sym := xs.flatMap (fun x => word x ++ [.fence])

-- Every transition resets the scratch registers except for a scan comparison.
-- Reset explicitly in the branch code to allow canonical configurations.

theorem start_empty (key ds : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg .start [] key ds [] n) =
      some (cfg (.restoreData false) [] key ds [] n) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem start_record (x : List Bool) (tail key ds : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg .start (word x ++ .fence::tail) key ds [] n) =
      some (cfg (.scan true) (word x ++ .fence::tail) key ds [] n) := by
  cases x with
  | nil => simp [program,cfg,jump,setA,emptyA,blankVars,word]
  | cons b x => cases b <;> simp [program,cfg,jump,setA,emptyA,blankVars,word,bit]

theorem scan_bits (ok a b : Bool) (xs ys ds ks : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg (.scan ok) (bit a::xs) (bit b::ys) ds ks n) =
      some (cfg (.scan (ok && (a == b))) xs ys (bit a::ds) (bit b::ks) n) := by
  cases ok <;> cases a <;> cases b <;>
    simp [program,cfg,jump,setA,setB,emptyB,fenceA,same,bit,blankVars]

theorem scan_noKey (ok a : Bool) (xs ds ks : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg (.scan ok) (bit a::xs) [] ds ks n) =
      some (cfg (.scan false) xs [] (bit a::ds) ks n) := by
  cases a <;> simp [program,cfg,jump,setA,setB,emptyB,fenceA,same,bit,blankVars]

theorem scan_end (ok : Bool) (tail : List Sym) (y : List Bool) (ds ks : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg (.scan ok) (.fence::tail) (word y) ds ks n) =
      some (cfg (.restoreKey (ok && y.isEmpty)) tail (word y) (.fence::ds) ks n) := by
  cases y with
  | nil => simp [program,cfg,jump,setA,setB,emptyB,fenceA,same,blankVars,word]
  | cons b y => cases b <;> simp [program,cfg,jump,setA,setB,emptyB,fenceA,same,bit,blankVars,word]

theorem restoreKey_one (ok : Bool) (xs ys ds ks : List Sym) (b : Bool) (n : Nat) :
    Turing.TM2.step program (cfg (.restoreKey ok) xs ys ds (bit b::ks) n) =
      some (cfg (.restoreKey ok) xs (bit b::ys) ds ks n) := by
  cases b <;> simp [program,cfg,jump,move,setA,emptyA,blankVars,bit]

theorem restoreKey_end (ok : Bool) (xs ys ds : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg (.restoreKey ok) xs ys ds [] n) =
      some (cfg (if ok then .restoreData true else .start) xs ys ds [] (if ok then n else n+1)) := by
  cases ok <;> simp [program,cfg,jump,move,setA,emptyA,blankVars,← List.replicate_succ]

theorem restoreData_one (found : Bool) (xs ys ds : List Sym) (a : Sym) (h : a ≠ .blank) (n : Nat) :
    Turing.TM2.step program (cfg (.restoreData found) xs ys (a::ds) [] n) =
      some (cfg (.restoreData found) (a::xs) ys ds [] n) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,h]

theorem restoreData_end (found : Bool) (xs ys : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg (.restoreData found) xs ys [] [] n) =
      some (cfg (.done found) xs ys [] [] n) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]


theorem scan_run (x y : List Bool) (ok : Bool) (tail ds ks : List Sym) (n : Nat) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg (.scan ok) (word x ++ .fence::tail) (word y) ds ks n)
      (cfg (.restoreKey (ok && (x == y))) tail (word (y.drop x.length))
        (.fence::(word x).reverse++ds) ((word (y.take x.length)).reverse++ks) n) := by
  induction x generalizing y ok ds ks with
  | nil =>
    cases y with
    | nil => simpa [word] using Steps.cons (scan_end ok tail [] ds ks n) (Steps.nil _)
    | cons b y => simpa [word] using Steps.cons (scan_end ok tail (b::y) ds ks n) (Steps.nil _)
  | cons a xs ih =>
    cases y with
    | nil =>
      have h := ih [] false (bit a::ds) ks
      have E := Steps.cons (scan_noKey ok a (word xs++.fence::tail) ds ks n) h
      simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using E
    | cons b ys =>
      have h := ih ys (ok && (a == b)) (bit a::ds) (bit b::ks)
      have E := Steps.cons (scan_bits ok a b (word xs++.fence::tail) (word ys) ds ks n) h
      simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc,Bool.and_assoc] using E

theorem restoreKey_run (ok : Bool) (m : List Bool) (xs ys ds : List Sym) (n : Nat) :
    Steps (Turing.TM2.step program) (m.length+1)
      (cfg (.restoreKey ok) xs ys ds (word m) n)
      (cfg (if ok then .restoreData true else .start) xs ((word m).reverse++ys) ds []
        (if ok then n else n+1)) := by
  induction m generalizing ys with
  | nil => simpa [word] using Steps.cons (restoreKey_end ok xs ys ds n) (Steps.nil _)
  | cons b m ih =>
    have h := Steps.cons (restoreKey_one ok xs ys ds (word m) b n) (ih (bit b::ys))
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using h

theorem restoreData_run (found : Bool) (xs ys ds : List Sym) (n : Nat) (h : ∀ a ∈ ds, a ≠ .blank) :
    Steps (Turing.TM2.step program) (ds.length+1) (cfg (.restoreData found) xs ys ds [] n)
      (cfg (.done found) (ds.reverse++xs) ys [] [] n) := by
  induction ds generalizing xs with
  | nil => simpa using Steps.cons (restoreData_end found xs ys n) (Steps.nil _)
  | cons a ds ih =>
    have H := Steps.cons (restoreData_one found xs ys ds a (h a List.mem_cons_self) n)
      (ih (a::xs) (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using H

theorem word_nonblank (w : List Bool) : ∀ a ∈ word w, a ≠ .blank := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  cases b <;> decide

theorem word_length (w : List Bool) : (word w).length = w.length := List.length_map _

theorem word_reverse (w : List Bool) : word w.reverse = (word w).reverse := by
  simp [word,List.map_reverse]

theorem word_append (x y : List Bool) : word (x++y) = word x++word y := List.map_append

theorem record_run (x y : List Bool) (tail ds : List Sym) (n : Nat) :
    let same := (x == y)
    Steps (Turing.TM2.step program) (x.length+min x.length y.length+3)
      (cfg .start (word x++.fence::tail) (word y) ds [] n)
      (cfg (if same then .restoreData true else .start) tail (word y)
        (.fence::(word x).reverse++ds) [] (if same then n else n+1)) := by
  have H := Steps.cons (start_record x tail (word y) ds n)
    (scan_run x y true tail ds [] n)
  simp only [Bool.true_and,List.append_nil] at H
  have E := restoreKey_run (x == y) (y.take x.length).reverse tail
      (word (y.drop x.length)) (.fence::(word x).reverse++ds) n
  rw [word_reverse,List.reverse_reverse,← word_append,List.take_append_drop] at E
  have F := H.thenDo E
  simpa [List.length_reverse,List.length_take,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using F

theorem records_cons (x : List Bool) (xs : List (List Bool)) :
    records (x::xs) = word x++.fence::records xs := by simp [records,List.append_assoc]

theorem records_nonblank (xs : List (List Bool)) : ∀ a ∈ records xs, a ≠ .blank := by
  intro a h
  obtain ⟨w,_,hw⟩ := List.mem_flatMap.mp h
  simp only [List.mem_append,List.mem_singleton] at hw
  rcases hw with hw|rfl
  · exact word_nonblank w a hw
  · decide



theorem extendScratch_nonblank (x : List Bool) (ds : List Sym)
    (h : ∀ a ∈ ds, a ≠ .blank) : ∀ a ∈ (.fence::(word x).reverse++ds), a ≠ .blank := by
  intro a ha
  simp only [List.mem_cons,List.mem_append,List.mem_reverse] at ha
  rcases ha with (rfl | hx) | hd
  · decide
  · exact word_nonblank x a hx
  · exact h a hd

theorem extendScratch_reverse (x : List Bool) (ds tail : List Sym) :
    (.fence::(word x).reverse++ds).reverse++tail = ds.reverse++word x++.fence::tail := by
  simp [List.reverse_cons,List.reverse_append,List.append_assoc]

theorem searchLoop (xs : List (List Bool)) (key : List Bool) (ds : List Sym) (n : Nat)
    (h : ∀ a ∈ ds, a ≠ .blank) :
    ∃ t ds' tail,
      Steps (Turing.TM2.step program) t
        (cfg .start (records xs) (word key) ds [] n)
        (cfg (.restoreData (xs.contains key)) tail (word key) ds' [] (n+xs.idxOf key)) ∧
      t ≤ 3*(records xs).length+1 ∧
      ds'.reverse++tail = ds.reverse++records xs ∧
      (∀ a ∈ ds', a ≠ .blank) := by
  induction xs generalizing ds n with
  | nil =>
    refine ⟨1,ds,[],?_,by simp [records],by simp [records],h⟩
    simpa [records] using Steps.cons (start_empty (word key) ds n) (Steps.nil _)
  | cons x xs ih =>
    let ds' := .fence::(word x).reverse++ds
    have H := record_run x key (records xs) ds n
    have hn := extendScratch_nonblank x ds h
    have he := extendScratch_reverse x ds (records xs)
    have hlen : (records (x::xs)).length = x.length+1+(records xs).length := by
      rw [records_cons]
      simp [word_length]
      omega
    by_cases e : x = key
    · subst key
      refine ⟨x.length+min x.length x.length+3,ds',records xs,?_,?_,?_,hn⟩
      · simpa [ds',records_cons,List.contains_cons] using H
      · rw [hlen]; omega
      · rw [records_cons]; simp [ds',List.append_assoc]
    · have eq : (x == key) = false := by simp [e]
      have hstep : Steps (Turing.TM2.step program) (x.length+min x.length key.length+3)
        (cfg .start (records (x::xs)) (word key) ds [] n)
        (cfg .start (records xs) (word key) ds' [] (n+1)) := by
        simpa [ds',records_cons,eq] using H
      obtain ⟨t,ds'',tail,hr,ht,he',hn'⟩ := ih ds' (n+1) hn
      refine ⟨(x.length+min x.length key.length+3)+t,ds'',tail,?_,?_,?_,hn'⟩
      · simpa [List.idxOf_cons,List.contains_cons,eq,Ne.symm e,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hstep.thenDo hr
      · rw [hlen]; omega
      · rw [he',he,records_cons,List.append_assoc]

/-- Linear-time search in the length of the encoded record table.
Both the table and search key are restored; the unary counter accumulates
the exact index, or the number of records if no matching record exists. -/
theorem lookup_run (xs : List (List Bool)) (key : List Bool) (n : Nat) :
    ∃ t ≤ 4*(records xs).length+2,
      Steps (Turing.TM2.step program) t (cfg .start (records xs) (word key) [] [] n)
        (cfg (.done (xs.contains key)) (records xs) (word key) [] [] (n+xs.idxOf key)) := by
  obtain ⟨t,ds,tail,hr,ht,he,hn⟩ := searchLoop xs key [] n (by simp)
  have he' : ds.reverse++tail = records xs := by simpa using he
  have H := restoreData_run (xs.contains key) tail (word key) ds (n+xs.idxOf key) hn
  rw [he'] at H
  have hlen := congrArg List.length he'
  simp at hlen
  exact ⟨t+(ds.length+1),by omega,hr.thenDo H⟩

#print axioms lookup_run
#print axioms record_run
end ViramelisII.RecordLookupTM2
