module
public import Viramelis_II_RecordUniqueTM2

@[expose] public section
namespace ViramelisII.RecordFilterTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA setB emptyA emptyB fenceA same word bit records)

inductive Idx | data | key | dataScratch | keyScratch | outRev | result
  deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

inductive Label
  | start | scan (ok : Bool) | restoreKey (ok : Bool) | payload (keep : Bool)
  | restoreData | reverseOut | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))

/-- Each row contains an encoded key and payload, both fence-terminated.
The fixed machine copies all and only matching payloads, preserving order,
and restores input and query. -/
def program : Label → Stmt
  | .start => peek .data setA (branch emptyA (jump .restoreData) (jump (.scan true)))
  | .scan ok =>
    pop .data setA (push .dataScratch Vars.a (branch fenceA
      (peek .key setB (branch emptyB (jump (.restoreKey ok)) (jump (.restoreKey false))))
      (pop .key setB (branch emptyB (jump (.scan false))
        (push .keyScratch Vars.b (branch same (jump (.scan ok)) (jump (.scan false))))))))
  | .restoreKey ok => peek .keyScratch setA (branch emptyA (jump (.payload ok))
      (move .keyScratch .key (.restoreKey ok)))
  | .payload keep =>
    pop .data setA (push .dataScratch Vars.a
      (if keep then push .outRev Vars.a (branch fenceA (jump .start) (jump (.payload keep)))
       else branch fenceA (jump .start) (jump (.payload keep))))
  | .restoreData => peek .dataScratch setA (branch emptyA (jump .reverseOut)
      (move .dataScratch .data .restoreData))
  | .reverseOut => peek .outRev setA (branch emptyA (jump .done) (move .outRev .result .reverseOut))
  | .done => .halt

def mem (data key ds ks out res : List Sym) : Idx → List Sym
  | .data => data
  | .key => key
  | .dataScratch => ds
  | .keyScratch => ks
  | .outRev => out
  | .result => res

def cfg (q : Label) (data key ds ks out res : List Sym) : Cfg := ⟨some q,blankVars,mem data key ds ks out res⟩

@[simp] theorem mem_data (a b c d e f : List Sym) : mem a b c d e f .data = a := rfl
@[simp] theorem mem_key (a b c d e f : List Sym) : mem a b c d e f .key = b := rfl
@[simp] theorem mem_ds (a b c d e f : List Sym) : mem a b c d e f .dataScratch = c := rfl
@[simp] theorem mem_ks (a b c d e f : List Sym) : mem a b c d e f .keyScratch = d := rfl
@[simp] theorem mem_out (a b c d e f : List Sym) : mem a b c d e f .outRev = e := rfl
@[simp] theorem mem_res (a b c d e f : List Sym) : mem a b c d e f .result = f := rfl
@[simp] theorem upd_data (a b c d e f x : List Sym) :
    Function.update (mem a b c d e f) .data x = mem x b c d e f := by funext i; cases i <;> rfl
@[simp] theorem upd_key (a b c d e f x : List Sym) :
    Function.update (mem a b c d e f) .key x = mem a x c d e f := by funext i; cases i <;> rfl
@[simp] theorem upd_ds (a b c d e f x : List Sym) :
    Function.update (mem a b c d e f) .dataScratch x = mem a b x d e f := by funext i; cases i <;> rfl
@[simp] theorem upd_ks (a b c d e f x : List Sym) :
    Function.update (mem a b c d e f) .keyScratch x = mem a b c x e f := by funext i; cases i <;> rfl
@[simp] theorem upd_out (a b c d e f x : List Sym) :
    Function.update (mem a b c d e f) .outRev x = mem a b c d x f := by funext i; cases i <;> rfl
@[simp] theorem upd_res (a b c d e f x : List Sym) :
    Function.update (mem a b c d e f) .result x = mem a b c d e x := by funext i; cases i <;> rfl

theorem start_empty (key ds out res : List Sym) :
    Turing.TM2.step program (cfg .start [] key ds [] out res) =
      some (cfg .restoreData [] key ds [] out res) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem start_record (x : List Bool) (tail key ds out res : List Sym) :
    Turing.TM2.step program (cfg .start (word x ++ .fence::tail) key ds [] out res) =
      some (cfg (.scan true) (word x ++ .fence::tail) key ds [] out res) := by
  cases x with
  | nil => simp [program,cfg,jump,setA,emptyA,blankVars,word]
  | cons b x => cases b <;> simp [program,cfg,jump,setA,emptyA,blankVars,word,bit]

theorem scan_bits (ok a b : Bool) (xs ys ds ks out res : List Sym) :
    Turing.TM2.step program (cfg (.scan ok) (bit a::xs) (bit b::ys) ds ks out res) =
      some (cfg (.scan (ok && (a == b))) xs ys (bit a::ds) (bit b::ks) out res) := by
  cases ok <;> cases a <;> cases b <;>
    simp [program,cfg,jump,setA,setB,emptyB,fenceA,same,bit,blankVars]

theorem scan_noKey (ok a : Bool) (xs ds ks out res : List Sym) :
    Turing.TM2.step program (cfg (.scan ok) (bit a::xs) [] ds ks out res) =
      some (cfg (.scan false) xs [] (bit a::ds) ks out res) := by
  cases a <;> simp [program,cfg,jump,setA,setB,emptyB,fenceA,same,bit,blankVars]

theorem scan_end (ok : Bool) (tail : List Sym) (y : List Bool) (ds ks out res : List Sym) :
    Turing.TM2.step program (cfg (.scan ok) (.fence::tail) (word y) ds ks out res) =
      some (cfg (.restoreKey (ok && y.isEmpty)) tail (word y) (.fence::ds) ks out res) := by
  cases y with
  | nil => simp [program,cfg,jump,setA,setB,emptyB,fenceA,same,blankVars,word]
  | cons b y => cases b <;> simp [program,cfg,jump,setA,setB,emptyB,fenceA,same,bit,blankVars,word]

theorem restoreKey_one (ok : Bool) (xs ys ds ks out res : List Sym) (b : Bool) :
    Turing.TM2.step program (cfg (.restoreKey ok) xs ys ds (bit b::ks) out res) =
      some (cfg (.restoreKey ok) xs (bit b::ys) ds ks out res) := by
  cases b <;> simp [program,cfg,jump,move,setA,emptyA,blankVars,bit]

theorem restoreKey_end (ok : Bool) (xs ys ds out res : List Sym) :
    Turing.TM2.step program (cfg (.restoreKey ok) xs ys ds [] out res) =
      some (cfg (.payload ok) xs ys ds [] out res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem payload_one (keep b : Bool) (tail key ds out res : List Sym) :
    Turing.TM2.step program (cfg (.payload keep) (bit b::tail) key ds [] out res) =
      some (cfg (.payload keep) tail key (bit b::ds) [] (if keep then bit b::out else out) res) := by
  cases keep <;> cases b <;> simp [program,cfg,jump,setA,fenceA,blankVars,bit]

theorem payload_end (keep : Bool) (tail key ds out res : List Sym) :
    Turing.TM2.step program (cfg (.payload keep) (.fence::tail) key ds [] out res) =
      some (cfg .start tail key (.fence::ds) [] (if keep then .fence::out else out) res) := by
  cases keep <;> simp [program,cfg,jump,setA,fenceA,blankVars]

theorem restoreData_one (xs ys ds out res : List Sym) (a : Sym) (h : a ≠ .blank) :
    Turing.TM2.step program (cfg .restoreData xs ys (a::ds) [] out res) =
      some (cfg .restoreData (a::xs) ys ds [] out res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,h]

theorem restoreData_end (xs ys out res : List Sym) :
    Turing.TM2.step program (cfg .restoreData xs ys [] [] out res) =
      some (cfg .reverseOut xs ys [] [] out res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem reverseOut_one (xs ys out res : List Sym) (a : Sym) (h : a ≠ .blank) :
    Turing.TM2.step program (cfg .reverseOut xs ys [] [] (a::out) res) =
      some (cfg .reverseOut xs ys [] [] out (a::res)) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,h]

theorem reverseOut_end (xs ys res : List Sym) :
    Turing.TM2.step program (cfg .reverseOut xs ys [] [] [] res) =
      some (cfg .done xs ys [] [] [] res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem scan_run (x y : List Bool) (ok : Bool) (tail ds ks out res : List Sym) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg (.scan ok) (word x ++ .fence::tail) (word y) ds ks out res)
      (cfg (.restoreKey (ok && (x == y))) tail (word (y.drop x.length))
        (.fence::(word x).reverse++ds) ((word (y.take x.length)).reverse++ks) out res) := by
  induction x generalizing y ok ds ks with
  | nil =>
    cases y with
    | nil => simpa [word] using Steps.cons (scan_end ok tail [] ds ks out res) (Steps.nil _)
    | cons b y => simpa [word] using Steps.cons (scan_end ok tail (b::y) ds ks out res) (Steps.nil _)
  | cons a xs ih =>
    cases y with
    | nil =>
      have h := ih [] false (bit a::ds) ks
      have E := Steps.cons (scan_noKey ok a (word xs++.fence::tail) ds ks out res) h
      simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using E
    | cons b ys =>
      have h := ih ys (ok && (a == b)) (bit a::ds) (bit b::ks)
      have E := Steps.cons (scan_bits ok a b (word xs++.fence::tail) (word ys) ds ks out res) h
      simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc,Bool.and_assoc] using E

theorem restoreKey_run (ok : Bool) (m : List Bool) (xs ys ds out res : List Sym) :
    Steps (Turing.TM2.step program) (m.length+1)
      (cfg (.restoreKey ok) xs ys ds (word m) out res)
      (cfg (.payload ok) xs ((word m).reverse++ys) ds [] out res) := by
  induction m generalizing ys with
  | nil => simpa [word] using Steps.cons (restoreKey_end ok xs ys ds out res) (Steps.nil _)
  | cons b m ih =>
    have h := Steps.cons (restoreKey_one ok xs ys ds (word m) out res b) (ih (bit b::ys))
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using h

theorem payload_run (x : List Bool) (keep : Bool) (tail key ds out res : List Sym) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg (.payload keep) (word x++.fence::tail) key ds [] out res)
      (cfg .start tail key (.fence::(word x).reverse++ds) []
        (if keep then .fence::(word x).reverse++out else out) res) := by
  induction x generalizing ds out with
  | nil => simpa [word] using Steps.cons (payload_end keep tail key ds out res) (Steps.nil _)
  | cons b xs ih =>
    have H := Steps.cons (payload_one keep b (word xs++.fence::tail) key ds out res)
      (ih (bit b::ds) (if keep then bit b::out else out))
    cases keep <;> simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using H

theorem restoreData_run (xs ys ds out res : List Sym) (h : ∀ a ∈ ds, a ≠ .blank) :
    Steps (Turing.TM2.step program) (ds.length+1) (cfg .restoreData xs ys ds [] out res)
      (cfg .reverseOut (ds.reverse++xs) ys [] [] out res) := by
  induction ds generalizing xs with
  | nil => simpa using Steps.cons (restoreData_end xs ys out res) (Steps.nil _)
  | cons a ds ih =>
    have H := Steps.cons (restoreData_one xs ys ds out res a (h a List.mem_cons_self))
      (ih (a::xs) (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using H

theorem reverseOut_run (xs ys out res : List Sym) (h : ∀ a ∈ out, a ≠ .blank) :
    Steps (Turing.TM2.step program) (out.length+1) (cfg .reverseOut xs ys [] [] out res)
      (cfg .done xs ys [] [] [] (out.reverse++res)) := by
  induction out generalizing res with
  | nil => simpa using Steps.cons (reverseOut_end xs ys res) (Steps.nil _)
  | cons a out ih =>
    have H := Steps.cons (reverseOut_one xs ys out res a (h a List.mem_cons_self))
      (ih (a::res) (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using H

theorem row_run (x y payload : List Bool) (tail ds out res : List Sym) :
    let keep := (x == y)
    Steps (Turing.TM2.step program) (x.length+min x.length y.length+payload.length+4)
      (cfg .start (word x++.fence::(word payload++.fence::tail)) (word y) ds [] out res)
      (cfg .start tail (word y) (.fence::(word payload).reverse++(.fence::(word x).reverse++ds)) []
        (if keep then .fence::(word payload).reverse++out else out) res) := by
  have H := Steps.cons (start_record x (word payload++.fence::tail) (word y) ds out res)
    (scan_run x y true (word payload++.fence::tail) ds [] out res)
  simp only [Bool.true_and,List.append_nil] at H
  have E := restoreKey_run (x == y) (y.take x.length).reverse (word payload++.fence::tail)
      (word (y.drop x.length)) (.fence::(word x).reverse++ds) out res
  rw [RecordLookupTM2.word_reverse,List.reverse_reverse,← RecordLookupTM2.word_append,List.take_append_drop] at E
  have F := (H.thenDo E).thenDo (payload_run payload (x == y) tail (word y)
    (.fence::(word x).reverse++ds) out res)
  simpa [List.length_reverse,List.length_take,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using F

def rows (xs : List (List Bool × List Bool)) : List Sym :=
  xs.flatMap (fun x => word x.1++.fence::(word x.2++.fence::[]))

def filtered (key : List Bool) (xs : List (List Bool × List Bool)) : List (List Bool) :=
  (xs.filter fun x => x.1 == key).map Prod.snd

theorem rows_cons (k p : List Bool) (xs : List (List Bool × List Bool)) :
    rows ((k,p)::xs) = word k++.fence::(word p++.fence::rows xs) := by simp [rows,List.append_assoc]

theorem filtered_cons (k p key : List Bool) (xs : List (List Bool × List Bool)) :
    filtered key ((k,p)::xs) = if k == key then p::filtered key xs else filtered key xs := by
  by_cases e : k = key <;> simp [filtered,e]

theorem loop (xs : List (List Bool × List Bool)) (key : List Bool) (ds out res : List Sym)
    (hd : ∀ a ∈ ds, a ≠ .blank) (ho : ∀ a ∈ out, a ≠ .blank) :
    ∃ t ≤ 2*(rows xs).length+1,
      Steps (Turing.TM2.step program) t (cfg .start (rows xs) (word key) ds [] out res)
      (cfg .restoreData [] (word key) ((rows xs).reverse++ds) []
        ((records (filtered key xs)).reverse++out) res) := by
  induction xs generalizing ds out with
  | nil =>
    refine ⟨1,by simp [rows],?_⟩
    simpa [rows,filtered,records] using Steps.cons (start_empty (word key) ds out res) (Steps.nil _)
  | cons r xs ih =>
    obtain ⟨k,p⟩ := r
    let ds' := .fence::(word p).reverse++(.fence::(word k).reverse++ds)
    let out' := if k == key then .fence::(word p).reverse++out else out
    have H := row_run k key p (rows xs) ds out res
    have hds := RecordLookupTM2.extendScratch_nonblank p _ (RecordLookupTM2.extendScratch_nonblank k ds hd)
    have hout : ∀ a ∈ out', a ≠ .blank := by
      by_cases e : k = key
      · simpa [out',e] using RecordLookupTM2.extendScratch_nonblank p out ho
      · simpa [out',e] using ho
    obtain ⟨t,ht,E⟩ := ih ds' out' hds hout
    have F := H.thenDo E
    refine ⟨k.length+min k.length key.length+p.length+4+t,?_,?_⟩
    · rw [rows_cons]
      simp only [List.length_append,List.length_cons,RecordLookupTM2.word_length]
      omega
    · rw [rows_cons,filtered_cons]
      by_cases e : k = key
      · subst k
        simp only [beq_self_eq_true,ite_true,RecordLookupTM2.records_cons] at F ⊢
        simpa [ds',out',List.reverse_cons,List.reverse_append,List.append_assoc] using F
      · have hb : (k == key) = false := by simp [e]
        simp only [hb,Bool.false_eq_true,ite_false] at F ⊢
        simpa [ds',out',hb,List.reverse_cons,List.reverse_append,List.append_assoc] using F


theorem rows_nonblank (xs : List (List Bool × List Bool)) : ∀ a ∈ rows xs, a ≠ .blank := by
  intro a h
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp h
  simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with hk | rfl | hp | rfl
  · exact RecordLookupTM2.word_nonblank r.1 a hk
  · decide
  · exact RecordLookupTM2.word_nonblank r.2 a hp
  · decide

theorem filtered_length (xs : List (List Bool × List Bool)) (key : List Bool) :
    (records (filtered key xs)).length ≤ (rows xs).length := by
  induction xs with
  | nil => simp [filtered,records,rows]
  | cons r xs ih =>
    obtain ⟨k,p⟩ := r
    rw [rows_cons,filtered_cons]
    by_cases e : k = key
    · simp [e,RecordLookupTM2.records_cons] at *
      omega
    · have h : (k == key) = false := by simp [e]
      simp only [h,Bool.false_eq_true,ite_false,List.length_append,List.length_cons] at *
      omega

/-- Linear-time filter on alternating key and payload records. The query
and full table survive, and output contains exactly the selected payloads. -/
theorem filter_run (xs : List (List Bool × List Bool)) (key : List Bool) :
    ∃ t ≤ 4*(rows xs).length+3,
      Steps (Turing.TM2.step program) t (cfg .start (rows xs) (word key) [] [] [] [])
        (cfg .done (rows xs) (word key) [] [] [] (records (filtered key xs))) := by
  obtain ⟨t,ht,H⟩ := loop xs key [] [] [] (by simp) (by simp)
  simp only [List.append_nil] at H
  have E := restoreData_run [] (word key) (rows xs).reverse
    (records (filtered key xs)).reverse [] (by simpa using rows_nonblank xs)
  rw [List.reverse_reverse,List.append_nil] at E
  have F := reverseOut_run (rows xs) (word key) (records (filtered key xs)).reverse []
    (by simpa using RecordLookupTM2.records_nonblank (filtered key xs))
  rw [List.reverse_reverse,List.append_nil] at F
  have G := (H.thenDo E).thenDo F
  have hl := filtered_length xs key
  refine ⟨t+((rows xs).reverse.length+1)+((records (filtered key xs)).reverse.length+1),?_,G⟩
  simp only [List.length_reverse]
  omega

#print axioms filter_run
#print axioms row_run
#print axioms loop
end ViramelisII.RecordFilterTM2
