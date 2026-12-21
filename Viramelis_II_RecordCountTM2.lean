module
public import Viramelis_II_PathAdjacentTM2

@[expose] public section
namespace ViramelisII.RecordCountTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA fenceA bit word records)
open ShadeDecodeTM2 (Idx mem)

inductive Label
  | start | scan | restore | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))

def program : Label → Stmt
  | .start => push .output (fun _ => .zero) (jump .scan)
  | .scan => pop .input setA (branch emptyA (jump .restore)
      (push .scratch Vars.a (branch fenceA (push .output (fun _ => .one) (jump .scan)) (jump .scan))))
  | .restore => peek .scratch setA (branch emptyA (jump .done) (move .scratch .input .restore))
  | .done => .halt

def cfg (q : Label) (inp scratch : List Sym) (res : List Sym) : Cfg := ⟨some q,blankVars,mem inp scratch [] res⟩

theorem start_step (inp : List Sym) :
    Turing.TM2.step program (cfg .start inp [] []) =
      some (cfg .scan inp [] [.zero]) := by simp [program,cfg,jump]

theorem scan_bit (b : Bool) (tail ss res : List Sym) :
    Turing.TM2.step program (cfg .scan (bit b::tail) ss res) =
      some (cfg .scan tail (bit b::ss) res) := by
  cases b <;> simp [program,cfg,jump,setA,emptyA,fenceA,bit,blankVars]

theorem scan_fence (tail ss res : List Sym) :
    Turing.TM2.step program (cfg .scan (.fence::tail) ss res) =
      some (cfg .scan tail (.fence::ss) (.one::res)) := by
  simp [program,cfg,jump,setA,emptyA,fenceA,blankVars]

theorem scan_end (ss res : List Sym) :
    Turing.TM2.step program (cfg .scan [] ss res) =
      some (cfg .restore [] ss res) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem restore_one (tail ss res : List Sym) (a : Sym) (h : a ≠ .blank) :
    Turing.TM2.step program (cfg .restore tail (a::ss) res) =
      some (cfg .restore (a::tail) ss res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,h]

theorem restore_end (tail res : List Sym) :
    Turing.TM2.step program (cfg .restore tail [] res) = some (cfg .done tail [] res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem scan_word (x : List Bool) (tail ss res : List Sym) :
    Steps (Turing.TM2.step program) x.length
      (cfg .scan (word x++tail) ss res)
      (cfg .scan tail ((word x).reverse++ss) res) := by
  induction x generalizing ss with
  | nil => simpa [word] using Steps.nil (cfg .scan tail ss res)
  | cons b xs ih =>
    simpa [word,List.reverse_cons,List.append_assoc] using
      Steps.cons (scan_bit b (word xs++tail) ss res) (ih (bit b::ss))

theorem scan_record (x : List Bool) (tail ss res : List Sym) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg .scan (word x++.fence::tail) ss res)
      (cfg .scan tail (.fence::(word x).reverse++ss) (.one::res)) := by
  exact (scan_word x (.fence::tail) ss res).thenDo
    (Steps.cons (scan_fence tail ((word x).reverse++ss) res) (Steps.nil _))

theorem scan_all (xs : List (List Bool)) (ss res : List Sym) :
    Steps (Turing.TM2.step program) ((records xs).length+1)
      (cfg .scan (records xs) ss res)
      (cfg .restore [] ((records xs).reverse++ss) (List.replicate xs.length .one++res)) := by
  induction xs generalizing ss res with
  | nil => simpa [records] using Steps.cons (scan_end ss res) (Steps.nil _)
  | cons x xs ih =>
    have H := (scan_record x (records xs) ss res).thenDo (ih (.fence::(word x).reverse++ss) (.one::res))
    have R : List.replicate xs.length Sym.one ++ Sym.one::res = List.replicate (xs.length+1) .one++res := by
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [R] at H
    convert H using 1 <;>
      simp [RecordLookupTM2.records_cons,List.reverse_append,List.reverse_cons,List.append_assoc,
        RecordLookupTM2.word_length]; omega

theorem restore_run (tail ss res : List Sym) (h : ∀ a ∈ ss, a ≠ .blank) :
    Steps (Turing.TM2.step program) (ss.length+1) (cfg .restore tail ss res)
      (cfg .done (ss.reverse++tail) [] res) := by
  induction ss generalizing tail with
  | nil => simpa using Steps.cons (restore_end tail res) (Steps.nil _)
  | cons a ss ih =>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (restore_one tail ss res a (h a List.mem_cons_self))
        (ih (a::tail) (fun b hb => h b (List.mem_cons_of_mem _ hb)))

/-- Exact unary number of records, preserving the original table. -/
theorem count_run (xs : List (List Bool)) :
    Steps (Turing.TM2.step program) (2*(records xs).length+3)
      (cfg .start (records xs) [] [])
      (cfg .done (records xs) [] (List.replicate xs.length .one++[.zero])) := by
  have H := Steps.cons (start_step (records xs)) (scan_all xs [] [.zero])
  simp only [List.append_nil] at H
  have E := restore_run [] (records xs).reverse (List.replicate xs.length .one++[.zero])
    (by simpa using RecordLookupTM2.records_nonblank xs)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at E
  have F := H.thenDo E
  convert F using 1
  omega

#print axioms count_run
end ViramelisII.RecordCountTM2
