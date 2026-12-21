module
public import Viramelis_II_MarkRegistryPassTM2

@[expose] public section
namespace ViramelisII.RecordOrderTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA fenceA bit word records)

inductive Idx | input | scratch | output
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
inductive Label | start | scan | restore | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := .pop a setA (.push b Vars.a (jump l))
def program : Label → Stmt
 | .start => .peek .input setA (.branch emptyA (jump .done) (jump .scan))
 | .scan => .pop .input setA (.branch fenceA (.push .output (fun _ => .fence) (jump .restore))
     (.push .scratch Vars.a (jump .scan)))
 | .restore => .peek .scratch setA (.branch emptyA (jump .start) (move .scratch .output .restore))
 | .done => .halt
def mem (a b c : List Sym) : Idx → List Sym
 | .input => a
 | .scratch => b
 | .output => c
def cfg (q : Label) (a b c : List Sym) : Cfg := ⟨some q,blankVars,mem a b c⟩
@[simp] theorem mem_i (a b c : List Sym) : mem a b c .input=a := rfl
@[simp] theorem mem_s (a b c : List Sym) : mem a b c .scratch=b := rfl
@[simp] theorem mem_o (a b c : List Sym) : mem a b c .output=c := rfl
@[simp] theorem upd_i (a b c x : List Sym) : Function.update (mem a b c) .input x=mem x b c := by funext k; cases k <;> rfl
@[simp] theorem upd_s (a b c x : List Sym) : Function.update (mem a b c) .scratch x=mem a x c := by funext k; cases k <;> rfl
@[simp] theorem upd_o (a b c x : List Sym) : Function.update (mem a b c) .output x=mem a b x := by funext k; cases k <;> rfl

theorem read_word (x : List Bool) (tail scratch out : List Sym) :
    Steps (Turing.TM2.step program) x.length
      (cfg .scan (word x++tail) scratch out) (cfg .scan tail ((word x).reverse++scratch) out) := by
  induction x generalizing scratch with
  | nil => exact Steps.nil _
  | cons b x ih =>
    have H : Turing.TM2.step program (cfg .scan (word (b::x)++tail) scratch out) =
        some (cfg .scan (word x++tail) (bit b::scratch) out) := by
      cases b <;> simp [program,cfg,jump,setA,fenceA,blankVars,word,bit]
    simpa [word,List.reverse_cons,List.append_assoc] using Steps.cons H (ih (bit b::scratch))
theorem drain (x : List Sym) (tail out : List Sym) (h : StackCopyTM2.clean x) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg .restore tail x out) (cfg .start tail [] (x.reverse++out)) := by
  induction x generalizing out with
  | nil => exact Steps.cons (by simp [program,cfg,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a xs ih =>
    have ha := h a (by simp)
    have H : Turing.TM2.step program (cfg .restore tail (a::xs) out) =
      some (cfg .restore tail xs (a::out)) := by simp [program,cfg,jump,move,setA,emptyA,blankVars,ha]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using Steps.cons H (ih (a::out) (fun b hb => h b (by simp [hb])))
theorem clean_word (x : List Bool) : StackCopyTM2.clean (word x) := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  cases b <;> decide
theorem clean_records (xs : List (List Bool)) : StackCopyTM2.clean (records xs) := by
  induction xs with
  | nil => simp [StackCopyTM2.clean,records]
  | cons x xs ih =>
    intro a ha
    rw [RecordLookupTM2.records_cons] at ha
    simp only [List.mem_append,List.mem_cons] at ha
    rcases ha with h|h|h
    · exact clean_word x a h
    · subst a; decide
    · exact ih a h

theorem one_record (x : List Bool) (tail out : List Sym) :
    Steps (Turing.TM2.step program) (2*x.length+3)
      (cfg .start (word x++.fence::tail) [] out) (cfg .start tail [] (word x++.fence::out)) := by
  have A : Turing.TM2.step program (cfg .start (word x++.fence::tail) [] out) =
      some (cfg .scan (word x++.fence::tail) [] out) := by cases x with
    | nil => rfl
    | cons b x => cases b <;> rfl
  have B := read_word x (.fence::tail) [] out
  simp only [List.append_nil] at B
  have J : Turing.TM2.step program (cfg .scan (.fence::tail) (word x).reverse out) =
      some (cfg .restore tail (word x).reverse (.fence::out)) := by simp [program,cfg,jump,setA,fenceA,blankVars]
  have D := drain (word x).reverse tail (.fence::out)
    (by intro a ha; exact clean_word x a (by simpa using ha))
  rw [List.reverse_reverse,List.length_reverse,RecordLookupTM2.word_length] at D
  have E := (Steps.cons A B).thenDo (Steps.cons J D)
  convert E using 1
  omega

theorem record_order (xs : List (List Bool)) (out : List Sym) :
    Steps (Turing.TM2.step program) (2*(records xs).length+xs.length+1)
      (cfg .start (records xs) [] out) (cfg .done [] [] (records xs.reverse++out)) := by
  induction xs generalizing out with
  | nil => exact Steps.cons (by simp [records,program,cfg,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons x xs ih =>
    have A := one_record x (records xs) out
    have H := ih (word x++.fence::out)
    have E := A.thenDo H
    convert E using 1 <;> simp [records,List.reverse_cons,List.flatMap_append,List.append_assoc,RecordLookupTM2.word_length]; omega

#print axioms record_order
end ViramelisII.RecordOrderTM2
