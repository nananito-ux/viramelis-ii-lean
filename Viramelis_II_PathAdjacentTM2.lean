module
public import Viramelis_II_ShadeDecodeTM2

@[expose] public section
namespace ViramelisII.PathAdjacentTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA bit word)
open ShadeDecodeTM2 (Idx mem oneA)
open PathShade (adjacent)

inductive Label
  | start | scan (prev : Bool) | restore | reverseOut | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))

def program : Label → Stmt
  | .start => pop .input setA (branch emptyA (jump .restore)
      (push .scratch Vars.a (branch oneA (jump (.scan true)) (jump (.scan false)))))
  | .scan prev => pop .input setA (branch emptyA (jump .restore)
      (push .scratch Vars.a (push .revOut (fun v => bit (prev == oneA v))
        (branch oneA (jump (.scan true)) (jump (.scan false))))))
  | .restore => peek .scratch setA (branch emptyA (jump .reverseOut)
      (move .scratch .input .restore))
  | .reverseOut => peek .revOut setA (branch emptyA (jump .done) (move .revOut .output .reverseOut))
  | .done => .halt

def cfg (q : Label) (inp scratch out res : List Sym) : Cfg := ⟨some q,blankVars,mem inp scratch out res⟩

theorem start_empty (ss out res : List Sym) :
    Turing.TM2.step program (cfg .start [] ss out res) = some (cfg .restore [] ss out res) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem start_bit (b : Bool) (tail ss out res : List Sym) :
    Turing.TM2.step program (cfg .start (bit b::tail) ss out res) =
      some (cfg (.scan b) tail (bit b::ss) out res) := by
  cases b <;> simp [program,cfg,jump,setA,emptyA,blankVars,bit,oneA]

theorem scan_bit (p b : Bool) (tail ss out res : List Sym) :
    Turing.TM2.step program (cfg (.scan p) (bit b::tail) ss out res) =
      some (cfg (.scan b) tail (bit b::ss) (bit (p == b)::out) res) := by
  cases p <;> cases b <;> simp [program,cfg,jump,setA,emptyA,oneA,bit,blankVars]

theorem scan_end (p : Bool) (ss out res : List Sym) :
    Turing.TM2.step program (cfg (.scan p) [] ss out res) =
      some (cfg .restore [] ss out res) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem restore_one (tail ss out res : List Sym) (a : Sym) (h : a ≠ .blank) :
    Turing.TM2.step program (cfg .restore tail (a::ss) out res) =
      some (cfg .restore (a::tail) ss out res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,h]

theorem restore_end (tail out res : List Sym) :
    Turing.TM2.step program (cfg .restore tail [] out res) = some (cfg .reverseOut tail [] out res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem reverse_one (tail out res : List Sym) (b : Bool) :
    Turing.TM2.step program (cfg .reverseOut tail [] (bit b::out) res) =
      some (cfg .reverseOut tail [] out (bit b::res)) := by
  cases b <;> simp [program,cfg,jump,move,setA,emptyA,blankVars,bit]

theorem reverse_end (tail res : List Sym) :
    Turing.TM2.step program (cfg .reverseOut tail [] [] res) = some (cfg .done tail [] [] res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem scan_run (x : List Bool) (p : Bool) (ss out res : List Sym) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg (.scan p) (word x) ss out res)
      (cfg .restore [] ((word x).reverse++ss) ((word (adjacent (p::x))).reverse++out) res) := by
  induction x generalizing p ss out with
  | nil => simpa [word,adjacent] using Steps.cons (scan_end p ss out res) (Steps.nil _)
  | cons b xs ih =>
    have H := Steps.cons (scan_bit p b (word xs) ss out res) (ih b (bit b::ss) (bit (p == b)::out))
    simpa [word,adjacent,List.reverse_cons,List.append_assoc,Nat.add_assoc] using H

theorem scan_all (x : List Bool) :
    Steps (Turing.TM2.step program) (x.length+1)
      (cfg .start (word x) [] [] []) (cfg .restore [] (word x).reverse (word (adjacent x)).reverse []) := by
  cases x with
  | nil => simpa [word,adjacent] using Steps.cons (start_empty [] [] []) (Steps.nil _)
  | cons b xs =>
    have H := Steps.cons (start_bit b (word xs) [] [] []) (scan_run xs b [bit b] [] [])
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using H

theorem restore_run (tail ss out res : List Sym) (h : ∀ a ∈ ss, a ≠ .blank) :
    Steps (Turing.TM2.step program) (ss.length+1) (cfg .restore tail ss out res)
      (cfg .reverseOut (ss.reverse++tail) [] out res) := by
  induction ss generalizing tail with
  | nil => simpa using Steps.cons (restore_end tail out res) (Steps.nil _)
  | cons a ss ih =>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (restore_one tail ss out res a (h a List.mem_cons_self))
        (ih (a::tail) (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem reverse_run (tail : List Sym) (xs : List Bool) (res : List Sym) :
    Steps (Turing.TM2.step program) (xs.length+1) (cfg .reverseOut tail [] (word xs) res)
      (cfg .done tail [] [] ((word xs).reverse++res)) := by
  induction xs generalizing res with
  | nil => simpa [word] using Steps.cons (reverse_end tail res) (Steps.nil _)
  | cons b xs ih =>
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (reverse_one tail (word xs) res b) (ih (bit b::res))

theorem adjacent_run (x : List Bool) :
    ∃ t ≤ 3*x.length+3,
      Steps (Turing.TM2.step program) t (cfg .start (word x) [] [] [])
        (cfg .done (word x) [] [] (word (adjacent x))) := by
  have H := scan_all x
  have E := restore_run [] (word x).reverse (word (adjacent x)).reverse []
    (by simpa using RecordLookupTM2.word_nonblank x)
  rw [List.reverse_reverse,List.append_nil] at E
  have F := reverse_run (word x) (adjacent x).reverse []
  rw [RecordLookupTM2.word_reverse,List.reverse_reverse,List.append_nil] at F
  simp only [List.length_reverse,RecordLookupTM2.word_length,PathShade.adjacent_length] at E F
  exact ⟨_,by omega,(H.thenDo E).thenDo F⟩

#print axioms adjacent_run
end ViramelisII.PathAdjacentTM2
