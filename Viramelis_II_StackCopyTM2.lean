module
public import Viramelis_II_GateRelationLoopTM2

@[expose] public section
namespace ViramelisII.StackCopyTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA)

inductive Idx | input | scratch | output
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
inductive Label | reverse | copy | restore | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := .pop a setA (.push b Vars.a (jump l))
def program : Label → Stmt
 | .reverse => .peek .input setA (.branch emptyA (jump .done) (move .input .output .reverse))
 | .copy => .peek .input setA (.branch emptyA (jump .restore)
      (.pop .input setA (.push .scratch Vars.a (.push .output Vars.a (jump .copy)))))
 | .restore => .peek .scratch setA (.branch emptyA (jump .done) (move .scratch .input .restore))
 | .done => .halt
def mem (input scratch out : List Sym) : Idx → List Sym
 | .input => input
 | .scratch => scratch
 | .output => out
def cfg (q : Label) (input scratch out : List Sym) : Cfg := ⟨some q,blankVars,mem input scratch out⟩
@[simp] theorem mem_i (a b c : List Sym) : mem a b c .input = a := rfl
@[simp] theorem mem_s (a b c : List Sym) : mem a b c .scratch = b := rfl
@[simp] theorem mem_o (a b c : List Sym) : mem a b c .output = c := rfl
@[simp] theorem upd_i (a b c x : List Sym) : Function.update (mem a b c) .input x = mem x b c := by funext k; cases k <;> rfl
@[simp] theorem upd_s (a b c x : List Sym) : Function.update (mem a b c) .scratch x = mem a x c := by funext k; cases k <;> rfl
@[simp] theorem upd_o (a b c x : List Sym) : Function.update (mem a b c) .output x = mem a b x := by funext k; cases k <;> rfl
def clean (xs : List Sym) : Prop := ∀ a∈xs,a≠.blank

theorem reverse_run (xs scratch out : List Sym) (h : clean xs) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (cfg .reverse xs scratch out) (cfg .done [] scratch (xs.reverse++out)) := by
  induction xs generalizing out with
  | nil => exact Steps.cons (by simp [program,cfg,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a xs ih =>
    have ha := h a (by simp)
    have H : Turing.TM2.step program (cfg .reverse (a::xs) scratch out) =
        some (cfg .reverse xs scratch (a::out)) := by simp [program,cfg,jump,move,setA,emptyA,blankVars,ha]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using Steps.cons H (ih (a::out) (fun b hb => h b (by simp [hb])))

theorem restore_run (xs input out : List Sym) (h : clean xs) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (cfg .restore input xs out) (cfg .done (xs.reverse++input) [] out) := by
  induction xs generalizing input with
  | nil => exact Steps.cons (by simp [program,cfg,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a xs ih =>
    have ha := h a (by simp)
    have H : Turing.TM2.step program (cfg .restore input (a::xs) out) =
        some (cfg .restore (a::input) xs out) := by simp [program,cfg,jump,move,setA,emptyA,blankVars,ha]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using Steps.cons H (ih (a::input) (fun b hb => h b (by simp [hb])))

theorem copy_scan (xs scratch out : List Sym) (h : clean xs) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (cfg .copy xs scratch out) (cfg .restore [] (xs.reverse++scratch) (xs.reverse++out)) := by
  induction xs generalizing scratch out with
  | nil => exact Steps.cons (by simp [program,cfg,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a xs ih =>
    have ha := h a (by simp)
    have H : Turing.TM2.step program (cfg .copy (a::xs) scratch out) =
        some (cfg .copy xs (a::scratch) (a::out)) := by simp [program,cfg,jump,setA,emptyA,blankVars,ha]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using Steps.cons H (ih (a::scratch) (a::out) (fun b hb => h b (by simp [hb])))

theorem reverse_copy (xs out : List Sym) (h : clean xs) :
    Steps (Turing.TM2.step program) (2*xs.length+2)
      (cfg .copy xs [] out) (cfg .done xs [] (xs.reverse++out)) := by
  have H := copy_scan xs [] out h
  simp at H
  have E := restore_run xs.reverse [] (xs.reverse++out) (by intro a ha; exact h a (by simpa using ha))
  simp at E
  have F := H.thenDo E
  convert F using 1
  omega

#print axioms reverse_run
#print axioms reverse_copy
end ViramelisII.StackCopyTM2
