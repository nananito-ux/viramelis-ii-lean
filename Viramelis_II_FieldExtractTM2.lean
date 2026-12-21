module
public import Viramelis_II_AllPhysicalTM2

@[expose] public section
namespace ViramelisII.FieldExtractTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA bit word)

inductive Idx | data | skip | savedData | savedSkip | out
  deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
inductive Label
  | choose | skipField | copyField | restoreData | restoreSkip | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))
def zeroA (v : Vars) : Bool := decide (v.a = .zero)
def oneA (v : Vars) : Bool := decide (v.a = .one)

def program : Label → Stmt
  | .choose => peek .skip setA (branch emptyA (jump .copyField) (jump .skipField))
  | .skipField => pop .data setA (branch oneA (push .savedData Vars.a (jump .skipField))
      (branch zeroA (push .savedData Vars.a (move .skip .savedSkip .choose)) (jump .bad)))
  | .copyField => pop .data setA (branch oneA (push .savedData Vars.a (push .out Vars.a (jump .copyField)))
      (branch zeroA (push .savedData Vars.a (jump .restoreData)) (jump .bad)))
  | .restoreData => peek .savedData setA (branch emptyA (jump .restoreSkip) (move .savedData .data .restoreData))
  | .restoreSkip => peek .savedSkip setA (branch emptyA (jump .done) (move .savedSkip .skip .restoreSkip))
  | .done | .bad => .halt

def mem (data saved out : List Sym) (skip back : Nat) : Idx → List Sym
  | .data => data
  | .skip => List.replicate skip .one
  | .savedData => saved
  | .savedSkip => List.replicate back .one
  | .out => out
def cfg (q : Label) (data saved out : List Sym) (skip back : Nat) : Cfg := ⟨some q,blankVars,mem data saved out skip back⟩
@[simp] theorem mem_data (d s o : List Sym) (n b : Nat) : mem d s o n b .data = d := rfl
@[simp] theorem mem_saved (d s o : List Sym) (n b : Nat) : mem d s o n b .savedData = s := rfl
@[simp] theorem mem_out (d s o : List Sym) (n b : Nat) : mem d s o n b .out = o := rfl
@[simp] theorem mem_skip (d s o : List Sym) (n b : Nat) : mem d s o n b .skip = List.replicate n .one := rfl
@[simp] theorem mem_back (d s o : List Sym) (n b : Nat) : mem d s o n b .savedSkip = List.replicate b .one := rfl
@[simp] theorem upd_data (d s o x : List Sym) (n b : Nat) : Function.update (mem d s o n b) .data x = mem x s o n b := by funext i; cases i <;> rfl
@[simp] theorem upd_saved (d s o x : List Sym) (n b : Nat) : Function.update (mem d s o n b) .savedData x = mem d x o n b := by funext i; cases i <;> rfl
@[simp] theorem upd_out (d s o x : List Sym) (n b : Nat) : Function.update (mem d s o n b) .out x = mem d s x n b := by funext i; cases i <;> rfl
@[simp] theorem upd_skip (d s o : List Sym) (n b x : Nat) : Function.update (mem d s o n b) .skip (List.replicate x .one) = mem d s o x b := by funext i; cases i <;> rfl
@[simp] theorem upd_back (d s o : List Sym) (n b x : Nat) : Function.update (mem d s o n b) .savedSkip (List.replicate x .one) = mem d s o n x := by funext i; cases i <;> rfl
@[simp] theorem head_marks (n : Nat) : (List.replicate (n+1) Sym.one).head?.getD Sym.blank = .one := rfl

def field (q : Nat) (tail : List Sym) : List Sym := List.replicate q .one++ .zero::tail
def fields (xs : List Nat) : List Sym := word (BitLanguage.toBits xs)
theorem fields_cons (x : Nat) (xs : List Nat) : fields (x::xs) = field x (fields xs) := by
  simp [fields,field,word,BitLanguage.toBits,BitLanguage.token,bit,List.append_assoc]

theorem choose_skip (d s o : List Sym) (n b : Nat) :
    Turing.TM2.step program (cfg .choose d s o (n+1) b) = some (cfg .skipField d s o (n+1) b) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]
theorem choose_copy (d s o : List Sym) (b : Nat) :
    Turing.TM2.step program (cfg .choose d s o 0 b) = some (cfg .copyField d s o 0 b) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]
theorem skip_one (d s o : List Sym) (n b : Nat) :
    Turing.TM2.step program (cfg .skipField (.one::d) s o n b) = some (cfg .skipField d (.one::s) o n b) := by
  simp [program,cfg,jump,setA,oneA,zeroA,blankVars]
theorem skip_zero (d s o : List Sym) (n b : Nat) :
    Turing.TM2.step program (cfg .skipField (.zero::d) s o (n+1) b) =
      some (cfg .choose d (.zero::s) o n (b+1)) := by
  simp [program,cfg,jump,move,setA,oneA,zeroA,blankVars,← List.replicate_succ]
theorem copy_one (d s o : List Sym) (n b : Nat) :
    Turing.TM2.step program (cfg .copyField (.one::d) s o n b) =
      some (cfg .copyField d (.one::s) (.one::o) n b) := by
  simp [program,cfg,jump,setA,oneA,zeroA,blankVars]
theorem copy_zero (d s o : List Sym) (n b : Nat) :
    Turing.TM2.step program (cfg .copyField (.zero::d) s o n b) =
      some (cfg .restoreData d (.zero::s) o n b) := by
  simp [program,cfg,jump,setA,oneA,zeroA,blankVars]
theorem restoreData_one (d s o : List Sym) (n b : Nat) (a : Sym) (h : a ≠ .blank) :
    Turing.TM2.step program (cfg .restoreData d (a::s) o n b) =
      some (cfg .restoreData (a::d) s o n b) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,h]
theorem restoreData_zero (d o : List Sym) (n b : Nat) :
    Turing.TM2.step program (cfg .restoreData d [] o n b) = some (cfg .restoreSkip d [] o n b) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]
theorem restoreSkip_one (d o : List Sym) (n b : Nat) :
    Turing.TM2.step program (cfg .restoreSkip d [] o n (b+1)) =
      some (cfg .restoreSkip d [] o (n+1) b) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,← List.replicate_succ]
theorem restoreSkip_zero (d o : List Sym) (n : Nat) :
    Turing.TM2.step program (cfg .restoreSkip d [] o n 0) = some (cfg .done d [] o n 0) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem skip_run (q : Nat) (tail s o : List Sym) (n b : Nat) :
    Steps (Turing.TM2.step program) (q+1) (cfg .skipField (field q tail) s o (n+1) b)
      (cfg .choose tail (.zero::List.replicate q .one++s) o n (b+1)) := by
  induction q generalizing s with
  | zero => simpa [field] using Steps.cons (skip_zero tail s o n b) (Steps.nil _)
  | succ q ih =>
    have H := Steps.cons (skip_one (field q tail) s o (n+1) b) (ih (.one::s))
    have R : List.replicate q Sym.one ++ Sym.one::s = List.replicate (q+1) .one++s := by
      rw [List.replicate_succ',List.append_assoc]; rfl
    simp only [List.cons_append] at H
    rw [R] at H
    simpa [field,List.replicate_succ,Nat.add_assoc] using H

theorem skip_all (xs : List Nat) (tail s o : List Sym) (n b : Nat) :
    Steps (Turing.TM2.step program) ((fields xs).length+xs.length)
      (cfg .choose (fields xs++tail) s o (n+xs.length) b)
      (cfg .choose tail ((fields xs).reverse++s) o n (b+xs.length)) := by
  induction xs generalizing s b with
  | nil => simpa [fields,BitLanguage.toBits,word] using Steps.nil (cfg .choose tail s o n b)
  | cons x xs ih =>
    have H := Steps.cons (choose_skip (field x (fields xs++tail)) s o (n+xs.length) b)
      (skip_run x (fields xs++tail) s o (n+xs.length) b)
    have E := H.thenDo (ih (.zero::List.replicate x .one++s) (b+1))
    convert E using 1 <;> simp [fields_cons,field,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega

theorem copy_run (q : Nat) (tail s o : List Sym) (b : Nat) :
    Steps (Turing.TM2.step program) (q+1) (cfg .copyField (field q tail) s o 0 b)
      (cfg .restoreData tail (.zero::List.replicate q .one++s) (List.replicate q .one++o) 0 b) := by
  induction q generalizing s o with
  | zero => simpa [field] using Steps.cons (copy_zero tail s o 0 b) (Steps.nil _)
  | succ q ih =>
    have H := Steps.cons (copy_one (field q tail) s o 0 b) (ih (.one::s) (.one::o))
    have R (u : List Sym) : List.replicate q Sym.one ++ Sym.one::u = List.replicate (q+1) .one++u := by
      rw [List.replicate_succ',List.append_assoc]; rfl
    simp only [List.cons_append] at H
    rw [R s,R o] at H
    simpa [field,List.replicate_succ,Nat.add_assoc] using H

theorem restoreData_run (tail s o : List Sym) (n b : Nat) (h : ∀ a ∈ s, a ≠ .blank) :
    Steps (Turing.TM2.step program) (s.length+1) (cfg .restoreData tail s o n b)
      (cfg .restoreSkip (s.reverse++tail) [] o n b) := by
  induction s generalizing tail with
  | nil => simpa using Steps.cons (restoreData_zero tail o n b) (Steps.nil _)
  | cons a xs ih =>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (restoreData_one tail xs o n b a (h a List.mem_cons_self))
        (ih (a::tail) (fun u hu => h u (List.mem_cons_of_mem _ hu)))

theorem restoreSkip_run (tail o : List Sym) (n b : Nat) :
    Steps (Turing.TM2.step program) (b+1) (cfg .restoreSkip tail [] o n b)
      (cfg .done tail [] o (n+b) 0) := by
  induction b generalizing n with
  | zero => exact Steps.cons (restoreSkip_zero tail o n) (Steps.nil _)
  | succ b ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using Steps.cons (restoreSkip_one tail o n b) (ih (n+1))

theorem fields_nonblank (xs : List Nat) : ∀ a ∈ fields xs, a ≠ .blank :=
  RecordLookupTM2.word_nonblank _

/-- Extract the selected unary field while leaving the source record
and skip counter unchanged, even if an arbitrary suffix follows. -/
theorem extract_run (pre : List Nat) (x : Nat) (tail out : List Sym) :
    Steps (Turing.TM2.step program) (2*((fields pre).length+pre.length+x)+5)
      (cfg .choose (fields pre++field x tail) [] out pre.length 0)
      (cfg .done (fields pre++field x tail) [] (List.replicate x .one++out) pre.length 0) := by
  have H := skip_all pre (field x tail) [] out 0 0
  simp only [Nat.zero_add,List.append_nil] at H
  have E := Steps.cons (choose_copy (field x tail) (fields pre).reverse out pre.length)
    (copy_run x tail (fields pre).reverse out pre.length)
  let s := .zero::List.replicate x Sym.one++(fields pre).reverse
  have hs : ∀ a ∈ s, a ≠ .blank := by
    intro a ha
    simp [s] at ha
    rcases ha with rfl | ⟨_,rfl⟩ | h
    · decide
    · decide
    · exact fields_nonblank pre a h
  have R := restoreData_run tail s (List.replicate x .one++out) 0 pre.length hs
  have F := restoreSkip_run (s.reverse++tail) (List.replicate x .one++out) 0 pre.length
  have G := ((H.thenDo E).thenDo R).thenDo F
  convert G using 1 <;> simp [s,field,List.reverse_cons,List.reverse_append,List.append_assoc]; omega

#print axioms extract_run
end ViramelisII.FieldExtractTM2
