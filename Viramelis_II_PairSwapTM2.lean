module
public import Viramelis_II_TerminalFilterTM2
public import Viramelis_II_StackCopyTM2

@[expose] public section
namespace ViramelisII.PairSwapTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA fenceA bit word records)
open RecordFilterTM2 (rows)
inductive Idx | input | scratch | held | revOut | output
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
inductive Label | start | readKey | restoreKey | payload | emitKey | reverse | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def move (a b : Idx) (l : Label) : Stmt := .pop a setA (.push b Vars.a (jump l))
def program : Label → Stmt
 | .start => .peek .input setA (.branch emptyA (jump .reverse) (jump .readKey))
 | .readKey => .pop .input setA (.branch fenceA (jump .restoreKey) (.push .scratch Vars.a (jump .readKey)))
 | .restoreKey => .peek .scratch setA (.branch emptyA (jump .payload) (move .scratch .held .restoreKey))
 | .payload => .pop .input setA (.push .revOut Vars.a (.branch fenceA (jump .emitKey) (jump .payload)))
 | .emitKey => .peek .held setA (.branch emptyA (.push .revOut (fun _=>Sym.fence) (jump .start)) (move .held .revOut .emitKey))
 | .reverse => .peek .revOut setA (.branch emptyA (jump .done) (move .revOut .output .reverse))
 | .done => .halt
def mem (a b c d e : List Sym) : Idx→List Sym
 | .input => a
 | .scratch => b
 | .held => c
 | .revOut => d
 | .output => e
def cfg (q : Label) (a b c d e : List Sym) : Cfg := ⟨some q,blankVars,mem a b c d e⟩
@[simp] theorem upd_input (a b c d e x : List Sym) :
    Function.update (mem a b c d e) .input x=mem x b c d e := by funext k; cases k <;> rfl
@[simp] theorem upd_scratch (a b c d e x : List Sym) :
    Function.update (mem a b c d e) .scratch x=mem a x c d e := by funext k; cases k <;> rfl
@[simp] theorem upd_held (a b c d e x : List Sym) :
    Function.update (mem a b c d e) .held x=mem a b x d e := by funext k; cases k <;> rfl
@[simp] theorem upd_rev (a b c d e x : List Sym) :
    Function.update (mem a b c d e) .revOut x=mem a b c x e := by funext k; cases k <;> rfl
@[simp] theorem upd_out (a b c d e x : List Sym) :
    Function.update (mem a b c d e) .output x=mem a b c d x := by funext k; cases k <;> rfl

theorem read_key (k : List Bool) (tail scratch rev out : List Sym) :
    Steps (Turing.TM2.step program) k.length
      (cfg .readKey (word k++tail) scratch [] rev out)
      (cfg .readKey tail ((word k).reverse++scratch) [] rev out) := by
  induction k generalizing scratch with
  | nil => exact Steps.nil _
  | cons b k ih =>
    have E : Turing.TM2.step program (cfg .readKey (word (b::k)++tail) scratch [] rev out)=
      some (cfg .readKey (word k++tail) (bit b::scratch) [] rev out) := by
      cases b <;> simp [program,cfg,mem,jump,setA,fenceA,blankVars,word,bit]
    simpa [word,List.reverse_cons,List.append_assoc] using Steps.cons E (ih (bit b::scratch))
theorem restore_key (scratch held tail rev out : List Sym) (h : StackCopyTM2.clean scratch) :
    Steps (Turing.TM2.step program) (scratch.length+1)
      (cfg .restoreKey tail scratch held rev out)
      (cfg .payload tail [] (scratch.reverse++held) rev out) := by
  induction scratch generalizing held with
  | nil => exact Steps.cons (by simp [program,cfg,mem,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a xs ih =>
    have E : Turing.TM2.step program (cfg .restoreKey tail (a::xs) held rev out)=
       some (cfg .restoreKey tail xs (a::held) rev out) := by simp [program,cfg,mem,jump,move,setA,emptyA,blankVars,h a (by simp)]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using Steps.cons E (ih (a::held) (fun b hb=>h b (by simp [hb])))
theorem read_payload (v : List Bool) (tail held rev out : List Sym) :
    Steps (Turing.TM2.step program) (v.length+1)
      (cfg .payload (word v++Sym.fence::tail) [] held rev out)
      (cfg .emitKey tail [] held (Sym.fence::(word v).reverse++rev) out) := by
  induction v generalizing rev with
  | nil => exact Steps.cons (by simp [program,cfg,mem,jump,setA,fenceA,blankVars,word]) (Steps.nil _)
  | cons b v ih =>
    have E : Turing.TM2.step program (cfg .payload (word (b::v)++Sym.fence::tail) [] held rev out)=
      some (cfg .payload (word v++Sym.fence::tail) [] held (bit b::rev) out) := by
      cases b <;> simp [program,cfg,mem,jump,setA,fenceA,blankVars,word,bit]
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using Steps.cons E (ih (bit b::rev))
theorem emit_key (held tail rev out : List Sym) (h : StackCopyTM2.clean held) :
    Steps (Turing.TM2.step program) (held.length+1)
      (cfg .emitKey tail [] held rev out)
      (cfg .start tail [] [] (Sym.fence::held.reverse++rev) out) := by
  induction held generalizing rev with
  | nil => exact Steps.cons (by simp [program,cfg,mem,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a xs ih =>
    have E : Turing.TM2.step program (cfg .emitKey tail [] (a::xs) rev out)=
      some (cfg .emitKey tail [] xs (a::rev) out) := by simp [program,cfg,mem,jump,move,setA,emptyA,blankVars,h a (by simp)]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using Steps.cons E (ih (a::rev) (fun b hb=>h b (by simp [hb])))
theorem one_pair (k v : List Bool) (tail rev out : List Sym) :
    Steps (Turing.TM2.step program) (3*k.length+v.length+5)
      (cfg .start (word k++Sym.fence::(word v++Sym.fence::tail)) [] [] rev out)
      (cfg .start tail [] [] ((word v++Sym.fence::(word k++[Sym.fence])).reverse++rev) out) := by
  have A : Turing.TM2.step program (cfg .start (word k++Sym.fence::(word v++Sym.fence::tail)) [] [] rev out) =
    some (cfg .readKey (word k++Sym.fence::(word v++Sym.fence::tail)) [] [] rev out) := by
    cases k with
    | nil => rfl
    | cons b k => cases b <;> rfl
  have B := read_key k (Sym.fence::(word v++Sym.fence::tail)) [] rev out
  simp only [List.append_nil] at B
  have J : Turing.TM2.step program (cfg .readKey (Sym.fence::(word v++Sym.fence::tail)) (word k).reverse [] rev out)=
    some (cfg .restoreKey (word v++Sym.fence::tail) (word k).reverse [] rev out) := by simp [program,cfg,mem,jump,setA,fenceA,blankVars]
  have C := restore_key (word k).reverse [] (word v++Sym.fence::tail) rev out
    (by intro a ha; exact RecordLookupTM2.word_nonblank k a (by simpa using ha))
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,RecordLookupTM2.word_length] at C
  have D := read_payload v tail (word k) rev out
  have E := emit_key (word k) tail (Sym.fence::(word v).reverse++rev) out (RecordLookupTM2.word_nonblank k)
  simp only [RecordLookupTM2.word_length] at E
  have H := ((((Steps.cons A B).thenDo (Steps.cons J C)).thenDo D).thenDo E)
  convert H using 1 <;> first | omega | simp [List.reverse_append,List.reverse_cons,List.append_assoc]

def swap (xs : List (List Bool × List Bool)) : List (List Bool × List Bool) := xs.map Prod.swap
theorem loop (xs : List (List Bool × List Bool)) (rev out : List Sym) :
    ∃ t≤3*(rows xs).length+1, Steps (Turing.TM2.step program) t
      (cfg .start (rows xs) [] [] rev out)
      (cfg .reverse [] [] [] ((rows (swap xs)).reverse++rev) out) := by
  induction xs generalizing rev with
  | nil =>
    exact ⟨1,by simp [rows],Steps.cons (by simp [program,cfg,mem,jump,setA,emptyA,blankVars,rows,swap]) (Steps.nil _)⟩
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    have A := one_pair k v (rows xs) rev out
    obtain ⟨t,ht,H⟩ := ih ((word v++Sym.fence::(word k++[Sym.fence])).reverse++rev)
    refine ⟨3*k.length+v.length+5+t,?_,?_⟩
    · rw [RecordFilterTM2.rows_cons]
      simp only [List.length_append,List.length_cons,RecordLookupTM2.word_length]; omega
    · simpa [RecordFilterTM2.rows_cons,swap,List.reverse_append,List.reverse_cons,List.append_assoc] using A.thenDo H
theorem reverse_run (rev out : List Sym) (h : StackCopyTM2.clean rev) :
    Steps (Turing.TM2.step program) (rev.length+1)
      (cfg .reverse [] [] [] rev out) (cfg .done [] [] [] [] (rev.reverse++out)) := by
  induction rev generalizing out with
  | nil => exact Steps.cons (by simp [program,cfg,mem,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a xs ih =>
    have E : Turing.TM2.step program (cfg .reverse [] [] [] (a::xs) out)=
      some (cfg .reverse [] [] [] xs (a::out)) := by simp [program,cfg,mem,jump,move,setA,emptyA,blankVars,h a (by simp)]
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using Steps.cons E (ih (a::out) (fun b hb=>h b (by simp [hb])))
theorem swap_length (xs : List (List Bool × List Bool)) : (rows (swap xs)).length=(rows xs).length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    simp [swap,RecordFilterTM2.rows_cons,RecordLookupTM2.word_length,List.length_append] at *
    omega
theorem swap_run (xs : List (List Bool × List Bool)) :
    ∃ t≤4*(rows xs).length+2, Steps (Turing.TM2.step program) t
      (cfg .start (rows xs) [] [] [] []) (cfg .done [] [] [] [] (rows (swap xs))) := by
  obtain ⟨t,ht,H⟩ := loop xs [] []
  simp only [List.append_nil] at H
  have E := reverse_run (rows (swap xs)).reverse [] (by intro a ha; exact RecordFilterTM2.rows_nonblank _ a (by simpa using ha))
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at E
  rw [swap_length] at E
  exact ⟨t+((rows xs).length+1),by omega,H.thenDo E⟩
#print axioms swap_run
end ViramelisII.PairSwapTM2
