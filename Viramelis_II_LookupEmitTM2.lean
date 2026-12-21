module
public import Viramelis_II_GateEmitTM2
public import Viramelis_II_KeyBuildTM2
public import Viramelis_II_RecordIndexTM2

@[expose] public section
namespace ViramelisII.LookupEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA word records)
open MachineFrame
open GateEmitTM2 (rfield)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx | core (i : RecordLookupTM2.Idx) | output
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def placeMap : StackMap RecordLookupTM2.Idx Idx :=
 ⟨Idx.core,fun | .core i => some i | _ => none,
 by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩

inductive Label
 | lookup (q : RecordLookupTM2.Label) | emit | clearKey | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program : Label → Stmt
 | .lookup (.done _) => jump .emit
 | .lookup q => liftStmt placeMap Label.lookup (RecordLookupTM2.program q)
 | .emit => .peek (.core .counter) setA (.branch emptyA
       (.push .output (fun _=>.zero) (jump .clearKey))
       (.pop (.core .counter) setA (.push .output (fun _=>.one) (jump .emit))))
 | .clearKey => .peek (.core .key) setA (.branch emptyA (jump .done) (.pop (.core .key) setA (jump .clearKey)))
 | .done => .halt
def mem (data key : List Sym) (n : Nat) (out : List Sym) : Idx → List Sym
 | .core i => RecordLookupTM2.mem data key [] [] n i
 | .output => out
def cfg (q : Label) (data key : List Sym) (n : Nat) (out : List Sym) : Cfg := ⟨some q,blankVars,mem data key n out⟩
@[simp] theorem upd_counter (data key out : List Sym) (n m : Nat) :
    Function.update (mem data key n out) (.core .counter) (List.replicate m .one)=mem data key m out := by
  funext k; cases k with
  | core r => cases r <;> rfl
  | output => rfl
@[simp] theorem upd_output (data key out next : List Sym) (n : Nat) :
    Function.update (mem data key n out) .output next=mem data key n next := by funext k; cases k <;> rfl
@[simp] theorem upd_key (data key key' out : List Sym) (n : Nat) :
    Function.update (mem data key n out) (.core .key) key'=mem data key' n out := by
  funext k; cases k with
  | core r => cases r <;> rfl
  | output => rfl

theorem lookup_prog (q : RecordLookupTM2.Label) :
    program (.lookup q)=liftStmt placeMap Label.lookup (RecordLookupTM2.program q) ∨ RecordLookupTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
def outFrame (out : List Sym) : Idx → List Sym
 | .output => out
 | _ => []
theorem lookup_embed (q : RecordLookupTM2.Label) (data key out : List Sym) (n : Nat) :
    embed placeMap Label.lookup (outFrame out) (RecordLookupTM2.cfg q data key [] [] n) =
      cfg (.lookup q) data key n out := by
  unfold embed RecordLookupTM2.cfg cfg
  congr 1
  funext g
  cases g <;> rfl
theorem lookup_stage (xs : List (List Bool)) (k : List Bool) (out : List Sym) :
    ∃ t≤4*(records xs).length+3, Steps (Turing.TM2.step program) t
      (cfg (.lookup .start) (records xs) (word k) 0 out)
      (cfg .emit (records xs) (word k) (xs.idxOf k) out) := by
  obtain ⟨t,ht,H⟩ := RecordLookupTM2.lookup_run xs k 0
  simp only [Nat.zero_add] at H
  have E := lift_trace placeMap Label.lookup (outFrame out) RecordLookupTM2.program program lookup_prog H rfl
  rw [lookup_embed,lookup_embed] at E
  have J : Turing.TM2.step program (cfg (.lookup (.done (xs.contains k))) (records xs) (word k) (xs.idxOf k) out)=
      some (cfg .emit (records xs) (word k) (xs.idxOf k) out) := rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem emit_run (data key out : List Sym) (n : Nat) :
    Steps (Turing.TM2.step program) (n+1)
      (cfg .emit data key n out) (cfg .clearKey data key 0 (rfield n out)) := by
  induction n generalizing out with
  | zero => exact Steps.cons (by simp [program,cfg,mem,jump,setA,emptyA,blankVars,rfield]) (Steps.nil _)
  | succ n ih =>
    have E : Turing.TM2.step program (cfg .emit data key (n+1) out) =
        some (cfg .emit data key n (.one::out)) := by simp [program,cfg,mem,jump,setA,emptyA,blankVars]
    simpa [rfield,List.replicate_succ',List.append_assoc] using Steps.cons E (ih (.one::out))

theorem clear_run (data key out : List Sym) (h : ∀ a∈key,a≠.blank) :
    Steps (Turing.TM2.step program) (key.length+1)
      (cfg .clearKey data key 0 out) (cfg .done data [] 0 out) := by
  induction key with
  | nil => exact Steps.cons (by simp [program,cfg,mem,jump,setA,emptyA,blankVars]) (Steps.nil _)
  | cons a key ih =>
    have ha := h a (by simp)
    have E : Turing.TM2.step program (cfg .clearKey data (a::key) 0 out)=
       some (cfg .clearKey data key 0 out) := by simp [program,cfg,mem,jump,setA,emptyA,blankVars,ha]
    exact Steps.cons E (ih (fun x hx=>h x (by simp [hx])))

theorem run (xs : List (List Bool)) (k : List Bool) (out : List Sym) :
    ∃ t≤5*(records xs).length+k.length+5,
      Steps (Turing.TM2.step program) t
        (cfg (.lookup .start) (records xs) (word k) 0 out)
        (cfg .done (records xs) [] 0 (rfield (xs.idxOf k) out)) := by
  obtain ⟨t,ht,H⟩ := lookup_stage xs k out
  have E := emit_run (records xs) (word k) out (xs.idxOf k)
  have F := clear_run (records xs) (word k) (rfield (xs.idxOf k) out) (RecordLookupTM2.word_nonblank k)
  have hidx : xs.idxOf k≤xs.length := List.idxOf_le_length
  have hl := RecordInsertTM2.records_length_ge xs
  refine ⟨t+(xs.idxOf k+1)+((word k).length+1),?_,(H.thenDo E).thenDo F⟩
  rw [RecordLookupTM2.word_length]
  omega

theorem encoded_run {A : Type} [DecidableEq A] (fields : A→List Nat)
    (inj : Function.Injective fields) (xs : List A) (a : A) (out : List Sym) :
    let data := records (xs.map (RecordEncoding.key fields))
    let k := RecordEncoding.key fields a
    ∃ t≤5*data.length+k.length+5,
      Steps (Turing.TM2.step program) t
        (cfg (.lookup .start) data (word k) 0 out)
        (cfg .done data [] 0 (rfield (xs.idxOf a) out)) := by
  have H := run (xs.map (RecordEncoding.key fields)) (RecordEncoding.key fields a) out
  rw [RecordEncoding.key_index fields inj] at H
  exact H

#print axioms encoded_run
end ViramelisII.LookupEmitTM2
