module
public import Viramelis_II_MachineFrame

@[expose] public section
namespace ViramelisII.ClearSlotsTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA)
variable {R : Type}

inductive Label (n : Nat) | run (p : Fin (n+1)) | done
noncomputable instance (n : Nat) : Fintype (Label n) := derive_fintype% (Label n)
abbrev Stmt (R : Type) (n : Nat) := Turing.TM2.Stmt (fun _ : R=>Sym) (Label n) Vars
abbrev Cfg (R : Type) (n : Nat) := Turing.TM2.Cfg (fun _ : R=>Sym) (Label n) Vars
def jump {n : Nat} (l : Label n) : Stmt R n := .load (fun _=>blankVars) (.goto (fun _=>l))
def next (n : Nat) (p : Fin (n+1)) : Fin (n+1) := ⟨min (p.val+1) n,by omega⟩
def program (schema : List R) : Label schema.length→Stmt R schema.length
 | .run p => match (schema.drop p.val).head? with
    | none => jump .done
    | some r => .peek r setA (.branch emptyA (jump (.run (next schema.length p)))
       (.pop r setA (jump (.run p))))
 | .done => .halt
def start (schema : List R) : Label schema.length := .run ⟨0,by omega⟩
def state {n : Nat} (q : Label n) (S : R→List Sym) : Cfg R n := ⟨some q,blankVars,S⟩
variable [DecidableEq R]
def clearMem : List R→(R→List Sym)→R→List Sym
 | [],S => S
 | r::rs,S => clearMem rs (Function.update S r [])
def clean (xs : List Sym) : Prop := ∀ a∈xs,a≠.blank
omit [DecidableEq R] in theorem next_drop (schema : List R) (p : Fin (schema.length+1)) (r : R) (rest : List R)
    (h : schema.drop p.val=r::rest) : schema.drop (next schema.length p).val=rest := by
  have H := congrArg List.length h
  simp at H
  have e : (next schema.length p).val=p.val+1 := by unfold next; simp; omega
  rw [e,← List.drop_drop,h]; rfl

theorem clear_one (schema : List R) (p : Fin (schema.length+1)) (r : R) (rest : List R)
    (h : schema.drop p.val=r::rest) (S : R→List Sym) (xs : List Sym) (hs : S r=xs) (hc : clean xs) :
    Steps (Turing.TM2.step (program schema)) (xs.length+1)
      (state (.run p) S) (state (.run (next schema.length p)) (Function.update S r [])) := by
  induction xs generalizing S with
  | nil =>
    have e : Function.update S r []=S := by rw [← hs,Function.update_eq_self]
    rw [e]
    exact Steps.cons (by simp [program,h,state,jump,setA,emptyA,blankVars,hs]) (Steps.nil _)
  | cons a xs ih =>
    have E : Turing.TM2.step (program schema) (state (.run p) S)=
       some (state (.run p) (Function.update S r xs)) := by simp [program,h,state,jump,setA,emptyA,blankVars,hs,hc a (by simp)]
    have H := Steps.cons E (ih (Function.update S r xs) (by simp) (fun b hb=>hc b (by simp [hb])))
    simpa [Function.update_idem] using H

theorem loop (schema rest : List R) (p : Fin (schema.length+1)) (h : schema.drop p.val=rest)
    (S : R→List Sym) (B : Nat) (hS : ∀ r,(S r).length≤B) (hc : ∀ r,clean (S r)) :
    ∃ t≤rest.length*(B+1)+1, Steps (Turing.TM2.step (program schema)) t
      (state (.run p) S) (state .done (clearMem rest S)) := by
  induction rest generalizing p S with
  | nil =>
    have J : Turing.TM2.step (program schema) (state (.run p) S)=some (state .done S) := by simp [program,h,state,jump]
    exact ⟨1,by simp,Steps.cons J (Steps.nil _)⟩
  | cons r rs ih =>
    have A := clear_one schema p r rs h S (S r) rfl (hc r)
    let T := Function.update S r []
    have hb : ∀ a,(T a).length≤B := by intro a; by_cases e:a=r <;> simp [T,e,hS]
    have hC : ∀ a,clean (T a) := by
      intro a
      by_cases e:a=r
      · simp [T,e,clean]
      · simpa [T,e] using hc a
    obtain ⟨t,ht,H⟩ := ih (next schema.length p) (next_drop schema p r rs h) T hb hC
    refine ⟨(S r).length+1+t,?_,A.thenDo H⟩
    rw [List.length_cons,Nat.add_mul,Nat.one_mul]
    have Hs := hS r
    omega
theorem run (schema : List R) (S : R→List Sym) (B : Nat) (hS : ∀ r,(S r).length≤B) (hc : ∀ r,clean (S r)) :
    ∃ t≤schema.length*(B+1)+1, Steps (Turing.TM2.step (program schema)) t
      (state (start schema) S) (state .done (clearMem schema S)) :=
 loop schema schema ⟨0,by omega⟩ rfl S B hS hc
#print axioms run
end ViramelisII.ClearSlotsTM2
