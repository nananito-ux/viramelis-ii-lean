module
public import Viramelis_II_TM2StackBound

@[expose] public section
namespace ViramelisII.TM2CleanupWrapper
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2
open Turing.TM2.Stmt
open MachineFrame (StackMap)
open VariableFrameTM2 (leftMap)
local instance : Inhabited Sym := ⟨.blank⟩

variable {K Q V : Type} [DecidableEq K] [DecidableEq Q]
inductive Label (Q : Type) (n : Nat)
 | run (q : Q)
 | clear (p : Fin (n+1))
noncomputable instance [Fintype Q] (n : Nat) : Fintype (Label Q n) := derive_fintype% (Label Q n)
abbrev Stmt (K Q V : Type) (n : Nat) := Turing.TM2.Stmt (fun _ : K=>Sym) (Label Q n) (V×Bool)
abbrev Cfg (K Q V : Type) (n : Nat) := Turing.TM2.Cfg (fun _ : K=>Sym) (Label Q n) (V×Bool)
def idMap : StackMap K K :=
 ⟨id,some,by intro i; rfl,by intro g i h; simpa using h.symm⟩
def blankFrame : K→List Sym := fun _=>[]
def jump {n : Nat} (v : V) (q : Label Q n) : Stmt K Q V n :=
 .load (fun _=>(v,false)) (.goto (fun _=>q))
def next (n : Nat) (p : Fin (n+1)) : Fin (n+1) := ⟨min (p.val+1) n,by omega⟩
def startClear (n : Nat) : Label Q n := .clear ⟨0,by omega⟩

/-- Pop actual stack cells by observing Option.isSome. Unlike a sentinel
comparison, this clears even stacks containing the symbol blank. -/
-- The executable wrapper uses a finite fixed cleanup schema.
def wrapper (M : Q→Turing.TM2.Stmt (fun _ : K=>Sym) Q V) (done : Q) (v0 : V)
    (schema : List K) : Label Q schema.length→Stmt K Q V schema.length
 | .run q => if q=done then jump v0 (startClear schema.length)
     else VariableFrameTM2.liftStmt idMap Label.run (leftMap _ _) (M q)
 | .clear p => match (schema.drop p.val).head? with
    | none => .load (fun _=>(v0,false)) .halt
    | some k => .peek k (fun v x=>(v.1,x.isSome)) (.branch Prod.snd
       (.pop k (fun v _=>v) (jump v0 (.clear p)))
       (jump v0 (.clear (next schema.length p))))

def loading {n : Nat} (v0 : V) (q : Label Q n) (S : K→List Sym) : Cfg K Q V n :=
 ⟨some q,(v0,false),S⟩
def halt {n : Nat} (v0 : V) (S : K→List Sym) : Cfg K Q V n := ⟨none,(v0,false),S⟩
def runState (schema : List K) (c : Turing.TM2.Cfg (fun _ : K=>Sym) Q V) : Cfg K Q V schema.length :=
 VariableFrameTM2.embed idMap Label.run (leftMap _ _) blankFrame false c
omit [DecidableEq K] in
theorem run_prog (M : Q→Turing.TM2.Stmt (fun _ : K=>Sym) Q V) (done : Q) (v0 : V)
    (schema : List K) (hd : M done=.halt) (q : Q) :
    wrapper M done v0 schema (.run q)=VariableFrameTM2.liftStmt idMap Label.run (leftMap _ _) (M q) ∨ M q=.halt := by
  by_cases h : q=done
  · subst q; exact Or.inr hd
  · exact Or.inl (by simp [wrapper,h])

def clearMem (xs : List K) (S : K→List Sym) : K→List Sym :=
 fun k=> if k∈xs then [] else S k
theorem clear_cons (r : K) (rs : List K) (S : K→List Sym) :
    clearMem (r::rs) S=clearMem rs (Function.update S r []) := by
  funext k
  by_cases h:k=r <;> by_cases he:k∈rs <;> simp [clearMem,Function.update,h,he]

omit [DecidableEq K] in
theorem next_drop (schema : List K) (p : Fin (schema.length+1)) (r : K) (rest : List K)
    (h : schema.drop p.val=r::rest) : schema.drop (next schema.length p).val=rest := by
  have H := congrArg List.length h
  simp at H
  have e : (next schema.length p).val=p.val+1 := by unfold next; simp; omega
  rw [e,← List.drop_drop,h]; rfl

theorem clear_one (M : Q→Turing.TM2.Stmt (fun _ : K=>Sym) Q V) (done : Q) (v0 : V)
    (schema : List K) (p : Fin (schema.length+1)) (r : K) (rest : List K)
    (h : schema.drop p.val=r::rest) (S : K→List Sym) (xs : List Sym) (hs : S r=xs) :
    Steps (step (wrapper M done v0 schema)) (xs.length+1)
      (loading v0 (.clear p) S) (loading v0 (.clear (next schema.length p)) (Function.update S r [])) := by
  induction xs generalizing S with
  | nil =>
    have e : Function.update S r []=S := by rw [← hs,Function.update_eq_self]
    rw [e]
    exact .cons (by simp [wrapper,h,loading,jump,hs]) (.nil _)
  | cons a xs ih =>
    have E : step (wrapper M done v0 schema) (loading v0 (.clear p) S)=
       some (loading v0 (.clear p) (Function.update S r xs)) := by simp [wrapper,h,loading,jump,hs]
    have H := Steps.cons E (ih (Function.update S r xs) (by simp))
    simpa [Function.update_idem] using H

theorem clear_loop (M : Q→Turing.TM2.Stmt (fun _ : K=>Sym) Q V) (done : Q) (v0 : V)
    (schema rest : List K) (p : Fin (schema.length+1)) (h : schema.drop p.val=rest)
    (S : K→List Sym) (B : Nat) (hb : ∀ r,(S r).length≤B) :
    ∃ t≤rest.length*(B+1)+1, Steps (step (wrapper M done v0 schema)) t
      (loading v0 (.clear p) S) (halt v0 (clearMem rest S)) := by
  induction rest generalizing p S with
  | nil =>
    have J : step (wrapper M done v0 schema) (loading v0 (.clear p) S)=some (halt v0 S) := by
      simp [wrapper,h,loading,halt]
    exact ⟨1,by simp,.cons J (.nil _)⟩
  | cons r rs ih =>
    have A := clear_one M done v0 schema p r rs h S (S r) rfl
    let T := Function.update S r []
    have hT : ∀ a,(T a).length≤B := by intro a; by_cases e:a=r <;> simp [T,e,hb]
    obtain ⟨t,ht,H⟩ := ih (next schema.length p) (next_drop schema p r rs h) T hT
    refine ⟨(S r).length+1+t,?_,?_⟩
    · simp [Nat.add_mul]; have Hs := hb r; omega
    · rw [clear_cons]
      exact A.thenDo H

theorem wrap_run (M : Q→Turing.TM2.Stmt (fun _ : K=>Sym) Q V) (done : Q) (v0 : V)
    (schema : List K) (a f : Turing.TM2.Cfg (fun _ : K=>Sym) Q V) (t B : Nat)
    (hd : M done=.halt) (H : Steps (step M) t a f) (hf : f.l=some done)
    (hb : ∀ r,(f.stk r).length≤B) :
    ∃ c≤t+1+schema.length*(B+1)+1, Steps (step (wrapper M done v0 schema)) c
      (runState schema a) (halt v0 (clearMem schema f.stk)) := by
  have E := VariableFrameTM2.lift_trace idMap Label.run (leftMap _ _) blankFrame false M
    (wrapper M done v0 schema) (run_prog M done v0 schema hd) H (by rw [hf]; rfl)
  have J : step (wrapper M done v0 schema) (runState schema f)=
      some (loading v0 (startClear schema.length) f.stk) := by
    unfold runState VariableFrameTM2.embed
    rw [hf]
    simp [wrapper,jump,loading,leftMap,idMap]
    rfl
  obtain ⟨z,hz,Z⟩ := clear_loop M done v0 schema schema ⟨0,by omega⟩ rfl f.stk B hb
  exact ⟨t+(z+1),by omega,(E.thenDo (Steps.cons J Z))⟩

variable [Fintype K]
noncomputable def cleanupSchema (out : K) : List K :=
 (Finset.univ.toList.filter (fun k=> k≠out))
theorem schema_mem (out k : K) : k∈cleanupSchema out ↔ k≠out := by
  simp [cleanupSchema]
def outputStacks (out : K) (xs : List Sym) : K→List Sym :=
 fun k=>if k=out then xs else []
theorem clear_output (out : K) (S : K→List Sym) :
    clearMem (cleanupSchema out) S=outputStacks out (S out) := by
  funext k
  by_cases h:k=out
  · subst k; simp [clearMem,outputStacks,schema_mem]
  · simp [clearMem,outputStacks,schema_mem,h]
#print axioms wrap_run
#print axioms clear_output
end ViramelisII.TM2CleanupWrapper
