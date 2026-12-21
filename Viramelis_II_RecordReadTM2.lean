module
public import Viramelis_II_ForwardFieldTM2
public import Viramelis_II_KeyBuildTM2

@[expose] public section
namespace ViramelisII.RecordReadTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA fenceA)
open FieldExtractTM2 (fields field)
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩
variable {R : Type}

inductive Label (R : Type) (n : Nat)
 | run (p : Fin (n+1)) | read (p : Fin (n+1)) (q : ForwardFieldTM2.Label R) | done | bad
noncomputable instance [Fintype R] (n : Nat) : Fintype (Label R n) := derive_fintype% (Label R n)
abbrev Stmt (R : Type) (n : Nat) := Turing.TM2.Stmt (fun _ : ReverseFieldTM2.Idx R=>Sym) (Label R n) Vars
abbrev Cfg (R : Type) (n : Nat) := Turing.TM2.Cfg (fun _ : ReverseFieldTM2.Idx R=>Sym) (Label R n) Vars
def jump {n : Nat} (l : Label R n) : Stmt R n := .load (fun _=>blankVars) (.goto (fun _=>l))
def idMap : StackMap (ReverseFieldTM2.Idx R) (ReverseFieldTM2.Idx R) :=
 ⟨id,some,by intro i; rfl,by intro g i h; simpa using h.symm⟩
def program (schema : List R) : Label R schema.length → Stmt R schema.length
 | .run p => match (schema.drop p.val).head? with
    | some r => jump (.read p (.clear r))
    | none => .pop .input setA (.branch fenceA (jump .done) (jump .bad))
 | .read p (.done _) => jump (.run (KeyBuildTM2.next schema.length p))
 | .read p q => liftStmt idMap (Label.read p) (ForwardFieldTM2.program q)
 | .done | .bad => .halt
def start (schema : List R) : Label R schema.length := .run ⟨0,by omega⟩
def cfg {n : Nat} (q : Label R n) (inp : List Sym) (S : R→Nat) : Cfg R n := ⟨some q,blankVars,ReverseFieldTM2.mem inp S⟩

theorem read_prog (schema : List R) (p : Fin (schema.length+1)) (q : ForwardFieldTM2.Label R) :
    program schema (.read p q)=liftStmt idMap (Label.read p) (ForwardFieldTM2.program q) ∨ ForwardFieldTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem read_embed {n : Nat} (p : Fin (n+1)) (q : ForwardFieldTM2.Label R) (inp : List Sym) (S : R→Nat) :
    embed idMap (Label.read p) (fun _=>[]) (ForwardFieldTM2.cfg q inp S)=cfg (.read p q) inp S := rfl
variable [DecidableEq R]
def assign : List (R×Nat) → (R→Nat) → R→Nat
 | [],S => S
 | (r,x)::xs,S => assign xs (Function.update S r x)

theorem one (schema : List R) (p : Fin (schema.length+1)) (r : R) (rest : List R) (h : schema.drop p.val=r::rest)
    (S : R→Nat) (x : Nat) (tail : List Sym) :
    Steps (Turing.TM2.step (program schema)) (S r+x+4)
      (cfg (.run p) (field x tail) S)
      (cfg (.run (KeyBuildTM2.next schema.length p)) tail (Function.update S r x)) := by
  have A : Turing.TM2.step (program schema) (cfg (.run p) (field x tail) S)=some (cfg (.read p (.clear r)) (field x tail) S) := by
    simp [program,h,cfg,jump]
  have H := ForwardFieldTM2.field_run r tail S x
  have E := lift_trace idMap (Label.read p) (fun _=>[]) ForwardFieldTM2.program (program schema) (read_prog schema p) H rfl
  rw [read_embed,read_embed] at E
  have J : Turing.TM2.step (program schema) (cfg (.read p (.done r)) tail (Function.update S r x)) =
     some (cfg (.run (KeyBuildTM2.next schema.length p)) tail (Function.update S r x)) := rfl
  exact (Steps.cons A E).thenDo (Steps.cons J (Steps.nil _))
theorem loop (schema : List R) (xs : List (R×Nat)) (p : Fin (schema.length+1))
    (h : schema.drop p.val=xs.map Prod.fst) (S : R→Nat) (tail : List Sym) (B : Nat)
    (hS : ∀ r,S r≤B) (hx : ∀ pair∈xs,pair.2≤B) :
    ∃ t≤xs.length*(2*B+4)+1, Steps (Turing.TM2.step (program schema)) t
      (cfg (.run p) (fields (xs.map Prod.snd)++.fence::tail) S)
      (cfg .done tail (assign xs S)) := by
  induction xs generalizing p S with
  | nil =>
    have J : Turing.TM2.step (program schema) (cfg (.run p) (.fence::tail) S)=some (cfg .done tail S) := by
      simp [program,h,cfg,jump,setA,fenceA,blankVars]
    exact ⟨1,by simp,Steps.cons J (Steps.nil _)⟩
  | cons pair xs ih =>
    obtain ⟨r,x⟩ := pair
    have h' : schema.drop p.val=r::xs.map Prod.fst := h
    have A := one schema p r (xs.map Prod.fst) h' S x (fields (xs.map Prod.snd)++.fence::tail)
    have hB := hx (r,x) (by simp)
    have hS' : ∀ a, Function.update S r x a≤B := by
      intro a; by_cases e:a=r
      · subst a; simpa using hB
      · simpa [Function.update,e] using hS a
    obtain ⟨t,ht,H⟩ := ih (KeyBuildTM2.next schema.length p) (KeyBuildTM2.next_drop schema p r (xs.map Prod.fst) h') (Function.update S r x) hS'
      (by intro a ha; exact hx a (by simp [ha]))
    have hr := hS r
    refine ⟨S r+x+4+t,?_,?_⟩
    · simp [Nat.add_mul]; omega
    · simpa [assign,FieldExtractTM2.fields_cons,field,List.append_assoc] using A.thenDo H
theorem read_record (xs : List (R×Nat)) (S : R→Nat) (tail : List Sym) (B : Nat)
    (hS : ∀ r,S r≤B) (hx : ∀ pair∈xs,pair.2≤B) :
    let schema := xs.map Prod.fst
    ∃ t≤xs.length*(2*B+4)+1, Steps (Turing.TM2.step (program schema)) t
      (cfg (start schema) (fields (xs.map Prod.snd)++.fence::tail) S)
      (cfg .done tail (assign xs S)) :=
  loop (xs.map Prod.fst) xs ⟨0,by omega⟩ rfl S tail B hS hx

#print axioms read_record
end ViramelisII.RecordReadTM2
