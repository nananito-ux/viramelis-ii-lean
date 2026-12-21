module
public import Viramelis_II_ForwardEmitTM2

@[expose] public section
namespace ViramelisII.KeyBuildTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open FieldExtractTM2 (fields field)
open MachineFrame
open UnaryProgramTM2 (Idx mem)
local instance : Inhabited Sym := ⟨.blank⟩
variable {R : Type}

inductive Label (R : Type) (n : Nat)
 | emit (p : Fin (n+1)) (q : ForwardEmitTM2.Label R)
 | run (p : Fin (n+1))
 | done
noncomputable instance [Fintype R] (n : Nat) : Fintype (Label R n) := derive_fintype% (Label R n)
abbrev Stmt (R : Type) (n : Nat) := Turing.TM2.Stmt (fun _ : Idx R => Sym) (Label R n) Vars
abbrev Cfg (R : Type) (n : Nat) := Turing.TM2.Cfg (fun _ : Idx R => Sym) (Label R n) Vars
def jump {n : Nat} (l : Label R n) : Stmt R n := .load (fun _=>blankVars) (.goto (fun _=>l))
def idMap : StackMap (Idx R) (Idx R) :=
 ⟨id,some,by intro i; rfl,by intro g i h; simpa using h.symm⟩
def next (n : Nat) (p : Fin (n+1)) : Fin (n+1) := ⟨min (p.val+1) n,by omega⟩
/-- Fixed key schema in reverse order. Each field is prepended in forward
unary encoding, so the final key is the forward schema. -/
def program (xs : List R) : Label R xs.length → Stmt R xs.length
 | .run p => match (xs.drop p.val).head? with
    | some r => jump (.emit p (.start r))
    | none => jump .done
 | .emit p (.done _) => jump (.run (next xs.length p))
 | .emit p q => liftStmt idMap (Label.emit p) (ForwardEmitTM2.program q)
 | .done => .halt

def cfg {n : Nat} (q : Label R n) (S : R→Nat) (out : List Sym) : Cfg R n := ⟨some q,blankVars,mem S 0 out⟩
variable [DecidableEq R]
omit [DecidableEq R] in theorem emit_prog (xs : List R) (p : Fin (xs.length+1)) (q : ForwardEmitTM2.Label R) :
    program xs (.emit p q)=liftStmt idMap (Label.emit p) (ForwardEmitTM2.program q) ∨ ForwardEmitTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
omit [DecidableEq R] in theorem emit_embed {n : Nat} (p : Fin (n+1)) (q : ForwardEmitTM2.Label R) (S : R→Nat) (out : List Sym) :
    embed idMap (Label.emit p) (fun _=>[]) (ForwardEmitTM2.cfg q S 0 out)=cfg (.emit p q) S out := rfl
omit [DecidableEq R] in theorem next_drop (xs : List R) (p : Fin (xs.length+1)) (r : R) (rest : List R)
    (h : xs.drop p.val=r::rest) : xs.drop (next xs.length p).val=rest := by
  have H := congrArg List.length h
  simp at H
  have e : (next xs.length p).val=p.val+1 := by unfold next; simp; omega
  rw [e,← List.drop_drop,h]; rfl

theorem one (xs : List R) (p : Fin (xs.length+1)) (r : R) (rest : List R) (h : xs.drop p.val=r::rest)
    (S : R→Nat) (out : List Sym) :
    Steps (Turing.TM2.step (program xs)) (2*S r+5)
      (cfg (.run p) S out) (cfg (.run (next xs.length p)) S (field (S r) out)) := by
  have A : Turing.TM2.step (program xs) (cfg (.run p) S out)=some (cfg (.emit p (.start r)) S out) := by
    simp [program,h,cfg,jump]
  have H := ForwardEmitTM2.field_run r S out
  have E := lift_trace idMap (Label.emit p) (fun _=>[]) ForwardEmitTM2.program (program xs) (emit_prog xs p) H rfl
  rw [emit_embed,emit_embed] at E
  have J : Turing.TM2.step (program xs) (cfg (.emit p (.done r)) S (field (S r) out)) =
      some (cfg (.run (next xs.length p)) S (field (S r) out)) := rfl
  exact (Steps.cons A E).thenDo (Steps.cons J (Steps.nil _))

theorem loop (xs rest : List R) (p : Fin (xs.length+1)) (h : xs.drop p.val=rest) (S : R→Nat) (out : List Sym) (B : Nat)
    (hb : ∀ r∈rest,S r≤B) :
    ∃ t≤rest.length*(2*B+5)+1, Steps (Turing.TM2.step (program xs)) t
      (cfg (.run p) S out) (cfg .done S (fields (rest.reverse.map S)++out)) := by
  induction rest generalizing p out with
  | nil =>
    have J : Turing.TM2.step (program xs) (cfg (.run p) S out)=some (cfg .done S out) := by simp [program,h,cfg,jump]
    exact ⟨1,by simp,Steps.cons J (Steps.nil _)⟩
  | cons r rest ih =>
    have A := one xs p r rest h S out
    obtain ⟨t,ht,H⟩ := ih (next xs.length p) (next_drop xs p r rest h) (field (S r) out)
      (by intro a ha; exact hb a (by simp [ha]))
    have hr := hb r (by simp)
    refine ⟨2*S r+5+t,?_,?_⟩
    · simp [Nat.add_mul]; omega
    · simpa [List.reverse_cons,List.map_append,fields,field,RecordLookupTM2.word,BitLanguage.toBits,BitLanguage.token,
        RecordLookupTM2.bit,List.append_assoc] using A.thenDo H

theorem build (schema : List R) (S : R→Nat) (out : List Sym) (B : Nat) (h : ∀ r∈schema,S r≤B) :
    ∃ t≤schema.length*(2*B+5)+1,
      Steps (Turing.TM2.step (program schema.reverse)) t
       (cfg (.run ⟨0,by omega⟩) S out) (cfg .done S (fields (schema.map S)++out)) := by
  obtain ⟨t,ht,H⟩ := loop schema.reverse schema.reverse ⟨0,by omega⟩ rfl S out B (by simpa using h)
  exact ⟨t,by simpa using ht,by simpa using H⟩

#print axioms build
end ViramelisII.KeyBuildTM2
