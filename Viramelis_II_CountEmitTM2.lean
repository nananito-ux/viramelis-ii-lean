module
public import Viramelis_II_LookupEmitTM2

@[expose] public section
namespace ViramelisII.CountEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA records)
open MachineFrame
open GateEmitTM2 (rfield)
open FieldExtractTM2 (oneA zeroA)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx | core (r : ShadeDecodeTM2.Idx) | output
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def placeMap : StackMap ShadeDecodeTM2.Idx Idx :=
 ⟨Idx.core,fun | .core i => some i | _ => none,
 by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
inductive Label | count (q : RecordCountTM2.Label) | emit | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program : Label → Stmt
 | .count .done => jump .emit
 | .count q => liftStmt placeMap Label.count (RecordCountTM2.program q)
 | .emit => .pop (.core .output) setA (.branch oneA (.push .output (fun _=>.one) (jump .emit))
          (.branch zeroA (.push .output (fun _=>.zero) (jump .done)) (jump .bad)))
 | .done | .bad => .halt
def mem (data count out : List Sym) : Idx → List Sym
 | .core r => ShadeDecodeTM2.mem data [] [] count r
 | .output => out
def cfg (q : Label) (data count out : List Sym) : Cfg := ⟨some q,blankVars,mem data count out⟩
@[simp] theorem upd_count (data count out x : List Sym) :
    Function.update (mem data count out) (.core .output) x = mem data x out := by
  funext k; cases k with
  | core r => cases r <;> rfl
  | _ => rfl
@[simp] theorem upd_output (data count out x : List Sym) :
    Function.update (mem data count out) .output x = mem data count x := by funext k; cases k <;> rfl
theorem count_prog (q : RecordCountTM2.Label) :
    program (.count q)=liftStmt placeMap Label.count (RecordCountTM2.program q) ∨ RecordCountTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
def outFrame (out : List Sym) : Idx → List Sym
 | .output => out
 | _ => []
theorem count_embed (q : RecordCountTM2.Label) (data count out : List Sym) :
    embed placeMap Label.count (outFrame out) (RecordCountTM2.cfg q data [] count)=cfg (.count q) data count out := by
  unfold embed RecordCountTM2.cfg cfg
  congr 1
  funext g; cases g <;> rfl
theorem emit_run (data out : List Sym) (n : Nat) :
    Steps (Turing.TM2.step program) (n+1)
      (cfg .emit data (List.replicate n .one++[.zero]) out) (cfg .done data [] (rfield n out)) := by
  induction n generalizing out with
  | zero => exact Steps.cons (by simp [program,cfg,mem,jump,setA,oneA,zeroA,blankVars,rfield]) (Steps.nil _)
  | succ n ih =>
    have E : Turing.TM2.step program (cfg .emit data (List.replicate (n+1) .one++[.zero]) out)=
      some (cfg .emit data (List.replicate n .one++[.zero]) (.one::out)) := by
      rw [show List.replicate (n+1) Sym.one++[.zero]=.one::(List.replicate n .one++[.zero]) by rfl]
      simp [program,cfg,mem,jump,setA,oneA,blankVars]
    simpa [rfield,List.replicate_succ',List.append_assoc] using Steps.cons E (ih (.one::out))
theorem count_emit (xs : List (List Bool)) (out : List Sym) :
    Steps (Turing.TM2.step program) (2*(records xs).length+xs.length+5)
      (cfg (.count .start) (records xs) [] out) (cfg .done (records xs) [] (rfield xs.length out)) := by
  have H := RecordCountTM2.count_run xs
  have E := lift_trace placeMap Label.count (outFrame out) RecordCountTM2.program program count_prog H rfl
  rw [count_embed,count_embed] at E
  have J : Turing.TM2.step program (cfg (.count .done) (records xs) (List.replicate xs.length .one++[.zero]) out) =
      some (cfg .emit (records xs) (List.replicate xs.length .one++[.zero]) out) := rfl
  have F := E.thenDo (Steps.cons J (emit_run (records xs) out xs.length))
  convert F using 1
  omega

#print axioms count_emit
end ViramelisII.CountEmitTM2
