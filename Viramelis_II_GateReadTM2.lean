module
public import Viramelis_II_ReverseFieldTM2

@[expose] public section
namespace ViramelisII.GateReadTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA fenceA)
open ReverseFieldTM2 (boundary)
open GateEmitTM2 (rfield gateAcc)
open SourceWireRanks (NumericGate)
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩

inductive R | output | cond | yes | no
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
inductive Label
 | start | field (q : ReverseFieldTM2.Label R) | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Idx := ReverseFieldTM2.Idx R
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def idMap : StackMap Idx Idx := ⟨id,some,by intro i; rfl,by intro g i h; simpa using h.symm⟩
def next : R → Label
 | .no => .field (.start .yes)
 | .yes => .field (.start .cond)
 | .cond => .field (.start .output)
 | .output => .done

def program : Label → Stmt
 | .start => .pop .input setA (.branch fenceA (jump (.field (.start .no))) (jump .bad))
 | .field (.done r) => jump (next r)
 | .field q => liftStmt idMap Label.field (ReverseFieldTM2.program q)
 | .done | .bad => .halt
def cfg (q : Label) (inp : List Sym) (S : R → Nat) : Cfg := ⟨some q,blankVars,ReverseFieldTM2.mem inp S⟩
def gateRegs (g : NumericGate) : R → Nat
 | .output => g.output
 | .cond => g.cond
 | .yes => g.yes
 | .no => g.no

theorem field_prog (q : ReverseFieldTM2.Label R) :
    program (.field q) = liftStmt idMap Label.field (ReverseFieldTM2.program q) ∨ ReverseFieldTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem field_embed (q : ReverseFieldTM2.Label R) (inp : List Sym) (S : R → Nat) :
    embed idMap Label.field (fun _ => []) (ReverseFieldTM2.cfg q inp S) = cfg (.field q) inp S := rfl

theorem field_stage (r : R) (tail : List Sym) (S : R → Nat) (x : Nat) (h : boundary tail) :
    Steps (Turing.TM2.step program) (S r+x+4) (cfg (.field (.start r)) (rfield x tail) S)
      (cfg (next r) tail (Function.update S r x)) := by
  have H := ReverseFieldTM2.field_run r tail S x h
  have E := lift_trace idMap Label.field (fun _ => []) ReverseFieldTM2.program program field_prog H rfl
  rw [field_embed,field_embed] at E
  have J : Turing.TM2.step program (cfg (.field (.done r)) tail (Function.update S r x)) =
      some (cfg (next r) tail (Function.update S r x)) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))

theorem boundary_field (x : Nat) (tail : List Sym) : boundary (rfield x tail) := by
  simp [boundary,rfield]

theorem gate_run (g : NumericGate) (tail : List Sym) (S : R → Nat) (h : boundary tail) :
    Steps (Turing.TM2.step program)
      (S .no+S .yes+S .cond+S .output+g.no+g.yes+g.cond+g.output+17)
      (cfg .start (gateAcc g tail) S) (cfg .done tail (gateRegs g)) := by
  let a := rfield g.output tail
  let b := rfield g.cond a
  let c := rfield g.yes b
  let d := rfield g.no c
  let s1 := Function.update S .no g.no
  let s2 := Function.update s1 .yes g.yes
  let s3 := Function.update s2 .cond g.cond
  let s4 := Function.update s3 .output g.output
  have A : Turing.TM2.step program (cfg .start (gateAcc g tail) S) =
      some (cfg (.field (.start .no)) d S) := by simp [program,cfg,jump,gateAcc,d,c,b,a,setA,fenceA,blankVars]
  have B := field_stage .no c S g.no (boundary_field _ _)
  have C := field_stage .yes b s1 g.yes (boundary_field _ _)
  have D := field_stage .cond a s2 g.cond (boundary_field _ _)
  have E := field_stage .output tail s3 g.output h
  have H := (((Steps.cons A B).thenDo C).thenDo D).thenDo E
  have eq : s4 = gateRegs g := by funext r; cases r <;> simp [s4,s3,s2,s1,gateRegs]
  change Steps _ _ _ (cfg .done tail s4) at H
  rw [eq] at H
  simp [s1,s2,s3] at H
  convert H using 1
  omega

#print axioms gate_run
end ViramelisII.GateReadTM2
