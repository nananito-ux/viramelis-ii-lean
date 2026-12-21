module
public import Viramelis_II_RegistryComposeSpec

@[expose] public section
namespace ViramelisII.RegistryResetTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2

inductive R | row (r : RegistryRowEmitTM2.R) | source
 deriving DecidableEq
noncomputable instance : Fintype R := derive_fintype% R
inductive P | clear | copy | done
noncomputable instance : Fintype P := derive_fintype% P
def prog (none : Bool) : P → Instruction R P
 | .clear => .clear (.row .wire) .copy
 | .copy => .addCopy (if none then .row .three else .source) (.row .wire) .done
 | .done => .halt
def regs (w i outID : Nat) : R → Nat
 | .row r => RegistryRowEmitTM2.values w i r
 | .source => outID
@[simp] theorem wire_read (w i outID : Nat) : regs w i outID (.row .wire)=w := rfl
@[simp] theorem three_read (w i outID : Nat) : regs w i outID (.row .three)=3 := rfl
@[simp] theorem source_read (w i outID : Nat) : regs w i outID .source=outID := rfl
@[simp] theorem upd_wire (w i outID x : Nat) :
    Function.update (regs w i outID) (.row .wire) x=regs x i outID := by
  funext r
  cases r with
  | source => rfl
  | row r => cases r <;> rfl
theorem reset_run (none : Bool) (w i outID : Nat) (out : List Sym) :
    let n := if none then 3 else outID
    TR (prog none) (w+2*n+5)
      (cfg (.run .clear) (regs w i outID) 0 out)
      (cfg (.run .done) (regs n i outID) 0 out) := by
  have H := clear_run (prog none) .clear (.row .wire) .copy rfl (regs w i outID) out
  simp at H
  cases none
  · have E := add_run (prog false) .copy .source (.row .wire) .done rfl (by decide)
       (regs 0 i outID) out
    simp at E
    have F := H.thenDo E
    simp only [Bool.false_eq_true,ite_false]
    convert F using 1
    omega
  · have E := add_run (prog true) .copy (.row .three) (.row .wire) .done rfl (by decide)
       (regs 0 i outID) out
    simp at E
    have F := H.thenDo E
    simp only [ite_true]
    convert F using 1
#print axioms reset_run
end ViramelisII.RegistryResetTM2
