module
public import Viramelis_II_RawReductionTM2

@[expose] public section
namespace ViramelisII.RawReductionTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceBits TotalSource
open SourceValidate (validateRaw validateRaw_spec)
open RecordLookupTM2 (word)

def poly (N : Nat) := 11*N+27+SourcePreparedTM2.poly N

theorem invalid_reduce (check : Bool) (s : List Bool) (h : validateRaw check s=false) :
    NumericTotal.reduce check s=[] := by
  have H : ¬∃ c,decodeSource s=some c ∧
      (if check then c.exMinusOne=0 ∧ valid c.gates (checkRefsCount c) c.output
       else valid c.gates (fixRefsCount c) c.output) := by
    intro e
    have I := (validateRaw_spec check s).mpr e
    rw [h] at I
    cases I
  cases hd : decodeSource s with
  | none => simp [NumericTotal.reduce,hd]
  | some c =>
    have Hc := fun a=>H ⟨c,hd,a⟩
    cases check
    · have h' : ¬valid c.gates (fixRefsCount c) c.output := Hc
      simp [NumericTotal.reduce,hd,NumericTotal.validGates_spec,h']
    · have h' : ¬(c.exMinusOne=0 ∧ valid c.gates (checkRefsCount c) c.output) := Hc
      simp [NumericTotal.reduce,hd,NumericTotal.validGates_spec,h']

theorem raw_run (check : Bool) (s : List Bool) :
    ∃ t f,t≤poly s.length ∧ f.l=some .done ∧ f.var=blankVars ∧
      f.stk resultStack=word (NumericTotal.reduce check s) ∧
      Steps (Turing.TM2.step (program check)) t (initialState (word s)) f := by
  have A := copy_both check (word s) (RecordLookupTM2.word_nonblank s)
  obtain ⟨b,rem,live,out,hb,B⟩ := validate_stage check s
  cases h : validateRaw check s
  · rw [h] at B
    let v := SourceLoopTM2.cfg (.verdict false) rem live out
    have J := false_handoff check (word s) rem live out
    let f := rejectedState v (word s)
    refine ⟨(3*(word s).length+5)+b+1,f,?_,rfl,rfl,?_,(A.thenDo B).thenDo (Steps.cons J (Steps.nil _))⟩
    · rw [RecordLookupTM2.word_length]
      unfold poly; omega
    · rw [invalid_reduce check s h]
      rfl
  · rw [h] at B
    obtain ⟨c,hd,hc⟩ := (validateRaw_spec check s).mp h
    have hcheck : check=true→c.exMinusOne=0 := by
      intro q; subst check; exact hc.1
    have hv : valid c.gates (if check then checkRefsCount c else fixRefsCount c) c.output := by
      cases check
      · exact hc
      · exact hc.2
    obtain ⟨d,p,hd',hL,hv',hs,P⟩ := SourcePreparedTM2.valid_run check s c hd hcheck hv
    let v := SourceLoopTM2.cfg (.verdict true) rem live out
    have E := compile_stage check (word s) rem live out p d P hL hv'
    let f := finalState v p
    refine ⟨(3*(word s).length+5)+b+(d+2),f,?_,rfl,rfl,?_,(A.thenDo B).thenDo E⟩
    · rw [RecordLookupTM2.word_length]
      unfold poly; omega
    · rw [final_read]; exact hs
#print axioms raw_run
end ViramelisII.RawReductionTM2
