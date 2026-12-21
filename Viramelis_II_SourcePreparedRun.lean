module
public import Viramelis_II_SourcePreparedTM2

@[expose] public section
namespace ViramelisII.SourcePreparedTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceBits TotalSource SourceWireRanks
open NumericRebase NumericCompile
open GateEmitTM2 (accumulation remap)
open RecordLookupTM2 (word)
open RegistryValueBounds (gateBound)

theorem remap_fix (n : Nat) : remap (2+n)=fixRemap n := by funext x; simp [remap,fixRemap,Nat.add_assoc]
theorem remap_check : remap 3=checkRemap := rfl

def poly (N : Nat) := 200*(N+1)^2+PreparedCompilerTM2.poly N+2

theorem valid_data (check : Bool) (s : List Bool) (c : Code) (hd : decodeSource s=some c)
    (hcheck : check=true→c.exMinusOne=0)
    (hv : valid c.gates (if check then checkRefsCount c else fixRefsCount c) c.output) :
    let n := c.exMinusOne
    let j := c.universals
    let k := c.gates.length
    let base := genBase n j
    let offset := if check then 3 else 2+n
    let gs := RebasedRef.gates base 0 (remap offset) c.gates
    let out := RebasedRef.reference base k (remap offset) c.output
    n≤s.length ∧ j≤s.length ∧ k≤s.length ∧ gs.length=k ∧
        (∀ g∈gs,gateBound (base+k) g) ∧ out≤base+k := by
  cases check
  · have H := PreparedSerializePoly.fix_gate_data s c hd (by exact hv)
    simpa [remap_fix] using H
  · have H := PreparedSerializePoly.check_gate_data s c hd (by exact hv)
    simpa [hcheck rfl,remap_check] using H

set_option maxHeartbeats 600000 in
theorem layout_agrees (check : Bool) (c : Code) (hcheck : check=true→c.exMinusOne=0)
    (hv : valid c.gates (if check then checkRefsCount c else fixRefsCount c) c.output) :
    let n := c.exMinusOne
    let j := c.universals
    let k := c.gates.length
    let base := genBase n j
    let offset := if check then 3 else 2+n
    let gs := RebasedRef.gates base 0 (remap offset) c.gates
    let out := RebasedRef.reference base k (remap offset) c.output
    layout n j k gs out check=codeTokens check c := by
  cases check
  · have H := NumericTotal.direct_fix hv
    change layout c.exMinusOne c.universals c.gates.length
      (RebasedRef.gates (genBase c.exMinusOne c.universals) 0 (fixRemap c.exMinusOne) c.gates)
      (RebasedRef.reference (genBase c.exMinusOne c.universals) c.gates.length (fixRemap c.exMinusOne) c.output) false=codeTokens false c at H
    rw [← remap_fix] at H
    exact H
  · let f := fun n => layout n c.universals c.gates.length
      (RebasedRef.gates (genBase n c.universals) 0 checkRemap c.gates)
      (RebasedRef.reference (genBase n c.universals) c.gates.length checkRemap c.output) true
    have H : f c.exMinusOne = f 0 := congrArg f (hcheck rfl)
    have I : f 0=codeTokens true c := NumericTotal.direct_check hv
    exact H.trans I

theorem reduce_eq (check : Bool) (s : List Bool) (c : Code) (hd : decodeSource s=some c)
    (hcheck : check=true→c.exMinusOne=0)
    (hv : valid c.gates (if check then checkRefsCount c else fixRefsCount c) c.output) :
    NumericTotal.reduce check s = BitLanguage.toBits (codeTokens check c) := by
  cases check
  · have H : valid c.gates (fixRefsCount c) c.output := hv
    simp [NumericTotal.reduce,hd,NumericTotal.validGates_spec,H]
  · have H : valid c.gates (checkRefsCount c) c.output := hv
    simp [NumericTotal.reduce,hd,NumericTotal.validGates_spec,hcheck rfl,H]

set_option maxHeartbeats 800000 in
theorem valid_run (check : Bool) (s : List Bool) (c : Code) (hd : decodeSource s=some c)
    (hcheck : check=true→c.exMinusOne=0)
    (hv : valid c.gates (if check then checkRefsCount c else fixRefsCount c) c.output) :
    ∃ t f,t≤poly s.length ∧ f.l=some .done ∧ f.var=blankVars ∧
      f.stk resultStack=word (NumericTotal.reduce check s) ∧
      Steps (Turing.TM2.step (program check)) t
        (sourceState (SourceCompileTM2.headerState (.start check) (word s) 0 0 0 0 0)) f := by
  let n := c.exMinusOne
  let j := c.universals
  let k := c.gates.length
  let base := genBase n j
  let offset := if check then 3 else 2+n
  let gs := RebasedRef.gates base 0 (remap offset) c.gates
  let out := RebasedRef.reference base k (remap offset) c.output
  obtain ⟨hn,hj,hk,hcount,hg,ho⟩ := valid_data check s c hd hcheck hv
  have he : SourceCompileTM2.sourceInput c=word s := by rw [SourceCompileTM2.sourceInput_eq,encodeSource_decode _ _ hd]
  obtain ⟨a,ha,A⟩ := SourceCompileTM2.source_run_poly check c hcheck
  rw [he] at A ha
  obtain ⟨b,pf,qf,hb,hs,P⟩ := PreparedCompilerTM2.full_run n j k s.length gs out check hn hj hk hcount hg ho
  let p := PreparedCompilerTM2.finalState pf qf
  let cf := SourceCompileTM2.state .done [] base k n j out offset (accumulation gs [])
  have H := compose_run check _ n j out base k offset (accumulation gs []) p a b A P rfl rfl
  refine ⟨a+b+2,finalState cf p,?_,rfl,rfl,?_,H⟩
  · simp only [RecordLookupTM2.word_length] at ha
    unfold poly; omega
  · rw [final_read]
    rw [reduce_eq check s c hd hcheck hv]
    have L := layout_agrees check c hcheck hv
    change layout n j k gs out check=codeTokens check c at L
    rw [← L]
    exact hs
#print axioms valid_run
end ViramelisII.SourcePreparedTM2
