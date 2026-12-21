module
public import Viramelis_II_ReductionPolynomial
public import Viramelis_II_TM2CleanupWrapper

@[expose] public section
namespace ViramelisII.ReductionPolyTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2
open Polynomial
open RecordLookupTM2 (word)
open TM2CleanupWrapper (cleanupSchema wrapper Label runState halt clearMem outputStacks)
open RawReductionTM2 (Idx Vars inputStack resultStack initialState blankVars)
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
noncomputable local instance : DecidableEq RawReductionTM2.Label := Classical.decEq _
local instance : Inhabited Sym := ⟨.blank⟩
noncomputable def schema : List Idx := cleanupSchema resultStack
noncomputable abbrev machine (check : Bool) : Turing.FinTM2 :=
 { K := Idx
   k₀ := inputStack
   k₁ := resultStack
   Γ := fun _=>Sym
   Λ := TM2CleanupWrapper.Label RawReductionTM2.Label schema.length
   main := .run (.copy false .copy)
   σ := Vars×Bool
   initialState := (blankVars,false)
   m := wrapper (RawReductionTM2.program check) .done blankVars schema }

noncomputable def timeGeneric (R : Polynomial Nat) (k push : Nat) : Polynomial Nat :=
  R+1+C k*(X+C push*R+1)+1

theorem timeGeneric_eval (R : Polynomial Nat) (k push N : Nat) :
    (timeGeneric R k push).eval N=R.eval N+1+k*(N+push*R.eval N+1)+1 := by
  simp [timeGeneric]

noncomputable def time (check : Bool) : Polynomial Nat :=
  timeGeneric (ReductionPolynomial.rawP X) schema.length (TM2StackBound.maxPush (RawReductionTM2.program check))

theorem time_eval (check : Bool) (N : Nat) :
    (time check).eval N=RawReductionTM2.poly N+1+
      schema.length*(N+TM2StackBound.maxPush (RawReductionTM2.program check)*RawReductionTM2.poly N+1)+1 := by
  unfold time
  rw [timeGeneric_eval,ReductionPolynomial.eval_raw]

theorem standard_init (check : Bool) (s : List Sym) :
    Turing.initList (machine check) s=runState schema (initialState s) := by
  change (⟨some (.run (.copy false .copy)),(blankVars,false),_⟩ : (machine check).Cfg)=_
  unfold runState VariableFrameTM2.embed VariableFrameTM2.leftMap
  congr 1; funext k
  cases k with
  | validator r => cases r <;> rfl
  | compiler r => cases r with
    | source r => cases r <;> rfl
    | prepared r => rfl
  | _ => rfl

theorem standard_halt (check : Bool) (s : List Sym) :
    Turing.haltList (machine check) s=halt (n:=schema.length) (Q:=RawReductionTM2.Label) blankVars (outputStacks resultStack s) := by
  change (⟨none,(blankVars,false),_⟩ : (machine check).Cfg)=_
  rfl

theorem init_bound (s : List Sym) : ∀ r,((initialState s).stk r).length≤s.length := by
  intro r
  cases r with
  | validator r => cases r <;> simp [initialState,RawReductionTM2.copyState,RawReductionTM2.copyMem]
  | compiler r => cases r with
    | source r => cases r <;> simp [initialState,RawReductionTM2.copyState,RawReductionTM2.copyMem]
    | prepared r => simp [initialState,RawReductionTM2.copyState,RawReductionTM2.copyMem]
  | _ => simp [initialState,RawReductionTM2.copyState,RawReductionTM2.copyMem]

theorem full_run (check : Bool) (s : List Bool) :
    ∃ t≤(time check).eval s.length,
      Steps (step (machine check).m) t (Turing.initList (machine check) (word s))
        (Turing.haltList (machine check) (word (NumericTotal.reduce check s))) := by
  obtain ⟨a,f,ha,hL,hv,hs,H⟩ := RawReductionTM2.raw_run check s
  let B := s.length+TM2StackBound.maxPush (RawReductionTM2.program check)*RawReductionTM2.poly s.length
  have hb : ∀ r,(f.stk r).length≤B := by
    intro r
    have I := TM2StackBound.trace_bound (RawReductionTM2.program check) H r
    have J := init_bound (word s) r
    rw [RecordLookupTM2.word_length] at J
    have K := Nat.mul_le_mul_left (TM2StackBound.maxPush (RawReductionTM2.program check)) ha
    unfold B; omega
  obtain ⟨t,ht,E⟩ := TM2CleanupWrapper.wrap_run (RawReductionTM2.program check) .done blankVars schema
     _ f a B rfl H hL hb
  have Eclear : clearMem schema f.stk=outputStacks resultStack (f.stk resultStack) := by
    exact TM2CleanupWrapper.clear_output resultStack f.stk
  rw [Eclear] at E
  rw [hs] at E
  refine ⟨t,?_,?_⟩
  · rw [time_eval]
    unfold B at ht
    omega
  · rw [standard_init,standard_halt]
    exact E

theorem standard_outputs (check : Bool) (s : List Bool) :
    Nonempty (Turing.TM2OutputsInTime (machine check) (word s)
      (some (word (NumericTotal.reduce check s))) ((time check).eval (word s).length)) := by
  obtain ⟨t,ht,H⟩ := full_run check s
  constructor
  refine ⟨⟨t,TM2Bridge.steps_iter H⟩,?_⟩
  simpa only [RecordLookupTM2.word_length] using ht

/-- Genuine standard finite-stack machine, with an explicit Nat polynomial
bound, accepting both well-formed and malformed bit inputs and producing
the exact total reduction. -/
noncomputable def reducePoly (check : Bool) :
    Turing.TM2ComputableInPolyTime word word (NumericTotal.reduce check) where
  tm := machine check
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := time check
  outputsFun s := by
    have H := standard_outputs check s
    change Turing.TM2OutputsInTime (machine check) (List.map (id : Sym→Sym) (word s))
       (some (List.map (id : Sym→Sym) (word (NumericTotal.reduce check s)))) ((time check).eval (word s).length)
    rw [List.map_id,List.map_id]
    exact Classical.choice H
#print axioms reducePoly
#print axioms full_run
end ViramelisII.ReductionPolyTM2
