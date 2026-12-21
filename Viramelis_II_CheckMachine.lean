module
public import Viramelis_II_WitnessFinal

@[expose] public section
namespace ViramelisII.CheckMachine
open Controller
open FieldMachine (Sym Tape syms marks front)
open ClearMachine (blanks)
open TapeDirect (U)
open TapeStream (bits)

structure Initial (g : Memory) (u h s : List Bool) where
  header : Header.Initial g u h s
  pc : Nat
  pd : Nat
  pq : Nat
  cp : g .c = front (blanks pc)
  dp : g .d = front (blanks pd)
  qp : g .basis = front (blanks pq)

inductive Phase where
  | header (q : Header.Phase)
  | rows (flag : Bool) (q : RowLoop.Phase)
  | witness (q : WitnessFinal.Phase)
  | done (value : Bool)

structure Cfg where
  phase : Phase
  mem : Memory

def headCfg (p : Header.Cfg) : Cfg := ⟨.header p.phase,p.mem⟩
def rowsCfg (f : Bool) (p : RowLoop.Cfg) : Cfg := ⟨.rows f p.phase,p.mem⟩
def witCfg (p : WitnessFinal.Cfg) : Cfg := ⟨.witness p.phase,p.mem⟩

def transition (p : Cfg) : Option Cfg :=
  match p.phase with
  | .header .malformed | .header (.flags .malformed) => some ⟨.done true,p.mem⟩
  | .header (.flags (.done f)) => some (rowsCfg f (RowLoop.next false p.mem))
  | .header q => (Header.transition ⟨q,p.mem⟩).map headCfg
  | .rows _ .malformed => some ⟨.done true,p.mem⟩
  | .rows f (.done b) => some (witCfg (WitnessFinal.embed
      (WitnessFinal.state (.lengthU (f && !b)) p.mem)))
  | .rows f q => (RowLoop.transition ⟨q,p.mem⟩).map (rowsCfg f)
  | .witness (.done v) => some ⟨.done v,p.mem⟩
  | .witness q => (WitnessFinal.transition ⟨q,p.mem⟩).map witCfg
  | .done _ => none

theorem liftHead {x y : Header.Cfg} {k : Nat} (tr : Steps Header.transition k x y) :
    Steps transition k (headCfg x) (headCfg y) := by
  apply tr.map headCfg
  intro x y e
  rcases x with ⟨q,g⟩
  cases q with
  | malformed => simp [Header.transition] at e
  | head p => simp [transition,headCfg,e]
  | flags f =>
    cases f with
    | done a => simp [Header.transition,FlagLoop.transition] at e
    | malformed => simp [Header.transition,FlagLoop.transition] at e
    | _ => simp [transition,headCfg,e]

theorem liftRows (f : Bool) {x y : RowLoop.Cfg} {k : Nat} (tr : Steps RowLoop.transition k x y) :
    Steps transition k (rowsCfg f x) (rowsCfg f y) := by
  apply tr.map (rowsCfg f)
  intro x y e
  rcases x with ⟨q,g⟩
  cases q with
  | malformed => simp [RowLoop.transition] at e
  | done v => simp [RowLoop.transition] at e
  | _ => simp [transition,rowsCfg,e]

theorem liftWit {x y : WitnessFinal.Cfg} {k : Nat} (tr : Steps WitnessFinal.transition k x y) :
    Steps transition k (witCfg x) (witCfg y) := by
  apply tr.map witCfg
  intro x y e
  rcases x with ⟨q,g⟩
  cases q with
  | done v => simp [WitnessFinal.transition] at e
  | _ => simp [transition,witCfg,e]

/-- Every successful flag scan returns a suffix no larger than its input. -/
theorem flagsTail (n : U) (u h : List Bool) (k : U) (s : List Bool) (acc v : Bool)
    (tail : List Bool) (e : TapeStream.flags n u h k s acc = some (v,tail)) :
    tail.length ≤ s.length := by
  induction k generalizing s acc with
  | nil =>
    simp [TapeStream.flags] at e
    simp [e.2]
  | cons x k ih =>
    cases ea : TapeStream.field s [] with
    | none => simp [TapeStream.flags,ea] at e
    | some p =>
      rcases p with ⟨a,s1⟩
      cases eb : TapeStream.field s1 [] with
      | none => simp [TapeStream.flags,ea,eb] at e
      | some p =>
        rcases p with ⟨b,s2⟩
        have e' : (TapeGraphShape.less a n = true ∧ TapeGraphShape.less b n = true) ∧
            TapeStream.flags n u h k s2 (acc && TapeMoves.flag u h a b) = some (v,tail) := by
          simpa [TapeStream.flags,ea,eb] using e
        have z := ih s2 _ e'.2
        have l1 := TapeStream.field_decreases ea
        have l2 := TapeStream.field_decreases eb
        omega

/-- The vertex and root addresses, together with the unread suffix,
are bounded by the original encoded input length. -/
theorem prefixLength (s : List Bool) (n r k : U) (tail : List Bool)
    (e : Header.parsePrefix s = some (n,r,k,tail)) :
    n.length+r.length+k.length+tail.length ≤ s.length := by
  obtain ⟨xs,j,rfl⟩ := TapeStream.raw_form s
  match xs with
  | [] | [_] | [_,_] =>
    simp [Header.parsePrefix,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] at e
  | x::y::z::xs =>
    let t := TapeStream.encodePrefix xs (List.replicate j true)
    have eqp : Header.parsePrefix (TapeStream.encodePrefix (x::y::z::xs) (List.replicate j true)) =
      if TapeGraphShape.less y x then some (x,y,z,t) else none := by
      simp [Header.parsePrefix,TapeStream.encodePrefix,TapeStream.field_bits,t]
    rw [eqp] at e
    by_cases ok : TapeGraphShape.less y x = true
    · rw [ite_eq_left ok] at e
      have q : x=n ∧ y=r ∧ z=k ∧ t=tail := by simpa using e
      rw [← q.1,← q.2.1,← q.2.2.1,← q.2.2.2]
      change x.length+y.length+z.length+t.length ≤ (bits x (bits y (bits z t))).length
      simp [RawFlag.bits_length]; omega
    · simp [ok] at e

theorem headerLength (u h s : List Bool) (n r : U) (f : Bool) (tail : List Bool)
    (e : TapeStream.header u h s = some (n,r,f,tail)) :
    n.length+r.length+tail.length ≤ s.length := by
  rw [Header.prefix_agrees] at e
  cases p : Header.parsePrefix s with
  | none => simp [p] at e
  | some z =>
    rcases z with ⟨n',r',k,rest⟩
    rw [p] at e
    change (do let (v,t) ← TapeStream.flags n' u h k rest true; pure (n',r',v,t)) = _ at e
    cases t : TapeStream.flags n' u h k rest true with
    | none => simp [t] at e
    | some w =>
      rcases w with ⟨v,out⟩
      have eq : n'=n ∧ r'=r ∧ v=f ∧ out=tail := by simpa [t] using e
      have l1 := prefixLength s n' r' k rest p
      have l2 := flagsTail n' u h k rest true v out t
      rw [← eq.1,← eq.2.1,← eq.2.2.2]
      omega

theorem witness_eq (n r : U) (u h : List Bool) (f b : Bool) :
    WitnessFinal.result n r u h (f && !b) =
      (if TapeMoves.answer .sameLength n u && TapeMoves.answer .sameLength n h then
        !TapeMoves.answer .fetch r u && !TapeMoves.answer .fetch r h && f && h.any id && !b
        else false) := by
  cases e : TapeMoves.answer .sameLength n u <;>
    cases e' : TapeMoves.answer .sameLength n h <;>
    simp [WitnessFinal.result,WitnessFinal.good,e,e',Bool.and_assoc,Bool.and_comm,Bool.and_left_comm]

/-- Execute the whole raw CHECK verifier from a graph tape and two witness
tapes. Its finite control includes only small labels and Boolean bits.
Malformed graph encodings return true, as the exact reference verifier
requires; invalid witnesses for well-formed graphs return false. -/
theorem execute (g : Memory) (s u h : List Bool) (sh : Initial g u h s) :
    ∃ t G, Steps transition t (headCfg (Header.headCfg (Header.state .vertices g)))
      ⟨.done (TapeStream.evalStream s u h),G⟩ ∧ t ≤ 180*s.length+h.length+60 := by
  obtain ⟨t,G,q,tr,budget,bad,out⟩ := Header.headerAndFlags g u h s sh.header
  cases eh : TapeStream.header u h s with
  | none =>
    rw [eh] at bad out
    have e : transition (headCfg ⟨q,G⟩) = some ⟨.done true,G⟩ := by
      rcases bad rfl with e | e <;> rw [e] <;> rfl
    exact ⟨t+1,G,by simpa [TapeStream.evalStream,eh] using
      (liftHead tr).thenDo (Steps.cons e (.nil _)),by omega⟩
  | some z =>
    rcases z with ⟨n,r,f,tail⟩
    rw [eh] at bad out
    obtain ⟨pq,⟨shape⟩,frame⟩ := out n r f tail rfl
    have len := headerLength u h s n r f tail eh
    let rowShape : RowRead.Initial G n r u h tail :=
      ⟨shape.flag.iLeft,shape.flag.aPad,shape.flag.bPad,sh.pc,sh.pd,sh.pq,
       shape.flag.nPad,shape.rootPad,shape.flag.uPad,shape.flag.hPad,
       shape.flag.ip,shape.flag.ap,shape.flag.bp,
       frame.1.trans sh.cp,frame.2.1.trans sh.dp,frame.2.2.trans sh.qp,
       shape.flag.np,shape.rp,shape.flag.up,shape.flag.hp⟩
    have e : transition (headCfg ⟨q,G⟩) = some (rowsCfg f (RowLoop.next false G)) := by
      rw [pq]; rfl
    have ht := (liftHead tr).thenDo (Steps.cons e (.nil _))
    obtain ⟨j,G',tr',cost,out'⟩ := RowLoop.loop G n r u h tail false rowShape
    cases er : TapeStream.rows n u h tail false with
    | none =>
      rw [er] at tr' out'
      have finish : transition (rowsCfg f ⟨.malformed,G'⟩) = some ⟨.done true,G'⟩ := rfl
      have path := (ht.thenDo (liftRows f tr')).thenDo (Steps.cons finish (.nil _))
      exact ⟨t+1+j+1,G',by simpa [TapeStream.evalStream,eh,er] using path,by omega⟩
    | some b =>
      rw [er] at tr' out'
      obtain ⟨rowOut⟩ := out' b rfl
      let allow := f && !b
      have enter : transition (rowsCfg f ⟨.done b,G'⟩) = some (witCfg (WitnessFinal.embed
          (WitnessFinal.state (.lengthU allow) G'))) := rfl
      obtain ⟨k,K,wtr,wcost⟩ := WitnessFinal.finishWitness G' n r u h allow rowOut
      have finish : transition (witCfg ⟨.done (WitnessFinal.result n r u h allow),K⟩) =
          some ⟨.done (WitnessFinal.result n r u h allow),K⟩ := rfl
      have path := (((ht.thenDo (liftRows f tr')).thenDo (Steps.cons enter (.nil _))).thenDo
        (liftWit wtr)).thenDo (Steps.cons finish (.nil _))
      exact ⟨t+1+j+1+k+1,K,by simpa [TapeStream.evalStream,eh,er,allow,witness_eq] using path,by omega⟩

/-- Canonical initial configuration: inputs are raw bits on their tapes,
all work tapes blank, and a left fence is present on every tape. -/
def initialMem (s u h : List Bool) : Memory := fun
  | .input => front (syms s)
  | .u => front (syms u)
  | .h => front (syms h)
  | _ => front []

def start (s u h : List Bool) : Cfg :=
  headCfg (Header.headCfg (Header.state .vertices (initialMem s u h)))

theorem initial_shape (s u h : List Bool) : Nonempty (Initial (initialMem s u h) u h s) := by
  exact ⟨⟨⟨[Sym.fence],0,0,0,0,0,0,0,rfl,rfl,rfl,rfl,rfl,rfl,
    by simp [initialMem,QueryMachine.pad],by simp [initialMem,QueryMachine.pad]⟩,
    0,0,0,rfl,rfl,rfl⟩⟩

/-- All input strings, graph encodings, witness lengths and malformed cases
agree bit-for-bit with Certificates.checkReject. The bound counts transitions
of this explicitly defined finite controller, not an abstract list-program
meter. The machine is not yet linked to Mathlib's standard class definition. -/
theorem check_correct_time (s u h : List Bool) :
    ∃ t G, Steps transition t (start s u h) ⟨.done (Certificates.checkReject s u h),G⟩ ∧
      transition ⟨.done (Certificates.checkReject s u h),G⟩ = none ∧
      t ≤ 180*s.length+h.length+60 := by
  obtain ⟨shape⟩ := initial_shape s u h
  obtain ⟨t,G,tr,budget⟩ := execute (initialMem s u h) s u h shape
  refine ⟨t,G,?_,rfl,budget⟩
  simpa [start,TapeStream.eval_eq] using tr

#print axioms execute
#print axioms check_correct_time
end ViramelisII.CheckMachine
