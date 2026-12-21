module
public import Viramelis_II_SourceWireRanks

@[expose] public section
namespace ViramelisII.NumericExpression
open SourceWireRanks

structure Result where
  gates : List NumericGate
  out : Nat
  next : Nat
  deriving DecidableEq, Repr

/-- A direct numbered-gate version of the existing expression compiler.
All previous wire IDs are stable; no nested dependent wire types are
needed to allocate the next output. -/
def compile {I : Type} (e : MuxExpr I) (r : I → Nat) (next : Nat) : Result :=
  match e with
  | .read i => ⟨[],r i,next⟩
  | .mux w a b =>
    let cw := compile w r next
    let ca := compile a r cw.next
    let cb := compile b r ca.next
    ⟨cw.gates++ca.gates++cb.gates++[⟨cb.next,cw.out,ca.out,cb.out⟩],cb.next,cb.next+1⟩

theorem compile_count {I : Type} (e : MuxExpr I) (r : I → Nat) (next : Nat) :
    (compile e r next).next = next+e.muxCount ∧ (compile e r next).gates.length = e.muxCount := by
  induction e generalizing next with
  | read i => exact ⟨rfl,rfl⟩
  | mux w a b ihw iha ihb =>
    have hw := ihw next
    have ha := iha (compile w r next).next
    have hb := ihb (compile a r (compile w r next).next).next
    simp only [compile,MuxExpr.muxCount,List.length_append,List.length_cons,List.length_nil]
    rw [hb.1,hb.2,ha.1,ha.2,hw.1,hw.2]
    omega

/-- Exact stable-ID correspondence with the previously proved compiler.
This includes the gate list, next free rank, output rank, and rank of
every earlier wire after the dependent extension. -/
theorem compile_agrees {I V : Type} (e : MuxExpr I) (base : Nat) (r : I → Nat)
    (p : MuxCircuit I V) :
    let c := e.compile p
    let d := compile e r (base+p.gateCount)
    gateTable base r c.ext.circuit = gateTable base r p ++ d.gates ∧
    base+c.ext.circuit.gateCount = d.next ∧
    wireRank base r c.ext.circuit c.out = d.out ∧
    ∀ v, wireRank base r c.ext.circuit (c.ext.liftWire v) = wireRank base r p v := by
  induction e generalizing V with
  | read i =>
    simp [MuxExpr.compile,MuxExpr.compileCore,compile,MuxExtension.identity,input_rank]
  | mux w a b ihw iha ihb =>
    let cw := w.compile p
    let ca := a.compile cw.ext.circuit
    let cb := b.compile ca.ext.circuit
    let dw := compile w r (base+p.gateCount)
    let da := compile a r dw.next
    let db := compile b r da.next
    obtain ⟨tw,nw,ow,lw⟩ := ihw p
    change gateTable base r cw.ext.circuit = gateTable base r p ++ dw.gates at tw
    change base+cw.ext.circuit.gateCount = dw.next at nw
    change wireRank base r cw.ext.circuit cw.out = dw.out at ow
    change ∀ v, wireRank base r cw.ext.circuit (cw.ext.liftWire v) = wireRank base r p v at lw
    obtain ⟨ta,na,oa,la⟩ := iha cw.ext.circuit
    rw [nw] at ta na oa
    change gateTable base r ca.ext.circuit = gateTable base r cw.ext.circuit ++ da.gates at ta
    change base+ca.ext.circuit.gateCount = da.next at na
    change wireRank base r ca.ext.circuit ca.out = da.out at oa
    change ∀ v, wireRank base r ca.ext.circuit (ca.ext.liftWire v) =
      wireRank base r cw.ext.circuit v at la
    obtain ⟨tb,nb,ob,lb⟩ := ihb ca.ext.circuit
    rw [na] at tb nb ob
    change gateTable base r cb.ext.circuit = gateTable base r ca.ext.circuit ++ db.gates at tb
    change base+cb.ext.circuit.gateCount = db.next at nb
    change wireRank base r cb.ext.circuit cb.out = db.out at ob
    change ∀ v, wireRank base r cb.ext.circuit (cb.ext.liftWire v) =
      wireRank base r ca.ext.circuit v at lb
    let w' := cb.ext.liftWire (ca.ext.liftWire cw.out)
    let a' := cb.ext.liftWire ca.out
    have hw : wireRank base r cb.ext.circuit w' = dw.out := by
      dsimp [w']; rw [lb,la,ow]
    have ha : wireRank base r cb.ext.circuit a' = da.out := by
      dsimp [a']; rw [lb,oa]
    change gateTable base r (.gate cb.ext.circuit w' a' cb.out) =
        gateTable base r p ++ (dw.gates++da.gates++db.gates++[⟨db.next,dw.out,da.out,db.out⟩]) ∧
      base+(MuxCircuit.gate cb.ext.circuit w' a' cb.out).gateCount = db.next+1 ∧
      wireRank base r (.gate cb.ext.circuit w' a' cb.out) none = db.next ∧
      ∀ v, wireRank base r (.gate cb.ext.circuit w' a' cb.out)
          (some (cb.ext.liftWire (ca.ext.liftWire (cw.ext.liftWire v)))) = wireRank base r p v
    refine ⟨?_,?_,?_,?_⟩
    · simp [gateTable,tw,ta,tb,nb,hw,ha,ob,List.append_assoc]
    · simp only [MuxCircuit.gateCount]; omega
    · exact nb
    · intro v
      change wireRank base r cb.ext.circuit (cb.ext.liftWire (ca.ext.liftWire (cw.ext.liftWire v))) = _
      rw [lb,la,lw]

/-- Stable ranks under input-alphabet rebasing, using the same fixed
new input-base count and the rebased input rank function. -/
theorem rank_rebase {I K V : Type} (p : MuxCircuit I V) (f : I → K) (base : Nat) (r : K → Nat) :
    ∀ w, wireRank base r (p.rebase f).circuit ((p.rebase f).wire w) =
      wireRank base (r ∘ f) p w := by
  induction p with
  | inputs => intro w; rfl
  | gate q w a b ih =>
    intro x
    cases x with
    | none => simp [MuxCircuit.rebase,wireRank,MuxCircuit.rebase_gateCount]
    | some x => exact ih x

theorem gateTable_rebase {I K V : Type} (p : MuxCircuit I V) (f : I → K) (base : Nat) (r : K → Nat) :
    gateTable base r (p.rebase f).circuit = gateTable base (r ∘ f) p := by
  induction p with
  | inputs => rfl
  | gate q w a b ih =>
    change gateTable base r (.gate (q.rebase f).circuit ((q.rebase f).wire w)
      ((q.rebase f).wire a) ((q.rebase f).wire b)) = _
    simp [gateTable,ih,MuxCircuit.rebase_gateCount,rank_rebase]

structure BankResult (n : Nat) where
  gates : List NumericGate
  out : Fin n → Nat
  next : Nat

def compileBankNumeric {I : Type} (n : Nat) (e : Fin n → MuxExpr I)
    (r : I → Nat) (next : Nat) : BankResult n :=
  match n with
  | 0 => ⟨[],Fin.elim0,next⟩
  | n+1 =>
    let head := compile (e 0) r next
    let tail := compileBankNumeric n (fun j => e j.succ) r head.next
    ⟨head.gates++tail.gates,Fin.cases head.out tail.out,tail.next⟩

theorem bank_agrees {I V : Type} (n : Nat) (e : Fin n → MuxExpr I)
    (base : Nat) (r : I → Nat) (p : MuxCircuit I V) :
    let c := compileBank n p e
    let d := compileBankNumeric n e r (base+p.gateCount)
    gateTable base r c.ext.circuit = gateTable base r p ++ d.gates ∧
    base+c.ext.circuit.gateCount = d.next ∧
    (∀ i, wireRank base r c.ext.circuit (c.out i) = d.out i) ∧
    ∀ v, wireRank base r c.ext.circuit (c.ext.liftWire v) = wireRank base r p v := by
  induction n generalizing V with
  | zero =>
    simp [compileBank,compileBankNumeric,MuxExtension.identity]
  | succ n ih =>
    let ch := (e 0).compile p
    let ct := compileBank n ch.ext.circuit (fun j => e j.succ)
    let dh := compile (e 0) r (base+p.gateCount)
    let dt := compileBankNumeric n (fun j => e j.succ) r dh.next
    obtain ⟨th,nh,oh,lh⟩ := compile_agrees (e 0) base r p
    change gateTable base r ch.ext.circuit = gateTable base r p ++ dh.gates at th
    change base+ch.ext.circuit.gateCount = dh.next at nh
    change wireRank base r ch.ext.circuit ch.out = dh.out at oh
    change ∀ v, wireRank base r ch.ext.circuit (ch.ext.liftWire v) = wireRank base r p v at lh
    obtain ⟨tt,nt,ot,lt⟩ := ih (fun j => e j.succ) ch.ext.circuit
    rw [nh] at tt nt ot
    change gateTable base r ct.ext.circuit = gateTable base r ch.ext.circuit ++ dt.gates at tt
    change base+ct.ext.circuit.gateCount = dt.next at nt
    change ∀ i, wireRank base r ct.ext.circuit (ct.out i) = dt.out i at ot
    change ∀ v, wireRank base r ct.ext.circuit (ct.ext.liftWire v) = wireRank base r ch.ext.circuit v at lt
    change gateTable base r ct.ext.circuit = gateTable base r p ++ (dh.gates++dt.gates) ∧
      base+ct.ext.circuit.gateCount = dt.next ∧
      (∀ i, wireRank base r ct.ext.circuit (Fin.cases (ct.ext.liftWire ch.out) ct.out i) =
        Fin.cases dh.out dt.out i) ∧
      ∀ v, wireRank base r ct.ext.circuit (ct.ext.liftWire (ch.ext.liftWire v)) = wireRank base r p v
    refine ⟨?_,nt,?_,?_⟩
    · simp [tt,th,List.append_assoc]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cases_zero]; rw [lt,oh]
      · simp only [Fin.cases_succ]; exact ot j
    · intro v; rw [lt,lh]

structure MarkResult (n : Nat) where
  gates : List NumericGate
  marks : MarkLabel n → Nat
  next : Nat

def markBankNumeric {n : Nat} {J : Type} (r : GenInput n J → Nat) (next : Nat) :
    MarkResult n :=
  let zeros := compileBankNumeric (n+1) (fun i => markExpr (some (i,false))) r next
  let ones := compileBankNumeric (n+1) (fun i => markExpr (some (i,true))) r zeros.next
  ⟨zeros.gates++ones.gates,fun
    | none => r .mode
    | some (i,false) => zeros.out i
    | some (i,true) => ones.out i,ones.next⟩

/-- Stable IDs for both banks of marks, for every MarkProgram built from
the source circuit. The preexisting source-output ID is unchanged. -/
theorem markBank_agrees {n : Nat} {J V : Type} (p : MuxCircuit (GenInput n J) V)
    (out : V) (inputOnly : ∀ mode sel x y, p.extend (GenInput.assignment mode sel x y) out = phiFrom p out x y)
    (base : Nat) (r : GenInput n J → Nat) :
    let c := (buildMarkProgram p out inputOnly).2
    let d := markBankNumeric r (base+p.gateCount)
    gateTable base r c.circuit = gateTable base r p ++ d.gates ∧
    base+c.circuit.gateCount = d.next ∧
    (∀ l, wireRank base r c.circuit (c.mark l) = d.marks l) ∧
    wireRank base r c.circuit c.out = wireRank base r p out := by
  let cz := compileBank (n+1) p (fun i => markExpr (some (i,false)))
  let co := compileBank (n+1) cz.ext.circuit (fun i => markExpr (some (i,true)))
  let dz := compileBankNumeric (n+1) (fun i => markExpr (some (i,false))) r (base+p.gateCount)
  let don := compileBankNumeric (n+1) (fun i => markExpr (some (i,true))) r dz.next
  obtain ⟨tz,nz,oz,lz⟩ := bank_agrees (n+1) (fun i => markExpr (some (i,false))) base r p
  change gateTable base r cz.ext.circuit = gateTable base r p ++ dz.gates at tz
  change base+cz.ext.circuit.gateCount = dz.next at nz
  change ∀ i, wireRank base r cz.ext.circuit (cz.out i) = dz.out i at oz
  change ∀ v, wireRank base r cz.ext.circuit (cz.ext.liftWire v) = wireRank base r p v at lz
  obtain ⟨to',no,oo,lo⟩ := bank_agrees (n+1) (fun i => markExpr (some (i,true))) base r cz.ext.circuit
  rw [nz] at to' no oo
  change gateTable base r co.ext.circuit = gateTable base r cz.ext.circuit ++ don.gates at to'
  change base+co.ext.circuit.gateCount = don.next at no
  change ∀ i, wireRank base r co.ext.circuit (co.out i) = don.out i at oo
  change ∀ v, wireRank base r co.ext.circuit (co.ext.liftWire v) = wireRank base r cz.ext.circuit v at lo
  change gateTable base r co.ext.circuit = gateTable base r p ++ (dz.gates++don.gates) ∧
    base+co.ext.circuit.gateCount = don.next ∧
    (∀ l : MarkLabel n, wireRank base r co.ext.circuit
      (match l with
       | none => co.ext.circuit.inputRef .mode
       | some (i,false) => co.ext.liftWire (cz.out i)
       | some (i,true) => co.out i) =
      (match l with
       | none => r .mode
       | some (i,false) => dz.out i
       | some (i,true) => don.out i)) ∧
    wireRank base r co.ext.circuit (co.ext.liftWire (cz.ext.liftWire out)) = wireRank base r p out
  refine ⟨?_,no,?_,?_⟩
  · simp [to',tz,List.append_assoc]
  · intro l
    cases l with
    | none => exact input_rank _ _ _ _
    | some p =>
      obtain ⟨i,b⟩ := p
      cases b
      · rw [lo,oz]
      · exact oo i
  · rw [lo,lz]

#print axioms bank_agrees
#print axioms markBank_agrees
#print axioms compile_agrees
#print axioms gateTable_rebase
end ViramelisII.NumericExpression
