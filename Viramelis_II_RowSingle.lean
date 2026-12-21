module
public import Viramelis_II_RowRead

@[expose] public section
namespace ViramelisII.RowSingle
open Controller
open FieldMachine (Sym Tape syms marks front)
open ClearMachine (blanks)
open TapeDirect (U)

inductive Phase where
  | read (q : Ctrl RowRead.PC)
  | basis
  | basisNext
  | core (q : Ctrl RowCore.PC)
  | done (v : Bool)
  | malformed

structure Cfg where
  phase : Phase
  mem : Memory

def readCfg (p : Config RowRead.PC) : Cfg := ⟨.read p.ctrl,p.mem⟩
def coreCfg (p : Config RowCore.PC) : Cfg := ⟨.core p.ctrl,p.mem⟩

def transition (p : Cfg) : Option Cfg :=
  match p.phase with
  | .read (.ready .ready) => some ⟨.basis,p.mem⟩
  | .read (.ready .malformed) => some ⟨.malformed,p.mem⟩
  | .read q => (step RowRead.code ⟨q,p.mem⟩).map readCfg
  | .basis =>
    match (p.mem .basis).head with
    | .blank => some (coreCfg (RowCore.state (.rangeA false) p.mem))
    | .one => some ⟨.basisNext,put p.mem .basis ((p.mem .basis).move .right)⟩
    | _ => some ⟨.malformed,p.mem⟩
  | .basisNext =>
    match (p.mem .basis).head with
    | .blank => some (coreCfg (RowCore.state (.rangeA true)
        (put p.mem .basis ((p.mem .basis).move .left))))
    | _ => some ⟨.malformed,p.mem⟩
  | .core (.ready (.done v)) => some ⟨.done v,p.mem⟩
  | .core (.ready .malformed) => some ⟨.malformed,p.mem⟩
  | .core q => (step RowCore.code ⟨q,p.mem⟩).map coreCfg
  | .done _ | .malformed => none

private theorem halt_no_ready {PC : Type} {code : PC → Node PC}
    {x : Config PC} {j : Nat} {b : Bool} {g : Memory} {p : PC}
    (ready : x.ctrl = .ready p)
    (trace : Steps (step code) j ⟨.halted b,g⟩ x) : False := by
  cases trace with
  | nil => cases ready
  | cons e _ => simp [step] at e

theorem liftRead {x y : Config RowRead.PC} {k : Nat} {p : RowRead.PC}
    (hy : y.ctrl = .ready p) (tr : Steps (step RowRead.code) k x y) :
    Steps transition k (readCfg x) (readCfg y) := by
  induction tr with
  | nil => exact .nil _
  | @cons j a b y e tail ih =>
    refine .cons ?_ (ih hy)
    rcases a with ⟨q,g⟩
    cases q with
    | halted z => simp [step] at e
    | active op t f q => simp [transition,readCfg,e]
    | ready q =>
      cases q with
      | ready =>
        have e' : b = ⟨.halted true,g⟩ := Option.some.inj e.symm
        exact False.elim (halt_no_ready hy (e' ▸ tail))
      | malformed =>
        have e' : b = ⟨.halted false,g⟩ := Option.some.inj e.symm
        exact False.elim (halt_no_ready hy (e' ▸ tail))
      | _ => simp [transition,readCfg,e]

theorem liftCore {x y : Config RowCore.PC} {k : Nat} {p : RowCore.PC}
    (hy : y.ctrl = .ready p) (tr : Steps (step RowCore.code) k x y) :
    Steps transition k (coreCfg x) (coreCfg y) := by
  induction tr with
  | nil => exact .nil _
  | @cons j a b y e tail ih =>
    refine .cons ?_ (ih hy)
    rcases a with ⟨q,g⟩
    cases q with
    | halted z => simp [step] at e
    | active op t f q => simp [transition,coreCfg,e]
    | ready q =>
      cases q with
      | done v =>
        have e' : b = ⟨.halted v,g⟩ := Option.some.inj e.symm
        exact False.elim (halt_no_ready hy (e' ▸ tail))
      | malformed =>
        have e' : b = ⟨.halted false,g⟩ := Option.some.inj e.symm
        exact False.elim (halt_no_ready hy (e' ▸ tail))
      | _ => simp [transition,coreCfg,e]

theorem put_same (g : Memory) (k : Slot) (a : Tape) (eq : a = g k) :
    put g k a = g := by
  funext i
  by_cases e : i = k <;> simp [put,e,eq]

theorem put_shadow (g : Memory) (i : Slot) (a b : Tape) :
    put (put g i a) i b = put g i b := by
  funext j
  by_cases e : j = i <;> simp [put,e]

/-- At most two local transitions inspect a unary basis field. For a valid
field, the tape is restored exactly before entering the witness controller. -/
theorem basis (g : Memory) (q : U) (pad : Nat) (gp : g .basis = RowCore.addr q pad) :
    ∃ t G, Steps transition t ⟨.basis,g⟩
      (match TapeDirect.basisValue q with
        | none => ⟨.malformed,G⟩
        | some b => coreCfg (RowCore.state (.rangeA b) G)) ∧
      t ≤ 2 ∧ (∀ b, TapeDirect.basisValue q = some b → G = g) := by
  match q with
  | [] =>
    have e : transition ⟨.basis,g⟩ = some (coreCfg (RowCore.state (.rangeA false) g)) := by
      cases pad <;> simp [transition,gp,RowCore.addr,marks,QueryMachine.pad,front,Tape.head,List.replicate_succ]
    exact ⟨1,g,.cons e (.nil _),by decide,by simp⟩
  | [x] =>
    let G := put g .basis ⟨[Sym.one,Sym.fence],QueryMachine.pad pad⟩
    have e1 : transition ⟨.basis,g⟩ = some ⟨.basisNext,G⟩ := by
      simp [transition,gp,RowCore.addr,marks,front,Tape.head,Tape.move,G]
    have e2 : transition ⟨.basisNext,G⟩ = some (coreCfg (RowCore.state (.rangeA true) g)) := by
      have hh : put G .basis (RowCore.addr [x] pad) = g := by
        change put (put g .basis _) .basis _ = g
        rw [put_shadow]
        exact put_same g .basis _ gp.symm
      have hblank : (G .basis).head = .blank := by
        cases pad <;> simp [G,put,QueryMachine.pad,Tape.head,List.replicate_succ]
      have hback : (G .basis).move .left = RowCore.addr [x] pad := by
        simp [G,put,Tape.move,RowCore.addr,marks,front]
      simp [transition,hblank,hback,hh]
    exact ⟨2,g,.cons e1 (.cons e2 (.nil _)),by decide,by simp⟩
  | x::y::xs =>
    let G := put g .basis ((g .basis).move .right)
    have e1 : transition ⟨.basis,g⟩ = some ⟨.basisNext,G⟩ := by
      simp [transition,gp,RowCore.addr,marks,front,Tape.head,G,List.replicate_succ]
    have e2 : transition ⟨.basisNext,G⟩ = some ⟨.malformed,G⟩ := by
      simp [transition,G,put,gp,RowCore.addr,marks,front,Tape.head,Tape.move,List.replicate_succ]
    exact ⟨2,G,.cons e1 (.cons e2 (.nil _)),by decide,by simp [TapeDirect.basisValue]⟩

def evalOne (n : U) (u h s : List Bool) : Option (Bool × List Bool) := do
  let (a,b,c,d,q,r) ← RowRead.parse s
  if RowCore.valid a b c d n then
    let bit ← TapeDirect.basisValue q
    pure (TapeMoves.separation u h a b c d bit,r)
  else none

def target (result : Option (Bool × List Bool)) : Phase :=
  match result with | none => .malformed | some (v,_) => .done v

/-- Execute one complete raw row with bounded input consumption. Invalid
addresses, invalid basis codes and any truncated row yield malformed. A
successful row preserves the exact remainder and all persistent tapes. -/
theorem oneRow (g : Memory) (n r : U) (u h s : List Bool) (sh : RowRead.Initial g n r u h s) :
    ∃ t G, Steps transition t (readCfg (RowRead.state .a g)) ⟨target (evalOne n u h s),G⟩ ∧
      t ≤ 10*s.length+100 ∧
      (∀ v tail, evalOne n u h s = some (v,tail) →
        Nonempty (RowRead.Initial G n r u h tail) ∧ tail.length < s.length ∧ t+10*tail.length ≤ 10*s.length+100) := by
  obtain ⟨t,G,tr,budget,out⟩ := RowRead.arbitrary g n r u h s sh
  cases pe : RowRead.parse s with
  | none =>
    rw [pe] at tr out
    have e : transition (readCfg (RowRead.state .malformed G)) = some ⟨.malformed,G⟩ := rfl
    have path := (liftRead rfl tr).thenDo (Steps.cons e (.nil _))
    exact ⟨t+1,G,by simpa [evalOne,target,pe] using path,by omega,by simp [evalOne,pe]⟩
  | some z =>
    rcases z with ⟨a,b,c,d,q,tail⟩
    rw [pe] at tr out
    obtain ⟨⟨sh'⟩,tEq,len⟩ := out a b c d q tail rfl
    have e : transition (readCfg (RowRead.state .ready G)) = some ⟨.basis,G⟩ := rfl
    have start := (liftRead rfl tr).thenDo (Steps.cons e (.nil _))
    obtain ⟨j,G',btrace,bcost,bout⟩ := basis G q sh'.pq sh'.qp
    cases bval : TapeDirect.basisValue q with
    | none =>
      rw [bval] at btrace
      refine ⟨t+1+j,G',?_,?_,?_⟩
      · simpa [evalOne,target,pe,bval] using start.thenDo btrace
      · omega
      · simp [evalOne,pe,bval]
    | some bit =>
      rw [bval] at btrace bout
      have gEq := bout bit rfl
      subst G'
      obtain ⟨k,ctrace,cbound⟩ := RowCore.queries G a b c d n u h bit sh'.core
      have head := start.thenDo btrace
      by_cases good : RowCore.valid a b c d n = true
      · rw [good] at ctrace
        let v := TapeMoves.separation u h a b c d bit
        let GG := RowCore.cleared G a b c d q sh'.core.pa sh'.core.pb sh'.core.pc sh'.core.pd sh'.pq
        have clean := RowCore.clearAll G a b c d q n u h v sh'.core sh'.pq sh'.qp
        have done : transition (coreCfg (RowCore.state (.done v) GG)) = some ⟨.done v,GG⟩ := rfl
        have path := ((head.thenDo (liftCore rfl ctrace)).thenDo (liftCore rfl clean)).thenDo
          (Steps.cons done (.nil _))
        refine ⟨t+1+j+k+(2*(a.length+b.length+c.length+d.length+q.length)+20)+1,GG,?_,?_,?_⟩
        · simpa [evalOne,target,pe,bval,good,v] using path
        · omega
        · intro vv rr eq
          have ve : v = vv ∧ tail = rr := by simpa [evalOne,pe,bval,good,v] using eq
          obtain ⟨rfl,rfl⟩ := ve
          refine ⟨⟨⟨sh'.left,a.length+sh'.core.pa,b.length+sh'.core.pb,
            c.length+sh'.core.pc,d.length+sh'.core.pd,q.length+sh'.pq,
            sh'.core.pn,sh'.pr,sh'.core.pu,sh'.core.ph,
            ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩,by omega,by omega⟩
          · simpa [GG,RowCore.cleared,put] using sh'.ip
          · simp [GG,RowCore.cleared,put]
          · simp [GG,RowCore.cleared,put]
          · simp [GG,RowCore.cleared,put]
          · simp [GG,RowCore.cleared,put]
          · simp [GG,RowCore.cleared,put]
          · simpa [GG,RowCore.cleared,put] using sh'.core.np
          · simpa [GG,RowCore.cleared,put] using sh'.rp
          · simpa [GG,RowCore.cleared,put] using sh'.core.up
          · simpa [GG,RowCore.cleared,put] using sh'.core.hp
      · rw [Bool.eq_false_iff.mpr good] at ctrace
        have fail : transition (coreCfg (RowCore.state .malformed G)) = some ⟨.malformed,G⟩ := rfl
        have path := (head.thenDo (liftCore rfl ctrace)).thenDo (Steps.cons fail (.nil _))
        refine ⟨t+1+j+k+1,G,?_,?_,?_⟩
        · simpa [evalOne,target,pe,good] using path
        · omega
        · simp [evalOne,pe,good]

#print axioms basis
#print axioms oneRow
end ViramelisII.RowSingle
