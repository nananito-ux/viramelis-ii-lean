module
public import Viramelis_II_RawFlag

@[expose] public section
namespace ViramelisII.FlagLoop
open Controller
open FieldMachine (Sym Tape syms marks front)
open ClearMachine (blanks)
open TapeStream (bits)

inductive Phase where
  | count (acc : Bool)
  | pair (acc : Bool) (ctrl : Ctrl FlagPC)
  | done (acc : Bool)
  | malformed

structure Cfg where
  phase : Phase
  mem : Memory

def checkCount (acc : Bool) (g : Memory) : Cfg := ⟨.count acc,g⟩
def inPair (acc : Bool) (p : Config FlagPC) : Cfg := ⟨.pair acc p.ctrl,p.mem⟩

/-- Only one bit is carried across pair calls. The counter itself is the
read head on a named unary tape, not a number stored in the control. -/
def transition (p : Cfg) : Option Cfg :=
  match p.phase with
  | .count acc =>
    match (p.mem .count).head with
    | .one => some (inPair acc (flagState .loadA
        (put p.mem .count ((p.mem .count).move .right))))
    | .blank => some ⟨.done acc,p.mem⟩
    | _ => some ⟨.malformed,p.mem⟩
  | .pair acc (.ready (.done v)) => some (checkCount (acc && v) p.mem)
  | .pair _ (.ready .malformed) => some ⟨.malformed,p.mem⟩
  | .pair acc q => (step flagCode ⟨q,p.mem⟩).map (inPair acc)
  | .done _ | .malformed => none

private theorem halted_never_ready {x : Config FlagPC} {j : Nat} {b : Bool} {g : Memory}
    {p : FlagPC} (endReady : x.ctrl = .ready p)
    (trace : Steps (step flagCode) j ⟨.halted b,g⟩ x) : False := by
  cases trace with
  | nil => cases endReady
  | cons e _ => simp [step] at e

theorem lift_to_ready (acc : Bool) {x y : Config FlagPC} {k : Nat} {p : FlagPC}
    (hy : y.ctrl = .ready p) (tr : Steps (step flagCode) k x y) :
    Steps transition k (inPair acc x) (inPair acc y) := by
  induction tr with
  | nil => exact .nil _
  | @cons j a b y e tail ih =>
    refine .cons ?_ (ih hy)
    rcases a with ⟨q,g⟩
    cases q with
    | halted z => simp [step] at e
    | active op t f q => simp [transition,inPair,e]
    | ready q =>
      cases q with
      | done v =>
        have e' : b = ⟨.halted v,g⟩ := Option.some.inj e.symm
        exact False.elim (halted_never_ready hy (e' ▸ tail))
      | malformed =>
        have e' : b = ⟨.halted false,g⟩ := Option.some.inj e.symm
        exact False.elim (halted_never_ready hy (e' ▸ tail))
      | _ => simp [transition,inPair,e]

def target (result : Option (Bool × List Bool)) : Phase :=
  match result with | none => .malformed | some (v,_) => .done v

/-- The part of the tape representation required by the flag loop.
The pads and traversed left portions carry no runtime metadata. -/
structure Shape (g : Memory) (n k : List Unit) (u h s : List Bool) where
  iLeft : List Sym
  cLeft : List Sym
  cPad : Nat
  aPad : Nat
  bPad : Nat
  nPad : Nat
  uPad : Nat
  hPad : Nat
  ip : g .input = ⟨iLeft,syms s⟩
  cp : g .count = ⟨cLeft,marks k.length ++ blanks cPad⟩
  ap : g .a = front (blanks aPad)
  bp : g .b = front (blanks bPad)
  np : g .vertices = front (syms (List.replicate n.length true) ++ QueryMachine.pad nPad)
  up : g .u = front (syms u ++ QueryMachine.pad uPad)
  hp : g .h = front (syms h ++ QueryMachine.pad hPad)

/-- Linear cost for the entire flag loop, including malformed inputs.
The coefficient charges only fields actually read on successful iterations;
a failure may be charged against the remaining raw bits. -/
theorem loop (n k : List Unit) (u h s : List Bool) (g : Memory) (acc : Bool)
    (sh : Shape g n k u h s) :
    let result := TapeStream.flags n u h k s acc
    ∃ t G, Steps transition t (checkCount acc g) ⟨target result,G⟩ ∧
      t ≤ 10*s.length + 42*k.length + 1 ∧
      (∀ v r, result = some (v,r) → Nonempty (Shape G n [] u h r) ∧ G .root = g .root ∧ RawFlag.Frame g G) := by
  induction k generalizing s g acc with
  | nil =>
    have e : transition (checkCount acc g) = some ⟨.done acc,g⟩ := by
      cases j : sh.cPad <;> simp [checkCount,transition,sh.cp,marks,blanks,List.replicate_succ,Tape.head,j]
    exact ⟨1,g,.cons e (.nil _),by simp,by
      intro v r eq
      simp [TapeStream.flags] at eq
      exact ⟨⟨eq.2 ▸ sh⟩,rfl,RawFlag.Frame.refl _⟩⟩
  | cons x k ih =>
    let g1 := put g .count ⟨.one::sh.cLeft,marks k.length ++ blanks sh.cPad⟩
    have beginPair : transition (checkCount acc g) = some (inPair acc (flagState .loadA g1)) := by
      simp [transition,checkCount,g1,sh.cp,marks,List.replicate_succ,Tape.head,Tape.move]
    have ip1 : g1 .input=⟨sh.iLeft,syms s⟩ := by simpa [g1,put] using sh.ip
    have ap1 : g1 .a=front (blanks sh.aPad) := by simpa [g1,put] using sh.ap
    have bp1 : g1 .b=front (blanks sh.bPad) := by simpa [g1,put] using sh.bp
    have np1 : g1 .vertices = front (syms (List.replicate n.length true) ++ QueryMachine.pad sh.nPad) := by simpa [g1,put] using sh.np
    have up1 : g1 .u = front (syms u ++ QueryMachine.pad sh.uPad) := by simpa [g1,put] using sh.up
    have hp1 : g1 .h = front (syms h ++ QueryMachine.pad sh.hPad) := by simpa [g1,put] using sh.hp
    have cnt : ∃ l p, g1 .count = ⟨l,marks k.length ++ blanks p⟩ :=
      ⟨.one::sh.cLeft,sh.cPad,by simp [g1,put]⟩
    obtain ⟨xs,j,rfl⟩ := TapeStream.raw_form s
    match xs with
    | [] =>
      obtain ⟨G,tr⟩ := RawFlag.missingA g1 j sh.aPad sh.iLeft ip1 ap1
      have fail : transition (inPair acc (flagState .malformed G)) = some ⟨.malformed,G⟩ := rfl
      have path := (Steps.cons beginPair (lift_to_ready acc rfl tr)).thenDo
        (Steps.cons fail (.nil _))
      refine ⟨2*j+6,G,?_,?_,?_⟩
      · simpa [TapeStream.flags,TapeStream.encodePrefix,TapeStream.field_partial,target] using path
      · simp [TapeStream.encodePrefix]; omega
      · simp [TapeStream.flags,TapeStream.encodePrefix,TapeStream.field_partial]
    | [a] =>
      obtain ⟨G,tr⟩ := RawFlag.missingB g1 a j sh.aPad sh.bPad sh.iLeft ip1 ap1 bp1
      have fail : transition (inPair acc (flagState .malformed G)) = some ⟨.malformed,G⟩ := rfl
      have path := (Steps.cons beginPair (lift_to_ready acc rfl tr)).thenDo
        (Steps.cons fail (.nil _))
      refine ⟨((2*a.length+4)+(2*j+4))+2,G,?_,?_,?_⟩
      · simpa [TapeStream.flags,TapeStream.encodePrefix,TapeStream.field_bits,
          TapeStream.field_partial,target,Nat.add_assoc] using path
      · simp [TapeStream.encodePrefix,RawFlag.bits_length]; omega
      · simp [TapeStream.flags,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial]
    | a::b::xs =>
      let r := TapeStream.encodePrefix xs (List.replicate j true)
      let v := TapeMoves.flag u h a b
      have tailLength : (TapeStream.encodePrefix (a::b::xs) (List.replicate j true)).length =
          a.length+1+(b.length+1+r.length) := by
        change (bits a (bits b r)).length = _
        simp [RawFlag.bits_length]
      obtain ⟨t,G,tr,tBound,inp,vert,wu,wh,count,root,frame,clean⟩ :=
        RawFlag.rawPair g1 a b n u h r sh.iLeft sh.aPad sh.bPad sh.nPad sh.uPad sh.hPad
          ip1 ap1 bp1 np1 up1 hp1
      have psem : TapeStream.flags n u h [()] (bits a (bits b r)) true =
          if TapeGraphShape.less a n && TapeGraphShape.less b n then some (v,r) else none := by
        simp [TapeStream.flags,TapeStream.field_bits,v]
      have sem : TapeStream.flags n u h (x::k) (bits a (bits b r)) acc =
          if TapeGraphShape.less a n && TapeGraphShape.less b n then
            TapeStream.flags n u h k r (acc && v) else none := by
        simp [TapeStream.flags,TapeStream.field_bits,v]
      change ∃ t G, Steps transition t (checkCount acc g)
        ⟨target (TapeStream.flags n u h (x::k) (bits a (bits b r)) acc),G⟩ ∧ _ ∧
          (∀ v' r', TapeStream.flags n u h (x::k) (bits a (bits b r)) acc = some (v',r') →
            Nonempty (Shape G n [] u h r') ∧ G .root = g .root ∧ RawFlag.Frame g G)
      rw [sem]
      rw [psem] at tr clean
      by_cases good : (TapeGraphShape.less a n && TapeGraphShape.less b n) = true
      · rw [ite_eq_left good] at tr clean ⊢
        obtain ⟨ca,cb⟩ := clean rfl
        obtain ⟨cL,cP,hc⟩ := cnt
        let sh' : Shape G n k u h r :=
          ⟨_,cL,cP,_,_,sh.nPad,sh.uPad,sh.hPad,inp,
            count.trans hc,ca,cb,vert.trans np1,wu.trans up1,wh.trans hp1⟩
        obtain ⟨t',G',cont,budget,correct⟩ := ih r G (acc && v) sh'
        have ret : transition (inPair acc (flagState (.done v) G)) =
            some (checkCount (acc && v) G) := rfl
        have path := (Steps.cons beginPair (lift_to_ready acc rfl tr)).thenDo (Steps.cons ret cont)
        refine ⟨(t+1)+(t'+1),G',path,by simp only [List.length_cons]; omega,?_⟩
        intro v' r' e
        obtain ⟨shape,hr,hframe⟩ := correct v' r' e
        have f1 : RawFlag.Frame g g1 := by simp [RawFlag.Frame,g1,put]
        exact ⟨shape,hr.trans (root.trans (by simp [g1,put])),(f1.thenDo frame).thenDo hframe⟩
      · rw [ite_eq_right good] at tr ⊢
        have ret : transition (inPair acc (flagState .malformed G)) = some ⟨.malformed,G⟩ := rfl
        have path := (Steps.cons beginPair (lift_to_ready acc rfl tr)).thenDo (Steps.cons ret (.nil _))
        exact ⟨(t+1)+1,G,path,by simp only [List.length_cons]; omega,by simp⟩

#print axioms loop
end ViramelisII.FlagLoop
