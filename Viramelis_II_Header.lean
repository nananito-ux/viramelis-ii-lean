module
public import Viramelis_II_FlagLoop

@[expose] public section
namespace ViramelisII.Header
open Controller
open FieldMachine (Sym Tape syms marks front)
open ClearMachine (blanks)
open TapeStream (bits)
open TapeDirect (U)

inductive PC where
  | vertices | root | count | range | ready | malformed
  deriving DecidableEq, Repr

def code : PC → Node PC
  | .vertices => .call (.load .input .vertices) .root .malformed
  | .root => .call (.load .input .root) .count .malformed
  | .count => .call (.load .input .count) .range .malformed
  | .range => .call (.query .root .vertices .less) .ready .malformed
  | .ready => .halt true
  | .malformed => .halt false

def state (p : PC) (g : Memory) : Config PC := ⟨.ready p,g⟩

def loaded (g : Memory) (dst : Slot) (a : U) (rest : List Bool)
    (l : List Sym) (pad : Nat) : Memory :=
  put2 g .input dst ⟨.zero::(marks a.length++l),syms rest⟩
      (front (marks a.length ++ blanks (pad-a.length)))

theorem load (p t : PC) (dst : Slot) (ne : Slot.input ≠ dst)
    (d : code p = .call (.load .input dst) t .malformed)
    (g : Memory) (a : U) (rest : List Bool) (l : List Sym) (pad : Nat)
    (gi : g .input = ⟨l,syms (bits a rest)⟩)
    (gd : g dst = front (blanks pad)) :
    Steps (step code) (2*a.length+4) (state p g) (state t (loaded g dst a rest l pad)) := by
  have e := load_call code p t .malformed .input dst ne d g a.length pad l (syms rest)
    (by rw [gi,RawFlag.encoded]) gd
  exact e

theorem syms_true (n : Nat) : syms (List.replicate n true) = marks n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change Sym.one :: syms (List.replicate n true) = _
    rw [ih]
    rfl

theorem incomplete (p t : PC) (dst : Slot) (ne : Slot.input ≠ dst)
    (d : code p = .call (.load .input dst) t .malformed)
    (g : Memory) (j : Nat) (l : List Sym) (pad : Nat)
    (gi : g .input = ⟨l,syms (List.replicate j true)⟩)
    (gd : g dst = front (blanks pad)) :
    ∃ G, Steps (step code) (2*j+4) (state p g) (state .malformed G) := by
  exact ⟨_,load_bad_call code p t .malformed .input dst ne d g j pad l
    (by rw [gi,syms_true]) gd⟩

def parsePrefix (s : List Bool) : Option (U × U × U × List Bool) := do
  let (n,s) ← TapeStream.field s []
  let (r,s) ← TapeStream.field s []
  let (k,s) ← TapeStream.field s []
  if TapeGraphShape.less r n then some (n,r,k,s) else none

def target (result : Option (U × U × U × List Bool)) : PC :=
  if result.isSome then .ready else .malformed

structure Initial (g : Memory) (u h s : List Bool) where
  left : List Sym
  pn : Nat
  pr : Nat
  pk : Nat
  pa : Nat
  pb : Nat
  pu : Nat
  ph : Nat
  ip : g .input = ⟨left,syms s⟩
  np : g .vertices = front (blanks pn)
  rp : g .root = front (blanks pr)
  kp : g .count = front (blanks pk)
  ap : g .a = front (blanks pa)
  bp : g .b = front (blanks pb)
  up : g .u = front (syms u ++ QueryMachine.pad pu)
  hp : g .h = front (syms h ++ QueryMachine.pad ph)

structure Output (G : Memory) (n r k : U) (u h s : List Bool) where
  flag : FlagLoop.Shape G n k u h s
  rootPad : Nat
  rp : G .root = front (marks r.length ++ QueryMachine.pad rootPad)

/-- Parse the three unary fields, safely reject an invalid root, and preserve
the exact tail and all tapes needed by the count-driven flag loop. -/
theorem completeFields (g : Memory) (n r k : U) (u h s : List Bool)
    (sh : Initial g u h (bits n (bits r (bits k s)))) :
    ∃ t G, Steps (step code) t (state .vertices g)
      (state (if TapeGraphShape.less r n then .ready else .malformed) G) ∧
      t ≤ 4*n.length+4*r.length+2*k.length+16 ∧
      (TapeGraphShape.less r n = true → Nonempty (Output G n r k u h s) ∧ RawFlag.Frame g G) := by
  let l1 := .zero::(marks n.length++sh.left)
  let l2 := .zero::(marks r.length++l1)
  let l3 := .zero::(marks k.length++l2)
  let G1 := loaded g .vertices n (bits r (bits k s)) sh.left sh.pn
  let G2 := loaded G1 .root r (bits k s) l1 sh.pr
  let G3 := loaded G2 .count k s l2 sh.pk
  have e1 : Steps (step code) (2*n.length+4) (state .vertices g) (state .root G1) :=
    load .vertices .root .vertices (by decide) rfl g n _ sh.left sh.pn sh.ip sh.np
  have e2 : Steps (step code) (2*r.length+4) (state .root G1) (state .count G2) :=
    load .root .count .root (by decide) rfl G1 r _ l1 sh.pr
      (by simp [G1,loaded,put2,put,l1]) (by simpa [G1,loaded,put2,put] using sh.rp)
  have e3 : Steps (step code) (2*k.length+4) (state .count G2) (state .range G3) :=
    load .count .range .count (by decide) rfl G2 k s l2 sh.pk
      (by simp [G2,loaded,put2,put,l2]) (by simpa [G2,G1,loaded,put2,put] using sh.kp)
  have rn : G3 .root = front (marks r.length ++ QueryMachine.pad (sh.pr-r.length)) := by
    simp [G3,G2,loaded,put2,put,QueryMachine.pad,blanks]
  have vn : G3 .vertices =
      front (syms (List.replicate n.length true) ++ QueryMachine.pad (sh.pn-n.length)) := by
    simp [G3,G2,G1,loaded,put2,put,syms_true,QueryMachine.pad,blanks]
  have e4 := query_call code PC.range .ready .malformed .root .vertices .less
    (by decide) rfl G3 r.length (sh.pr-r.length) (sh.pn-n.length) (List.replicate n.length true) rn vn
  rw [QueryMachine.less_agrees r n] at e4
  simp only [List.length_replicate] at e4
  have en : finish PC.ready PC.malformed (TapeGraphShape.less r n) G3 =
      state (if TapeGraphShape.less r n then .ready else .malformed) G3 := rfl
  rw [en] at e4
  refine ⟨_,G3,((e1.thenDo e2).thenDo e3).thenDo e4,by omega,?_⟩
  intro _
  refine ⟨⟨⟨⟨l3, [Sym.fence], sh.pk-k.length, sh.pa,sh.pb,sh.pn-n.length,sh.pu,sh.ph,
    ?_,?_,?_,?_,vn,?_,?_⟩,sh.pr-r.length,rn⟩⟩,?_⟩
  · simp [G3,loaded,put2,put,l3]
  · simp [G3,loaded,put2,put,front]
  · simpa [G3,G2,G1,loaded,put2,put] using sh.ap
  · simpa [G3,G2,G1,loaded,put2,put] using sh.bp
  · simpa [G3,G2,G1,loaded,put2,put] using sh.up
  · simpa [G3,G2,G1,loaded,put2,put] using sh.hp
  · simp [RawFlag.Frame,G3,G2,G1,loaded,put2,put]

/-- Header parsing succeeds or rejects on every raw bitstring, including
an input ending midway through any of the three unary fields. -/
theorem arbitrary (g : Memory) (u h s : List Bool) (sh : Initial g u h s) :
    ∃ t G, Steps (step code) t (state .vertices g) (state (target (parsePrefix s)) G) ∧
      t ≤ 4*s.length+16 ∧
      (∀ n r k tail, parsePrefix s = some (n,r,k,tail) →
        Nonempty (Output G n r k u h tail) ∧ RawFlag.Frame g G) := by
  obtain ⟨xs,j,rfl⟩ := TapeStream.raw_form s
  match xs with
  | [] =>
    obtain ⟨G,tr⟩ := incomplete .vertices .root .vertices (by decide) rfl g j sh.left sh.pn sh.ip sh.np
    refine ⟨2*j+4,G,?_,by simp [TapeStream.encodePrefix]; omega,?_⟩
    · simpa [parsePrefix,target,TapeStream.encodePrefix,TapeStream.field_partial] using tr
    · simp [parsePrefix,TapeStream.encodePrefix,TapeStream.field_partial]
  | [n] =>
    let tail := List.replicate j true
    let l1 := .zero::(marks n.length++sh.left)
    let G1 := loaded g .vertices n tail sh.left sh.pn
    have e1 : Steps (step code) (2*n.length+4) (state .vertices g) (state .root G1) :=
      load .vertices .root .vertices (by decide) rfl g n tail sh.left sh.pn sh.ip sh.np
    obtain ⟨G,tr⟩ := incomplete .root .count .root (by decide) rfl G1 j l1 sh.pr
      (by simp [G1,loaded,put2,put,l1,tail]) (by simpa [G1,loaded,put2,put] using sh.rp)
    refine ⟨(2*n.length+4)+(2*j+4),G,?_,?_,?_⟩
    · simpa [parsePrefix,target,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] using e1.thenDo tr
    · simp [TapeStream.encodePrefix,RawFlag.bits_length]; omega
    · simp [parsePrefix,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial]
  | [n,r] =>
    let tail := List.replicate j true
    let l1 := .zero::(marks n.length++sh.left)
    let l2 := .zero::(marks r.length++l1)
    let G1 := loaded g .vertices n (bits r tail) sh.left sh.pn
    let G2 := loaded G1 .root r tail l1 sh.pr
    have e1 : Steps (step code) (2*n.length+4) (state .vertices g) (state .root G1) :=
      load .vertices .root .vertices (by decide) rfl g n _ sh.left sh.pn sh.ip sh.np
    have e2 : Steps (step code) (2*r.length+4) (state .root G1) (state .count G2) :=
      load .root .count .root (by decide) rfl G1 r tail l1 sh.pr
        (by simp [G1,loaded,put2,put,l1]) (by simpa [G1,loaded,put2,put] using sh.rp)
    obtain ⟨G,tr⟩ := incomplete .count .range .count (by decide) rfl G2 j l2 sh.pk
      (by simp [G2,loaded,put2,put,l2,tail]) (by simpa [G2,G1,loaded,put2,put] using sh.kp)
    refine ⟨(2*n.length+4)+(2*r.length+4)+(2*j+4),G,?_,?_,?_⟩
    · simpa [parsePrefix,target,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] using (e1.thenDo e2).thenDo tr
    · simp [TapeStream.encodePrefix,RawFlag.bits_length]; omega
    · simp [parsePrefix,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial]
  | n::r::k::xs =>
    let tail := TapeStream.encodePrefix xs (List.replicate j true)
    obtain ⟨t,G,tr,bound,out⟩ := completeFields g n r k u h tail sh
    have sem : parsePrefix (TapeStream.encodePrefix (n::r::k::xs) (List.replicate j true)) =
      if TapeGraphShape.less r n then some (n,r,k,tail) else none := by
      simp [parsePrefix,TapeStream.encodePrefix,TapeStream.field_bits,tail]
    have len : (TapeStream.encodePrefix (n::r::k::xs) (List.replicate j true)).length =
        n.length+1+(r.length+1+(k.length+1+tail.length)) := by
      change (bits n (bits r (bits k tail))).length = _
      simp [RawFlag.bits_length]
    refine ⟨t,G,?_,by omega,?_⟩
    · rw [sem]
      cases e : TapeGraphShape.less r n <;> simpa [target,e] using tr
    · rw [sem]
      by_cases good : TapeGraphShape.less r n = true
      · rw [ite_eq_left good]
        intro n' r' k' tail' e
        have eq := Option.some.inj e
        cases eq
        exact out good
      · rw [ite_eq_right good]
        simp

/-- Header fields and the entire flag scan are now part of one finite-control
machine. The flags' accumulated bit is never an unbounded controller value. -/
inductive Phase where
  | head (q : Ctrl PC)
  | flags (q : FlagLoop.Phase)
  | malformed

structure Cfg where
  phase : Phase
  mem : Memory

def headCfg (p : Config PC) : Cfg := ⟨.head p.ctrl,p.mem⟩
def flagCfg (p : FlagLoop.Cfg) : Cfg := ⟨.flags p.phase,p.mem⟩

def transition (p : Cfg) : Option Cfg :=
  match p.phase with
  | .head (.ready .ready) => some (flagCfg (FlagLoop.checkCount true p.mem))
  | .head (.ready .malformed) => some ⟨.malformed,p.mem⟩
  | .head q => (step code ⟨q,p.mem⟩).map headCfg
  | .flags q => (FlagLoop.transition ⟨q,p.mem⟩).map flagCfg
  | .malformed => none

private theorem halt_no_ready {x : Config PC} {j : Nat} {b : Bool} {g : Memory}
    {p : PC} (ready : x.ctrl = .ready p)
    (trace : Steps (step code) j ⟨.halted b,g⟩ x) : False := by
  cases trace with
  | nil => cases ready
  | cons e _ => simp [step] at e

theorem liftHead {x y : Config PC} {k : Nat} {p : PC} (hy : y.ctrl = .ready p)
    (tr : Steps (step code) k x y) :
    Steps transition k (headCfg x) (headCfg y) := by
  induction tr with
  | nil => exact .nil _
  | @cons j a b y e tail ih =>
    refine .cons ?_ (ih hy)
    rcases a with ⟨q,g⟩
    cases q with
    | halted z => simp [step] at e
    | active op t f q => simp [transition,headCfg,e]
    | ready q =>
      cases q with
      | ready =>
        have e' : b = ⟨.halted true,g⟩ := Option.some.inj e.symm
        exact False.elim (halt_no_ready hy (e' ▸ tail))
      | malformed =>
        have e' : b = ⟨.halted false,g⟩ := Option.some.inj e.symm
        exact False.elim (halt_no_ready hy (e' ▸ tail))
      | _ => simp [transition,headCfg,e]

theorem liftFlags {x y : FlagLoop.Cfg} {k : Nat}
    (tr : Steps FlagLoop.transition k x y) :
    Steps transition k (flagCfg x) (flagCfg y) := by
  exact tr.map flagCfg (by intro a b e; simp [transition,flagCfg,e])

theorem prefix_agrees (u h s : List Bool) :
    TapeStream.header u h s = (do
      let (n,r,k,s) ← parsePrefix s
      let (f,tail) ← TapeStream.flags n u h k s true
      pure (n,r,f,tail)) := by
  cases e : TapeStream.field s [] with
  | none => simp [TapeStream.header,parsePrefix,e]
  | some p =>
    rcases p with ⟨n,t⟩
    cases e2 : TapeStream.field t [] with
    | none => simp [TapeStream.header,parsePrefix,e,e2]
    | some p =>
      rcases p with ⟨r,t'⟩
      cases e3 : TapeStream.field t' [] with
      | none => simp [TapeStream.header,parsePrefix,e,e2,e3]
      | some p =>
        rcases p with ⟨k,tail⟩
        cases f : TapeGraphShape.less r n <;> simp [TapeStream.header,parsePrefix,e,e2,e3,f]

/-- Semantic composition for an arbitrary raw input, including a malformed
header or flags. The output retains the root and exact unread row suffix. -/
theorem headerAndFlags (g : Memory) (u h s : List Bool) (sh : Initial g u h s) :
    let result := TapeStream.header u h s
    ∃ t G q, Steps transition t (headCfg (state .vertices g)) ⟨q,G⟩ ∧
      t ≤ 60*s.length+30 ∧
      (result = none → q = .malformed ∨ q = .flags .malformed) ∧
      (∀ n r f tail, result = some (n,r,f,tail) →
        q = .flags (.done f) ∧ Nonempty (Output G n r [] u h tail) ∧ RawFlag.Frame g G) := by
  obtain ⟨t,G,tr,budget,out⟩ := arbitrary g u h s sh
  have sem := prefix_agrees u h s
  cases pe : parsePrefix s with
  | none =>
    rw [pe] at tr out sem
    have begin : transition (headCfg (state .malformed G)) = some ⟨.malformed,G⟩ := rfl
    have path := (liftHead rfl tr).thenDo (Steps.cons begin (.nil _))
    exact ⟨t+1,G,.malformed,path,by omega,by simp,by simp [sem]⟩
  | some z =>
    rcases z with ⟨n,r,k,tail⟩
    rw [pe] at tr out sem
    change TapeStream.header u h s = (do
      let (f,rest) ← TapeStream.flags n u h k tail true
      pure (n,r,f,rest)) at sem
    obtain ⟨⟨sh'⟩,frame⟩ := out n r k tail rfl
    obtain ⟨j,G',tr',cost,out'⟩ := FlagLoop.loop n k u h tail G true sh'.flag
    have begin : transition (headCfg (state .ready G)) = some (flagCfg (FlagLoop.checkCount true G)) := rfl
    have lengths : k.length+tail.length ≤ s.length := by
      obtain ⟨xs,a,eq⟩ := TapeStream.raw_form s
      rw [eq] at pe ⊢
      match xs with
      | [] | [_] | [_,_] =>
        simp [parsePrefix,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] at pe
      | x::y::z::zs =>
        let q := TapeStream.encodePrefix zs (List.replicate a true)
        have eqp : parsePrefix (TapeStream.encodePrefix (x::y::z::zs) (List.replicate a true)) =
            if TapeGraphShape.less y x then some (x,y,z,q) else none := by
          simp [parsePrefix,TapeStream.encodePrefix,TapeStream.field_bits,q]
        rw [eqp] at pe
        by_cases good : TapeGraphShape.less y x = true
        · rw [ite_eq_left good] at pe
          have e : x = n ∧ y = r ∧ z = k ∧ q = tail := by simpa using pe
          rw [← e.2.2.1, ← e.2.2.2]
          change z.length+q.length ≤ (bits x (bits y (bits z q))).length
          simp [RawFlag.bits_length]; omega
        · simp [good] at pe
    cases f : TapeStream.flags n u h k tail true with
    | none =>
      rw [f] at tr' out' sem
      have path := (liftHead rfl tr).thenDo (Steps.cons begin (liftFlags tr'))
      exact ⟨t+(j+1),G',.flags .malformed,path,by omega,by simp,by simp [sem]⟩
    | some p =>
      rcases p with ⟨v,rest⟩
      rw [f] at tr' out' sem
      have path := (liftHead rfl tr).thenDo (Steps.cons begin (liftFlags tr'))
      obtain ⟨⟨shape⟩,rootEq,frame'⟩ := out' v rest rfl
      refine ⟨t+(j+1),G',.flags (.done v),path,by omega,by simp [sem],?_⟩
      intro n' r' f' tail' e
      simp [sem] at e
      rcases e with ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,⟨⟨shape,sh'.rootPad,rootEq.trans sh'.rp⟩⟩,frame.thenDo frame'⟩

#print axioms completeFields
#print axioms arbitrary
#print axioms headerAndFlags
end ViramelisII.Header
