module
public import Viramelis_II_RowCore

@[expose] public section
namespace ViramelisII.RowRead
open Controller
open FieldMachine (Sym Tape syms marks front)
open ClearMachine (blanks)
open TapeStream (bits)
open TapeDirect (U)

inductive PC where
  | a | b | c | d | basis | ready | malformed
  deriving DecidableEq, Repr

def code : PC → Node PC
  | .a => .call (.load .input .a) .b .malformed
  | .b => .call (.load .input .b) .c .malformed
  | .c => .call (.load .input .c) .d .malformed
  | .d => .call (.load .input .d) .basis .malformed
  | .basis => .call (.load .input .basis) .ready .malformed
  | .ready => .halt true
  | .malformed => .halt false

def state (p : PC) (g : Memory) : Config PC := ⟨.ready p,g⟩

theorem load (p t : PC) (dst : Slot) (ne : Slot.input ≠ dst)
    (decl : code p = .call (.load .input dst) t .malformed)
    (g : Memory) (a : U) (rest : List Bool) (l : List Sym) (pad : Nat)
    (gi : g .input = ⟨l,syms (bits a rest)⟩)
    (gd : g dst = front (blanks pad)) :
    Steps (step code) (2*a.length+4) (state p g) (state t (Header.loaded g dst a rest l pad)) := by
  exact load_call code p t .malformed .input dst ne decl g a.length pad l (syms rest)
    (by rw [gi,RawFlag.encoded]) gd

theorem incomplete (p t : PC) (dst : Slot) (ne : Slot.input ≠ dst)
    (decl : code p = .call (.load .input dst) t .malformed)
    (g : Memory) (j : Nat) (l : List Sym) (pad : Nat)
    (gi : g .input = ⟨l,syms (List.replicate j true)⟩)
    (gd : g dst = front (blanks pad)) :
    ∃ G, Steps (step code) (2*j+4) (state p g) (state .malformed G) := by
  exact ⟨_,load_bad_call code p t .malformed .input dst ne decl g j pad l
    (by rw [gi,Header.syms_true]) gd⟩

def parse (s : List Bool) : Option (U × U × U × U × U × List Bool) := do
  let (a,s) ← TapeStream.field s []
  let (b,s) ← TapeStream.field s []
  let (c,s) ← TapeStream.field s []
  let (d,s) ← TapeStream.field s []
  let (q,s) ← TapeStream.field s []
  pure (a,b,c,d,q,s)

def target (result : Option (U × U × U × U × U × List Bool)) : PC :=
  if result.isSome then .ready else .malformed

structure Initial (g : Memory) (n r : U) (u h s : List Bool) where
  left : List Sym
  pa : Nat
  pb : Nat
  pc : Nat
  pd : Nat
  pq : Nat
  pn : Nat
  pr : Nat
  pu : Nat
  ph : Nat
  ip : g .input = ⟨left,syms s⟩
  ap : g .a = front (blanks pa)
  bp : g .b = front (blanks pb)
  cp : g .c = front (blanks pc)
  dp : g .d = front (blanks pd)
  qp : g .basis = front (blanks pq)
  np : g .vertices = front (syms (List.replicate n.length true) ++ QueryMachine.pad pn)
  rp : g .root = RowCore.addr r pr
  up : g .u = front (syms u ++ QueryMachine.pad pu)
  hp : g .h = front (syms h ++ QueryMachine.pad ph)

structure Output (G : Memory) (a b c d q n r : U) (u h s : List Bool) where
  core : RowCore.Shape G a b c d n u h
  left : List Sym
  pq : Nat
  pr : Nat
  ip : G .input = ⟨left,syms s⟩
  qp : G .basis = RowCore.addr q pq
  rp : G .root = RowCore.addr r pr

/-- The five unary fields are read into distinct tapes by a fixed sequence
of finite call labels. The rest of the input is unchanged. -/
theorem completeFields (g : Memory) (a b c d q n r : U) (u h s : List Bool)
    (sh : Initial g n r u h (bits a (bits b (bits c (bits d (bits q s))))) ) :
    ∃ G, Steps (step code) (2*(a.length+b.length+c.length+d.length+q.length)+20)
      (state .a g) (state .ready G) ∧ Nonempty (Output G a b c d q n r u h s) := by
  let l1 := .zero::(marks a.length++sh.left)
  let G1 := Header.loaded g .a a (bits b (bits c (bits d (bits q s)))) sh.left sh.pa
  let l2 := .zero::(marks b.length++l1)
  let G2 := Header.loaded G1 .b b (bits c (bits d (bits q s))) l1 sh.pb
  let l3 := .zero::(marks c.length++l2)
  let G3 := Header.loaded G2 .c c (bits d (bits q s)) l2 sh.pc
  let l4 := .zero::(marks d.length++l3)
  let G4 := Header.loaded G3 .d d (bits q s) l3 sh.pd
  let l5 := .zero::(marks q.length++l4)
  let G5 := Header.loaded G4 .basis q s l4 sh.pq
  have e1 : Steps (step code) (2*a.length+4) (state .a g) (state .b G1) :=
    load .a .b .a (by decide) rfl g a (bits b (bits c (bits d (bits q s)))) sh.left sh.pa sh.ip sh.ap
  have e2 : Steps (step code) (2*b.length+4) (state .b G1) (state .c G2) :=
    load .b .c .b (by decide) rfl G1 b (bits c (bits d (bits q s))) l1 sh.pb
      (by simp [G1,Header.loaded,put2,put,l1])
      (by simpa [G1,Header.loaded,put2,put] using sh.bp)
  have e3 : Steps (step code) (2*c.length+4) (state .c G2) (state .d G3) :=
    load .c .d .c (by decide) rfl G2 c (bits d (bits q s)) l2 sh.pc
      (by simp [G2,Header.loaded,put2,put,l2])
      (by simpa [G2,G1,Header.loaded,put2,put] using sh.cp)
  have e4 : Steps (step code) (2*d.length+4) (state .d G3) (state .basis G4) :=
    load .d .basis .d (by decide) rfl G3 d (bits q s) l3 sh.pd
      (by simp [G3,Header.loaded,put2,put,l3])
      (by simpa [G3,G2,G1,Header.loaded,put2,put] using sh.dp)
  have e5 : Steps (step code) (2*q.length+4) (state .basis G4) (state .ready G5) :=
    load .basis .ready .basis (by decide) rfl G4 q s l4 sh.pq
      (by simp [G4,Header.loaded,put2,put,l4])
      (by simpa [G4,G3,G2,G1,Header.loaded,put2,put] using sh.qp)
  have z := ((((e1.thenDo e2).thenDo e3).thenDo e4).thenDo e5)
  have time : (2*a.length+4)+(2*b.length+4)+(2*c.length+4)+(2*d.length+4)+(2*q.length+4)
      = 2*(a.length+b.length+c.length+d.length+q.length)+20 := by omega
  rw [time] at z
  refine ⟨G5,z,⟨⟨⟨sh.pa-a.length,sh.pb-b.length,sh.pc-c.length,sh.pd-d.length,
    sh.pn,sh.pu,sh.ph,?_,?_,?_,?_,?_,?_,?_⟩,l5,sh.pq-q.length,sh.pr,?_,?_,?_⟩⟩⟩
  · simp [G5,G4,G3,G2,G1,Header.loaded,put2,put,RowCore.addr,QueryMachine.pad,blanks]
  · simp [G5,G4,G3,G2,Header.loaded,put2,put,RowCore.addr,QueryMachine.pad,blanks]
  · simp [G5,G4,G3,Header.loaded,put2,put,RowCore.addr,QueryMachine.pad,blanks]
  · simp [G5,G4,Header.loaded,put2,put,RowCore.addr,QueryMachine.pad,blanks]
  · simpa [G5,G4,G3,G2,G1,Header.loaded,put2,put] using sh.np
  · simpa [G5,G4,G3,G2,G1,Header.loaded,put2,put] using sh.up
  · simpa [G5,G4,G3,G2,G1,Header.loaded,put2,put] using sh.hp
  · simp [G5,Header.loaded,put2,put,l5]
  · simp [G5,Header.loaded,put2,put,RowCore.addr,QueryMachine.pad,blanks]
  · simpa [G5,G4,G3,G2,G1,Header.loaded,put2,put] using sh.rp

/-- All raw inputs are covered, including a partial last unary field.
The tape lengths and heads in Output are the interface for RowCore. -/
theorem arbitrary (g : Memory) (n r : U) (u h s : List Bool) (sh : Initial g n r u h s) :
    ∃ t G, Steps (step code) t (state .a g) (state (target (parse s)) G) ∧
      t ≤ 2*s.length+20 ∧
      (∀ a b c d q tail, parse s = some (a,b,c,d,q,tail) →
        Nonempty (Output G a b c d q n r u h tail) ∧
          t = 2*(a.length+b.length+c.length+d.length+q.length)+20 ∧
          a.length+b.length+c.length+d.length+q.length+5+tail.length = s.length) := by
  obtain ⟨xs,j,rfl⟩ := TapeStream.raw_form s
  match xs with
  | [] =>
    obtain ⟨G,tr⟩ := incomplete .a .b .a (by decide) rfl g j sh.left sh.pa
      sh.ip sh.ap
    refine ⟨(2*j+4),G,?_,?_,?_⟩
    · simpa [parse,target,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] using tr
    · simp [TapeStream.encodePrefix]
    · simp [parse,TapeStream.encodePrefix,TapeStream.field_partial]
  | [a] =>
    let tail := List.replicate j true
    let l1 := .zero::(marks a.length++sh.left)
    let G1 := Header.loaded g .a a tail sh.left sh.pa
    have e1 : Steps (step code) (2*a.length+4) (state .a g) (state .b G1) :=
      load .a .b .a (by decide) rfl g a tail sh.left sh.pa sh.ip sh.ap
    obtain ⟨G,tr⟩ := incomplete .b .c .b (by decide) rfl G1 j l1 sh.pb
      (by simp [G1,Header.loaded,put2,put,l1,tail])
      (by simpa [G1,Header.loaded,put2,put] using sh.bp)
    refine ⟨(2*a.length+4)+(2*j+4),G,?_,?_,?_⟩
    · simpa [parse,target,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] using e1.thenDo tr
    · simp [TapeStream.encodePrefix,RawFlag.bits_length]; omega
    · simp [parse,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial]
  | [a,b] =>
    let tail := List.replicate j true
    let l1 := .zero::(marks a.length++sh.left)
    let G1 := Header.loaded g .a a (bits b tail) sh.left sh.pa
    let l2 := .zero::(marks b.length++l1)
    let G2 := Header.loaded G1 .b b tail l1 sh.pb
    have e1 : Steps (step code) (2*a.length+4) (state .a g) (state .b G1) :=
      load .a .b .a (by decide) rfl g a (bits b tail) sh.left sh.pa sh.ip sh.ap
    have e2 : Steps (step code) (2*b.length+4) (state .b G1) (state .c G2) :=
      load .b .c .b (by decide) rfl G1 b tail l1 sh.pb
        (by simp [G1,Header.loaded,put2,put,l1])
        (by simpa [G1,Header.loaded,put2,put] using sh.bp)
    obtain ⟨G,tr⟩ := incomplete .c .d .c (by decide) rfl G2 j l2 sh.pc
      (by simp [G2,Header.loaded,put2,put,l2,tail])
      (by simpa [G2,G1,Header.loaded,put2,put] using sh.cp)
    refine ⟨(2*a.length+4)+(2*b.length+4)+(2*j+4),G,?_,?_,?_⟩
    · simpa [parse,target,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] using (e1.thenDo e2).thenDo tr
    · simp [TapeStream.encodePrefix,RawFlag.bits_length]; omega
    · simp [parse,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial]
  | [a,b,c] =>
    let tail := List.replicate j true
    let l1 := .zero::(marks a.length++sh.left)
    let G1 := Header.loaded g .a a (bits b (bits c tail)) sh.left sh.pa
    let l2 := .zero::(marks b.length++l1)
    let G2 := Header.loaded G1 .b b (bits c tail) l1 sh.pb
    let l3 := .zero::(marks c.length++l2)
    let G3 := Header.loaded G2 .c c tail l2 sh.pc
    have e1 : Steps (step code) (2*a.length+4) (state .a g) (state .b G1) :=
      load .a .b .a (by decide) rfl g a (bits b (bits c tail)) sh.left sh.pa sh.ip sh.ap
    have e2 : Steps (step code) (2*b.length+4) (state .b G1) (state .c G2) :=
      load .b .c .b (by decide) rfl G1 b (bits c tail) l1 sh.pb
        (by simp [G1,Header.loaded,put2,put,l1])
        (by simpa [G1,Header.loaded,put2,put] using sh.bp)
    have e3 : Steps (step code) (2*c.length+4) (state .c G2) (state .d G3) :=
      load .c .d .c (by decide) rfl G2 c tail l2 sh.pc
        (by simp [G2,Header.loaded,put2,put,l2])
        (by simpa [G2,G1,Header.loaded,put2,put] using sh.cp)
    obtain ⟨G,tr⟩ := incomplete .d .basis .d (by decide) rfl G3 j l3 sh.pd
      (by simp [G3,Header.loaded,put2,put,l3,tail])
      (by simpa [G3,G2,G1,Header.loaded,put2,put] using sh.dp)
    refine ⟨(2*a.length+4)+(2*b.length+4)+(2*c.length+4)+(2*j+4),G,?_,?_,?_⟩
    · simpa [parse,target,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] using ((e1.thenDo e2).thenDo e3).thenDo tr
    · simp [TapeStream.encodePrefix,RawFlag.bits_length]; omega
    · simp [parse,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial]
  | [a,b,c,d] =>
    let tail := List.replicate j true
    let l1 := .zero::(marks a.length++sh.left)
    let G1 := Header.loaded g .a a (bits b (bits c (bits d tail))) sh.left sh.pa
    let l2 := .zero::(marks b.length++l1)
    let G2 := Header.loaded G1 .b b (bits c (bits d tail)) l1 sh.pb
    let l3 := .zero::(marks c.length++l2)
    let G3 := Header.loaded G2 .c c (bits d tail) l2 sh.pc
    let l4 := .zero::(marks d.length++l3)
    let G4 := Header.loaded G3 .d d tail l3 sh.pd
    have e1 : Steps (step code) (2*a.length+4) (state .a g) (state .b G1) :=
      load .a .b .a (by decide) rfl g a (bits b (bits c (bits d tail))) sh.left sh.pa sh.ip sh.ap
    have e2 : Steps (step code) (2*b.length+4) (state .b G1) (state .c G2) :=
      load .b .c .b (by decide) rfl G1 b (bits c (bits d tail)) l1 sh.pb
        (by simp [G1,Header.loaded,put2,put,l1])
        (by simpa [G1,Header.loaded,put2,put] using sh.bp)
    have e3 : Steps (step code) (2*c.length+4) (state .c G2) (state .d G3) :=
      load .c .d .c (by decide) rfl G2 c (bits d tail) l2 sh.pc
        (by simp [G2,Header.loaded,put2,put,l2])
        (by simpa [G2,G1,Header.loaded,put2,put] using sh.cp)
    have e4 : Steps (step code) (2*d.length+4) (state .d G3) (state .basis G4) :=
      load .d .basis .d (by decide) rfl G3 d tail l3 sh.pd
        (by simp [G3,Header.loaded,put2,put,l3])
        (by simpa [G3,G2,G1,Header.loaded,put2,put] using sh.dp)
    obtain ⟨G,tr⟩ := incomplete .basis .ready .basis (by decide) rfl G4 j l4 sh.pq
      (by simp [G4,Header.loaded,put2,put,l4,tail])
      (by simpa [G4,G3,G2,G1,Header.loaded,put2,put] using sh.qp)
    refine ⟨(2*a.length+4)+(2*b.length+4)+(2*c.length+4)+(2*d.length+4)+(2*j+4),G,?_,?_,?_⟩
    · simpa [parse,target,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial] using (((e1.thenDo e2).thenDo e3).thenDo e4).thenDo tr
    · simp [TapeStream.encodePrefix,RawFlag.bits_length]; omega
    · simp [parse,TapeStream.encodePrefix,TapeStream.field_bits,TapeStream.field_partial]
  | a::b::c::d::q::xs =>
    let tail := TapeStream.encodePrefix xs (List.replicate j true)
    obtain ⟨G,tr,out⟩ := completeFields g a b c d q n r u h tail sh
    have sem : parse (TapeStream.encodePrefix (a::b::c::d::q::xs) (List.replicate j true)) =
      some (a,b,c,d,q,tail) := by
      simp [parse,TapeStream.encodePrefix,TapeStream.field_bits,tail]
    have len : (TapeStream.encodePrefix (a::b::c::d::q::xs) (List.replicate j true)).length =
        a.length+1+(b.length+1+(c.length+1+(d.length+1+(q.length+1+tail.length)))) := by
      change (bits a (bits b (bits c (bits d (bits q tail))))).length = _
      simp [RawFlag.bits_length]
    refine ⟨2*(a.length+b.length+c.length+d.length+q.length)+20,G,?_,?_,?_⟩
    · rw [sem]
      exact tr
    · omega
    · rw [sem]
      intro a' b' c' d' q' rest eq
      have e := Option.some.inj eq
      cases e
      exact ⟨out,rfl,by omega⟩

#print axioms completeFields
#print axioms arbitrary
end ViramelisII.RowRead
