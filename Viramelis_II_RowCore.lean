module
public import Viramelis_II_Header

@[expose] public section
namespace ViramelisII.RowCore
open Controller
open FieldMachine (Sym Tape syms marks front)
open ClearMachine (blanks)
open TapeDirect (U)

inductive PC where
  | rangeA (q : Bool) | rangeB (q : Bool) | rangeC (q : Bool) | rangeD (q : Bool)
  | hA (q : Bool) | hB (q a : Bool) | hC (q ab : Bool) | hD (q ab c : Bool)
  | uA (q hh : Bool) | uB (q hh a : Bool) | uC (q hh ab : Bool) | uD (q hh ab c : Bool)
  | clearA (v : Bool) | clearB (v : Bool) | clearC (v : Bool) | clearD (v : Bool)
  | clearQ (v : Bool) | done (v : Bool) | malformed
  deriving DecidableEq, Repr

def code : PC → Node PC
  | .rangeA q => .call (.query .a .vertices .less) (.rangeB q) .malformed
  | .rangeB q => .call (.query .b .vertices .less) (.rangeC q) .malformed
  | .rangeC q => .call (.query .c .vertices .less) (.rangeD q) .malformed
  | .rangeD q => .call (.query .d .vertices .less) (.hA q) .malformed
  | .hA q => .call (.query .a .h .fetch) (.hB q true) (.hB q false)
  | .hB q a => .call (.query .b .h .fetch) (.hC q (!a)) (.hC q a)
  | .hC q ab => .call (.query .c .h .fetch) (.hD q ab true) (.hD q ab false)
  | .hD q ab c => .call (.query .d .h .fetch) (.uA q (ab && !c)) (.uA q (ab && c))
  | .uA q hh => .call (.query .a .u .fetch) (.uB q hh true) (.uB q hh false)
  | .uB q hh a => .call (.query .b .u .fetch) (.uC q hh (!a)) (.uC q hh a)
  | .uC q hh ab => .call (.query .c .u .fetch) (.uD q hh ab true) (.uD q hh ab false)
  | .uD q hh ab c => .call (.query .d .u .fetch)
      (.clearA (hh && (q == Bool.xor ab (!c)))) (.clearA (hh && (q == Bool.xor ab c)))
  | .clearA v => .call (.erase .a) (.clearB v) .malformed
  | .clearB v => .call (.erase .b) (.clearC v) .malformed
  | .clearC v => .call (.erase .c) (.clearD v) .malformed
  | .clearD v => .call (.erase .d) (.clearQ v) .malformed
  | .clearQ v => .call (.erase .basis) (.done v) .malformed
  | .done v => .halt v
  | .malformed => .halt false

def state (p : PC) (g : Memory) : Config PC := ⟨.ready p,g⟩

def addr (a : U) (pad : Nat) : Tape := front (marks a.length ++ QueryMachine.pad pad)

theorem fetch (p : PC) (next : Bool → PC) (i j : Slot) (ne : i ≠ j)
    (decl : code p = .call (.query i j .fetch) (next true) (next false))
    (g : Memory) (a : U) (w : List Bool) (pa pw : Nat)
    (ga : g i = addr a pa) (gw : g j = front (syms w ++ QueryMachine.pad pw)) :
    Steps (step code) (2*min a.length w.length+4) (state p g)
      (state (next (TapeMoves.answer .fetch a w)) g) := by
  have e := query_call code p (next true) (next false) i j .fetch ne decl
    g a.length pa pw w ga gw
  rw [QueryMachine.fetch_agrees a w] at e
  cases v : TapeMoves.answer .fetch a w <;> simpa [finish,state,v] using e

theorem range (p t : PC) (i : Slot) (ne : i ≠ Slot.vertices)
    (decl : code p = .call (.query i .vertices .less) t .malformed)
    (g : Memory) (a n : U) (pa pn : Nat)
    (ga : g i = addr a pa)
    (gn : g .vertices = front (syms (List.replicate n.length true) ++ QueryMachine.pad pn)) :
    Steps (step code) (2*min a.length n.length+4) (state p g)
      (state (if TapeGraphShape.less a n then t else .malformed) g) := by
  have e := query_call code p t .malformed i .vertices .less ne decl
    g a.length pa pn (List.replicate n.length true) ga gn
  rw [QueryMachine.less_agrees a n] at e
  simpa [finish,state] using e

structure Shape (g : Memory) (a b c d n : U) (u h : List Bool) where
  pa : Nat
  pb : Nat
  pc : Nat
  pd : Nat
  pn : Nat
  pu : Nat
  ph : Nat
  ap : g .a = addr a pa
  bp : g .b = addr b pb
  cp : g .c = addr c pc
  dp : g .d = addr d pd
  np : g .vertices = front (syms (List.replicate n.length true) ++ QueryMachine.pad pn)
  up : g .u = front (syms u ++ QueryMachine.pad pu)
  hp : g .h = front (syms h ++ QueryMachine.pad ph)

/-- One row's four address checks and eight witness queries. The controller
stores only Boolean values in its finite labels and leaves all tapes intact. -/
theorem witness (g : Memory) (a b c d n : U) (u h : List Bool) (q : Bool)
    (sh : Shape g a b c d n u h) :
    ∃ t, Steps (step code) t (state (.hA q) g)
      (state (.clearA (TapeMoves.separation u h a b c d q)) g) ∧
      t ≤ 4*(a.length+b.length+c.length+d.length)+32 := by
  let ha := TapeMoves.answer .fetch a h
  let hb := TapeMoves.answer .fetch b h
  let hc := TapeMoves.answer .fetch c h
  let hd := TapeMoves.answer .fetch d h
  let ua := TapeMoves.answer .fetch a u
  let ub := TapeMoves.answer .fetch b u
  let uc := TapeMoves.answer .fetch c u
  let ud := TapeMoves.answer .fetch d u
  let hab := Bool.xor ha hb
  let hh := hab && Bool.xor hc hd
  let uab := Bool.xor ua ub
  have t1 := fetch (.hA q) (PC.hB q) .a .h (by decide) rfl g a h _ _ sh.ap sh.hp
  have t2 := fetch (.hB q ha) (fun v => .hC q (Bool.xor ha v)) .b .h (by decide)
    (by cases ha <;> rfl) g b h _ _ sh.bp sh.hp
  have t3 := fetch (.hC q hab) (PC.hD q hab) .c .h (by decide) rfl g c h _ _ sh.cp sh.hp
  have t4 := fetch (.hD q hab hc) (fun v => .uA q (hab && Bool.xor hc v)) .d .h (by decide)
    (by cases hc <;> rfl) g d h _ _ sh.dp sh.hp
  have t5 := fetch (.uA q hh) (PC.uB q hh) .a .u (by decide) rfl g a u _ _ sh.ap sh.up
  have t6 := fetch (.uB q hh ua) (fun v => .uC q hh (Bool.xor ua v)) .b .u (by decide)
    (by cases ua <;> rfl) g b u _ _ sh.bp sh.up
  have t7 := fetch (.uC q hh uab) (PC.uD q hh uab) .c .u (by decide) rfl g c u _ _ sh.cp sh.up
  have t8 := fetch (.uD q hh uab uc)
    (fun v => .clearA (hh && (q == Bool.xor uab (Bool.xor uc v)))) .d .u
    (by decide) (by cases uc <;> rfl) g d u _ _ sh.dp sh.up
  have z := ((((((t1.thenDo t2).thenDo t3).thenDo t4).thenDo t5).thenDo t6).thenDo t7).thenDo t8
  refine ⟨(2*min a.length h.length+4)+(2*min b.length h.length+4)+(2*min c.length h.length+4)+(2*min d.length h.length+4)+(2*min a.length u.length+4)+(2*min b.length u.length+4)+(2*min c.length u.length+4)+(2*min d.length u.length+4),?_,?_⟩
  · simpa [ha,hb,hc,hd,ua,ub,uc,ud,hab,hh,uab,TapeMoves.separation,TapeMoves.parity] using z
  · omega

def valid (a b c d n : U) : Bool :=
  TapeGraphShape.less a n && TapeGraphShape.less b n &&
    TapeGraphShape.less c n && TapeGraphShape.less d n

theorem queries (g : Memory) (a b c d n : U) (u h : List Bool) (q : Bool)
    (sh : Shape g a b c d n u h) :
    ∃ t, Steps (step code) t (state (.rangeA q) g)
      (state (if valid a b c d n then .clearA (TapeMoves.separation u h a b c d q)
        else .malformed) g) ∧ t ≤ 6*(a.length+b.length+c.length+d.length)+48 := by
  have t1 := range (.rangeA q) (.rangeB q) .a (by decide) rfl g a n _ _ sh.ap sh.np
  have t2 := range (.rangeB q) (.rangeC q) .b (by decide) rfl g b n _ _ sh.bp sh.np
  have t3 := range (.rangeC q) (.rangeD q) .c (by decide) rfl g c n _ _ sh.cp sh.np
  have t4 := range (.rangeD q) (.hA q) .d (by decide) rfl g d n _ _ sh.dp sh.np
  by_cases ea : TapeGraphShape.less a n = true
  · rw [ea] at t1
    by_cases eb : TapeGraphShape.less b n = true
    · rw [eb] at t2
      by_cases ec : TapeGraphShape.less c n = true
      · rw [ec] at t3
        by_cases ed : TapeGraphShape.less d n = true
        · rw [ed] at t4
          obtain ⟨t,tr,cost⟩ := witness g a b c d n u h q sh
          refine ⟨(2*min a.length n.length+4)+(2*min b.length n.length+4)+(2*min c.length n.length+4)+(2*min d.length n.length+4)+t,?_,?_⟩
          · simpa [valid,ea,eb,ec,ed] using (((t1.thenDo t2).thenDo t3).thenDo t4).thenDo tr
          · omega
        · rw [Bool.eq_false_iff.mpr ed] at t4
          refine ⟨(2*min a.length n.length+4)+(2*min b.length n.length+4)+(2*min c.length n.length+4)+(2*min d.length n.length+4),?_,?_⟩
          · simpa [valid,ea,eb,ec,ed] using ((t1.thenDo t2).thenDo t3).thenDo t4
          · omega
      · rw [Bool.eq_false_iff.mpr ec] at t3
        refine ⟨(2*min a.length n.length+4)+(2*min b.length n.length+4)+(2*min c.length n.length+4),?_,?_⟩
        · simpa [valid,ea,eb,ec] using (t1.thenDo t2).thenDo t3
        · omega
    · rw [Bool.eq_false_iff.mpr eb] at t2
      refine ⟨(2*min a.length n.length+4)+(2*min b.length n.length+4),?_,?_⟩
      · simpa [valid,ea,eb] using t1.thenDo t2
      · omega
  · rw [Bool.eq_false_iff.mpr ea] at t1
    refine ⟨(2*min a.length n.length+4),?_,?_⟩
    · simpa [valid,ea] using t1
    · omega

/-- After a valid row has been tested, clear all five temporary tapes.
No other tape is modified by this subroutine. -/
def cleared (g : Memory) (a b c d q : U) (pa pb pc pd pq : Nat) : Memory :=
  put (put (put (put (put g .a (front (blanks (a.length+pa))))
    .b (front (blanks (b.length+pb)))) .c (front (blanks (c.length+pc))))
    .d (front (blanks (d.length+pd)))) .basis (front (blanks (q.length+pq)))

theorem clearAll (g : Memory) (a b c d q n : U) (u h : List Bool) (v : Bool)
    (sh : Shape g a b c d n u h) (pq : Nat) (qp : g .basis = addr q pq) :
    Steps (step code) (2*(a.length+b.length+c.length+d.length+q.length)+20)
      (state (.clearA v) g) (state (.done v)
      (cleared g a b c d q sh.pa sh.pb sh.pc sh.pd pq)) := by
  let G1 := put g .a (front (blanks (a.length+sh.pa)))
  let G2 := put G1 .b (front (blanks (b.length+sh.pb)))
  let G3 := put G2 .c (front (blanks (c.length+sh.pc)))
  let G4 := put G3 .d (front (blanks (d.length+sh.pd)))
  have e1 := clear_call code (.clearA v) (.clearB v) .malformed .a rfl
    g a.length sh.pa (by simpa [addr,QueryMachine.pad,blanks] using sh.ap)
  have e2 := clear_call code (.clearB v) (.clearC v) .malformed .b rfl
    G1 b.length sh.pb (by simpa [G1,put,addr,QueryMachine.pad,blanks] using sh.bp)
  have e3 := clear_call code (.clearC v) (.clearD v) .malformed .c rfl
    G2 c.length sh.pc (by simpa [G2,G1,put,addr,QueryMachine.pad,blanks] using sh.cp)
  have e4 := clear_call code (.clearD v) (.clearQ v) .malformed .d rfl
    G3 d.length sh.pd (by simpa [G3,G2,G1,put,addr,QueryMachine.pad,blanks] using sh.dp)
  have e5 := clear_call code (.clearQ v) (.done v) .malformed .basis rfl
    G4 q.length pq (by simpa [G4,G3,G2,G1,put,addr,QueryMachine.pad,blanks] using qp)
  have z := (((e1.thenDo e2).thenDo e3).thenDo e4).thenDo e5
  have time : (2*a.length+4)+(2*b.length+4)+(2*c.length+4)+(2*d.length+4)+(2*q.length+4)
      = 2*(a.length+b.length+c.length+d.length+q.length)+20 := by omega
  rw [time] at z
  exact z

#print axioms witness
#print axioms queries
#print axioms clearAll
end ViramelisII.RowCore
