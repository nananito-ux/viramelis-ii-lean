module
public import Viramelis_II_QueryMachine
public import Viramelis_II_ClearMachine

@[expose] public section
namespace ViramelisII.Controller
open FieldMachine (Tape)

inductive Slot where
  | input | vertices | root | count | a | b | c | d | basis | u | h
  deriving DecidableEq, Repr

abbrev Memory := Slot → Tape

def put (g : Memory) (i : Slot) (a : Tape) : Memory := fun j => if j = i then a else g j
def put2 (g : Memory) (i j : Slot) (a b : Tape) : Memory := put (put g i a) j b

theorem put2_left (g : Memory) (i j : Slot) (a b : Tape) (ne : i ≠ j) :
    put2 g i j a b i = a := by simp [put2,put,ne]

theorem put2_right (g : Memory) (i j : Slot) (a b : Tape) :
    put2 g i j a b j = b := by simp [put2,put]

theorem put2_replace (g : Memory) (i j : Slot) (a b x y : Tape) :
    put2 (put2 g i j a b) i j x y = put2 g i j x y := by
  funext k
  by_cases e : k = j <;> by_cases e' : k = i <;> simp [put2,put,e,e']

inductive Op where
  | load (src dst : Slot)
  | query (addr src : Slot) (mode : QueryMachine.Mode)
  | erase (dst : Slot)
  deriving DecidableEq, Repr

inductive Local where
  | load (q : FieldMachine.State)
  | query (q : QueryMachine.State)
  | erase (q : ClearMachine.State)
  deriving DecidableEq, Repr

def start : Op → Local
  | .load .. => .load .load
  | .query _ _ m => .query (.scan m)
  | .erase _ => .erase .erase

inductive Node (PC : Type) where
  | call (op : Op) (onTrue onFalse : PC)
  | halt (value : Bool)

inductive Ctrl (PC : Type) where
  | ready (p : PC)
  | active (op : Op) (onTrue onFalse : PC) (q : Local)
  | halted (value : Bool)

structure Config (PC : Type) where
  ctrl : Ctrl PC
  mem : Memory

def finish {PC : Type} (t f : PC) (v : Bool) (g : Memory) : Config PC :=
  ⟨.ready (if v then t else f),g⟩

/-- Only finite labels, tape names, and a local finite state are stored in the
controller. No call stack, dynamic tape index or unbounded counter. -/
def step {PC : Type} (code : PC → Node PC) (c : Config PC) : Option (Config PC) :=
  match c.ctrl with
  | .halted _ => none
  | .ready p =>
    some (match code p with
      | .halt v => ⟨.halted v,c.mem⟩
      | .call op t f => ⟨.active op t f (start op), c.mem⟩)
  | .active op t f q =>
    match op,q with
    | .load i j,.load q =>
      match FieldMachine.step ⟨q,c.mem i,c.mem j⟩ with
      | some a => some ⟨.active op t f (.load a.state),put2 c.mem i j a.input a.work⟩
      | none => some (finish t f (q == .yes) c.mem)
    | .query i j _,.query q =>
      match QueryMachine.step ⟨q,c.mem i,c.mem j⟩ with
      | some a => some ⟨.active op t f (.query a.state),put2 c.mem i j a.address a.data⟩
      | none => some (finish t f (match q with | .stop v => v | _ => false) c.mem)
    | .erase i,.erase q =>
      match ClearMachine.step (q,c.mem i) with
      | some (r,a) => some ⟨.active op t f (.erase r),put c.mem i a⟩
      | none => some (finish t f true c.mem)
    | _,_ => some ⟨.halted false,c.mem⟩

inductive Steps {C : Type} (s : C → Option C) : Nat → C → C → Prop
  | nil (a) : Steps s 0 a a
  | cons {k a b c} : s a = some b → Steps s k b c → Steps s (k+1) a c

theorem Steps.thenDo {C : Type} {s : C → Option C} {a b c : C} {k n : Nat}
    (h : Steps s k a b) (j : Steps s n b c) : Steps s (k+n) a c := by
  induction h with
  | nil => simpa
  | @cons k a b d e h ih =>
    rw [show k+1+n = (k+n)+1 by omega]
    exact .cons e (ih j)

theorem Steps.map {C D : Type} {s : C → Option C} {d : D → Option D} {a b : C}
    {k : Nat} (h : Steps s k a b) (embed : C → D)
    (sim : ∀ a b, s a = some b → d (embed a) = some (embed b)) :
    Steps d k (embed a) (embed b) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (sim _ _ e) ih

def embedLoad {PC : Type} (i j : Slot) (t f : PC) (g : Memory) (x : FieldMachine.Config) : Config PC :=
  ⟨.active (.load i j) t f (.load x.state),put2 g i j x.input x.work⟩

theorem load_step {PC : Type} (code : PC → Node PC) (i j : Slot) (ne : i ≠ j)
    (t f : PC) (g : Memory) (a b : FieldMachine.Config) (e : FieldMachine.step a = some b) :
    step code (embedLoad i j t f g a) = some (embedLoad i j t f g b) := by
  simp [step,embedLoad,put2_left,put2_right,ne,e,put2_replace]

def embedQuery {PC : Type} (i j : Slot) (m : QueryMachine.Mode) (t f : PC)
    (g : Memory) (x : QueryMachine.Config) : Config PC :=
  ⟨.active (.query i j m) t f (.query x.state),put2 g i j x.address x.data⟩

theorem query_step {PC : Type} (code : PC → Node PC) (i j : Slot) (ne : i ≠ j)
    (m : QueryMachine.Mode) (t f : PC) (g : Memory) (a b : QueryMachine.Config)
    (e : QueryMachine.step a = some b) :
    step code (embedQuery i j m t f g a) = some (embedQuery i j m t f g b) := by
  simp [step,embedQuery,put2_left,put2_right,ne,e,put2_replace]

def embedClear {PC : Type} (i : Slot) (t f : PC) (g : Memory)
    (x : ClearMachine.State × Tape) : Config PC :=
  ⟨.active (.erase i) t f (.erase x.1),put g i x.2⟩

theorem clear_step {PC : Type} (code : PC → Node PC) (i : Slot) (t f : PC)
    (g : Memory) (a b : ClearMachine.State × Tape) (e : ClearMachine.step a = some b) :
    step code (embedClear i t f g a) = some (embedClear i t f g b) := by
  have hh (T U : Tape) : put (put g i T) i U = put g i U := by
    funext j
    by_cases h : j = i <;> simp [put,h]
  simp [step,embedClear,put,e,hh]

def run {C : Type} (s : C → Option C) : Nat → C → Option (Nat × C)
  | 0,c => if (s c).isNone then some (0,c) else none
  | f+1,c =>
    match s c with
    | none => some (0,c)
    | some c' => (run s f c').map fun p => (p.1+1,p.2)

theorem run_exact {C : Type} (s : C → Option C) {a b : C} {k f : Nat}
    (h : run s f a = some (k,b)) : Steps s k a b ∧ s b = none := by
  induction f generalizing a k with
  | zero =>
    cases e : s a <;> simp [run,e] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨.nil _,e⟩
  | succ f ih =>
    cases e : s a with
    | none =>
      simp [run,e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨.nil _,e⟩
    | some x =>
      cases r : run s f x with
      | none => simp [run,e,r] at h
      | some p =>
        obtain ⟨n,d⟩ := p
        simp [run,e,r] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨trace,halt⟩ := ih r
        exact ⟨.cons e trace,halt⟩

theorem query_run_eq (f : Nat) (c : QueryMachine.Config) :
    QueryMachine.run f c = run QueryMachine.step f c := by
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    simp only [QueryMachine.run,run]
    cases QueryMachine.step c <;> simp [ih]

theorem load_run_eq (f : Nat) (c : FieldMachine.Config) :
    FieldMachine.run f c = run FieldMachine.step f c := by
  induction f generalizing c with
  | zero => rfl
  | succ f ih =>
    simp only [FieldMachine.run,run]
    cases FieldMachine.step c <;> simp [ih]

theorem clear_run_eq (f : Nat) (c : ClearMachine.State × Tape) :
    ClearMachine.run f c = (run ClearMachine.step f c).map (fun p => (p.1,p.2.2)) := by
  induction f generalizing c with
  | zero => cases e : ClearMachine.step c <;> simp [e,ClearMachine.run,run]
  | succ f ih =>
    simp only [ClearMachine.run,run]
    cases ClearMachine.step c <;> simp [ih,Option.map_map,Function.comp_def]

theorem put2_same (g : Memory) (i j : Slot) : put2 g i j (g i) (g j) = g := by
  funext k
  by_cases e : k = j
  · subst k; simp [put2_right]
  · by_cases d : k = i
    · subst k; simp [put2_left,e]
    · simp [put2,put,e,d]

theorem query_call {PC : Type} (code : PC → Node PC) (p t f : PC) (i j : Slot)
    (m : QueryMachine.Mode) (ne : i ≠ j) (decl : code p = .call (.query i j m) t f)
    (g : Memory) (k pa pb : Nat) (w : List Bool)
    (a : g i = FieldMachine.front (FieldMachine.marks k ++ QueryMachine.pad pa))
    (b : g j = FieldMachine.front (FieldMachine.syms w ++ QueryMachine.pad pb)) :
    Steps (step code) (2*min k w.length+4) ⟨.ready p,g⟩
      (finish t f (QueryMachine.expected m k w) g) := by
  let src : QueryMachine.Config := ⟨.scan m,g i,g j⟩
  let dst : QueryMachine.Config := ⟨.stop (QueryMachine.expected m k w),g i,g j⟩
  have h : QueryMachine.run (2*min k w.length+2) src = some (2*min k w.length+2,dst) := by
    simpa [src,dst,a,b] using QueryMachine.query_padded m k w pa pb 0
  have e := (run_exact QueryMachine.step ((query_run_eq _ _) ▸ h)).1
  have mid := e.map (embedQuery i j m t f g) (query_step code i j ne m t f g)
  have st : step code ⟨.ready p,g⟩ = some (embedQuery i j m t f g src) := by
    simp [step,decl,start,embedQuery,src,put2_same]
  have en : step code (embedQuery i j m t f g dst) =
      some (finish t f (QueryMachine.expected m k w) g) := by
    simp [step,embedQuery,dst,put2_same,QueryMachine.step,QueryMachine.transition]
  have final := mid.thenDo (Steps.cons en (.nil _))
  exact .cons st final

theorem load_call {PC : Type} (code : PC → Node PC) (p t f : PC) (i j : Slot)
    (ne : i ≠ j) (decl : code p = .call (.load i j) t f)
    (g : Memory) (k pad : Nat) (l r : List FieldMachine.Sym)
    (a : g i = ⟨l,FieldMachine.marks k ++ .zero::r⟩)
    (b : g j = FieldMachine.front (ClearMachine.blanks pad)) :
    Steps (step code) (2*k+4) ⟨.ready p,g⟩
      (finish t f true (put2 g i j ⟨.zero::(FieldMachine.marks k ++ l),r⟩
        (FieldMachine.front (FieldMachine.marks k ++ ClearMachine.blanks (pad-k))))) := by
  let src : FieldMachine.Config := ⟨.load,g i,g j⟩
  let dst : FieldMachine.Config := ⟨.yes,⟨.zero::(FieldMachine.marks k ++ l),r⟩,
      FieldMachine.front (FieldMachine.marks k ++ ClearMachine.blanks (pad-k))⟩
  have h : FieldMachine.run (2*k+2) src = some (2*k+2,dst) := by
    simpa [src,dst,a,b,ClearMachine.buildPad,FieldMachine.front,FieldMachine.marks] using
      ClearMachine.reload k 0 pad l r 0
  have e := (run_exact FieldMachine.step ((load_run_eq _ _) ▸ h)).1
  have mid := e.map (embedLoad i j t f g) (load_step code i j ne t f g)
  have st : step code ⟨.ready p,g⟩ = some (embedLoad i j t f g src) := by
    simp [step,decl,start,embedLoad,src,put2_same]
  have en : step code (embedLoad i j t f g dst) =
      some (finish t f true (put2 g i j dst.input dst.work)) := by rfl
  exact .cons st (mid.thenDo (.cons en (.nil _)))

theorem load_bad_call {PC : Type} (code : PC → Node PC) (p t f : PC) (i j : Slot)
    (ne : i ≠ j) (decl : code p = .call (.load i j) t f)
    (g : Memory) (k pad : Nat) (l : List FieldMachine.Sym)
    (a : g i = ⟨l,FieldMachine.marks k⟩)
    (b : g j = FieldMachine.front (ClearMachine.blanks pad)) :
    Steps (step code) (2*k+4) ⟨.ready p,g⟩
      (finish t f false (put2 g i j ⟨FieldMachine.marks k ++ l,[]⟩
        (FieldMachine.front (FieldMachine.marks k ++ ClearMachine.blanks (pad-k))))) := by
  let src : FieldMachine.Config := ⟨.load,g i,g j⟩
  let dst : FieldMachine.Config := ⟨.no,⟨FieldMachine.marks k ++ l,[]⟩,
      FieldMachine.front (FieldMachine.marks k ++ ClearMachine.blanks (pad-k))⟩
  have h : FieldMachine.run (2*k+2) src = some (2*k+2,dst) := by
    simpa [src,dst,a,b,ClearMachine.buildPad,FieldMachine.front,FieldMachine.marks] using
      ClearMachine.reload_bad k 0 pad l 0
  have e := (run_exact FieldMachine.step ((load_run_eq _ _) ▸ h)).1
  have mid := e.map (embedLoad i j t f g) (load_step code i j ne t f g)
  have st : step code ⟨.ready p,g⟩ = some (embedLoad i j t f g src) := by
    simp [step,decl,start,embedLoad,src,put2_same]
  have en : step code (embedLoad i j t f g dst) =
      some (finish t f false (put2 g i j dst.input dst.work)) := by rfl
  exact .cons st (mid.thenDo (.cons en (.nil _)))

theorem clear_call {PC : Type} (code : PC → Node PC) (p t f : PC) (i : Slot)
    (decl : code p = .call (.erase i) t f) (g : Memory) (k pad : Nat)
    (a : g i = FieldMachine.front (FieldMachine.marks k ++ ClearMachine.blanks pad)) :
    Steps (step code) (2*k+4) ⟨.ready p,g⟩
      (finish t f true (put g i (FieldMachine.front (ClearMachine.blanks (k+pad))))) := by
  let src := (ClearMachine.State.erase,g i)
  let w := FieldMachine.front (ClearMachine.blanks (k+pad))
  have h : ClearMachine.run (2*k+2) src = some (2*k+2,w) := by
    simpa [src,a,w] using ClearMachine.clear k pad 0
  rw [clear_run_eq] at h
  obtain ⟨q,h⟩ : ∃ q, run ClearMachine.step (2*k+2) src = some (2*k+2,(q,w)) := by
    cases e : run ClearMachine.step (2*k+2) src with
    | none => simp [e] at h
    | some v =>
      obtain ⟨n,q,W⟩ := v
      simp [e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨q,rfl⟩
  have e := run_exact ClearMachine.step h
  have mid := e.1.map (embedClear i t f g) (clear_step code i t f g)
  have st : step code ⟨.ready p,g⟩ = some (embedClear i t f g src) := by
    have same : put g i (g i) = g := by
      funext j
      by_cases d : j=i <;> simp [put,d]
    simp [step,decl,start,embedClear,src,same]
  have en : step code (embedClear i t f g (q,w)) =
      some (finish t f true (put g i w)) := by
    simp [step,embedClear,put,e.2]
  exact .cons st (mid.thenDo (.cons en (.nil _)))

#print axioms load_call
#print axioms load_bad_call
#print axioms clear_call

inductive FlagPC where
  | loadA | loadB
  | rangeA | rangeB | fetchUA | fetchUB (uA : Bool)
  | fetchHA (uParity : Bool) | fetchHB (uParity hA : Bool)
  | result (ok : Bool) | clearB (ok : Bool) | done (ok : Bool) | malformed
  deriving DecidableEq, Repr

def flagCode : FlagPC → Node FlagPC
  | .loadA => .call (.load .input .a) .loadB .malformed
  | .loadB => .call (.load .input .b) .rangeA .malformed
  | .rangeA => .call (.query .a .vertices .less) .rangeB .malformed
  | .rangeB => .call (.query .b .vertices .less) .fetchUA .malformed
  | .fetchUA => .call (.query .a .u .fetch) (.fetchUB true) (.fetchUB false)
  | .fetchUB a => .call (.query .b .u .fetch) (.fetchHA (!a)) (.fetchHA a)
  | .fetchHA p => .call (.query .a .h .fetch) (.fetchHB p true) (.fetchHB p false)
  | .fetchHB p a => .call (.query .b .h .fetch) (.result (!p && a)) (.result (!p && !a))
  | .result b => .call (.erase .a) (.clearB b) .malformed
  | .clearB b => .call (.erase .b) (.done b) .malformed
  | .done b => .halt b
  | .malformed => .halt false

def flagState (p : FlagPC) (g : Memory) : Config FlagPC := ⟨.ready p,g⟩

theorem flagQueries (g : Memory) (a b n : List Unit) (u h : List Bool) (pa pb pn pu ph : Nat)
    (ga : g .a = FieldMachine.front (FieldMachine.marks a.length ++ QueryMachine.pad pa))
    (gb : g .b = FieldMachine.front (FieldMachine.marks b.length ++ QueryMachine.pad pb))
    (gn : g .vertices = FieldMachine.front
      (FieldMachine.syms (List.replicate n.length true) ++ QueryMachine.pad pn))
    (gu : g .u = FieldMachine.front (FieldMachine.syms u ++ QueryMachine.pad pu))
    (gh : g .h = FieldMachine.front (FieldMachine.syms h ++ QueryMachine.pad ph)) :
    ∃ k, Steps (step flagCode) k (flagState .rangeA g)
      (flagState (if TapeGraphShape.less a n && TapeGraphShape.less b n then
        .result (TapeMoves.flag u h a b) else .malformed) g) ∧ k ≤ 6*(a.length+b.length)+24 := by
  let Uₐ := QueryMachine.expected .fetch a.length u
  let Uᵦ := QueryMachine.expected .fetch b.length u
  let Hₐ := QueryMachine.expected .fetch a.length h
  let Hᵦ := QueryMachine.expected .fetch b.length h
  have ra := query_call flagCode FlagPC.rangeA _ _ .a .vertices .less (by decide)
    rfl g _ _ _ _ ga gn
  have rb := query_call flagCode FlagPC.rangeB _ _ .b .vertices .less (by decide)
    rfl g _ _ _ _ gb gn
  rw [QueryMachine.less_agrees a n] at ra
  rw [QueryMachine.less_agrees b n] at rb
  by_cases ea : TapeGraphShape.less a n = true
  · rw [ea] at ra
    by_cases eb : TapeGraphShape.less b n = true
    · rw [eb] at rb
      have ua := query_call flagCode FlagPC.fetchUA _ _ .a .u .fetch (by decide)
        rfl g _ _ _ _ ga gu
      have ub := query_call flagCode (FlagPC.fetchUB Uₐ) _ _ .b .u .fetch (by decide)
        rfl g _ _ _ _ gb gu
      have ha := query_call flagCode (FlagPC.fetchHA (Bool.xor Uₐ Uᵦ)) _ _ .a .h .fetch
        (by decide) rfl g _ _ _ _ ga gh
      have hb := query_call flagCode (FlagPC.fetchHB (Bool.xor Uₐ Uᵦ) Hₐ) _ _ .b .h .fetch
        (by decide) rfl g _ _ _ _ gb gh
      have e1 : finish (FlagPC.fetchUB true) (.fetchUB false) Uₐ g =
          flagState (.fetchUB Uₐ) g := by cases Uₐ <;> rfl
      have e2 : finish (FlagPC.fetchHA (!Uₐ)) (.fetchHA Uₐ) Uᵦ g =
          flagState (.fetchHA (Bool.xor Uₐ Uᵦ)) g := by cases Uₐ <;> cases Uᵦ <;> rfl
      have e3 : finish (FlagPC.fetchHB (Bool.xor Uₐ Uᵦ) true)
          (.fetchHB (Bool.xor Uₐ Uᵦ) false) Hₐ g =
          flagState (.fetchHB (Bool.xor Uₐ Uᵦ) Hₐ) g := by cases Hₐ <;> rfl
      have e4 : finish (FlagPC.result (!(Bool.xor Uₐ Uᵦ) && Hₐ))
          (.result (!(Bool.xor Uₐ Uᵦ) && !Hₐ)) Hᵦ g =
          flagState (.result (TapeMoves.flag u h a b)) g := by
        have v : TapeMoves.flag u h a b = (!(Bool.xor Uₐ Uᵦ) && !(Bool.xor Hₐ Hᵦ)) := by
          simp [TapeMoves.flag,TapeMoves.parity,Uₐ,Uᵦ,Hₐ,Hᵦ,QueryMachine.fetch_agrees]
        rw [v]
        cases Hₐ <;> cases Hᵦ <;> rfl
      change Steps _ _ _ (finish _ _ Uₐ g) at ua
      change Steps _ _ _ (finish _ _ Uᵦ g) at ub
      change Steps _ _ _ (finish _ _ Hₐ g) at ha
      change Steps _ _ _ (finish _ _ Hᵦ g) at hb
      rw [e1] at ua; rw [e2] at ub; rw [e3] at ha; rw [e4] at hb
      have z := ((((ra.thenDo rb).thenDo ua).thenDo ub).thenDo ha).thenDo hb
      refine ⟨(2*min a.length n.length+4)+(2*min b.length n.length+4)+
        (2*min a.length u.length+4)+(2*min b.length u.length+4)+
        (2*min a.length h.length+4)+(2*min b.length h.length+4), ?_, ?_⟩
      · simpa [ea,eb,flagState] using z
      · omega
    · have again : TapeGraphShape.less b n = false := Bool.eq_false_iff.mpr eb
      rw [again] at rb
      refine ⟨(2*min a.length n.length+4)+(2*min b.length n.length+4), ?_, ?_⟩
      · simpa [ea,again,finish,flagState] using ra.thenDo rb
      · omega
  · have again : TapeGraphShape.less a n = false := Bool.eq_false_iff.mpr ea
    rw [again] at ra
    refine ⟨2*min a.length n.length+4, ?_, ?_⟩
    · simpa [again,finish,flagState] using ra
    · omega

#print axioms flagQueries
#print axioms query_call
#print axioms query_step
#print axioms run_exact
end ViramelisII.Controller
