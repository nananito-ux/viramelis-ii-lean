module
public import Viramelis_II_RowLoop

@[expose] public section
namespace ViramelisII.WitnessFinal
open Controller
open FieldMachine (Sym Tape syms marks front)
open TapeDirect (U)

inductive PC where
  | lengthU (allow : Bool)
  | lengthH (allow : Bool)
  | rootU (allow : Bool)
  | rootH (allow : Bool)
  | scan
  | doneFalse
  deriving DecidableEq, Repr

def code : PC → Node PC
  | .lengthU a => .call (.query .vertices .u .sameLength) (.lengthH a) .doneFalse
  | .lengthH a => .call (.query .vertices .h .sameLength) (.rootU a) .doneFalse
  | .rootU a => .call (.query .root .u .fetch) .doneFalse (.rootH a)
  | .rootH a => .call (.query .root .h .fetch) .doneFalse (if a then .scan else .doneFalse)
  | .scan => .halt true
  | .doneFalse => .halt false

def state (p : PC) (g : Memory) : Config PC := ⟨.ready p,g⟩

def good (n r : U) (u h : List Bool) (allow : Bool) : Bool :=
  TapeMoves.answer .sameLength n u && TapeMoves.answer .sameLength n h &&
  !TapeMoves.answer .fetch r u && !TapeMoves.answer .fetch r h && allow

def result (n r : U) (u h : List Bool) (allow : Bool) : Bool :=
  good n r u h allow && h.any id

theorem queries (g : Memory) (n r : U) (u h : List Bool) (allow : Bool)
    (sh : RowRead.Initial g n r u h []) :
    ∃ t, Steps (step code) t (state (.lengthU allow) g)
      (state (if good n r u h allow then .scan else .doneFalse) g) ∧
      t ≤ 4*(n.length+r.length)+16 := by
  have vn : g .vertices = front (marks n.length ++ QueryMachine.pad sh.pn) := by
    simpa [Header.syms_true] using sh.np
  have lu := query_call code (PC.lengthU allow) (.lengthH allow) .doneFalse
    .vertices .u .sameLength (by decide) rfl g n.length sh.pn sh.pu u vn sh.up
  have lh := query_call code (PC.lengthH allow) (.rootU allow) .doneFalse
    .vertices .h .sameLength (by decide) rfl g n.length sh.pn sh.ph h vn sh.hp
  have ru := query_call code (PC.rootU allow) .doneFalse (.rootH allow)
    .root .u .fetch (by decide) rfl g r.length sh.pr sh.pu u sh.rp sh.up
  have rh := query_call code (PC.rootH allow) .doneFalse (if allow then .scan else .doneFalse)
    .root .h .fetch (by decide) rfl g r.length sh.pr sh.ph h sh.rp sh.hp
  rw [QueryMachine.length_agrees n u] at lu
  rw [QueryMachine.length_agrees n h] at lh
  rw [QueryMachine.fetch_agrees r u] at ru
  rw [QueryMachine.fetch_agrees r h] at rh
  by_cases a : TapeMoves.answer .sameLength n u = true
  · rw [a] at lu
    by_cases b : TapeMoves.answer .sameLength n h = true
    · rw [b] at lh
      by_cases c : TapeMoves.answer .fetch r u = true
      · rw [c] at ru
        refine ⟨(2*min n.length u.length+4)+(2*min n.length h.length+4)+(2*min r.length u.length+4),
          ?_,by omega⟩
        simpa [good,a,b,c,finish,state] using (lu.thenDo lh).thenDo ru
      · rw [Bool.eq_false_iff.mpr c] at ru
        by_cases d : TapeMoves.answer .fetch r h = true
        · rw [d] at rh
          refine ⟨(2*min n.length u.length+4)+(2*min n.length h.length+4)+
            (2*min r.length u.length+4)+(2*min r.length h.length+4),?_,by omega⟩
          simpa [good,a,b,c,d,finish,state] using ((lu.thenDo lh).thenDo ru).thenDo rh
        · rw [Bool.eq_false_iff.mpr d] at rh
          refine ⟨(2*min n.length u.length+4)+(2*min n.length h.length+4)+
            (2*min r.length u.length+4)+(2*min r.length h.length+4),?_,by omega⟩
          simpa [good,a,b,c,d,finish,state] using ((lu.thenDo lh).thenDo ru).thenDo rh
    · rw [Bool.eq_false_iff.mpr b] at lh
      refine ⟨(2*min n.length u.length+4)+(2*min n.length h.length+4),?_,by omega⟩
      simpa [good,a,b,finish,state] using lu.thenDo lh
  · rw [Bool.eq_false_iff.mpr a] at lu
    refine ⟨2*min n.length u.length+4,?_,by omega⟩
    simpa [good,a,finish,state] using lu

inductive Phase where
  | query (q : Ctrl PC)
  | scan
  | done (v : Bool)

structure Cfg where
  phase : Phase
  mem : Memory

def embed (p : Config PC) : Cfg := ⟨.query p.ctrl,p.mem⟩

def transition (p : Cfg) : Option Cfg :=
  match p.phase with
  | .query (.ready .scan) => some ⟨.scan,p.mem⟩
  | .query (.ready .doneFalse) => some ⟨.done false,p.mem⟩
  | .query q => (step code ⟨q,p.mem⟩).map embed
  | .scan =>
    match (p.mem .h).head with
    | .one => some ⟨.done true,p.mem⟩
    | .zero => some ⟨.scan,put p.mem .h ((p.mem .h).move .right)⟩
    | _ => some ⟨.done false,p.mem⟩
  | .done _ => none

private theorem halt_no_ready {x : Config PC} {j : Nat} {b : Bool} {g : Memory} {p : PC}
    (ready : x.ctrl = .ready p) (tr : Steps (step code) j ⟨.halted b,g⟩ x) : False := by
  cases tr with
  | nil => cases ready
  | cons e _ => simp [step] at e

theorem lift {x y : Config PC} {k : Nat} {p : PC} (hy : y.ctrl = .ready p)
    (tr : Steps (step code) k x y) : Steps transition k (embed x) (embed y) := by
  induction tr with
  | nil => exact .nil _
  | @cons j a b y e tail ih =>
    refine .cons ?_ (ih hy)
    rcases a with ⟨q,g⟩
    cases q with
    | halted z => simp [step] at e
    | active op t f q => simp [transition,embed,e]
    | ready q =>
      cases q with
      | scan =>
        have e' : b = ⟨.halted true,g⟩ := Option.some.inj e.symm
        exact False.elim (halt_no_ready hy (e' ▸ tail))
      | doneFalse =>
        have e' : b = ⟨.halted false,g⟩ := Option.some.inj e.symm
        exact False.elim (halt_no_ready hy (e' ▸ tail))
      | _ => simp [transition,embed,e]

/-- A nonzero difference witness is tested by a one-way scan, with no
stored index or count. The scan halts at the first one or the blank. -/
theorem scan (g : Memory) (h : List Bool) (l : List Sym) (pad : Nat)
    (hp : g .h = ⟨l,syms h ++ QueryMachine.pad pad⟩) :
    ∃ t G, Steps transition t ⟨.scan,g⟩ ⟨.done (h.any id),G⟩ ∧ t ≤ h.length+1 := by
  induction h generalizing g l with
  | nil =>
    have e : transition ⟨.scan,g⟩ = some ⟨.done false,g⟩ := by
      cases pad <;> simp [transition,hp,syms,QueryMachine.pad,Tape.head,List.replicate_succ]
    exact ⟨1,g,.cons e (.nil _),by simp⟩
  | cons b h ih =>
    cases b
    · let G := put g .h ⟨.zero::l,syms h++QueryMachine.pad pad⟩
      have e : transition ⟨.scan,g⟩ = some ⟨.scan,G⟩ := by
        simp [transition,hp,syms,Tape.head,Tape.move,G]
      obtain ⟨t,K,tr,bound⟩ := ih G (.zero::l) (by simp [G,put])
      exact ⟨t+1,K,by simpa using Steps.cons e tr,by simp; omega⟩
    · have e : transition ⟨.scan,g⟩ = some ⟨.done true,g⟩ := by
        simp [transition,hp,syms,Tape.head]
      exact ⟨1,g,by simpa using Steps.cons e (.nil _),by simp⟩

theorem finishWitness (g : Memory) (n r : U) (u h : List Bool) (allow : Bool)
    (sh : RowRead.Initial g n r u h []) :
    ∃ t G, Steps transition t (embed (state (.lengthU allow) g))
      ⟨.done (result n r u h allow),G⟩ ∧ t ≤ 4*(n.length+r.length)+h.length+18 := by
  obtain ⟨t,tr,cost⟩ := queries g n r u h allow sh
  by_cases ok : good n r u h allow = true
  · rw [ok] at tr
    have e : transition (embed (state .scan g)) = some ⟨.scan,g⟩ := rfl
    obtain ⟨k,G,path,bound⟩ := scan g h [Sym.fence] sh.ph sh.hp
    exact ⟨t+k+1,G,by simpa [result,ok,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using (lift rfl tr).thenDo (Steps.cons e path),by omega⟩
  · rw [Bool.eq_false_iff.mpr ok] at tr
    have e : transition (embed (state .doneFalse g)) = some ⟨.done false,g⟩ := rfl
    exact ⟨t+1,g,by simpa [result,ok] using (lift rfl tr).thenDo (Steps.cons e (.nil _)),by omega⟩

#print axioms queries
#print axioms scan
#print axioms finishWitness
end ViramelisII.WitnessFinal
