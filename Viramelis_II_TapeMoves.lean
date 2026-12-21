module
public import Viramelis_II_TapeDirect

@[expose] public section
namespace ViramelisII.TapeMoves
open TapeLookup TapeCycle

abbrev Output := Bool × List Unit × List Bool

/-- A direct return phase with no prior length scan. The result count
is proof instrumentation: decisions use only the two boundary tests. -/
def backward (answer : Bool) :
    List Unit → List Bool → List Unit → List Bool → Option Output × Nat
  | [], [], ar, br => (some (answer, ar, br), 1)
  | a::al, b::bl, ar, br =>
    let q := backward answer al bl (a::ar) (b::br)
    (q.1,q.2+1)
  | _, _, _, _ => (none,1)

theorem backward_spec (answer : Bool) (al : List Unit) (bl : List Bool)
    (ar : List Unit) (br : List Bool) (fuel : Nat)
    (he : al.length = bl.length) (hf : al.length+1 ≤ fuel) :
    backward answer al bl ar br =
      (rewind fuel answer ⟨al,ar⟩ ⟨bl,br⟩,al.length+1) := by
  induction al generalizing bl ar br fuel with
  | nil =>
    cases bl with
    | nil => cases fuel with | zero => simp at hf | succ f => rfl
    | cons b bl => simp at he
  | cons a al ih =>
    cases bl with
    | nil => simp at he
    | cons b bl =>
      cases fuel with
      | zero => omega
      | succ f =>
        simp only [backward,rewind,List.length_cons]
        rw [ih bl (a::ar) (b::br) f (by simpa using he) (by simp at hf; omega)]

/-- Forward steps consume a pair of cells until one tape is at the
delimiter. Left lists model visited cells nearest first. Rewind uses
only those cells and the saved answer; no numerical fuel is read. -/
def forward (m : Mode) (al : List Unit) (bl : List Bool) :
    List Unit → List Bool → Option Output × Nat
  | [], [] =>
    let q := backward (match m with | .fetch => false | .sameLength => true) al bl [] []
    (q.1,q.2+1)
  | [], b::br =>
    let q := backward (match m with | .fetch => b | .sameLength => false) al bl [] (b::br)
    (q.1,q.2+1)
  | a::ar, [] =>
    let q := backward false al bl (a::ar) []
    (q.1,q.2+1)
  | a::ar, b::br =>
    let q := forward m (a::al) (b::bl) ar br
    (q.1,q.2+1)

theorem forward_spec (m : Mode) (al : List Unit) (bl : List Bool)
    (ar : List Unit) (br : List Bool) (f back : Nat)
    (he : al.length = bl.length) (hf : min ar.length br.length+1 ≤ f)
    (hb : al.length + min ar.length br.length+1 ≤ back) :
    forward m al bl ar br =
      (cycle m f back ⟨al,ar⟩ ⟨bl,br⟩, 2 * min ar.length br.length + al.length + 2) := by
  induction ar generalizing al bl br f with
  | nil =>
    have hb' : al.length+1 ≤ back := by simpa using hb
    cases f with
    | zero => simp at hf
    | succ f =>
      cases br <;> simp [forward,cycle,backward_spec _ _ _ _ _ _ he hb',Nat.add_assoc] <;> rfl
  | cons a ar ih =>
    cases br with
    | nil =>
      have hb' : al.length+1 ≤ back := by simpa using hb
      cases f with
      | zero => simp at hf
      | succ f => simp [forward,cycle,backward_spec _ _ _ _ _ _ he hb',Nat.add_assoc] <;> rfl
    | cons b br =>
      cases f with
      | zero => omega
      | succ f =>
        have hm : min (ar.length+1) (br.length+1) = min ar.length br.length+1 := by omega
        simp only [List.length_cons, hm] at hf hb ⊢
        simp only [forward,cycle]
        rw [ih (a::al) (b::bl) br f (by simp [he]) (by omega)
          (by simp only [List.length_cons]; omega)]
        simp only [List.length_cons, Prod.mk.injEq, true_and]
        omega

def runDirect (m : Mode) (a : List Unit) (w : List Bool) :=
  forward m [] [] a w

theorem runDirect_spec (m : Mode) (a : List Unit) (w : List Bool) :
    runDirect m a w =
      (cycle m (a.length+1) (a.length+1) ⟨[],a⟩ ⟨[],w⟩, 2*min a.length w.length+2) := by
  unfold runDirect
  simpa using forward_spec m [] [] a w (a.length+1) (a.length+1) rfl (by omega) (by simp; omega)

def answer (m : Mode) (a : List Unit) (w : List Bool) : Bool :=
  ((runDirect m a w).1.map Prod.fst).getD false

theorem access_sim (a : List Unit) (w : List Bool) :
    answer .fetch a w = TapeDirect.access a w := by
  simp only [answer,runDirect_spec,TapeDirect.access]
  split <;> rename_i eq <;> rw [eq] <;> rfl

theorem sameLen_sim (a : List Unit) (w : List Bool) :
    answer .sameLength a w = TapeDirect.sameLen a w := by
  simp only [answer,runDirect_spec,TapeDirect.sameLen]
  split <;> rename_i eq <;> rw [eq] <;> rfl

theorem ticks_le (m : Mode) (a : List Unit) (w : List Bool) :
    (runDirect m a w).2 ≤ 2*(a.length+1) := by
  rw [runDirect_spec]
  simp
  omega

def parity (w : List Bool) (a b : TapeDirect.U) :=
  Bool.xor (answer .fetch a w) (answer .fetch b w)

def flag (u h : List Bool) (a b : TapeDirect.U) :=
  !parity u a b && !parity h a b

def separation (u h : List Bool) (a b c d : TapeDirect.U) (q : Bool) :=
  parity h a b && parity h c d && (q == Bool.xor (parity u a b) (parity u c d))

theorem flag_eq (u h : List Bool) (a b : TapeDirect.U) :
    flag u h a b = TapeDirect.flag u h a b := by
  simp [flag,parity,TapeDirect.flag,TapeDirect.parity,access_sim]

theorem separation_eq (u h : List Bool) (a b c d : TapeDirect.U) (q : Bool) :
    separation u h a b c d q = TapeDirect.separation u h a b c d q := by
  simp [separation,parity,TapeDirect.separation,TapeDirect.parity,access_sim]

/-- The scan state needs one accumulated answer bit; malformed-input
checks continue even when the Boolean result can no longer change. -/
def flagAcc (n : TapeDirect.U) (u h : List Bool) :
    TapeDirect.U → List TapeDirect.U → Bool → Option (Bool × List TapeDirect.U)
  | [], xs, acc => some (acc,xs)
  | _::k, a::b::xs, acc =>
    if TapeGraphShape.less a n && TapeGraphShape.less b n then
      flagAcc n u h k xs (acc && flag u h a b)
    else none
  | _, _, _ => none

theorem flagAcc_spec (n : TapeDirect.U) (u h : List Bool)
    (k : TapeDirect.U) (xs : List TapeDirect.U) (acc : Bool) :
    flagAcc n u h k xs acc =
      (TapeDirect.flagScan n u h k xs).map (fun p => (acc && p.1,p.2)) := by
  induction k generalizing xs acc with
  | nil => simp [flagAcc,TapeDirect.flagScan]
  | cons a k ih =>
    match xs with
    | [] | [_] => rfl
    | a :: b :: xs =>
      by_cases good : (TapeGraphShape.less a n && TapeGraphShape.less b n) = true
      · simp [flagAcc,TapeDirect.flagScan,good,ih,Option.map_map,Function.comp_def,Bool.and_assoc,flag_eq]
      · simp [flagAcc,TapeDirect.flagScan,good]

def rowAcc (n : TapeDirect.U) (u h : List Bool) :
    List TapeDirect.U → Bool → Option Bool
  | [], acc => some acc
  | a::b::c::d::q::xs, acc =>
    if TapeGraphShape.less a n && TapeGraphShape.less b n &&
        TapeGraphShape.less c n && TapeGraphShape.less d n then do
      let v ← TapeDirect.basisValue q
      rowAcc n u h xs (acc || separation u h a b c d v)
    else none
  | _, _ => none

theorem rowAcc_spec (n : TapeDirect.U) (u h : List Bool)
    (xs : List TapeDirect.U) (acc : Bool) :
    rowAcc n u h xs acc = (TapeDirect.rowScan n u h xs).map (acc || ·) := by
  induction xs using TapeDirect.rowScan.induct n generalizing acc with
  | case1 => simp [rowAcc,TapeDirect.rowScan]
  | case2 a b c d q xs yes ih =>
    simp [rowAcc,TapeDirect.rowScan,yes]
    cases TapeDirect.basisValue q with
    | none => rfl
    | some v => cases hf : TapeDirect.rowScan n u h xs <;> simp [ih,hf,Bool.or_assoc,separation_eq]
  | case3 a b c d q xs no => simp [rowAcc,TapeDirect.rowScan,no]
  | case4 s he hs =>
    match s with
    | [] => exact False.elim (he rfl)
    | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
    | a::b::c::d::q::xs => exact False.elim (hs a b c d q xs rfl)

theorem flagAcc_init (n : TapeDirect.U) (u h : List Bool)
    (k : TapeDirect.U) (xs : List TapeDirect.U) :
    flagAcc n u h k xs true = TapeDirect.flagScan n u h k xs := by
  rw [flagAcc_spec]
  cases TapeDirect.flagScan n u h k xs <;> simp

theorem rowAcc_init (n : TapeDirect.U) (u h : List Bool) (xs : List TapeDirect.U) :
    rowAcc n u h xs false = TapeDirect.rowScan n u h xs := by
  rw [rowAcc_spec]
  cases TapeDirect.rowScan n u h xs <;> simp

def evalBlocks (u h : List Bool) : List TapeDirect.U → Option Bool
  | n::r::k::xs =>
    if TapeGraphShape.less r n then do
      let (f,rest) ← flagAcc n u h k xs true
      let b ← rowAcc n u h rest false
      pure (if answer .sameLength n u && answer .sameLength n h then
        !answer .fetch r u && !answer .fetch r h && f && h.any id && !b
      else false)
    else none
  | _ => none

theorem evalBlocks_eq (u h : List Bool) (xs : List TapeDirect.U) :
    evalBlocks u h xs = TapeDirect.evalBlocks u h xs := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | n::r::k::xs =>
    simp [evalBlocks,TapeDirect.evalBlocks,flagAcc_init,rowAcc_init,sameLen_sim,access_sim]

def evaluate (s u h : List Bool) : Bool :=
  match TapeParser.lex (s.length+1) s [] [] with
  | none => true
  | some fields => (evalBlocks u h fields.reverse).getD true

theorem evaluate_eq (s u h : List Bool) :
    evaluate s u h = Certificates.checkReject s u h := by
  rw [← TapeDirect.evaluate_eq]
  unfold evaluate TapeDirect.evaluate
  cases TapeParser.lex (s.length+1) s [] [] <;> simp [evalBlocks_eq]

#print axioms evaluate_eq
#print axioms flagAcc_init
#print axioms rowAcc_init
#print axioms runDirect_spec
#print axioms access_sim
#print axioms sameLen_sim
#print axioms ticks_le
end ViramelisII.TapeMoves
