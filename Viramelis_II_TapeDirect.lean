module
public import Viramelis_II_TapeBudget

@[expose] public section
namespace ViramelisII.TapeDirect
open BitLanguage TapeGraphShape TapeCycle
abbrev U := List Unit

theorem address_eq (a : U) : LinkedVerifier.address a.length = a := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    cases x
    simp [LinkedVerifier.address, List.replicate_succ] at ih ⊢
    exact ih

def access (a : U) (w : List Bool) : Bool :=
  match cycle .fetch (a.length+1) (a.length+1) ⟨[],a⟩ ⟨[],w⟩ with
  | some (b,_,_) => b
  | none => false

def sameLen (a : U) (w : List Bool) : Bool :=
  match cycle .sameLength (a.length+1) (a.length+1) ⟨[],a⟩ ⟨[],w⟩ with
  | some (b,_,_) => b
  | none => false

theorem access_eq (a : U) (w : List Bool) {n : Nat} (i : Fin n)
    (hi : i.val = a.length) : access a w = TapeCheck.fetch w i := by
  simp only [access,TapeCheck.fetch,hi,address_eq] <;> rfl

theorem fetch_field (a : U) (w : List Bool) {n : Nat} (ha : a.length < n) :
    TapeCheck.fetch w ⟨a.length,ha⟩ = access a w :=
  (access_eq a w ⟨a.length,ha⟩ rfl).symm

theorem sameLen_eq (a : U) (w : List Bool) :
    sameLen a w = TapeCheck.lengthOK a.length w := by
  simp only [sameLen,TapeCheck.lengthOK,address_eq] <;> rfl

def parity (w : List Bool) (a b : U) := Bool.xor (access a w) (access b w)
def flag (u h : List Bool) (a b : U) := !parity u a b && !parity h a b
def separation (u h : List Bool) (a b c d : U) (q : Bool) :=
  parity h a b && parity h c d && (q == Bool.xor (parity u a b) (parity u c d))

def basisValue : U → Option Bool
  | [] => some false
  | [_] => some true
  | _ => none

theorem basisValue_eq (q : U) : basisValue q = bit q.length := by
  match q with
  | [] | [_] | _ :: _ :: _ => rfl

/-- Count down one flag per unary marker. The returned tail begins at the
first register. Out-of-range fields and truncated flags must still fail
even if a previous flag already disproved the witness. -/
def flagScan (n : U) (u h : List Bool) : U → List U → Option (Bool × List U)
  | [], xs => some (true, xs)
  | _::k, a::b::xs =>
    if less a n && less b n then
      (flagScan n u h k xs).map (fun p => (flag u h a b && p.1,p.2))
    else none
  | _, _ => none

def rowScan (n : U) (u h : List Bool) : List U → Option Bool
  | [] => some false
  | a::b::c::d::q::xs =>
    if less a n && less b n && less c n && less d n then do
      let v ← basisValue q
      let tail ← rowScan n u h xs
      pure (separation u h a b c d v || tail)
    else none
  | _ => none

def flagTest {n : Nat} (u h : List Bool) (e : Fin n × Fin n) :=
  !edgeParity (TapeCheck.fetch u) e && !edgeParity (TapeCheck.fetch h) e

def rowTest {n : Nat} (u h : List Bool) (r : EdgePair (Fin n) × Bool) :=
  NumberedGraph.separatesB r.1 r.2 (TapeCheck.fetch u) (TapeCheck.fetch h)

theorem flagScan_eq (n : U) (u h : List Bool) (k : U) (xs : List U) :
    (flagScan n u h k xs).map (fun p => (p.1,p.2.map List.length)) =
      (readFlags n.length k.length (xs.map List.length)).map
        (fun p => (p.1.all (flagTest u h),p.2)) := by
  induction k generalizing xs with
  | nil => rfl
  | cons x k ih =>
    match xs with
    | [] | [_] => rfl
    | a :: b :: xs =>
      by_cases ha : a.length < n.length <;> by_cases hb : b.length < n.length
      all_goals simp [flagScan,less_correct,ha,hb,List.length_cons,readFlags,vertex]
      have hi := ih xs
      cases hf : flagScan n u h k xs <;> cases hg : readFlags n.length k.length (xs.map List.length)
      all_goals simp [hf,hg] at hi
      · rfl
      · rename_i fl gs
        obtain ⟨f,tail⟩ := fl
        obtain ⟨fs,rest⟩ := gs
        obtain ⟨he,hrest⟩ := hi
        change f = fs.all (flagTest u h) at he
        simp [he,hrest,flagTest,edgeParity,flag,parity,fetch_field]

theorem rowScan_eq (n : U) (u h : List Bool) (xs : List U) :
    rowScan n u h xs = (readRows n.length (xs.map List.length)).map
       (fun ds => ds.any (rowTest u h)) := by
  induction xs using rowScan.induct n with
  | case1 => rfl
  | case2 a b c d q xs _ ih =>
    rw [rowScan,basisValue_eq]
    by_cases ha : a.length < n.length <;> by_cases hb : b.length < n.length <;>
      by_cases hc : c.length < n.length <;> by_cases hd : d.length < n.length
    all_goals simp [less_correct,ha,hb,hc,hd,readRows,vertex]
    rw [ih]
    cases bit q.length <;> cases readRows n.length (xs.map List.length) <;>
      simp [rowTest,NumberedGraph.separatesB,edgeParity,separation,parity,fetch_field]
  | case3 a b c d q xs no =>
    rw [rowScan,basisValue_eq]
    by_cases ha : a.length < n.length <;> by_cases hb : b.length < n.length <;>
      by_cases hc : c.length < n.length <;> by_cases hd : d.length < n.length
    all_goals simp [ha,hb,hc,hd,less_correct,readRows,vertex] at no ⊢
  | case4 s he hs =>
    match s with
    | [] => exact False.elim (he rfl)
    | [_] | [_,_] | [_,_,_] | [_,_,_,_] => rfl
    | a :: b :: c :: d :: q :: xs => exact False.elim (hs a b c d q xs rfl)

def evalBlocks (u h : List Bool) : List U → Option Bool
  | n::r::k::xs =>
    if less r n then do
      let (f,rest) ← flagScan n u h k xs
      let b ← rowScan n u h rest
      pure (if sameLen n u && sameLen n h then
        !access r u && !access r h && f && h.any id && !b
      else false)
    else none
  | _ => none

theorem evalBlocks_eq (u h : List Bool) (xs : List U) :
    evalBlocks u h xs =
      (readGraph (xs.map List.length)).map (fun g => TapeCheck.acceptGraph g u h) := by
  match xs with
  | [] | [_] | [_,_] => rfl
  | n::r::k::xs =>
    by_cases hr : r.length < n.length
    · have hflags := flagScan_eq n u h k xs
      cases hf : flagScan n u h k xs <;>
        cases hg : readFlags n.length k.length (xs.map List.length)
      all_goals simp [hf,hg] at hflags
      · simp [evalBlocks,less_correct,hr,hf,readGraph,vertex,hg]
      · rename_i fl gs
        obtain ⟨f,tail⟩ := fl
        obtain ⟨flags,rest⟩ := gs
        obtain ⟨he,hrest⟩ := hflags
        have hrows := rowScan_eq n u h tail
        change tail.map List.length = rest at hrest
        rw [hrest] at hrows
        cases hd : readRows n.length rest with
        | none =>
          simp [hd] at hrows
          simp [evalBlocks,less_correct,hr,hf,hrows,readGraph,vertex,hg,hd]
        | some ds =>
          simp only [hd,Option.map_some] at hrows
          simp [evalBlocks,less_correct,hr,hf,hrows,readGraph,vertex,hg,hd,sameLen_eq]
          let g : NumberedGraph := ⟨n.length,⟨r.length,hr⟩,flags,ds⟩
          change (TapeCheck.lengthOK g.count u && TapeCheck.lengthOK g.count h &&
            (!access r u && !access r h && f && h.any id && !(ds.any (rowTest u h)))) =
              TapeCheck.acceptGraph g u h
          unfold TapeCheck.acceptGraph
          by_cases ok : (TapeCheck.lengthOK g.count u && TapeCheck.lengthOK g.count h) = true
          · have hh : h.length = g.count := by
              rw [Bool.and_eq_true,TapeCheck.lengthOK_eq,TapeCheck.lengthOK_eq] at ok
              exact (beq_iff_eq.mp ok.2).symm
            rw [ok]
            change f = flags.all (flagTest u h) at he
            rw [he]
            simp only [Bool.true_and,ite_true,TapeCheck.oneScan,NumberedGraph.validPair,
              TapeBudget.any_fetch_eq g h hh,access_eq r u g.root rfl,access_eq r h g.root rfl]
            rfl
          · have no := Bool.eq_false_iff.mpr ok
            simp [no]
    · simp [evalBlocks,less_correct,hr,readGraph,vertex]

def evaluate (s u h : List Bool) : Bool :=
  match TapeParser.lex (s.length+1) s [] [] with
  | none => true
  | some fields => (evalBlocks u h fields.reverse).getD true

theorem evaluate_eq (s u h : List Bool) : evaluate s u h = Certificates.checkReject s u h := by
  rw [← TapeCheck.check_eq]
  unfold evaluate TapeCheck.check
  cases hs : TapeParser.lex (s.length+1) s [] [] with
  | none => rfl
  | some fields =>
    change (evalBlocks u h fields.reverse).getD true = _
    rw [evalBlocks_eq]
    cases hd : readGraph (fields.reverse.map List.length) <;> simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, Option.bind_some, hd]

theorem evaluate_certifies (s : List Bool) :
    (¬ CheckLanguage s) ↔ ∃ u h : List Bool, u.length+h.length ≤ 2*s.length ∧
        evaluate s u h = true := by
  simpa only [evaluate_eq] using Certificates.check_reject_iff s

#print axioms flagScan_eq
#print axioms rowScan_eq
#print axioms evaluate_eq
#print axioms evaluate_certifies
end ViramelisII.TapeDirect
