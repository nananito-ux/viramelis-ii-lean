module
public import Viramelis_II_LinkedVerifier

@[expose] public section
namespace ViramelisII.FixRewrite
open BitLanguage

/-- Setting substitution changes only the fifth field of each row. Reject
old nonbinary basis tokens, missing row fields, and surplus/short settings. -/
def patchRows : List Nat → List Bool → Option (List Nat)
  | [], [] => some []
  | a::b::c::d::q::xs, x::bs =>
    if q ≤ 1 then (patchRows xs bs).map (fun ys => a::b::c::d::bitToken x::ys) else none
  | _, _ => none

def patchFlags : Nat → List Nat → List Bool → Option (List Nat)
  | 0, xs, bs => patchRows xs bs
  | k+1, a::b::xs, bs => (patchFlags k xs bs).map (fun ys => a::b::ys)
  | _, _, _ => none

def patchTokens : List Nat → List Bool → Option (List Nat)
  | n::r::k::xs, bs => (patchFlags k xs bs).map (fun ys => n::r::k::ys)
  | _, _ => none

def retagRows {P : Type} : List (P × Bool) → List Bool → Option (List (P × Bool))
  | [], [] => some []
  | x::xs, b::bs => (retagRows xs bs).map (fun ys => (x.1,b)::ys)
  | _, _ => none

def retagGraph (g : NumberedGraph) (b : List Bool) : Option NumberedGraph :=
  (retagRows g.data b).map (fun ds => {g with data := ds})

theorem retag_shape {P : Type} (xs : List (P × Bool)) (b : List Bool)
    (ys : List (P × Bool)) (e : retagRows xs b = some ys) :
    ys.map Prod.fst = xs.map Prod.fst ∧ ys.map Prod.snd = b ∧ xs.length = b.length := by
  induction xs generalizing b ys with
  | nil => cases b <;> simp [retagRows] at e <;> subst ys <;> simp
  | cons x xs ih =>
    cases b with
    | nil => simp [retagRows] at e
    | cons b bs =>
      cases h : retagRows xs bs with
      | none => simp [retagRows,h] at e
      | some zs =>
        simp [retagRows,h] at e
        subst ys
        obtain ⟨a,c,d⟩ := ih bs zs h
        simp [a,c,d]

theorem retag_exists {P : Type} (xs : List (P × Bool)) (b : List Bool)
    (e : xs.length = b.length) : ∃ ys, retagRows xs b = some ys := by
  induction xs generalizing b with
  | nil => cases b <;> simp_all [retagRows]
  | cons x xs ih =>
    cases b with
    | nil => simp at e
    | cons y ys =>
      obtain ⟨zs,h⟩ := ih ys (by simpa using e)
      exact ⟨(x.1,y)::zs,by simp [retagRows,h]⟩

theorem bit_valid (q : Nat) : (bit q).isSome = decide (q ≤ 1) := by
  cases q with
  | zero => rfl
  | succ q => cases q <;> simp [bit]

theorem map_none_transfer {A B C : Type} (x : Option A) (f : A → B) (g : A → C)
    (e : none = x.map f) : none = x.map g := by
  cases x <;> simp_all

theorem patchRows_correct (n : Nat) (xs : List Nat) (bs : List Bool) :
    (patchRows xs bs).bind (readRows n) =
      (readRows n xs).bind (fun ds => retagRows ds bs) := by
  induction xs using readRows.induct generalizing bs with
  | case1 => cases bs <;> rfl
  | case2 a b c d q xs ih =>
    cases bs with
    | nil =>
      cases ha : vertex n a <;> cases hb : vertex n b <;>
      cases hc : vertex n c <;> cases hd : vertex n d <;>
      cases hq : bit q <;> cases ht : readRows n xs <;>
      simp [patchRows,readRows,ha,hb,hc,hd,hq,ht,retagRows]
    | cons z zs =>
      have H := ih zs
      have test := bit_valid q
      cases hq : bit q with
      | none =>
        have bad : ¬ q ≤ 1 := by simpa [hq] using test.symm
        simp [patchRows,readRows,hq,bad]
      | some v =>
        have good : q ≤ 1 := by simpa [hq] using test.symm
        cases ha : vertex n a <;> cases hb : vertex n b <;>
        cases hc : vertex n c <;> cases hd : vertex n d <;>
        cases hp : patchRows xs zs <;> cases ht : readRows n xs <;>
        simp [patchRows,readRows,ha,hb,hc,hd,hq,hp,ht,retagRows,
          bit_read,good] at *
        all_goals first
          | rw [← H]; rfl
          | rw [H]; rfl
          | rw [H,Option.map_eq_bind]; rfl
          | simp [H]
  | case3 ys h0 h1 =>
    have he : readRows n ys = none := by
      unfold readRows
      split
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 _ _ _ _ _ _ rfl)
      · rfl
    have pe : patchRows ys bs = none := by
      unfold patchRows
      split
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 _ _ _ _ _ _ rfl)
      · rfl
    simp [he,pe]

def readBody (n k : Nat) (xs : List Nat) :
    Option (List (Fin n × Fin n) × List (EdgePair (Fin n) × Bool)) :=
  (readFlags n k xs).bind fun (fs,rest) =>
    (readRows n rest).map fun ds => (fs,ds)

def retagBody {P Q : Type} (x : P × List (Q × Bool)) (bs : List Bool) :
    Option (P × List (Q × Bool)) :=
  (retagRows x.2 bs).map (x.1, ·)

theorem readBody_zero (n : Nat) (xs : List Nat) :
    readBody n 0 xs = (readRows n xs).map ([], ·) := rfl

theorem body_cons (n k a b : Nat) (xs : List Nat) :
    readBody n (k+1) (a::b::xs) =
      (vertex n a).bind fun aa => (vertex n b).bind fun bb =>
        (readBody n k xs).map fun (fs,ds) => ((aa,bb)::fs,ds) := by
  cases ha : vertex n a <;> cases hb : vertex n b <;>
  cases ht : readFlags n k xs <;>
  simp [readBody,readFlags,ha,hb,ht]
  rename_i aa bb p
  rcases p with ⟨fs,rest⟩
  cases hr : readRows n rest <;> simp

theorem patchFlags_correct (n k : Nat) (xs : List Nat) (bs : List Bool) :
    (patchFlags k xs bs).bind (readBody n k) =
      (readBody n k xs).bind (fun x => retagBody x bs) := by
  induction k generalizing xs with
  | zero =>
    simp [patchFlags,readBody_zero]
    have h := patchRows_correct n xs bs
    cases hp : patchRows xs bs <;> cases hr : readRows n xs <;>
      simp [hp,hr,retagBody] at *
    all_goals first | rw [← h]; rfl | simp [readBody_zero,h]
  | succ k ih =>
    match xs with
    | [] => rfl
    | [_] => rfl
    | a::b::xs =>
      have H := ih xs
      cases ha : vertex n a <;> cases hb : vertex n b <;>
      cases hp : patchFlags k xs bs <;> cases hr : readBody n k xs <;>
      simp [patchFlags,body_cons,ha,hb,hp,hr,retagBody] at *
      all_goals first
        | exact H
        | exact map_none_transfer _ _ _ H
        | rw [← H]; rfl
        | rw [H]; rfl
        | rw [H]; simp [Function.comp_def]
        | simp [H,Function.comp_def]

theorem patchTokens_correct (xs : List Nat) (bs : List Bool) :
    (patchTokens xs bs).bind readGraph =
      (readGraph xs).bind (fun g => retagGraph g bs) := by
  match xs with
  | [] => rfl
  | [_] => rfl
  | [_,_] => rfl
  | n::r::k::xs =>
    have body (ys : List Nat) : readGraph (n::r::k::ys) =
        (vertex n r).bind fun root =>
          (readBody n k ys).map fun (fs,ds) => (⟨n,root,fs,ds⟩ : NumberedGraph) := by
      cases hv : vertex n r <;> cases hf : readFlags n k ys <;>
        simp [readGraph,readBody,hv,hf]
      rename_i root p
      rcases p with ⟨fs,rest⟩
      cases hd : readRows n rest <;> simp
    have h := patchFlags_correct n k xs bs
    cases hv : vertex n r <;> cases hp : patchFlags k xs bs <;>
      cases hr : readBody n k xs <;>
      simp [patchTokens,body,hv,hp,hr,retagGraph,retagBody] at *
    all_goals first
      | exact h
      | exact map_none_transfer _ _ _ h
      | rw [← h]; rfl
      | rw [h]; rfl
      | rw [h]; simp [Function.comp_def]
      | simp [h,Function.comp_def]

def rewrite (s b : List Bool) : List Bool :=
  (((scanTokens s 0).bind fun xs => patchTokens xs b).map toBits).getD []

theorem decode_rewrite (s b : List Bool) :
    decode (rewrite s b) = (decode s).bind (fun g => retagGraph g b) := by
  unfold rewrite decode
  cases hs : scanTokens s 0 with
  | none => simp [scanTokens,readGraph]
  | some xs =>
    have h := patchTokens_correct xs b
    cases hp : patchTokens xs b <;> simp [hs,hp,scan_encode,scanTokens,readGraph] at *
    all_goals first | exact h | exact h.symm | contradiction

theorem retag_length {P : Type} (xs : List (P × Bool)) (b : List Bool)
    (ys : List (P × Bool)) (e : retagRows xs b = some ys) : ys.length = xs.length := by
  have t := congrArg List.length (retag_shape xs b ys e).1
  simpa using t

theorem retag_none_iff {P : Type} (xs : List (P × Bool)) (bs : List Bool) :
    retagRows xs bs = none ↔ xs.length ≠ bs.length := by
  constructor
  · intro hn h
    obtain ⟨ys,e⟩ := retag_exists xs bs h
    rw [hn] at e
    contradiction
  · intro hn
    cases e : retagRows xs bs with
    | none => rfl
    | some ys => exact False.elim (hn (retag_shape xs bs ys e).2.2)

theorem retag_pair {P : Type} (xs : List (P × Bool)) (bs : List Bool)
    (ys : List (P × Bool)) (e : retagRows xs bs = some ys) (i : Nat)
    (hi : i < ys.length) :
    (ys[i]).1 = (xs[i]'(by rw [← retag_length xs bs ys e]; exact hi)).1 := by
  have h := (retag_shape xs bs ys e).1
  have z := congrArg (fun zs : List P => zs[i]?) h
  have hx : i < xs.length := by rw [← retag_length xs bs ys e]; exact hi
  simpa [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hx] using z

theorem retag_setting {P : Type} (xs : List (P × Bool)) (bs : List Bool)
    (ys : List (P × Bool)) (e : retagRows xs bs = some ys) (i : Nat)
    (hi : i < ys.length) :
    (ys[i]).2 = bs[i]'(by rw [← (retag_shape xs bs ys e).2.2,← retag_length xs bs ys e]; exact hi) := by
  have h := (retag_shape xs bs ys e).2.1
  have z := congrArg (fun zs : List Bool => zs[i]?) h
  have hx : i < bs.length := by rw [← (retag_shape xs bs ys e).2.2,← retag_length xs bs ys e]; exact hi
  simpa [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hx] using z

theorem rowAny_retag (g : NumberedGraph) (b : List Bool)
    (ds : List (EdgePair (Fin g.count) × Bool))
    (e : retagRows g.data b = some ds) (u h : g.Word) :
    (fiList ds.length).any (fun i => NumberedGraph.separatesB (ds.get i).1 (ds.get i).2 u h) =
    (fiList g.data.length).any (fun i =>
      NumberedGraph.separatesB (g.pair i) (LinkedVerifier.view b i) u h) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,mem_fiList,true_and]
  have len := retag_length g.data b ds e
  have lb := (retag_shape g.data b ds e).2.2
  constructor
  · rintro ⟨i,hi⟩
    let j : Fin g.data.length := ⟨i,by rw [← len]; exact i.isLt⟩
    refine ⟨j,?_⟩
    have ep := retag_pair g.data b ds e i.val i.isLt
    have es := retag_setting g.data b ds e i.val i.isLt
    have ib : i.val < b.length := by omega
    have viewEq : LinkedVerifier.view b j = b[i.val] := LinkedVerifier.lookup_get (bs:=b) ⟨i.val,ib⟩
    simpa [NumberedGraph.pair,j,← ep,viewEq,← es] using hi
  · rintro ⟨i,hi⟩
    let j : Fin ds.length := ⟨i,by rw [len]; exact i.isLt⟩
    refine ⟨j,?_⟩
    have ep := retag_pair g.data b ds e j.val j.isLt
    have es := retag_setting g.data b ds e j.val j.isLt
    have ib : i.val < b.length := by omega
    have viewEq : LinkedVerifier.view b i = b[i.val] := LinkedVerifier.lookup_get (bs:=b) ⟨i.val,ib⟩
    simpa [NumberedGraph.pair,j,ep,es,viewEq] using hi

theorem retag_badCase (g : NumberedGraph) (b : List Bool)
    (ds : List (EdgePair (Fin g.count) × Bool))
    (e : retagRows g.data b = some ds) (u h : g.Word) :
    let G : NumberedGraph := {g with data := ds}
    G.badCase G.prescribed u h = g.badCase (LinkedVerifier.view b) u h := by
  change (g.validPair u h && !(fiList ds.length).any
    (fun i => NumberedGraph.separatesB (ds.get i).1 (ds.get i).2 u h)) =
    (g.validPair u h && !(fiList g.data.length).any
      (fun i => NumberedGraph.separatesB (g.pair i) (LinkedVerifier.view b i) u h))
  rw [rowAny_retag g b ds e u h]

theorem rewrite_fix (s b u h : List Bool) :
    (! (Certificates.checkReject (rewrite s b) u h)) = Certificates.fixTest s b u h := by
  rw [← LinkedVerifier.linked_fix_agrees,← LinkedVerifier.linked_check_agrees]
  unfold LinkedVerifier.linkedFixTest LinkedVerifier.linkedCheckReject
  rw [decode_rewrite]
  cases hd : decode s with
  | none => rfl
  | some g =>
    cases hds : retagRows g.data b with
    | none =>
      have l : g.data.length ≠ b.length := (retag_none_iff g.data b).mp hds
      simp [retagGraph,hds,NumberedGraph.settingBits,Ne.symm l]
    | some ds =>
      have l := (retag_shape g.data b ds hds).2.2
      let G : NumberedGraph := {g with data := ds}
      have e : retagGraph g b = some G := by simp [retagGraph,hds,G]
      have hp : LinkedVerifier.view (Vector.ofFn G.prescribed).toList = G.prescribed := by
        funext i
        rw [LinkedVerifier.view_vector,NumberedGraph.vector_get_ofFn]
      have bad : LinkedVerifier.linkedBad G (Vector.ofFn G.prescribed).toList u h =
          LinkedVerifier.linkedBad g b u h := by
        unfold LinkedVerifier.linkedBad
        rw [hp]
        exact retag_badCase g b ds hds _ _
      simp only [e,Option.bind_some,NumberedGraph.settingBits,l,ne_eq,not_true_eq_false,ite_false]
      change (!(if u.length = g.count ∧ h.length = g.count then
        LinkedVerifier.linkedBad G (Vector.ofFn G.prescribed).toList u h else false)) =
        (if u.length = g.count ∧ h.length = g.count then !LinkedVerifier.linkedBad g b u h else true)
      rw [bad]
      by_cases good : u.length = g.count ∧ h.length = g.count <;> simp [good]

#print axioms rewrite_fix
#print axioms decode_rewrite
end ViramelisII.FixRewrite
