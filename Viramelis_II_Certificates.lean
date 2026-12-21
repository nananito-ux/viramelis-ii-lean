module
public import Viramelis_II_BitLanguage

@[expose] public section
namespace ViramelisII.Certificates
open BitLanguage

def checkedVector (n : Nat) (xs : List Bool) : Option (Vector Bool n) :=
  if h : xs.length = n then some ⟨xs.toArray,by simpa using h⟩ else none

theorem checked_list {n : Nat} (v : Vector Bool n) :
    checkedVector n v.toList = some v := by
  obtain ⟨a,ha⟩ := v
  simp [checkedVector,Vector.toList,ha]

def checkReject (s u h : List Bool) : Bool :=
  match decode s with
  | none => true
  | some g =>
    match checkedVector g.count u, checkedVector g.count h with
    | some uu, some hh => g.verify (Vector.ofFn g.prescribed) uu hh
    | _, _ => false

def fixTest (s b u h : List Bool) : Bool :=
  match decode s with
  | none => false
  | some g =>
    match checkedVector g.settingBits b with
    | none => false
    | some bb =>
      match checkedVector g.count u, checkedVector g.count h with
      | some uu, some hh => !g.verify bb uu hh
      | _, _ => true

theorem check_reject_iff (s : List Bool) :
    (¬ CheckLanguage s) ↔ ∃ u h : List Bool, u.length+h.length ≤ 2*s.length ∧
        checkReject s u h = true := by
  classical
  cases hd : decode s with
  | none =>
    have hn := (malformed s hd).2
    exact ⟨fun _ => ⟨[],[],by simp,by simp [checkReject,hd]⟩,fun _ => hn⟩
  | some g =>
    have he : CheckLanguage s ↔ ¬ SourceCompiler.CheckNo g := by simp [CheckLanguage,hd]
    rw [he,Classical.not_not]
    constructor
    · rintro ⟨u,h,hh⟩
      have hb := (decoded_witness_bounds hd).1
      refine ⟨u.toList,h.toList,?_,?_⟩
      · simpa [NumberedGraph.wordBits,Nat.two_mul] using hb
      · simpa [checkReject,hd,checked_list] using hh
    · rintro ⟨u,h,_,hh⟩
      unfold checkReject at hh
      rw [hd] at hh
      cases hu : checkedVector g.count u <;> cases hv : checkedVector g.count h <;>
        simp [hu,hv] at hh
      exact ⟨_,_,hh⟩

theorem fix_test_iff (s : List Bool) :
    FixLanguage s ↔ ∃ b : List Bool, b.length ≤ s.length ∧
      ∀ u h : List Bool, u.length+h.length ≤ 2*s.length → fixTest s b u h = true := by
  classical
  cases hd : decode s with
  | none =>
    constructor
    · exact fun h => ((malformed s hd).1 h).elim
    · rintro ⟨b,_,h⟩
      have hh := h [] [] (by simp)
      simp [fixTest,hd] at hh
  | some g =>
    have he : FixLanguage s ↔ SourceCompiler.FixYes g := by simp [FixLanguage,hd]
    rw [he]
    constructor
    · rintro ⟨b,hb⟩
      refine ⟨b.toList,by simpa [NumberedGraph.settingBits] using (decoded_witness_bounds hd).2,?_⟩
      intro u h _
      have hv : checkedVector g.settingBits b.toList = some b := checked_list b
      cases hu : checkedVector g.count u <;> cases hh : checkedVector g.count h <;>
        simp [fixTest,hd,hv,hu,hh,hb]
    · rintro ⟨b,_,hb⟩
      cases heq : checkedVector g.settingBits b with
      | none =>
        have hh := hb [] [] (by simp)
        simp [fixTest,hd,heq] at hh
      | some bb =>
        refine ⟨bb,fun u h => ?_⟩
        have hlen : u.toList.length+h.toList.length ≤ 2*s.length := by
          simpa [NumberedGraph.wordBits,Nat.two_mul] using (decoded_witness_bounds hd).1
        have hh := hb u.toList h.toList hlen
        simpa [fixTest,hd,heq,checked_list] using hh

/-- The scan charges one list-node operation per input bit and one for
end-of-input. Integer increment is a word operation in this accounting. -/
def scanMeter (s : List Bool) (n : Nat) : Option (List Nat) × Nat :=
  (scanTokens s n,s.length+1)

theorem scan_meter (s : List Bool) (n : Nat) :
    scanMeter s n = (scanTokens s n,s.length+1) := rfl

theorem scan_fields_bound (s : List Bool) (n : Nat) (xs : List Nat)
    (h : scanTokens s n = some xs) : xs.length ≤ s.length := by
  induction s generalizing n xs with
  | nil =>
    simp only [scanTokens] at h
    split at h
    · simp_all
    · contradiction
  | cons b s ih =>
    cases b
    · change (scanTokens s 0).map _ = some xs at h
      cases he : scanTokens s 0 with
      | none => simp [he] at h
      | some ts =>
        simp [he] at h
        subst xs
        have hh := ih 0 ts he
        simp; omega
    · have hh := ih (n+1) xs h
      simp; omega

/-- Count a row attempt even when one field is invalid. The fixed charge
covers endpoint validations and list-pattern dispatch at that row. -/
def flagMeter (n : Nat) : Nat → List Nat →
    Option (List (Fin n × Fin n) × List Nat) × Nat
  | 0, xs => (some ([],xs),1)
  | k+1, x::y::xs =>
    match vertex n x,vertex n y with
    | some a,some b =>
      let r := flagMeter n k xs
      (r.1.map (fun p => ((a,b)::p.1,p.2)),r.2+2)
    | _,_ => (none,2)
  | _,_ => (none,1)

theorem flag_meter (n k : Nat) (xs : List Nat) :
    (flagMeter n k xs).1 = readFlags n k xs ∧ (flagMeter n k xs).2 ≤ xs.length+1 := by
  induction k generalizing xs with
  | zero => simp [flagMeter,readFlags]
  | succ k ih =>
    match xs with
    | [] => simp [flagMeter,readFlags]
    | [_] => simp [flagMeter,readFlags]
    | a::b::t =>
      have ⟨he,hc⟩ := ih t
      cases ha : vertex n a <;> cases hb : vertex n b <;>
        simp [flagMeter,readFlags,ha,hb,he]
      all_goals first | omega | (cases readFlags n k t <;> simp_all <;> omega)

def rowMeter (n : Nat) : List Nat → Option (List (EdgePair (Fin n) × Bool)) × Nat
  | [] => (some [],1)
  | a::b::c::d::e::xs =>
    match vertex n a,vertex n b,vertex n c,vertex n d,bit e with
    | some aa,some bb,some cc,some dd,some ee =>
      let r := rowMeter n xs
      (r.1.map (fun p => (((aa,bb),(cc,dd)),ee)::p),r.2+5)
    | _,_,_,_,_ => (none,5)
  | _ => (none,1)

theorem row_meter (n : Nat) (xs : List Nat) :
    (rowMeter n xs).1 = readRows n xs ∧ (rowMeter n xs).2 ≤ xs.length+1 := by
  induction xs using readRows.induct with
  | case1 => simp [rowMeter,readRows]
  | case2 a b c d e xs ih =>
    obtain ⟨he,hc⟩ := ih
    cases ha : vertex n a <;> cases hb : vertex n b <;> cases hc' : vertex n c <;>
      cases hd : vertex n d <;> cases hf : bit e <;>
      simp [rowMeter,readRows,ha,hb,hc',hd,hf,he]
    all_goals first | omega | (cases readRows n xs <;> simp_all <;> omega)
  | case3 ys h0 h1 =>
    have he : readRows n ys = none := by
      unfold readRows
      split
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 _ _ _ _ _ _ rfl)
      · rfl
    have hh : rowMeter n ys = (none,1) := by
      unfold rowMeter
      split
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 _ _ _ _ _ _ rfl)
      · rfl
    rw [he,hh]
    simp

def graphMeter (xs : List Nat) : Option NumberedGraph × Nat :=
  match xs with
  | n::r::k::xs =>
    match vertex n r with
    | none => (none,3)
    | some root =>
      let fs := flagMeter n k xs
      match fs.1 with
      | none => (none,3+fs.2)
      | some (flags,rest) =>
        let ds := rowMeter n rest
        (ds.1.map (fun data => ⟨n,root,flags,data⟩),3+fs.2+ds.2)
  | _ => (none,1)

theorem graph_meter (xs : List Nat) :
    (graphMeter xs).1 = readGraph xs ∧ (graphMeter xs).2 ≤ 2*xs.length+2 := by
  match xs with
  | n::r::k::xs =>
    have ⟨hf,hfc⟩ := flag_meter n k xs
    cases hr : vertex n r with
    | none => simp [graphMeter,readGraph,hr]; omega
    | some root =>
      cases he : (flagMeter n k xs).1 with
      | none => rw [he] at hf; simp [graphMeter,readGraph,hr,he,← hf]; omega
      | some p =>
        obtain ⟨flags,rest⟩ := p
        rw [he] at hf
        have hrest := (flags_sound k xs flags rest hf.symm).2
        have hlen : rest.length ≤ xs.length := by
          have hh := congrArg List.length hrest
          rw [List.length_append] at hh
          omega
        have ⟨hd,hdc⟩ := row_meter n rest
        cases hh : (rowMeter n rest).1 <;> rw [hh] at hd <;>
          simp [graphMeter,readGraph,hr,he,hh,← hf,← hd] <;> omega
  | [] => simp [graphMeter,readGraph]
  | [_] => simp [graphMeter,readGraph]
  | [_,_] => simp [graphMeter,readGraph]

def decodeMeter (s : List Bool) : Option NumberedGraph × Nat :=
  let ts := scanMeter s 0
  match ts.1 with
  | none => (none,ts.2)
  | some xs => let d := graphMeter xs; (d.1,ts.2+d.2)

theorem decode_meter (s : List Bool) :
    (decodeMeter s).1 = decode s ∧ (decodeMeter s).2 ≤ 3*s.length+3 := by
  unfold decodeMeter decode
  rw [scan_meter]
  cases hs : scanTokens s 0 with
  | none => simp; omega
  | some xs =>
    have hlen := scan_fields_bound s 0 xs hs
    have ⟨he,hc⟩ := graph_meter xs
    simp [he]
    omega

theorem verify_budget_from_decode {s : List Bool} {g : NumberedGraph}
    (h : decode s = some g) :
    g.linkedCellBudget ≤ 2+3*s.length+s.length*s.length := by
  obtain ⟨hn,hrows⟩ := decoded_shape_bounds s g h
  have hd : g.data.length ≤ s.length := by omega
  have hm := Nat.mul_le_mul hd hd
  simp only [NumberedGraph.linkedCellBudget,NumberedGraph.scanBudget]
  omega

/-- Combined model counts parser word operations, one witness scan, plus
the upper bound on row tests and linked-row cell accesses. It deliberately
does not assert equivalence of this cost with a step count on a bit TM. -/
def certificateBudget (s b u h : List Bool) : Nat :=
  (decodeMeter s).2 + (b.length+u.length+h.length+3) +
    match (decodeMeter s).1 with
    | none => 0
    | some g => g.linkedCellBudget

theorem certificate_budget_bound (s b u h : List Bool)
    (hb : b.length ≤ s.length) (hw : u.length+h.length ≤ 2*s.length) :
    certificateBudget s b u h ≤ 8+9*s.length+s.length*s.length := by
  have ⟨he,hc⟩ := decode_meter s
  unfold certificateBudget
  rw [he]
  cases hd : decode s with
  | none => simp; omega
  | some g =>
    have hh := verify_budget_from_decode hd
    simp
    omega

end ViramelisII.Certificates
