module
public import Viramelis_II_Certificates

@[expose] public section
namespace ViramelisII.LinkedVerifier

/-- An index is read in unary, with one simultaneous bit-list advance
per marker. Out-of-range positions return false. -/
def lookup : List Unit → List Bool → Bool × Nat
  | [], [] => (false,1)
  | [], b :: _ => (b,1)
  | _ :: _, [] => (false,1)
  | _ :: is, _ :: bs => let r := lookup is bs; (r.1,r.2+1)

theorem lookup_cost (is : List Unit) (bs : List Bool) :
    (lookup is bs).2 ≤ bs.length+1 ∧ (lookup is bs).2 ≤ is.length+1 := by
  induction is generalizing bs with
  | nil => cases bs <;> simp [lookup]
  | cons i is ih =>
    cases bs with
    | nil => simp [lookup]
    | cons b bs =>
      have ⟨hb,hi⟩ := ih bs
      simp only [lookup,List.length_cons]
      omega

def address (i : Nat) : List Unit := List.replicate i ()

theorem lookup_get {bs : List Bool} (i : Fin bs.length) :
    (lookup (address i.val) bs).1 = bs.get i := by
  induction bs with
  | nil => exact Fin.elim0 i
  | cons b bs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · simpa [address,List.replicate_succ,lookup] using ih j

def view {n : Nat} (bs : List Bool) (i : Fin n) : Bool :=
  (lookup (address i.val) bs).1

theorem view_vector {n : Nat} (v : Vector Bool n) (i : Fin n) :
    view v.toList i = v.get i := by
  have hh : i.val < v.toList.length := by simp
  have he := lookup_get (bs := v.toList) ⟨i.val,hh⟩
  change view v.toList i = v[i.val]
  simpa [view] using he

def linkedBad (g : NumberedGraph) (b u h : List Bool) : Bool :=
  g.badCase (view b) (view u) (view h)

theorem linked_verify (g : NumberedGraph) (b : Vector Bool g.data.length)
    (u h : Vector Bool g.count) :
    linkedBad g b.toList u.toList h.toList = g.verify b u h := by
  unfold linkedBad NumberedGraph.verify
  rw [show view b.toList = b.get from funext (view_vector b),
    show view u.toList = u.get from funext (view_vector u),
    show view h.toList = h.get from funext (view_vector h)]

/-- Conservative bounds on cells inspected by word-bit reads and
setting-bit reads. Root tests need two reads, flags at most four each,
and each paired register at most eight word reads and one setting read. -/
def bitReadBudget (g : NumberedGraph) : Nat :=
  (2+4*g.flags.length+8*g.data.length)*(g.count+1) +
    g.data.length*(g.data.length+1) + g.count

theorem individual_address (g : NumberedGraph) (u : List Bool) (j : Fin g.count) :
    (lookup (address j.val) u).2 ≤ g.count := by
  have h := (lookup_cost (address j.val) u).2
  simp [address] at h
  unfold address
  omega

theorem bitReadBudget_le {s : List Bool} {g : NumberedGraph}
    (h : BitLanguage.decode s = some g) :
    bitReadBudget g ≤ (2+12*s.length)*(s.length+1)+s.length*(s.length+1)+s.length := by
  obtain ⟨hn,hs⟩ := BitLanguage.decoded_shape_bounds s g h
  have ha : 2+4*g.flags.length+8*g.data.length ≤ 2+12*s.length := by omega
  have hb : g.count+1 ≤ s.length+1 := by omega
  have hd : g.data.length ≤ s.length := by omega
  have hd' : g.data.length+1 ≤ s.length+1 := by omega
  have hmul := Nat.mul_le_mul ha hb
  have hmul' := Nat.mul_le_mul hd hd'
  unfold bitReadBudget
  omega

def wordTrace (g : NumberedGraph) : List (Bool × Fin g.count) :=
  [(false,g.root),(true,g.root)] ++
  (g.flags.flatMap fun e => [(false,e.1),(false,e.2),(true,e.1),(true,e.2)]) ++
  (g.data.flatMap fun r =>
    let e := r.1
    [(false,e.1.1),(false,e.1.2),(false,e.2.1),(false,e.2.2),
     (true,e.1.1),(true,e.1.2),(true,e.2.1),(true,e.2.2)])

theorem wordTrace_length (g : NumberedGraph) :
    (wordTrace g).length = 2+4*g.flags.length+8*g.data.length := by
  have hf : ∀ fs : List (Fin g.count × Fin g.count),
    (fs.flatMap fun e => [(false,e.1),(false,e.2),(true,e.1),(true,e.2)]).length =
      4*fs.length := by
    intro fs
    induction fs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  have hd : ∀ ds : List (EdgePair (Fin g.count) × Bool),
    (ds.flatMap fun r =>
      let e := r.1
      [(false,e.1.1),(false,e.1.2),(false,e.2.1),(false,e.2.2),
       (true,e.1.1),(true,e.1.2),(true,e.2.1),(true,e.2.2)]).length = 8*ds.length := by
    intro ds
    induction ds with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  simp [wordTrace,hf,hd]
  omega

theorem sum_cost_le {A : Type} (xs : List A) (f : A → Nat) (k : Nat)
    (h : ∀ x ∈ xs, f x ≤ k) : (xs.map f).sum ≤ xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- Address lookup costs in an eager trace of the root, flag, and
register parity reads and per-register setting reads. The distinction
scan adds a linear pass through the difference bits. -/
def traceCost (g : NumberedGraph) (b u h : List Bool) : Nat :=
  ((wordTrace g).map (fun p =>
    (lookup (address p.2.val) (if p.1 then h else u)).2)).sum +
  ((fiList g.data.length).map (fun i => (lookup (address i.val) b).2)).sum + g.count

theorem traceCost_le (g : NumberedGraph) (b u h : List Bool) :
    traceCost g b u h ≤ bitReadBudget g := by
  have h₁ := sum_cost_le (wordTrace g)
    (fun p => (lookup (address p.2.val) (if p.1 then h else u)).2) (g.count+1)
    (fun p _ => Nat.le_trans (individual_address g _ p.2) (by omega))
  have h₂ := sum_cost_le (fiList g.data.length) (fun i => (lookup (address i.val) b).2)
    (g.data.length+1) (fun i _ => by
      have hh := (lookup_cost (address i.val) b).2
      have hi := i.isLt
      simp only [address,List.length_replicate] at hh
      change (lookup (address i.val) b).2 ≤ _
      unfold address
      omega)
  rw [wordTrace_length] at h₁
  have hl : (fiList g.data.length).length = g.data.length := by simp [fiList]
  rw [hl] at h₂
  unfold traceCost bitReadBudget
  omega

theorem checked_sound {n : Nat} {xs : List Bool} {v : Vector Bool n}
    (h : Certificates.checkedVector n xs = some v) : v.toList = xs := by
  unfold Certificates.checkedVector at h
  split at h
  · have he := Option.some.inj h
    rw [← he]
    simp [Vector.toList]
  · contradiction

def linkedFixTest (s b u h : List Bool) : Bool :=
  match BitLanguage.decode s with
  | none => false
  | some g =>
      if b.length ≠ g.settingBits then false else
      if u.length = g.count ∧ h.length = g.count then !linkedBad g b u h else true

def linkedCheckReject (s u h : List Bool) : Bool :=
  match BitLanguage.decode s with
  | none => true
  | some g =>
      if u.length = g.count ∧ h.length = g.count then
        linkedBad g (Vector.ofFn g.prescribed).toList u h
      else false

theorem checked_exact {n : Nat} {xs : List Bool} :
    (∃ v, Certificates.checkedVector n xs = some v) ↔ xs.length = n := by
  unfold Certificates.checkedVector
  split
  · rename_i h; exact ⟨fun _ => h, fun _ => ⟨_,rfl⟩⟩
  · simp_all

theorem linked_fix_agrees (s b u h : List Bool) :
    linkedFixTest s b u h = Certificates.fixTest s b u h := by
  unfold linkedFixTest Certificates.fixTest
  cases BitLanguage.decode s with
  | none => rfl
  | some g =>
    cases hb : Certificates.checkedVector g.settingBits b with
    | none =>
      have hlen : b.length ≠ g.settingBits := by
        intro h
        obtain ⟨v,hv⟩ := checked_exact.mpr h
        simp [hb] at hv
      simp [hb,hlen]
    | some bb =>
      have hlen := checked_exact.mp ⟨_,hb⟩
      simp only [ite_eq_right (not_not_intro hlen),hb]
      cases hu : Certificates.checkedVector g.count u <;>
        cases hh : Certificates.checkedVector g.count h
      · have ht : u.length ≠ g.count := by
          intro h
          obtain ⟨v,hv⟩ := checked_exact.mpr h
          simp [hu] at hv
        simp [ht]
      · have ht : u.length ≠ g.count := by
          intro h
          obtain ⟨v,hv⟩ := checked_exact.mpr h
          simp [hu] at hv
        simp [ht]
      · have ht : h.length ≠ g.count := by
          intro h
          obtain ⟨v,hv⟩ := checked_exact.mpr h
          simp [hh] at hv
        simp [ht]
      · simp only [checked_exact.mp ⟨_,hu⟩,checked_exact.mp ⟨_,hh⟩,and_self,ite_true]
        rw [← checked_sound hb,← checked_sound hu,← checked_sound hh,linked_verify]

theorem linked_check_agrees (s u h : List Bool) :
    linkedCheckReject s u h = Certificates.checkReject s u h := by
  unfold linkedCheckReject Certificates.checkReject
  cases BitLanguage.decode s with
  | none => rfl
  | some g =>
    cases hu : Certificates.checkedVector g.count u <;>
      cases hh : Certificates.checkedVector g.count h
    · have ht : u.length ≠ g.count := by
        intro h
        obtain ⟨v,hv⟩ := checked_exact.mpr h
        simp [hu] at hv
      simp [hu,hh,ht]
    · have ht : u.length ≠ g.count := by
        intro h
        obtain ⟨v,hv⟩ := checked_exact.mpr h
        simp [hu] at hv
      simp [hu,hh,ht]
    · have ht : h.length ≠ g.count := by
        intro h
        obtain ⟨v,hv⟩ := checked_exact.mpr h
        simp [hh] at hv
      simp [hu,hh,ht]
    · simp only [checked_exact.mp ⟨_,hu⟩,checked_exact.mp ⟨_,hh⟩,and_self,ite_true]
      rw [← checked_sound hu,← checked_sound hh,linked_verify,Certificates.checked_list,Certificates.checked_list]

end ViramelisII.LinkedVerifier
