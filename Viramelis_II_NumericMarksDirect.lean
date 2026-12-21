module
public import Viramelis_II_NumericExpression

@[expose] public section
namespace ViramelisII.NumericMarksDirect
open NumericExpression SourceWireRanks

def depth (n i : Nat) : Nat := min (i+1) n

/-- Gate rows for one selector, allocated from bottom to top, no
dependent syntax or expression tree is needed by a machine. -/
def selectorRow (n start i next j : Nat) : NumericGate :=
  let d := depth n i
  ⟨next+j,start+(d-1-j),
    if j=0 ∧ i<n then 1 else 0,
    if j=0 then (if i<n then 0 else 1) else next+j-1⟩

def selector (n start i next : Nat) : Result :=
  let d := depth n i
  ⟨(List.range d).map (selectorRow n start i next),
    if d=0 then 1 else next+d-1,next+d⟩

theorem depth_succ (n i : Nat) : depth (n+1) (i+1) = depth n i+1 := by
  unfold depth
  omega

theorem row_succ (n start i next j : Nat) (hj : j < depth n i) :
    selectorRow (n+1) start (i+1) next j = selectorRow n (start+1) i next j := by
  unfold selectorRow
  rw [depth_succ]
  have h : (i+1<n+1) ↔ i<n := by omega
  simp only [h]
  congr 1
  omega

theorem last_row (n start i next : Nat) :
    selectorRow (n+1) start (i+1) next (depth n i) =
      ⟨(selector n (start+1) i next).next,start,0,(selector n (start+1) i next).out⟩ := by
  unfold selectorRow selector
  rw [depth_succ]
  by_cases h : depth n i = 0
  · have hn : n=0 := by unfold depth at h; omega
    subst n
    simp [depth] at *
  · simp [h]

theorem selector_succ (n start i next : Nat) :
    selector (n+1) start (i+1) next =
      let s := selector n (start+1) i next
      ⟨s.gates++[⟨s.next,start,0,s.out⟩],s.next,s.next+1⟩ := by
  unfold selector
  rw [depth_succ]
  simp only [List.range_succ,List.map_append,List.map_cons,List.map_nil]
  have E : (List.range (depth n i)).map (selectorRow (n+1) start (i+1) next) =
      (List.range (depth n i)).map (selectorRow n (start+1) i next) := by
    apply List.map_congr_left
    intro j hj
    exact row_succ n start i next j (List.mem_range.mp hj)
  rw [E,last_row]
  simp only [selector]
  congr 1 <;> omega

theorem compile_selector {I : Type} (r : I → Nat) (zero one : I)
    (hz : r zero=0) (ho : r one=1) (n start next : Nat) (sel : Fin n → I)
    (hr : ∀ j, r (sel j)=start+j.val) (i : Fin (n+1)) :
    compile (selectorExpr zero one n sel i) r next = selector n start i.val next := by
  induction n generalizing start next with
  | zero =>
    simp [selectorExpr,compile,selector,depth,ho]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [selectorExpr,compile,selector,selectorRow,depth,hz,ho,hr]
    · have E := ih (start+1) next (fun j => sel j.succ) (by intro j; rw [hr]; simp; omega) j
      simp only [selectorExpr,Fin.cases_succ,compile,List.nil_append,hr,hz,Fin.val_zero,Nat.add_zero,Fin.val_succ]
      rw [E,selector_succ]

/-- One complete mark: negative-x gate if needed, selector gates, final
mode mux.  Input generator IDs 0,1,3 and 4.. appear exactly as in the
original compiler. -/
def mark (n i : Nat) (b : Bool) (next : Nat) : Result :=
  let x := 4+n+i
  let first := if b then (⟨[],x,next⟩ : Result) else ⟨[⟨next,x,0,1⟩],next,next+1⟩
  let s := selector n 4 i first.next
  ⟨first.gates++s.gates++[⟨s.next,3,first.out,s.out⟩],s.next,s.next+1⟩

theorem mark_agrees {n j : Nat} (i : Fin (n+1)) (b : Bool) (next : Nat) :
    compile (markExpr (some (i,b)) : MuxExpr (GenInput n (Fin j))) genRank next =
      mark n i.val b next := by
  have E (k : Nat) : compile (selectorExpr (.a : GenInput n (Fin j)) .s n GenInput.selector i) genRank k =
      selector n 4 i.val k := compile_selector genRank _ _ rfl rfl n 4 k _ (fun _ => rfl) i
  cases b <;> simp [markExpr,compile,genRank,mark,E]

/-- Sequential mark bank, with output list in the indexed label order. -/
def bank (n : Nat) (b : Bool) : Nat → Nat → Nat → List NumericGate × List Nat × Nat
  | 0,_,next => ([],[],next)
  | count+1,i,next =>
    let m := mark n i b next
    let tail := bank n b count (i+1) m.next
    (m.gates++tail.1,m.out::tail.2.1,tail.2.2)

theorem bank_length (n : Nat) (b : Bool) (count i next : Nat) :
    (bank n b count i next).2.1.length = count := by
  induction count generalizing i next with
  | zero => rfl
  | succ count ih => simp [bank,ih]

theorem bank_matches {n j count : Nat} (b : Bool) (i next : Nat) (h : i+count ≤ n+1) :
    let d := compileBankNumeric count (fun l : Fin count => markExpr (some (⟨i+l.val,by omega⟩,b))) (@genRank n j) next
    let m := bank n b count i next
    d.gates = m.1 ∧ d.next = m.2.2 ∧
      (∀ k : Fin count, d.out k = m.2.1[k.val]'(by rw [bank_length]; exact k.isLt)) := by
  induction count generalizing i next with
  | zero =>
    simp [compileBankNumeric,bank]
  | succ count ih =>
    let k : Fin (n+1) := ⟨i,by omega⟩
    let m := mark n i b next
    have H := mark_agrees (j:=j) k b next
    change compile (markExpr (some (k,b))) genRank next = m at H
    let sub := bank n b count (i+1) m.next
    obtain ⟨A,B,C⟩ := ih (i+1) m.next (by omega)
    simp only [compileBankNumeric,bank,Fin.val_zero,Nat.add_zero]
    rw [H]
    change _ = m.gates++sub.1 ∧ _ = sub.2.2 ∧ _
    have eq : (fun l : Fin count => @markExpr n (Fin j) (some (⟨i+l.succ.val,by omega⟩,b))) =
        (fun l : Fin count => @markExpr n (Fin j) (some (⟨i+1+l.val,by omega⟩,b))) := by
      funext l
      have hv : i+l.succ.val = i+1+l.val := by simp; omega
      exact congrArg (fun z : Fin (n+1) => @markExpr n (Fin j) (some (z,b))) (Fin.ext hv)
    rw [eq]
    refine ⟨congrArg (m.gates++·) A,B,?_⟩
    intro l
    refine Fin.cases ?_ (fun j => ?_) l
    · rfl
    · exact C j


def directBanks (n : Nat) (next : Nat) : MarkResult n :=
  let z := bank n false (n+1) 0 next
  let o := bank n true (n+1) 0 z.2.2
  ⟨z.1++o.1,fun
    | none => 3
    | some (i,false) => z.2.1[i.val]'(by rw [bank_length]; exact i.isLt)
    | some (i,true) => o.2.1[i.val]'(by rw [bank_length]; exact i.isLt),
    o.2.2⟩

theorem directBanks_agree (n j next : Nat) :
    markBankNumeric (@genRank n j) next = directBanks n next := by
  obtain ⟨Az,Bz,Cz⟩ := bank_matches (n:=n) (j:=j) (count:=n+1) false 0 next (by omega)
  simp only [Nat.zero_add] at Az Bz Cz
  let z := bank n false (n+1) 0 next
  obtain ⟨Ao,Bo,Co⟩ := bank_matches (n:=n) (j:=j) (count:=n+1) true 0 z.2.2 (by omega)
  simp only [Nat.zero_add] at Ao Bo Co
  dsimp only [markBankNumeric,directBanks]
  change (compileBankNumeric (n+1) (fun i => markExpr (some (i,false))) (@genRank n j) next).gates =
    (bank n false (n+1) 0 next).1 at Az
  change (compileBankNumeric (n+1) (fun i => markExpr (some (i,false))) (@genRank n j) next).next =
    (bank n false (n+1) 0 next).2.2 at Bz
  change (compileBankNumeric (n+1) (fun i => markExpr (some (i,true))) (@genRank n j) z.2.2).gates =
    (bank n true (n+1) 0 z.2.2).1 at Ao
  change (compileBankNumeric (n+1) (fun i => markExpr (some (i,true))) (@genRank n j) z.2.2).next =
    (bank n true (n+1) 0 z.2.2).2.2 at Bo
  rw [Az,Bz,Ao,Bo]
  congr 1
  funext l
  cases l with
  | none => rfl
  | some l =>
    obtain ⟨i,b⟩ := l
    cases b
    · exact Cz i
    · exact Co i

theorem selector_count (n start i next : Nat) :
    (selector n start i next).gates.length = depth n i ∧
    (selector n start i next).next = next+depth n i := by
  simp [selector]

theorem mark_count (n i : Nat) (b : Bool) (next : Nat) :
    (mark n i b next).gates.length ≤ n+2 ∧
    (mark n i b next).next = next+(mark n i b next).gates.length := by
  have hd : depth n i ≤ n := Nat.min_le_right _ _
  cases b <;> simp [mark,selector_count] <;> omega

theorem bank_budget (n : Nat) (b : Bool) (count i next : Nat) :
    (bank n b count i next).1.length ≤ count*(n+2) ∧
    (bank n b count i next).2.2 = next+(bank n b count i next).1.length := by
  induction count generalizing i next with
  | zero => simp [bank]
  | succ count ih =>
    have H := mark_count n i b next
    have E := ih (i+1) (mark n i b next).next
    simp only [bank,List.length_append,Nat.add_mul,Nat.one_mul]
    omega

#print axioms directBanks_agree
#print axioms bank_budget
#print axioms compile_selector
#print axioms mark_agrees
#print axioms bank_matches
end ViramelisII.NumericMarksDirect
