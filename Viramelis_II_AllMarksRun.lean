module
public import Viramelis_II_AllMarksTM2

@[expose] public section
namespace ViramelisII.AllMarksTM2
open FieldMachine (Sym)
open Controller (Steps)
open MarkBankPrepTM2 (Counters counters)
open NumericMarksDirect (bank)
open GateEmitTM2 (accumulation)
open MarkBankLoopTM2 (idAcc)

theorem counter_bound (n i B : Nat) (hi : i≤n) (hx : 4+2*n≤B) :
    let c := counters n i
    c.left≤B ∧ c.x≤B ∧ c.depth≤B ∧ c.cond≤B ∧ c.yes≤B ∧ c.prev≤B := by
  have hd : NumericMarksDirect.depth n i≤n := Nat.min_le_right _ _
  simp [counters]
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor
  · omega
  constructor <;> split <;> omega

/-- Two banks, including resetting the label counters from a retained total n.
The allocation counter advances through both banks and the two mark ID tables
are retained separately, in reverse record order. -/
theorem all_run (n B : Nat) (S : MarkSingleTM2.R → Nat) (c : Counters) (gates z o : List Sym)
    (hm : S .mode=3) (hs : ∀ r,S r≤B) (hx : 4+2*n≤B)
    (hl : c.left≤B) (hcx : c.x≤B) (hd : c.depth≤B) (hc : c.cond≤B) (hy : c.yes≤B) (hp : c.prev≤B)
    (hn : S (.work .next)+2*((n+1)*(n+2))≤B) :
    let m0 := bank n false (n+1) 0 (S (.work .next))
    let m1 := bank n true (n+1) 0 m0.2.2
    ∃ t Z, t≤2*(2000000*(B+1)+markBudget n B+3) ∧
      Z (.work .next)=m1.2.2 ∧ Z .mode=3 ∧ (∀ r,Z r≤B) ∧
      Steps (Turing.TM2.step program) t
        (state (.dispatch false) n S c gates z o)
        (state .done n Z (counters n n) (accumulation (m0.1++m1.1) gates)
          (idAcc m0.2.1 z) (idAcc m1.2.1 o)) := by
  let m0 := bank n false (n+1) 0 (S (.work .next))
  let m1 := bank n true (n+1) 0 m0.2.2
  obtain ⟨a,ha,A⟩ := init_stage false n B S c gates z o (by omega) hs hl hcx hd hc hy hp
  obtain ⟨b,Y,hb,hY,hYm,hYb,H⟩ := bank_stage false n B S gates z o hm hs hx (by omega)
  simp only [Bool.false_eq_true,ite_false,after] at H
  obtain ⟨L,X,D,C,Yh,P⟩ := counter_bound n n B (by omega) hx
  obtain ⟨d,hD,F⟩ := init_stage true n B Y (counters n n) (accumulation m0.1 gates)
    (idAcc m0.2.1 z) o (by omega) hYb L X D C Yh P
  have hb' : Y (.work .next)+(n+1)*(n+2)≤B := by
    rw [hY]
    change m0.2.2+(n+1)*(n+2)≤B
    have E := NumericMarksDirect.bank_budget n false (n+1) 0 (S (.work .next))
    change m0.1.length≤(n+1)*(n+2) ∧ m0.2.2=S (.work .next)+m0.1.length at E
    omega
  obtain ⟨e,Z,he,hZ,hZm,hZb,G⟩ := bank_stage true n B Y (accumulation m0.1 gates)
    (idAcc m0.2.1 z) o hYm hYb hx hb'
  simp only [ite_true,after] at G
  rw [hY] at hZ G
  refine ⟨a+b+d+e,Z,by omega,hZ,hZm,hZb,?_⟩
  simpa [MarkSingleTM2.accumulation_append] using (((A.thenDo H).thenDo F).thenDo G)

/-- From a cleared allocation frame and supplied unary n,next counters.
This selects a single polynomial budget in these two numeric parameters. -/
def initial (next : Nat) : MarkSingleTM2.R → Nat :=
  MarkSingleTM2.regs (SelectorLoopTM2.regs 0 0 next 0 0) ⟨0,0,0,0,0⟩
def emptyCounters : Counters := ⟨0,0,0,0,0,0⟩
def B (n next : Nat) : Nat := 4+2*n+next+2*((n+1)*(n+2))
theorem all_run_poly (n next : Nat) (gates : List Sym) :
    let m0 := bank n false (n+1) 0 next
    let m1 := bank n true (n+1) 0 m0.2.2
    ∃ t Z, t≤2*(2000000*(B n next+1)+markBudget n (B n next)+3) ∧
      Z (.work .next)=m1.2.2 ∧
      Steps (Turing.TM2.step program) t
        (state (.dispatch false) n (initial next) emptyCounters gates [] [])
        (state .done n Z (counters n n) (accumulation (m0.1++m1.1) gates)
          (idAcc m0.2.1 []) (idAcc m1.2.1 [])) := by
  have H : ∀ r, initial next r≤B n next := by
    intro r
    cases r with
    | work r => cases r <;> simp [initial,B]; omega
    | mode => simp [initial,B]; omega
    | _ => simp [initial,B]
  obtain ⟨t,Z,ht,hZ,_,_,E⟩ := all_run n (B n next) (initial next) emptyCounters gates [] []
    rfl H (by unfold B; omega) (by simp [emptyCounters]) (by simp [emptyCounters])
      (by simp [emptyCounters]) (by simp [emptyCounters]) (by simp [emptyCounters]) (by simp [emptyCounters])
      (by change next+2*((n+1)*(n+2))≤B n next; unfold B; omega)
  exact ⟨t,Z,ht,hZ,E⟩

#print axioms all_run
#print axioms all_run_poly
end ViramelisII.AllMarksTM2
