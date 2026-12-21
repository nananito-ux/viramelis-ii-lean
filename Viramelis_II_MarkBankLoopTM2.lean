module
public import Viramelis_II_MarkBankControllerTM2

@[expose] public section
namespace ViramelisII.MarkBankLoopTM2
open FieldMachine (Sym)
open Controller (Steps)
open UnaryProgramTM2
open MachineFrame
open MarkBankPrepTM2 (R Counters regs counters prepared)
open MarkBankControllerTM2
open NumericMarksDirect (mark bank depth)
open GateEmitTM2 (accumulation rfield)
local instance : Inhabited Sym := ⟨.blank⟩

theorem advance_stage (b : Bool) (n i : Nat) (h : i<n) (S : MarkSingleTM2.R → Nat) (gates ids : List Sym) :
    ∃ t ≤ 8, Steps (Turing.TM2.step (program b)) t
      (state (.advance (.run .check)) S (counters n i) gates ids)
      (state (start b) S (counters n (i+1)) gates ids) := by
  obtain ⟨t,ht,H⟩ : ∃ t≤7, TR MarkBankAdvanceTM2.prog t
      (cfg (.run .check) (regs S (counters n i)) 0 gates)
      (cfg (.run .next) (regs S (counters n (i+1))) 0 gates) := by
    by_cases h' : i+1=n
    · exact ⟨7,by omega,MarkBankAdvanceTM2.advance_last n i h' S gates⟩
    · exact ⟨5,by omega,MarkBankAdvanceTM2.advance_normal n i (by omega) S gates⟩
  have E := lift_trace (outerMap false) (@Label.advance b) (fun k => if false then (if k=.gates then gates else []) else
       (if k=.ids then ids else [])) (UnaryProgramTM2.program MarkBankAdvanceTM2.prog) (program b) (advance_prog b) H rfl
  have A := outer_embed b false (@Label.advance b) (.run .check) S (counters n i) gates ids
  have C := outer_embed b false (@Label.advance b) (.run .next) S (counters n (i+1)) gates ids
  simp only [Bool.false_eq_true,ite_false] at A C E
  rw [A,C] at E
  have J : Turing.TM2.step (program b) (state (.advance (.run .next)) S (counters n (i+1)) gates ids) =
      some (state (start b) S (counters n (i+1)) gates ids) := rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem last_stage (b : Bool) (n : Nat) (S : MarkSingleTM2.R → Nat) (gates ids : List Sym) :
    Steps (Turing.TM2.step (program b)) 2
      (state (.advance (.run .check)) S (counters n n) gates ids)
      (state .done S (counters n n) gates ids : Cfg b) := by
  have H := MarkBankAdvanceTM2.advance_done n S gates
  have E := lift_trace (outerMap false) (@Label.advance b) (fun k => if false then (if k=.gates then gates else []) else
       (if k=.ids then ids else [])) (UnaryProgramTM2.program MarkBankAdvanceTM2.prog) (program b) (advance_prog b) H rfl
  have A := outer_embed b false (@Label.advance b) (.run .check) S (counters n n) gates ids
  have C := outer_embed b false (@Label.advance b) (.run .done) S (counters n n) gates ids
  simp only [Bool.false_eq_true,ite_false] at A C E
  rw [A,C] at E
  have J : Turing.TM2.step (program b) (state (.advance (.run .done)) S (counters n n) gates ids) =
      some (state .done S (counters n n) gates ids : Cfg b) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))

def idAcc : List Nat → List Sym → List Sym
 | [],out => out
 | x::xs,out => idAcc xs (rfield x out)

def perMark (n B : Nat) : Nat := 2000000*(B+1)+(n+2)*(12*B+30)+16*B+100

theorem mark_bound (n i next B : Nat) (b : Bool) (hi : i≤n) (hn : next+n+2≤B)
    (hx : 4+2*n≤B) :
    ∀ r, afterMark n i b next r ≤ B := by
  have hd : depth n i ≤ n := Nat.min_le_right _ _
  have H := NumericMarksDirect.mark_count n i b next
  have ho : (mark n i b next).out + 1 = (mark n i b next).next := by cases b <;> rfl
  intro r
  cases r with
  | work r => cases r <;> simp [afterMark,SelectorLoopTM2.regs] <;> omega
  | depth => simp [afterMark,MarkSingleTM2.fixed]; omega
  | cond0 => simp [afterMark,MarkSingleTM2.fixed]; omega
  | yes0 => simp [afterMark,MarkSingleTM2.fixed]; split <;> omega
  | prev0 => simp [afterMark,MarkSingleTM2.fixed]; split <;> omega
  | markVal => simp [afterMark,MarkSingleTM2.fixed]; split <;> omega
  | mode => simp [afterMark]; omega

theorem one_mark (b : Bool) (n i B : Nat) (S : MarkSingleTM2.R → Nat) (gates ids : List Sym)
    (hi : i≤n) (hm : S .mode=3) (hs : ∀ r,S r≤B) (hx : 4+2*n≤B)
    (hn : S (.work .next)+n+2≤B) :
    let next := S (.work .next)
    let m := mark n i b next
    ∃ t ≤ perMark n B-8, Steps (Turing.TM2.step (program b)) t
      (state (start b) S (counters n i) gates ids)
      (state (.advance (.run .check)) (afterMark n i b next) (counters n i)
        (accumulation m.gates gates) (rfield m.out ids)) := by
  have hd : depth n i ≤ n := Nat.min_le_right _ _
  obtain ⟨a,ha,A⟩ := prep_stage b S (counters n i) gates ids B hm hs
    (by simp [counters]; omega) (by simp [counters]; omega) (by simp [counters]; omega)
    (by simp [counters]; split <;> omega) (by simp [counters]; split <;> omega) (by simp [counters]; omega)
  obtain ⟨d,hD,D⟩ := mark_stage n i b (S (.work .next)) B gates ids hi (by omega) (by omega)
  let m := mark n i b (S (.work .next))
  let Z := afterMark n i b (S (.work .next))
  have E := emit_stage b Z (counters n i) (accumulation m.gates gates) ids
  have hv : Z (.work .prev) = m.out := rfl
  rw [hv] at E
  have H := (A.thenDo D).thenDo E
  have hOut : m.out ≤ B := mark_bound n i _ B b hi hn hx (.work .prev)
  have hmul := Nat.mul_le_mul_right (12*B+30) (show depth n i+2 ≤ n+2 by omega)
  exact ⟨a+d+(2*m.out+4),by unfold perMark; omega,H⟩

/-- Iterate over every remaining label in the bank.  The counter at entry
contains the number of labels remaining after the current one. -/
theorem bank_loop (b : Bool) (r n i B : Nat) (S : MarkSingleTM2.R → Nat) (gates ids : List Sym)
    (hi : i+r=n) (hm : S .mode=3) (hs : ∀ r,S r≤B) (hx : 4+2*n≤B)
    (hn : S (.work .next)+(r+1)*(n+2)≤B) :
    let m := bank n b (r+1) i (S (.work .next))
    ∃ (t : Nat) (Z : MarkSingleTM2.R → Nat), t ≤ (r+1)*perMark n B ∧
      Z (.work .next) = m.2.2 ∧ Z .mode=3 ∧ (∀ a,Z a≤B) ∧
      Steps (Turing.TM2.step (program b)) t
        (state (start b) S (counters n i) gates ids)
        (state .done Z (counters n n) (accumulation m.1 gates) (idAcc m.2.1 ids) : Cfg b) := by
  induction r generalizing i S gates ids with
  | zero =>
    have e : i=n := by omega
    subst i
    let m := mark n n b (S (.work .next))
    let Z := afterMark n n b (S (.work .next))
    obtain ⟨t,ht,H⟩ := one_mark b n n B S gates ids (by omega) hm hs hx (by simp at hn; omega)
    have E := last_stage b n Z (accumulation m.gates gates) (rfield m.out ids)
    refine ⟨t+2,Z,?_,rfl,rfl,?_,?_⟩
    · simp [perMark] at ht ⊢; omega
    · exact mark_bound n n _ B b (by omega) (by simp at hn; omega) hx
    · simpa [bank,idAcc,MarkSingleTM2.accumulation_append,accumulation] using H.thenDo E
  | succ r ih =>
    let next := S (.work .next)
    let m := mark n i b next
    let Y := afterMark n i b next
    have Hn : next+n+2≤B := by rw [Nat.add_mul,Nat.one_mul] at hn; dsimp [next]; omega
    obtain ⟨a,ha,A⟩ := one_mark b n i B S gates ids (by omega) hm hs hx Hn
    obtain ⟨d,hd,D⟩ := advance_stage b n i (by omega) Y (accumulation m.gates gates) (rfield m.out ids)
    have HY : ∀ a,Y a≤B := mark_bound n i next B b (by omega) Hn hx
    have hnext : Y (.work .next) = m.next := rfl
    have hmode : Y .mode=3 := rfl
    have hBudget : Y (.work .next)+(r+1)*(n+2)≤B := by
      rw [hnext]
      have h := NumericMarksDirect.mark_count n i b next
      rw [show r+1+1 = (r+1)+1 by rfl,Nat.add_mul,Nat.one_mul] at hn
      dsimp [m,next] at *
      omega
    obtain ⟨e,Z,he,hZ,hZm,hZb,E⟩ := ih (i+1) Y (accumulation m.gates gates) (rfield m.out ids)
       (by omega) hmode HY hBudget
    rw [hnext] at hZ E
    refine ⟨a+d+e,Z,?_,hZ,hZm,hZb,?_⟩
    · rw [Nat.add_mul,Nat.one_mul]
      have hp : 8≤perMark n B := by unfold perMark; omega
      omega
    · simpa [bank,idAcc,MarkSingleTM2.accumulation_append] using (A.thenDo D).thenDo E

#print axioms bank_loop
end ViramelisII.MarkBankLoopTM2
