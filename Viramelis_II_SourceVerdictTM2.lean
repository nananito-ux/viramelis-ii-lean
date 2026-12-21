module
public import Viramelis_II_SourceLoopTM2

@[expose] public section
namespace ViramelisII.SourceVerdictTM2
open FieldMachine (Sym)
open Controller (Steps)
open SourceLoopTM2 (Label Cfg Stmt cfg)
open Turing.TM2

/-- The decision boundary is an active label. Stop here rather than
writing a separate Boolean output and losing the retained source copy. -/
def program : Label→Stmt
 | .verdict _ => .halt
 | q => SourceLoopTM2.program q

def past (c : Cfg) : Prop :=
 c.l=none ∨ (∃ b,c.l=some (.drain b)) ∨ (∃ q,c.l=some (.clean q))

theorem past_step (a b : Cfg) (ha : past a)
    (h : step SourceLoopTM2.program a=some b) : past b := by
  rcases a with ⟨l,v,S⟩
  rcases ha with h0|⟨ok,h1⟩|⟨q,h2⟩
  · simp only at h0
    subst l
    simp [step] at h
  · simp only at h1
    subst l
    have H : b = stepAux (SourceLoopTM2.program (.drain ok)) v S := (Option.some.inj h).symm
    subst b
    simp [SourceLoopTM2.program,stepAux,SourceLoopTM2.jump]
    split <;> simp [past]
  · simp only at h2
    subst l
    have H : b = stepAux (SourceLoopTM2.program (.clean q)) v S := (Option.some.inj h).symm
    subst b
    rw [SourceLoopTM2.program,SourceLoopTM2.lift_aux]
    rcases e : (stepAux (TM2Bridge.program q) v S).l with _|k
    · exact Or.inl (by simp [SourceLoopTM2.embed,e])
    · exact Or.inr (Or.inr ⟨k,by simp [SourceLoopTM2.embed,e]⟩)

theorem past_trace {a b : Cfg} {t : Nat} (H : Steps (step SourceLoopTM2.program) t a b) (ha : past a) :
    past b := by
  induction H with
  | nil => exact ha
  | cons h _ ih => exact ih (past_step _ _ ha h)

theorem verdict_step (a b : Cfg) (ok : Bool) (ha : a.l=some (.verdict ok))
    (h : step SourceLoopTM2.program a=some b) : past b := by
  rcases a with ⟨l,v,S⟩
  simp only at ha
  subst l
  have H : b = stepAux (SourceLoopTM2.program (.verdict ok)) v S := (Option.some.inj h).symm
  subst b
  exact Or.inr (Or.inl ⟨ok,rfl⟩)

theorem not_past_verdict (a : Cfg) (ok : Bool) (h : a.l=some (.verdict ok)) : ¬past a := by
  simp [past,h]

theorem cut_trace {a b : Cfg} {t : Nat} (H : Steps (step SourceLoopTM2.program) t a b)
    (ok : Bool) (hb : b.l=some (.verdict ok)) : Steps (step program) t a b := by
  induction H with
  | nil => exact .nil _
  | @cons n a c b h tail ih =>
    have hv : ∀ q,a.l≠some (.verdict q) := by
      intro q hq
      exact not_past_verdict b ok hb (past_trace tail (verdict_step a c q hq h))
    refine .cons ?_ (ih hb)
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp [step] at h
    | some q =>
      cases q with
      | verdict b => exact False.elim (hv b rfl)
      | _ => exact h

theorem validate_run (check : Bool) (s : List Bool) :
    ∃ t rem live out,
      Steps (step program) t
        (cfg (.start check) (s.map TM2Bridge.bitSym) 0 0)
        (cfg (.verdict (SourceValidate.validateRaw check s)) rem live out) ∧
      t ≤ 8*s.length+20 ∧ rem.length≤s.length ∧ live≤s.length+3 ∧ out≤s.length := by
  obtain ⟨t,rem,live,out,H,ht,hr,hl,ho⟩ := SourceLoopTM2.validate_run check s
  exact ⟨t,rem,live,out,cut_trace H _ rfl,ht,hr,hl,ho⟩
#print axioms validate_run
end ViramelisII.SourceVerdictTM2
