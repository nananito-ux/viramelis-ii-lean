module
public import Viramelis_II_MarkProgram

@[expose] public section
namespace ViramelisII

inductive MuxExpr (Input : Type)
  | read (i : Input)
  | mux (w a b : MuxExpr Input)

def MuxExpr.eval {Input : Type} (h : Bits Input) : MuxExpr Input → Bool
  | .read i => h i
  | .mux w a b => if w.eval h then a.eval h else b.eval h

/-- Boolean expression for a specified selector output. Shared prefix
wires are not represented by this expression-level construction. -/
def selectorExpr {I : Type} (zero one : I) :
    (n : Nat) → (Fin n → I) → Fin (n+1) → MuxExpr I
  | 0, _, _ => .read one
  | n+1, sel, i => Fin.cases
    (.mux (.read (sel 0)) (.read one) (.read zero))
    (fun j => .mux (.read (sel 0)) (.read zero)
      (selectorExpr zero one n (fun k => sel k.succ) j)) i

theorem selectorExpr_correct {I : Type} (h : Bits I) (zero one : I)
    (hz : h zero = false) (ho : h one = true) (n : Nat) (sel : Fin n → I)
    (i : Fin (n+1)) :
    (selectorExpr zero one n sel i).eval h =
      decide (firstSelector n (h ∘ sel) = i) := by
  induction n with
  | zero =>
    have hi : i = 0 := by apply Fin.ext; have hlt := i.isLt; change i.val = 0; omega
    subst i
    simp [selectorExpr, MuxExpr.eval, ho]
    rfl
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases hw : h (sel 0) <;> simp [selectorExpr, MuxExpr.eval, firstSelector, hw,
        hz, ho, Fin.succ_ne_zero]
    · cases hw : h (sel 0) <;> simp [selectorExpr, MuxExpr.eval, firstSelector, hw,
        hz, ih, Function.comp_def, Ne.symm (Fin.succ_ne_zero j)]

def markExpr {n : Nat} {J : Type} : MarkLabel n → MuxExpr (GenInput n J)
  | none => .read .mode
  | some (i,b) => .mux (.read .mode)
    (if b then .read (.x i) else .mux (.read (.x i)) (.read .a) (.read .s))
    (selectorExpr .a .s n GenInput.selector i)

theorem markExpr_correct {n : Nat} {J : Type} (m : Bool)
    (sel : Fin n → Bool) (x : Fin (n+1) → Bool) (y : J → Bool) (l : MarkLabel n) :
    (markExpr l).eval (GenInput.assignment m sel x y) = generatedMark m sel x l := by
  cases l with
  | none => rfl
  | some p =>
    obtain ⟨i,b⟩ := p
    simp only [markExpr, MuxExpr.eval, GenInput.assignment, generatedMark]
    rw [selectorExpr_correct (GenInput.assignment m sel x y) .a .s rfl rfl]
    cases m <;> cases b <;> cases hx : x i <;> simp [hx, GenInput.assignment, MuxExpr.eval, Function.comp_def] <;> rfl
end ViramelisII
