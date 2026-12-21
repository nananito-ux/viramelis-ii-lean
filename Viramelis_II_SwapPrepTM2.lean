module
public import Viramelis_II_PairSwapTM2

@[expose] public section
namespace ViramelisII.SwapPrepTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open RecordFilterTM2 (rows)
open MachineFrame
local instance : Inhabited Sym := ⟨.blank⟩
inductive Idx | ann | rev | swapIn | scratch | held | revOut | swap
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def copyPlace (b : Bool) : StackCopyTM2.Idx→Idx
 | .input => if b then .rev else .ann
 | .scratch => .scratch
 | .output => if b then .swapIn else .rev
def copyBack (b : Bool) : Idx→Option StackCopyTM2.Idx
 | .ann => if b then none else some .input
 | .rev => if b then some .input else some .output
 | .swapIn => if b then some .output else none
 | .scratch => some .scratch
 | _ => none
def copyMap (b : Bool) : StackMap StackCopyTM2.Idx Idx :=
 ⟨copyPlace b,copyBack b,by intro i; cases b <;> cases i <;> rfl,
  by intro g i h; cases b <;> cases g <;> simp [copyBack] at h <;> subst i <;> rfl⟩
def swapPlace : PairSwapTM2.Idx→Idx
 | .input => .swapIn
 | .scratch => .scratch
 | .held => .held
 | .revOut => .revOut
 | .output => .swap
def swapBack : Idx→Option PairSwapTM2.Idx
 | .swapIn => some .input
 | .scratch => some .scratch
 | .held => some .held
 | .revOut => some .revOut
 | .swap => some .output
 | _ => none
def swapMap : StackMap PairSwapTM2.Idx Idx :=
 ⟨swapPlace,swapBack,by intro i; cases i <;> rfl,
 by intro g i h; cases g <;> simp [swapBack] at h <;> subst i <;> rfl⟩
inductive Label
 | copy (b : Bool) (q : StackCopyTM2.Label)
 | swap (q : PairSwapTM2.Label) | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx=>Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx=>Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _=>blankVars) (.goto (fun _=>l))
def program : Label→Stmt
 | .copy false .done => jump (.copy true .reverse)
 | .copy true .done => jump (.swap .start)
 | .copy b q => liftStmt (copyMap b) (Label.copy b) (StackCopyTM2.program q)
 | .swap .done => jump .done
 | .swap q => liftStmt swapMap Label.swap (PairSwapTM2.program q)
 | .done => .halt
def state (q : Label) (ann rev inp out : List Sym) : Cfg :=
 ⟨some q,blankVars,fun | .ann => ann | .rev=>rev | .swapIn=>inp | .swap=>out | _=>[]⟩
def copyFrame (ann : List Sym) : Idx→List Sym
 | .ann => ann
 | _ => []
theorem copy_prog (b : Bool) (q : StackCopyTM2.Label) :
    program (.copy b q)=liftStmt (copyMap b) (Label.copy b) (StackCopyTM2.program q) ∨ StackCopyTM2.program q=.halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem swap_prog (q : PairSwapTM2.Label) :
    program (.swap q)=liftStmt swapMap Label.swap (PairSwapTM2.program q) ∨ PairSwapTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem copy_embed (q : StackCopyTM2.Label) (a rev : List Sym) :
    embed (copyMap false) (Label.copy false) (copyFrame []) (StackCopyTM2.cfg q a [] rev)=
      state (.copy false q) a rev [] [] := by
  unfold embed StackCopyTM2.cfg state
  congr 1; funext k; cases k <;> rfl
theorem reverse_embed (q : StackCopyTM2.Label) (ann rev inp : List Sym) :
    embed (copyMap true) (Label.copy true) (copyFrame ann) (StackCopyTM2.cfg q rev [] inp)=
      state (.copy true q) ann rev inp [] := by
  unfold embed StackCopyTM2.cfg state
  congr 1; funext k; cases k <;> rfl
theorem swap_embed (q : PairSwapTM2.Label) (ann inp out : List Sym) :
    embed swapMap Label.swap (copyFrame ann) (PairSwapTM2.cfg q inp [] [] [] out)=
      state (.swap q) ann [] inp out := by
  unfold embed PairSwapTM2.cfg state
  congr 1; funext k; cases k <;> rfl

theorem prepare_run (xs : List (List Bool × List Bool)) :
    ∃ t≤7*(rows xs).length+8, Steps (Turing.TM2.step program) t
      (state (.copy false .copy) (rows xs) [] [] [])
      (state .done (rows xs) [] [] (rows (PairSwapTM2.swap xs))) := by
  let a := rows xs
  have ha : StackCopyTM2.clean a := RecordFilterTM2.rows_nonblank xs
  have hr : StackCopyTM2.clean a.reverse := by intro x hx; exact ha x (by simpa using hx)
  have A := StackCopyTM2.reverse_copy a [] ha
  simp only [List.append_nil] at A
  have B := lift_trace (copyMap false) (Label.copy false) (copyFrame []) StackCopyTM2.program program (copy_prog false) A rfl
  rw [copy_embed,copy_embed] at B
  have J : Turing.TM2.step program (state (.copy false .done) a a.reverse [] []) =
     some (state (.copy true .reverse) a a.reverse [] []) := rfl
  have C := StackCopyTM2.reverse_run a.reverse [] [] hr
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at C
  have D := lift_trace (copyMap true) (Label.copy true) (copyFrame a) StackCopyTM2.program program (copy_prog true) C rfl
  rw [reverse_embed,reverse_embed] at D
  have K : Turing.TM2.step program (state (.copy true .done) a [] a []) =
     some (state (.swap .start) a [] a []) := rfl
  obtain ⟨t,ht,E⟩ := PairSwapTM2.swap_run xs
  have F := lift_trace swapMap Label.swap (copyFrame a) PairSwapTM2.program program swap_prog E rfl
  rw [swap_embed,swap_embed] at F
  have L : Turing.TM2.step program (state (.swap .done) a [] [] (rows (PairSwapTM2.swap xs))) =
     some (state .done a [] [] (rows (PairSwapTM2.swap xs))) := rfl
  refine ⟨(2*a.length+2)+(a.length+1)+t+3,?_,?_⟩
  · dsimp [a]; omega
  · have T := (((B.thenDo (Steps.cons J D)).thenDo (Steps.cons K F)).thenDo (Steps.cons L (Steps.nil _)))
    convert T using 1
    omega
#print axioms prepare_run
end ViramelisII.SwapPrepTM2
