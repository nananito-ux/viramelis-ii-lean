module
public import Viramelis_II_WireRankPrepTM2

@[expose] public section
namespace ViramelisII.WireRanksMachineTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars)
open UnaryProgramTM2
open MachineFrame
open WireRanksTM2 (R regs)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
 | core (i : UnaryProgramTM2.Idx R)
 | wire (b : Bool)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
def coreMap : StackMap (UnaryProgramTM2.Idx R) Idx :=
 ⟨Idx.core,fun | .core i => some i | _ => none,
 by intro i; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩

def copyPlace (b : Bool) : StackCopyTM2.Idx → Idx
 | .input => .core .output
 | .scratch => .core .scratch
 | .output => .wire b
def copyBack (b : Bool) : Idx → Option StackCopyTM2.Idx
 | .core .output => some .input
 | .core .scratch => some .scratch
 | .wire c => if b=c then some .output else none
 | _ => none
def copyMap (b : Bool) : StackMap StackCopyTM2.Idx Idx :=
 ⟨copyPlace b,copyBack b,by intro i; cases i <;> simp [copyPlace,copyBack],
 by intro g i h; cases g with
   | core r => cases r <;> simp [copyBack] at h <;> subst i <;> rfl
   | wire c => by_cases e:b=c
               · subst c; simp [copyBack] at h; subst i; rfl
               · simp [copyBack,e] at h⟩
inductive Label
 | prep (q : UnaryProgramTM2.Label R WireRankPrepTM2.P)
 | ranks (q : UnaryProgramTM2.Label R WireRanksTM2.P)
 | copy (b : Bool) (q : StackCopyTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def program : Label → Stmt
 | .prep (.run .done) => jump (.ranks (.run .highCheck))
 | .prep q => liftStmt coreMap Label.prep (UnaryProgramTM2.program WireRankPrepTM2.prog q)
 | .ranks (.run .done) => jump (.copy false .copy)
 | .ranks q => liftStmt coreMap Label.ranks (UnaryProgramTM2.program WireRanksTM2.prog q)
 | .copy false .done => jump (.copy true .reverse)
 | .copy true .done => jump .done
 | .copy b q => liftStmt (copyMap b) (Label.copy b) (StackCopyTM2.program q)
 | .done => .halt
def state (q : Label) (S : R → Nat) (rev a b : List Sym) : Cfg :=
 ⟨some q,blankVars,fun
    | .core i => UnaryProgramTM2.mem S 0 rev i
    | .wire x => if x then b else a⟩
def coreFrame (a b : List Sym) : Idx → List Sym
 | .wire x => if x then b else a
 | _ => []
def copyFrame (b : Bool) (S : R → Nat) (a c : List Sym) : Idx → List Sym
 | .core (.reg r) => List.replicate (S r) .one
 | .wire x => if x=b then [] else if x then c else a
 | _ => []

theorem prep_prog (q : UnaryProgramTM2.Label R WireRankPrepTM2.P) :
    program (.prep q) = liftStmt coreMap Label.prep (UnaryProgramTM2.program WireRankPrepTM2.prog q) ∨
      UnaryProgramTM2.program WireRankPrepTM2.prog q = .halt := by
  cases q with
  | run p => cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
  | _ => exact Or.inl rfl
theorem ranks_prog (q : UnaryProgramTM2.Label R WireRanksTM2.P) :
    program (.ranks q) = liftStmt coreMap Label.ranks (UnaryProgramTM2.program WireRanksTM2.prog q) ∨
      UnaryProgramTM2.program WireRanksTM2.prog q = .halt := by
  cases q with
  | run p => cases p <;> first | exact Or.inl rfl | exact Or.inr rfl
  | _ => exact Or.inl rfl
theorem copy_prog (b : Bool) (q : StackCopyTM2.Label) :
    program (.copy b q) = liftStmt (copyMap b) (Label.copy b) (StackCopyTM2.program q) ∨ StackCopyTM2.program q = .halt := by
  cases b <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem core_embed {P : Type} (f : UnaryProgramTM2.Label R P → Label) (q : UnaryProgramTM2.Label R P)
    (S : R → Nat) (rev a b : List Sym) :
    embed coreMap f (coreFrame a b) (cfg q S 0 rev) = state (f q) S rev a b := by
  unfold embed state cfg
  congr 1
  funext k; cases k <;> rfl
theorem copy_embed (b : Bool) (q : StackCopyTM2.Label) (S : R → Nat) (rev a c : List Sym) :
    embed (copyMap b) (Label.copy b) (copyFrame b S a c)
      (StackCopyTM2.cfg q rev [] (if b then c else a)) = state (.copy b q) S rev a c := by
  unfold embed state StackCopyTM2.cfg
  congr 1
  funext k
  cases b <;> cases k with
  | core r => cases r <;> rfl
  | wire x => cases x <;> rfl
theorem copyFrame_false (S : R → Nat) (a a' b : List Sym) : copyFrame false S a b = copyFrame false S a' b := by
  funext k; cases k with
  | core r => cases r <;> rfl
  | wire x => cases x <;> rfl
theorem copyFrame_true (S : R → Nat) (a b b' : List Sym) : copyFrame true S a b = copyFrame true S a b' := by
  funext k; cases k with
  | core r => cases r <;> rfl
  | wire x => cases x <;> rfl

theorem clean_wires (ws : List Nat) : StackCopyTM2.clean (AllPhysicalTM2.wireInputs ws) := by
  induction ws with
  | nil => simp [StackCopyTM2.clean,AllPhysicalTM2.wireInputs]
  | cons w ws ih =>
    intro x hx
    simp [AllPhysicalTM2.wireInputs,AllPhysicalTM2.field] at hx
    rcases hx with h|h|h
    · have e := h.2
      subst x; decide
    · subst x; decide
    · exact ih x h
theorem len_wires (ws : List Nat) (W : Nat) (h : ∀ w∈ws,w≤W) :
    (AllPhysicalTM2.wireInputs ws).length≤ws.length*(W+1) := by
  induction ws with
  | nil => simp [AllPhysicalTM2.wireInputs]
  | cons w ws ih =>
    have hw := h w (by simp)
    have H := ih (fun x hx=>h x (by simp [hx]))
    simp [AllPhysicalTM2.wireInputs,AllPhysicalTM2.field,Nat.add_mul] at *
    omega
theorem bound_ranks (b k : Nat) : ∀ w∈SourceWireRanks.refRanks b k,w≤b+k := by
  induction k with
  | zero => intro w h; simp [SourceWireRanks.refRanks] at h; omega
  | succ k ih =>
    intro w h
    simp [SourceWireRanks.refRanks] at h
    rcases h with rfl|h
    · omega
    · have H := ih w h; omega

theorem prep_stage (b k : Nat) :
    Steps (Turing.TM2.step program) (2*(b+k)+4*b+8)
      (state (.prep (.run .copyHigh)) (regs b 0 (b+k) 0) [] [] [])
      (state (.ranks (.run .highCheck)) (regs b k (b+k) 0) [] [] []) := by
  have H := WireRankPrepTM2.prep_run b k []
  have E := lift_trace coreMap Label.prep (coreFrame [] [])
    (UnaryProgramTM2.program WireRankPrepTM2.prog) program prep_prog H rfl
  rw [core_embed,core_embed] at E
  have J : Turing.TM2.step program (state (.prep (.run .done)) (regs b k (b+k) 0) [] [] []) =
     some (state (.ranks (.run .highCheck)) (regs b k (b+k) 0) [] [] []) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))
theorem ranks_stage (b k : Nat) :
    ∃ t≤(b+k)*(2*(b+k)+5)+3, Steps (Turing.TM2.step program) t
      (state (.ranks (.run .highCheck)) (regs b k (b+k) 0) [] [] [])
      (state (.copy false .copy) (regs 0 0 b b) (AllPhysicalTM2.wireInputs (SourceWireRanks.refRanks b k)).reverse [] []) := by
  obtain ⟨t,ht,H⟩ := WireRanksTM2.ranks_run b k []
  simp only [List.append_nil] at H
  have E := lift_trace coreMap Label.ranks (coreFrame [] [])
    (UnaryProgramTM2.program WireRanksTM2.prog) program ranks_prog H rfl
  rw [core_embed,core_embed] at E
  have J : Turing.TM2.step program (state (.ranks (.run .done)) (regs 0 0 b b) (AllPhysicalTM2.wireInputs (SourceWireRanks.refRanks b k)).reverse [] []) =
      some (state (.copy false .copy) (regs 0 0 b b) (AllPhysicalTM2.wireInputs (SourceWireRanks.refRanks b k)).reverse [] []) := rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem copies_stage (S : R → Nat) (x : List Sym) (hx : StackCopyTM2.clean x) :
    Steps (Turing.TM2.step program) (3*x.length+5)
      (state (.copy false .copy) S x.reverse [] [])
      (state .done S [] x x) := by
  have hrev : StackCopyTM2.clean x.reverse := by intro a ha; exact hx a (by simpa using ha)
  have H := StackCopyTM2.reverse_copy x.reverse [] hrev
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H
  have E := lift_trace (copyMap false) (Label.copy false) (copyFrame false S [] []) StackCopyTM2.program program (copy_prog false) H rfl
  have A := copy_embed false .copy S x.reverse [] []
  have C := copy_embed false .done S x.reverse x []
  simp only [Bool.false_eq_true,ite_false] at A C
  rw [A,copyFrame_false S [] x [],C] at E
  have J : Turing.TM2.step program (state (.copy false .done) S x.reverse x []) = some (state (.copy true .reverse) S x.reverse x []) := rfl
  have F := StackCopyTM2.reverse_run x.reverse [] [] hrev
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at F
  have G := lift_trace (copyMap true) (Label.copy true) (copyFrame true S x []) StackCopyTM2.program program (copy_prog true) F rfl
  have D := copy_embed true .reverse S x.reverse x []
  have K := copy_embed true .done S [] x x
  simp only [ite_true] at D K
  rw [D,copyFrame_true S x [] x,K] at G
  have L : Turing.TM2.step program (state (.copy true .done) S [] x x)=some (state .done S [] x x) := rfl
  have M := ((E.thenDo (Steps.cons J G)).thenDo (Steps.cons L (Steps.nil _)))
  convert M using 1
  omega

theorem wires_run (b k : Nat) :
    let x := AllPhysicalTM2.wireInputs (SourceWireRanks.refRanks b k)
    ∃ t≤2*(b+k)+4*b+8+((b+k)*(2*(b+k)+5)+3)+(3*((b+k)*(b+k+1))+5), Steps (Turing.TM2.step program) t
      (state (.prep (.run .copyHigh)) (regs b 0 (b+k) 0) [] [] [])
      (state .done (regs 0 0 b b) [] x x) := by
  let x := AllPhysicalTM2.wireInputs (SourceWireRanks.refRanks b k)
  have A := prep_stage b k
  obtain ⟨t,ht,H⟩ := ranks_stage b k
  have E := copies_stage (regs 0 0 b b) x (clean_wires _)
  have L := len_wires (SourceWireRanks.refRanks b k) (b+k) (bound_ranks b k)
  rw [SourceWireRanks.refRanks_length] at L
  change x.length≤(b+k)*(b+k+1) at L
  refine ⟨_,?_,(A.thenDo H).thenDo E⟩
  omega
#print axioms wires_run
end ViramelisII.WireRanksMachineTM2
