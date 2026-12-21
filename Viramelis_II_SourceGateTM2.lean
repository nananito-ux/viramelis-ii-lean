module
public import Viramelis_II_SourceCompareTM2

@[expose] public section
namespace ViramelisII.SourceGateTM2
open FieldMachine (Sym)
open TM2Bridge (Idx Vars blankVars Stacks)
open Controller (Slot Steps)
open Turing.TM2.Stmt

inductive Position
  | first | second | third
  deriving DecidableEq

noncomputable instance : Fintype Position := derive_fintype% Position

inductive Label
  | run (p : Position) (q : SourceCompareTM2.Label)
  | ready
  | reject

noncomputable instance : Fintype SourceCompareTM2.Label := derive_fintype% SourceCompareTM2.Label
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))

def liftStmt (p : Position) : SourceCompareTM2.Stmt → Stmt
  | .push k f t => .push k f (liftStmt p t)
  | .peek k f t => .peek k f (liftStmt p t)
  | .pop k f t => .pop k f (liftStmt p t)
  | .load f t => .load f (liftStmt p t)
  | .branch f t u => .branch f (liftStmt p t) (liftStmt p u)
  | .goto f => .goto (fun v => .run p (f v))
  | .halt => .halt

def program : Label → Stmt
  | .run _ (.done false) => jump .reject
  | .run .first (.done true) => jump (.run .second .compare)
  | .run .second (.done true) => jump (.run .third .compare)
  | .run .third (.done true) => .push SourceCompareTM2.liveStack (fun _ => .one) (jump .ready)
  | .run p q => liftStmt p (SourceCompareTM2.program q)
  | .ready => .halt
  | .reject => .halt

def embed (p : Position) (c : SourceCompareTM2.Cfg) : Cfg :=
    ⟨c.l.map (Label.run p),c.var,c.stk⟩

theorem lift_aux (p : Position) (t : SourceCompareTM2.Stmt) (v : Vars) (S : Stacks) :
    Turing.TM2.stepAux (liftStmt p t) v S = embed p (Turing.TM2.stepAux t v S) := by
  induction t generalizing v S with
  | push k f t ih => simp [liftStmt,ih]
  | peek k f t ih => simp [liftStmt,ih]
  | pop k f t ih => simp [liftStmt,ih]
  | load f t ih => simp [liftStmt,ih]
  | branch f t u ih1 ih2 => cases e : f v <;> simp [liftStmt,e,ih1,ih2]
  | goto f => rfl
  | halt => rfl

theorem halted_preserved {a b : SourceCompareTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step SourceCompareTM2.program) t a b) (e : a.l = none) :
    b.l = none := by
  cases tr with
  | nil => exact e
  | cons h _ =>
    rcases a with ⟨l,v,S⟩
    simp at e
    subst l
    simp at h

/-- Only the terminal comparator label is replaced. A trace reaching
a nonhalted label cannot have continued from a comparator done state. -/
theorem lift_trace (p : Position) {a b : SourceCompareTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step SourceCompareTM2.program) t a b)
    (endLabel : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed p a) (embed p b) := by
  induction tr with
  | nil => exact .nil _
  | @cons n a b c e tail ih =>
    refine .cons ?_ (ih endLabel)
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp at e
    | some l =>
      cases l with
      | done val =>
        have hb : b = ⟨none,v,S⟩ := (Option.some.inj e).symm
        have hc := halted_preserved tail (show b.l = none by rw [hb])
        simp [hc] at endLabel
      | compare =>
        have hb : b = Turing.TM2.stepAux (SourceCompareTM2.program .compare) v S :=
          (Option.some.inj e).symm
        subst b
        simp [embed,program,lift_aux]
      | skip =>
        have hb : b = Turing.TM2.stepAux (SourceCompareTM2.program .skip) v S :=
          (Option.some.inj e).symm
        subst b
        simp [embed,program,lift_aux]
      | restore ok =>
        have hb : b = Turing.TM2.stepAux (SourceCompareTM2.program (.restore ok)) v S :=
          (Option.some.inj e).symm
        subst b
        simp [embed,program,lift_aux]

def cfg (p : Position) (q : SourceCompareTM2.Label) (tail : List Sym) (live : Nat) (frame : Stacks) : Cfg :=
  embed p (SourceCompareTM2.framed (SourceCompareTM2.cfg q tail live 0) frame)

def gateMem (tail : List Sym) (live : Nat) (frame : Stacks) : Stacks :=
  SourceCompareTM2.overlay (SourceCompareTM2.mem tail live 0) frame

def finalCfg (q : Label) (tail : List Sym) (live : Nat) (frame : Stacks) : Cfg :=
  ⟨some q,blankVars,gateMem tail live frame⟩

def field (q : Nat) (tail : List Sym) : List Sym := List.replicate q .one ++ .zero::tail

def cost (q live : Nat) := q + min q live + 2

theorem field_run (p : Position) (q live : Nat) (tail : List Sym) (frame : Stacks) :
    Steps (Turing.TM2.step program) (cost q live)
      (cfg p .compare (field q tail) live frame)
      (cfg p (.done (decide (q < live))) tail live frame) :=
  lift_trace p (SourceCompareTM2.framed_compareField q live tail frame) rfl

theorem field_truncated (p : Position) (q live : Nat) (frame : Stacks) :
    Steps (Turing.TM2.step program) (cost q live)
      (cfg p .compare (List.replicate q .one) live frame)
      (cfg p (.done false) [] live frame) :=
  lift_trace p (SourceCompareTM2.framed_compareTruncated q live frame) rfl

theorem advance_first (tail : List Sym) (live : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg .first (.done true) tail live frame) =
      some (cfg .second .compare tail live frame) := rfl

theorem advance_second (tail : List Sym) (live : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg .second (.done true) tail live frame) =
      some (cfg .third .compare tail live frame) := rfl

theorem advance_reject (p : Position) (tail : List Sym) (live : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg p (.done false) tail live frame) =
      some (finalCfg .reject tail live frame) := rfl

theorem advance_third (tail : List Sym) (live : Nat) (frame : Stacks) :
    Turing.TM2.step program (cfg .third (.done true) tail live frame) =
      some (finalCfg .ready tail (live+1) frame) := by
  change some (⟨some .ready,blankVars,Function.update (gateMem tail live frame)
    SourceCompareTM2.liveStack (.one::gateMem tail live frame SourceCompareTM2.liveStack)⟩ : Cfg) = _
  have e : gateMem tail live frame SourceCompareTM2.liveStack = List.replicate live .one := by
    simp [gateMem,SourceCompareTM2.overlay,SourceCompareTM2.allowed,SourceCompareTM2.mem,SourceCompareTM2.liveStack]
  rw [e]
  simp [finalCfg]
  funext k
  by_cases hk : k = SourceCompareTM2.liveStack
  · subst k
    simp [gateMem,SourceCompareTM2.overlay,SourceCompareTM2.allowed,SourceCompareTM2.mem,
      SourceCompareTM2.liveStack,List.replicate_succ]
  · simp [gateMem,SourceCompareTM2.overlay,hk]
    cases k with
    | io => rfl
    | tape j side =>
      cases j <;> cases side <;> simp_all [SourceCompareTM2.liveStack,SourceCompareTM2.mem]

/-- Three valid references in one source gate, with live-wire counter
incremented exactly once. All of the caller's other stacks are preserved. -/
theorem gate_valid (a b c live : Nat) (tail : List Sym) (frame : Stacks)
    (ha : a < live) (hb : b < live) (hc : c < live) :
    Steps (Turing.TM2.step program) (cost a live + cost b live + cost c live + 3)
      (cfg .first .compare (field a (field b (field c tail))) live frame)
      (finalCfg .ready tail (live+1) frame) := by
  have p := field_run .first a live (field b (field c tail)) frame
  have q := field_run .second b live (field c tail) frame
  have r := field_run .third c live tail frame
  simp only [ha,hb,hc,decide_true] at p q r
  have pa := Steps.cons (advance_first (field b (field c tail)) live frame) (.nil _)
  have pb := Steps.cons (advance_second (field c tail) live frame) (.nil _)
  have pc := Steps.cons (advance_third tail live frame) (.nil _)
  have path := (((((p.thenDo pa).thenDo q).thenDo pb).thenDo r).thenDo pc)
  convert path using 1; omega

theorem gate_reject_first (a live : Nat) (tail : List Sym) (frame : Stacks) (h : ¬ a < live) :
    Steps (Turing.TM2.step program) (cost a live+1)
      (cfg .first .compare (field a tail) live frame) (finalCfg .reject tail live frame) := by
  have p := field_run .first a live tail frame
  simp only [h,decide_false] at p
  exact p.thenDo (.cons (advance_reject .first tail live frame) (.nil _))

theorem gate_reject_second (a b live : Nat) (tail : List Sym) (frame : Stacks)
    (ha : a < live) (hb : ¬ b < live) :
    Steps (Turing.TM2.step program) (cost a live+cost b live+2)
      (cfg .first .compare (field a (field b tail)) live frame)
      (finalCfg .reject tail live frame) := by
  have p := field_run .first a live (field b tail) frame
  have q := field_run .second b live tail frame
  simp only [ha,hb,decide_true,decide_false] at p q
  have path := ((p.thenDo (.cons (advance_first (field b tail) live frame) (.nil _))).thenDo q).thenDo
    (.cons (advance_reject .second tail live frame) (.nil _))
  convert path using 1; omega

theorem gate_reject_third (a b c live : Nat) (tail : List Sym) (frame : Stacks)
    (ha : a < live) (hb : b < live) (hc : ¬ c < live) :
    Steps (Turing.TM2.step program) (cost a live+cost b live+cost c live+3)
      (cfg .first .compare (field a (field b (field c tail))) live frame)
      (finalCfg .reject tail live frame) := by
  have p := field_run .first a live (field b (field c tail)) frame
  have q := field_run .second b live (field c tail) frame
  have r := field_run .third c live tail frame
  simp only [ha,hb,hc,decide_true,decide_false] at p q r
  have pa := Steps.cons (advance_first (field b (field c tail)) live frame) (.nil _)
  have pb := Steps.cons (advance_second (field c tail) live frame) (.nil _)
  have pc := Steps.cons (advance_reject .third tail live frame) (.nil _)
  have path := (((((p.thenDo pa).thenDo q).thenDo pb).thenDo r).thenDo pc)
  convert path using 1; omega

theorem gate_truncated_first (q live : Nat) (frame : Stacks) :
    Steps (Turing.TM2.step program) (cost q live+1)
      (cfg .first .compare (List.replicate q .one) live frame) (finalCfg .reject [] live frame) :=
  (field_truncated .first q live frame).thenDo (.cons (advance_reject .first [] live frame) (.nil _))

theorem gate_truncated_second (a q live : Nat) (frame : Stacks) (ha : a < live) :
    Steps (Turing.TM2.step program) (cost a live+cost q live+2)
      (cfg .first .compare (field a (List.replicate q .one)) live frame)
      (finalCfg .reject [] live frame) := by
  have p := field_run .first a live (List.replicate q .one) frame
  simp only [ha,decide_true] at p
  have z := field_truncated .second q live frame
  have path := ((p.thenDo (.cons (advance_first (List.replicate q .one) live frame) (.nil _))).thenDo z).thenDo
    (.cons (advance_reject .second [] live frame) (.nil _))
  convert path using 1; omega

theorem gate_truncated_third (a b q live : Nat) (frame : Stacks) (ha : a < live) (hb : b < live) :
    Steps (Turing.TM2.step program) (cost a live+cost b live+cost q live+3)
      (cfg .first .compare (field a (field b (List.replicate q .one))) live frame)
      (finalCfg .reject [] live frame) := by
  have p := field_run .first a live (field b (List.replicate q .one)) frame
  have z := field_run .second b live (List.replicate q .one) frame
  simp only [ha,hb,decide_true] at p z
  have pa := Steps.cons (advance_first (field b (List.replicate q .one)) live frame) (.nil _)
  have pb := Steps.cons (advance_second (List.replicate q .one) live frame) (.nil _)
  have r := field_truncated .third q live frame
  have pc := Steps.cons (advance_reject .third [] live frame) (.nil _)
  have path := (((((p.thenDo pa).thenDo z).thenDo pb).thenDo r).thenDo pc)
  convert path using 1; omega

theorem gate_cost (a b c live : Nat) :
    cost a live + cost b live + cost c live + 3 ≤ 2*(a+b+c)+9 := by
  unfold cost
  omega

#print axioms gate_truncated_first
#print axioms gate_truncated_second
#print axioms gate_truncated_third
#print axioms gate_cost
#print axioms gate_valid
#print axioms gate_reject_first
#print axioms gate_reject_second
#print axioms gate_reject_third
end ViramelisII.SourceGateTM2
