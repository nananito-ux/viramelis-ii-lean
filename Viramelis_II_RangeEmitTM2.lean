module
public import Viramelis_II_RecordEmitTM2

@[expose] public section
namespace ViramelisII.RangeEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA bit word records)
open RecordEmitTM2 (Tag)
open ShadeDecodeTM2 (oneA)

inductive Mode | all | ones | zeros
  deriving DecidableEq
noncomputable instance : Fintype Mode := derive_fintype% Mode
def selected : Mode → Bool → Bool
  | .all,_ => true
  | .ones,b => b
  | .zeros,b => !b

structure Pass where
  tag : Tag
  mode : Mode
  extra : Bool
noncomputable instance : Fintype Pass := derive_fintype% Pass

inductive Idx
  | core (i : RecordEmitTM2.Idx)
  | mask | saved
  deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

inductive Label
  | scan (p : Pass)
  | run (p : Pass) (last : Bool) (q : RecordEmitTM2.Label)
  | restore | clearIndex | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))
def inc (p : Pass) : Stmt := push (.core .index) (fun _ => .one) (jump (.scan p))

def liftStmt (p : Pass) (last : Bool) : RecordEmitTM2.Stmt → Stmt
  | .push k f t => .push (.core k) f (liftStmt p last t)
  | .peek k f t => .peek (.core k) f (liftStmt p last t)
  | .pop k f t => .pop (.core k) f (liftStmt p last t)
  | .load f t => .load f (liftStmt p last t)
  | .branch f t u => .branch f (liftStmt p last t) (liftStmt p last u)
  | .goto f => .goto fun v => .run p last (f v)
  | .halt => .halt

def program : Label → Stmt
  | .scan p => pop .mask setA (branch emptyA
      (if p.extra then jump (.run p true (.copyWire p.tag)) else jump .restore)
      (push .saved Vars.a (branch (fun v => selected p.mode (oneA v))
        (jump (.run p false (.copyWire p.tag))) (inc p))))
  | .run p last .done => if last then jump .restore else inc p
  | .run p last q => liftStmt p last (RecordEmitTM2.program q)
  | .restore => peek .saved setA (branch emptyA (jump .clearIndex) (move .saved .mask .restore))
  | .clearIndex => peek (.core .index) setA (branch emptyA (jump .done) (pop (.core .index) setA (jump .clearIndex)))
  | .done => .halt

def frame (mask saved : List Sym) (S : RecordEmitTM2.Idx → List Sym) : Idx → List Sym
  | .core i => S i
  | .mask => mask
  | .saved => saved

@[simp] theorem frame_core (mask saved : List Sym) (S : RecordEmitTM2.Idx → List Sym) (i : RecordEmitTM2.Idx) :
    frame mask saved S (.core i) = S i := rfl
@[simp] theorem frame_mask (mask saved : List Sym) (S : RecordEmitTM2.Idx → List Sym) :
    frame mask saved S .mask = mask := rfl
@[simp] theorem frame_saved (mask saved : List Sym) (S : RecordEmitTM2.Idx → List Sym) :
    frame mask saved S .saved = saved := rfl
@[simp] theorem frame_update_core (mask saved : List Sym) (S : RecordEmitTM2.Idx → List Sym)
    (i : RecordEmitTM2.Idx) (x : List Sym) :
    Function.update (frame mask saved S) (.core i) x = frame mask saved (Function.update S i x) := by
  funext k
  cases k with
  | core k => by_cases h : k = i <;> simp [Function.update,frame,h]
  | mask => rfl
  | saved => rfl
@[simp] theorem frame_update_mask (mask saved next : List Sym) (S : RecordEmitTM2.Idx → List Sym) :
    Function.update (frame mask saved S) .mask next = frame next saved S := by funext k; cases k <;> rfl
@[simp] theorem frame_update_saved (mask saved next : List Sym) (S : RecordEmitTM2.Idx → List Sym) :
    Function.update (frame mask saved S) .saved next = frame mask next S := by funext k; cases k <;> rfl

def embed (p : Pass) (last : Bool) (mask saved : List Sym) (c : RecordEmitTM2.Cfg) : Cfg :=
    ⟨c.l.map (Label.run p last),c.var,frame mask saved c.stk⟩
def cfg (q : Label) (mask saved : List Sym) (w i : Nat) (out : List Sym) : Cfg :=
    ⟨some q,blankVars,frame mask saved (RecordEmitTM2.mem w i 0 out)⟩

theorem lift_aux (p : Pass) (last : Bool) (mask saved : List Sym) (t : RecordEmitTM2.Stmt)
    (v : Vars) (S : RecordEmitTM2.Idx → List Sym) :
    Turing.TM2.stepAux (liftStmt p last t) v (frame mask saved S) =
      embed p last mask saved (Turing.TM2.stepAux t v S) := by
  induction t generalizing v S with
  | push k f t ih => simp [liftStmt,ih]
  | peek k f t ih => simp [liftStmt,ih]
  | pop k f t ih => simp [liftStmt,ih]
  | load f t ih => simp [liftStmt,ih]
  | branch f t u ih1 ih2 => cases e : f v <;> simp [liftStmt,e,ih1,ih2]
  | goto f => rfl
  | halt => rfl

theorem halt_preserved {a b : RecordEmitTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RecordEmitTM2.program) t a b) (h : a.l = none) : b.l = none := by
  cases tr with
  | nil => exact h
  | cons e _ =>
    rcases a with ⟨l,v,S⟩
    simp at h
    subst l
    simp at e

theorem lift_trace (p : Pass) (last : Bool) (mask saved : List Sym) {a b : RecordEmitTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RecordEmitTM2.program) t a b) (endLabel : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed p last mask saved a) (embed p last mask saved b) := by
  induction tr with
  | nil => exact .nil _
  | @cons n a b c e tail ih =>
    refine .cons ?_ (ih endLabel)
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp at e
    | some l =>
      cases l with
      | done =>
        have hb : b = ⟨none,v,S⟩ := (Option.some.inj e).symm
        have hc := halt_preserved tail (show b.l = none by rw [hb])
        simp [hc] at endLabel
      | copyWire tag =>
        have hb : b = Turing.TM2.stepAux (RecordEmitTM2.program (.copyWire tag)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | restoreWire tag =>
        have hb : b = Turing.TM2.stepAux (RecordEmitTM2.program (.restoreWire tag)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | emitTag tag =>
        have hb : b = Turing.TM2.stepAux (RecordEmitTM2.program (.emitTag tag)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | copyIndex =>
        have hb : b = Turing.TM2.stepAux (RecordEmitTM2.program .copyIndex) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | restoreIndex =>
        have hb : b = Turing.TM2.stepAux (RecordEmitTM2.program .restoreIndex) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | finish =>
        have hb : b = Turing.TM2.stepAux (RecordEmitTM2.program .finish) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]

def row (p : Pass) (w i : Nat) : List Bool := BitLanguage.toBits [w,p.tag.code,i]

theorem emit_framed (p : Pass) (last : Bool) (mask saved : List Sym) (w i : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (2*w+2*i+6)
      (cfg (.run p last (.copyWire p.tag)) mask saved w i out)
      (cfg (.run p last .done) mask saved w i (.fence::(word (row p w i)).reverse++out)) := by
  exact lift_trace p last mask saved (RecordEmitTM2.emit_record p.tag w i out) rfl

theorem scan_keep (p : Pass) (b : Bool) (mask saved : List Sym) (w i : Nat) (out : List Sym)
    (h : selected p.mode b = true) :
    Turing.TM2.step program (cfg (.scan p) (bit b::mask) saved w i out) =
      some (cfg (.run p false (.copyWire p.tag)) mask (bit b::saved) w i out) := by
  cases b <;> simp [program,cfg,jump,inc,setA,emptyA,oneA,bit,blankVars,h]

theorem scan_skip (p : Pass) (b : Bool) (mask saved : List Sym) (w i : Nat) (out : List Sym)
    (h : selected p.mode b = false) :
    Turing.TM2.step program (cfg (.scan p) (bit b::mask) saved w i out) =
      some (cfg (.scan p) mask (bit b::saved) w (i+1) out) := by
  cases b <;> simp [program,cfg,jump,inc,setA,emptyA,oneA,bit,blankVars,h,← List.replicate_succ]

theorem scan_end (p : Pass) (saved : List Sym) (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.scan p) [] saved w i out) =
      some (cfg (if p.extra then .run p true (.copyWire p.tag) else .restore) [] saved w i out) := by
  cases h : p.extra <;> simp [program,cfg,jump,setA,emptyA,blankVars,h]

theorem after_emit (p : Pass) (mask saved : List Sym) (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.run p false .done) mask saved w i out) =
      some (cfg (.scan p) mask saved w (i+1) out) := by
  simp [program,cfg,jump,inc,← List.replicate_succ]

theorem after_extra (p : Pass) (saved : List Sym) (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.run p true .done) [] saved w i out) =
      some (cfg .restore [] saved w i out) := by simp [program,cfg,jump]

theorem restore_one (mask saved : List Sym) (b : Bool) (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .restore mask (bit b::saved) w i out) =
      some (cfg .restore (bit b::mask) saved w i out) := by
  cases b <;> simp [program,cfg,jump,move,setA,emptyA,blankVars,bit]

theorem restore_end (mask : List Sym) (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .restore mask [] w i out) =
      some (cfg .clearIndex mask [] w i out) := by simp [program,cfg,jump,setA,emptyA,blankVars]

theorem clear_one (mask : List Sym) (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .clearIndex mask [] w (i+1) out) =
      some (cfg .clearIndex mask [] w i out) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem clear_end (mask : List Sym) (w : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .clearIndex mask [] w 0 out) =
      some (cfg .done mask [] w 0 out) := by simp [program,cfg,jump,setA,emptyA,blankVars]

/-- Every input bit advances the index, even when it emits no row.
The optional extra row is emitted at the final index. -/
def maskedRows (p : Pass) (w i : Nat) : List Bool → List (List Bool)
  | [] => if p.extra then [row p w i] else []
  | b::bs => (if selected p.mode b then [row p w i] else []) ++ maskedRows p w (i+1) bs

def pushRows (xs : List (List Bool)) (out : List Sym) : List Sym :=
  (records xs).reverse++out

theorem pushRows_nil (out : List Sym) : pushRows [] out = out := rfl
theorem pushRows_cons (x : List Bool) (xs : List (List Bool)) (out : List Sym) :
    pushRows (x::xs) out = pushRows xs (.fence::(word x).reverse++out) := by
  simp [pushRows,RecordLookupTM2.records_cons,List.reverse_append,List.reverse_cons,List.append_assoc]

/-- A mask pass on the actual finite TM2, from a current index i. -/
theorem scan_loop (p : Pass) (mask : List Bool) (saved : List Sym) (w i : Nat) (out : List Sym) :
    ∃ t ≤ (mask.length+1)*(2*w+2*(i+mask.length)+8),
      Steps (Turing.TM2.step program) t (cfg (.scan p) (word mask) saved w i out)
        (cfg .restore [] ((word mask).reverse++saved) w (i+mask.length)
          (pushRows (maskedRows p w i mask) out)) := by
  induction mask generalizing i saved out with
  | nil =>
    cases h : p.extra
    · refine ⟨1,by simp,?_⟩
      have E := scan_end p saved w i out
      simp only [h,Bool.false_eq_true,ite_false] at E
      simpa [word,maskedRows,h,pushRows_nil] using Steps.cons E (Steps.nil _)
    · have E := scan_end p saved w i out
      simp only [h,ite_true] at E
      have F := Steps.cons E (emit_framed p true [] saved w i out)
      have G := F.thenDo (Steps.cons (after_extra p saved w i (.fence::(word (row p w i)).reverse++out)) (Steps.nil _))
      refine ⟨2*w+2*i+8,by simp,?_⟩
      simpa [word,maskedRows,h,pushRows_cons,pushRows_nil,Nat.add_assoc] using G
  | cons b bs ih =>
    by_cases h : selected p.mode b = true
    · let out' := .fence::(word (row p w i)).reverse++out
      have E := Steps.cons (scan_keep p b (word bs) saved w i out h)
        (emit_framed p false (word bs) (bit b::saved) w i out)
      have F := E.thenDo (Steps.cons (after_emit p (word bs) (bit b::saved) w i out') (Steps.nil _))
      obtain ⟨t,ht,H⟩ := ih (bit b::saved) (i+1) out'
      have G := F.thenDo H
      refine ⟨2*w+2*i+8+t,?_,?_⟩
      · simp only [List.length_cons]
        have e : i+1+bs.length = i+(bs.length+1) := by omega
        rw [e] at ht
        rw [Nat.add_mul,Nat.one_mul]
        omega
      · convert G using 1 <;>
          simp [word,maskedRows,h,pushRows_cons,List.reverse_cons,List.append_assoc,out',
            Nat.add_left_comm,Nat.add_comm]
    · have hf : selected p.mode b = false := Bool.eq_false_iff.mpr h
      obtain ⟨t,ht,H⟩ := ih (bit b::saved) (i+1) out
      have G := Steps.cons (scan_skip p b (word bs) saved w i out hf) H
      refine ⟨t+1,?_,?_⟩
      · simp only [List.length_cons]
        have e : i+1+bs.length = i+(bs.length+1) := by omega
        rw [e] at ht
        rw [Nat.add_mul,Nat.one_mul]
        omega
      · simpa [word,maskedRows,hf,List.reverse_cons,List.append_assoc,
          Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using G

theorem restore_run (mask : List Sym) (saved : List Bool) (w i : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (saved.length+1) (cfg .restore mask (word saved) w i out)
      (cfg .clearIndex ((word saved).reverse++mask) [] w i out) := by
  induction saved generalizing mask with
  | nil => simpa [word] using Steps.cons (restore_end mask w i out) (Steps.nil _)
  | cons b bs ih =>
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (restore_one mask (word bs) b w i out) (ih (bit b::mask))

theorem clear_run (mask : List Sym) (w i : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (i+1) (cfg .clearIndex mask [] w i out)
      (cfg .done mask [] w 0 out) := by
  induction i with
  | zero => exact Steps.cons (clear_end mask w out) (Steps.nil _)
  | succ i ih => exact Steps.cons (clear_one mask w i out) ih

/-- Entire pass, mask restored, wire preserved, index and scratch cleared. -/
theorem pass_run (p : Pass) (mask : List Bool) (w : Nat) (out : List Sym) :
    ∃ t ≤ (mask.length+1)*(2*w+2*mask.length+8)+2*(mask.length+1),
      Steps (Turing.TM2.step program) t (cfg (.scan p) (word mask) [] w 0 out)
        (cfg .done (word mask) [] w 0 (pushRows (maskedRows p w 0 mask) out)) := by
  obtain ⟨t,ht,H⟩ := scan_loop p mask [] w 0 out
  simp only [Nat.zero_add,List.append_nil] at H ht
  have E := restore_run [] mask.reverse w mask.length (pushRows (maskedRows p w 0 mask) out)
  rw [RecordLookupTM2.word_reverse,List.reverse_reverse,List.append_nil] at E
  simp only [List.length_reverse] at E
  have F := (H.thenDo E).thenDo (clear_run (word mask) w mask.length (pushRows (maskedRows p w 0 mask) out))
  exact ⟨_,by omega,F⟩

#print axioms pass_run
end ViramelisII.RangeEmitTM2
