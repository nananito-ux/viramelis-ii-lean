module
public import Viramelis_II_PathEmitSpec

@[expose] public section
namespace ViramelisII.PathEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars word)
open RangeEmitTM2 (Idx Pass frame pushRows maskedRows)
open PathEmitSpec
open RecordEncoding

inductive Stage | terminal | middle | extra | left | direct | cross | right
noncomputable instance : Fintype Stage := derive_fintype% Stage
def pass : Stage → Pass
  | .terminal => terminalPass
  | .middle => middlePass
  | .extra => extraPass
  | .left => leftPass
  | .direct => directPass
  | .cross => crossPass
  | .right => rightPass
def next : Stage → Option Stage
  | .terminal => some .middle
  | .middle => some .extra
  | .extra => none
  | .left => some .direct
  | .direct => some .cross
  | .cross => some .right
  | .right => none

inductive Label
  | run (s : Stage) (q : RangeEmitTM2.Label)
  | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))

def liftStmt (s : Stage) : RangeEmitTM2.Stmt → Stmt
  | .push k f t => .push k f (liftStmt s t)
  | .peek k f t => .peek k f (liftStmt s t)
  | .pop k f t => .pop k f (liftStmt s t)
  | .load f t => .load f (liftStmt s t)
  | .branch f t u => .branch f (liftStmt s t) (liftStmt s u)
  | .goto f => .goto fun v => .run s (f v)
  | .halt => .halt

def after (s : Stage) : Label := (next s).elim .done fun t => .run t (.scan (pass t))
def program : Label → Stmt
  | .run s .done => jump (after s)
  | .run s q => liftStmt s (RangeEmitTM2.program q)
  | .done => .halt

def embed (s : Stage) (c : RangeEmitTM2.Cfg) : Cfg := ⟨c.l.map (Label.run s),c.var,c.stk⟩
def cfg (q : Label) (mask : List Sym) (w : Nat) (out : List Sym) : Cfg :=
    ⟨some q,blankVars,frame mask [] (RecordEmitTM2.mem w 0 0 out)⟩

theorem lift_aux (s : Stage) (t : RangeEmitTM2.Stmt) (v : Vars) (S : Idx → List Sym) :
    Turing.TM2.stepAux (liftStmt s t) v S = embed s (Turing.TM2.stepAux t v S) := by
  induction t generalizing v S with
  | push k f t ih => simp [liftStmt,ih]
  | peek k f t ih => simp [liftStmt,ih]
  | pop k f t ih => simp [liftStmt,ih]
  | load f t ih => simp [liftStmt,ih]
  | branch f t u ih1 ih2 => cases e : f v <;> simp [liftStmt,e,ih1,ih2]
  | goto f => rfl
  | halt => rfl

theorem halt_preserved {a b : RangeEmitTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RangeEmitTM2.program) t a b) (h : a.l = none) : b.l = none := by
  cases tr with
  | nil => exact h
  | cons e _ =>
    rcases a with ⟨l,v,S⟩
    simp at h
    subst l
    simp at e

theorem lift_trace (s : Stage) {a b : RangeEmitTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step RangeEmitTM2.program) t a b) (endLabel : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed s a) (embed s b) := by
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
      | scan p =>
        have hb : b = Turing.TM2.stepAux (RangeEmitTM2.program (.scan p)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | run p last q =>
        have hb : b = Turing.TM2.stepAux (RangeEmitTM2.program (.run p last q)) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | restore =>
        have hb : b = Turing.TM2.stepAux (RangeEmitTM2.program .restore) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]
      | clearIndex =>
        have hb : b = Turing.TM2.stepAux (RangeEmitTM2.program .clearIndex) v S := (Option.some.inj e).symm
        subst b; simp [embed,program,lift_aux]

def passBound (w n : Nat) : Nat := (n+1)*(2*w+2*n+8)+2*(n+1)

theorem stage_end (s : Stage) (mask : List Sym) (w : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.run s .done) mask w out) =
      some (cfg (after s) mask w out) := by simp [program,cfg,jump]

theorem stage_run (s : Stage) (mask : List Bool) (w : Nat) (out : List Sym) :
    ∃ t ≤ passBound w mask.length+1,
      Steps (Turing.TM2.step program) t (cfg (.run s (.scan (pass s))) (word mask) w out)
        (cfg (after s) (word mask) w (pushRows (maskedRows (pass s) w 0 mask) out)) := by
  obtain ⟨t,ht,H⟩ := RangeEmitTM2.pass_run (pass s) mask w out
  have E := lift_trace s H rfl
  have F := E.thenDo (Steps.cons (stage_end s (word mask) w (pushRows (maskedRows (pass s) w 0 mask) out)) (Steps.nil _))
  exact ⟨t+1,by unfold passBound; omega,F⟩

theorem pushRows_append (xs ys : List (List Bool)) (out : List Sym) :
    pushRows ys (pushRows xs out) = pushRows (xs++ys) out := by
  simp [pushRows,RecordUniqueTM2.records_append,List.reverse_append,List.append_assoc]

/-- Three passes generate all local vertices in exact original order into
the reverse accumulator, with mask restored and all counters cleared. -/
theorem vertices_run (w : Nat) (mask : List Bool) (out : List Sym) :
    ∃ t ≤ 3*(passBound w mask.length+1),
      Steps (Turing.TM2.step program) t (cfg (.run .terminal (.scan terminalPass)) (word mask) w out)
        (cfg .done (word mask) w (pushRows ((PathShade.vertices w mask).map (key vertexFields)) out)) := by
  obtain ⟨a,ha,A⟩ := stage_run .terminal mask w out
  obtain ⟨b,hb,B⟩ := stage_run .middle mask w (pushRows (maskedRows terminalPass w 0 mask) out)
  obtain ⟨c,hc,C⟩ := stage_run .extra mask w (pushRows (maskedRows middlePass w 0 mask)
    (pushRows (maskedRows terminalPass w 0 mask) out))
  have D := (A.thenDo B).thenDo C
  simp only [pass,after,next,Option.elim_none,pushRows_append,vertex_rows] at D
  exact ⟨a+b+c,by omega,D⟩

/-- Four passes generate the original flag record order. -/
theorem flags_run (w : Nat) (mask : List Bool) (out : List Sym) :
    ∃ t ≤ 4*(passBound w mask.length+1),
      Steps (Turing.TM2.step program) t (cfg (.run .left (.scan leftPass)) (word mask) w out)
        (cfg .done (word mask) w (pushRows ((PathShade.flags w mask).map (key flagFields)) out)) := by
  obtain ⟨a,ha,A⟩ := stage_run .left mask w out
  obtain ⟨b,hb,B⟩ := stage_run .direct mask w (pushRows (maskedRows leftPass w 0 mask) out)
  obtain ⟨c,hc,C⟩ := stage_run .cross mask w (pushRows (maskedRows directPass w 0 mask)
    (pushRows (maskedRows leftPass w 0 mask) out))
  obtain ⟨d,hd,D⟩ := stage_run .right mask w (pushRows (maskedRows crossPass w 0 mask)
    (pushRows (maskedRows directPass w 0 mask) (pushRows (maskedRows leftPass w 0 mask) out)))
  have E := ((A.thenDo B).thenDo C).thenDo D
  simp only [pass,after,next,Option.elim_none,pushRows_append,flag_rows] at E
  exact ⟨a+b+c+d,by omega,E⟩

#print axioms vertices_run
#print axioms flags_run
end ViramelisII.PathEmitTM2
