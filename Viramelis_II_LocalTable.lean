module
public import Viramelis_II_CheckMachine

@[expose] public section
namespace ViramelisII.LocalTable
open Controller
open FieldMachine (Sym Dir Tape)

abbrev Heads := Slot → Sym

structure Act where
  write : Option Sym
  move : Dir
  deriving DecidableEq, Repr

def idle : Act := ⟨none,.stay⟩
def moving (d : Dir) : Act := ⟨none,d⟩

abbrev Acts := Slot → Act

def still : Acts := fun _ => idle

def one (i : Slot) (a : Act) : Acts :=
  fun k => if k = i then a else idle

def two (i j : Slot) (a b : Act) : Acts :=
  fun k => if k = j then b else if k = i then a else idle

def applyAct (a : Act) (t : Tape) : Tape :=
  ((a.write.map t.write).getD t).move a.move

def applyActs (a : Acts) (g : Memory) : Memory :=
  fun i => applyAct (a i) (g i)

def heads (g : Memory) : Heads := fun i => (g i).head

@[simp] theorem apply_idle (t : Tape) : applyAct idle t = t := rfl
@[simp] theorem apply_move (d : Dir) (t : Tape) : applyAct (moving d) t = t.move d := rfl

@[simp] theorem apply_still (g : Memory) : applyActs still g = g := by
  funext k
  simp [applyActs,still]

theorem apply_one (i : Slot) (a : Act) (g : Memory) :
    applyActs (one i a) g = put g i (applyAct a (g i)) := by
  funext k
  by_cases e : k = i <;> simp [applyActs,one,put,e]

theorem apply_two (i j : Slot) (a b : Act) (g : Memory) :
    applyActs (two i j a b) g = put2 g i j (applyAct a (g i)) (applyAct b (g j)) := by
  funext k
  by_cases e : k = j
  · subst k; simp [applyActs,two,put2,put]
  · by_cases e' : k = i
    · subst k; simp [applyActs,two,put2,put,e]
    · simp [applyActs,two,put2,put,e,e']

abbrev LocalResult (P : Type) := Option (P × Acts)

def go {P : Type} (p : P) : LocalResult P := some (p,still)
def go1 {P : Type} (p : P) (i : Slot) (a : Act) : LocalResult P := some (p,one i a)
def go2 {P : Type} (p : P) (i j : Slot) (a b : Act) : LocalResult P := some (p,two i j a b)

def lift {P Q : Type} (f : P → Q) (r : LocalResult P) : LocalResult Q :=
  r.map fun (p,a) => (f p,a)

def realize {P C : Type} (mk : P → Memory → C) (g : Memory) (r : LocalResult P) : Option C :=
  r.map fun (p,a) => mk p (applyActs a g)

theorem realize_lift {P Q C : Type} (mk : Q → Memory → C) (f : P → Q) (g : Memory)
    (r : LocalResult P) :
    realize mk g (lift f r) = realize (fun p G => mk (f p) G) g r := by
  cases r <;> rfl

@[simp] theorem realize_go {P C : Type} (mk : P → Memory → C) (g : Memory) (p : P) :
    realize mk g (go p) = some (mk p g) := by simp [realize,go]

@[simp] theorem realize_go1 {P C : Type} (mk : P → Memory → C) (g : Memory) (p : P) (i : Slot) (a : Act) :
    realize mk g (go1 p i a) = some (mk p (put g i (applyAct a (g i)))) := by
  simp [realize,go1,apply_one]

@[simp] theorem realize_go2 {P C : Type} (mk : P → Memory → C) (g : Memory) (p : P) (i j : Slot) (a b : Act) :
    realize mk g (go2 p i j a b) = some (mk p (put2 g i j (applyAct a (g i)) (applyAct b (g j)))) := by
  simp [realize,go2,apply_two]

theorem map_realize {P C D : Type} (mk : P → Memory → C) (f : C → D) (g : Memory)
    (r : LocalResult P) :
    (realize mk g r).map f = realize (fun p G => f (mk p G)) g r := by
  cases r <;> rfl

/-- Controller instructions are selected from only the current control and
the eleven currently scanned symbols. No tape contents are accessible here. -/
def ctrl {PC : Type} (code : PC → Node PC) (q : Ctrl PC) (H : Heads) : LocalResult (Ctrl PC) :=
  match q with
  | .halted _ => none
  | .ready p =>
    match code p with
    | .halt v => go (.halted v)
    | .call op t f => go (.active op t f (start op))
  | .active op t f q =>
    match op,q with
    | .load i j,.load q =>
      match FieldMachine.transition q (H i) (H j) with
      | some a => go2 (.active op t f (.load a.next)) i j
          (moving a.inputMove) ⟨a.writeWork,a.workMove⟩
      | none => go (.ready (if q == .yes then t else f))
    | .query i j _,.query q =>
      match QueryMachine.transition q (H i) (H j) with
      | some (r,d) => go2 (.active op t f (.query r)) i j (moving d) (moving d)
      | none => go (.ready (if (match q with | .stop v => v | _ => false) then t else f))
    | .erase i,.erase q =>
      match ClearMachine.table q (H i) with
      | some (r,w,d) => go1 (.active op t f (.erase r)) i ⟨w,d⟩
      | none => go (.ready t)
    | _,_ => go (.halted false)

theorem ctrl_agrees {PC : Type} (code : PC → Node PC) (q : Ctrl PC) (g : Memory) :
    realize Config.mk g (ctrl code q (heads g)) = step code ⟨q,g⟩ := by
  cases q with
  | halted v => rfl
  | ready p => cases e : code p <;> simp [ctrl,step,e]
  | active op t f q =>
    cases op with
    | load i j =>
      cases q with
      | load q =>
        cases e : FieldMachine.transition q (g i).head (g j).head with
        | none => simp [ctrl,step,FieldMachine.step,heads,e,finish]
        | some a =>
          cases a with
          | mk n d w d' =>
            cases w <;> simp [ctrl,step,FieldMachine.step,heads,e,applyAct,moving]
      | _ => simp [ctrl,step]
    | query i j m =>
      cases q with
      | query q =>
        cases e : QueryMachine.transition q (g i).head (g j).head with
        | none => simp [ctrl,step,QueryMachine.step,heads,e,finish]
                  cases q <;> rfl
        | some a =>
          rcases a with ⟨r,d⟩
          simp [ctrl,step,QueryMachine.step,heads,e]
      | _ => simp [ctrl,step]
    | erase i =>
      cases q with
      | erase q =>
        cases e : ClearMachine.table q (g i).head with
        | none => simp [ctrl,step,ClearMachine.step,heads,e,finish]
        | some a =>
          rcases a with ⟨r,w,d⟩
          simp [ctrl,step,ClearMachine.step,heads,e,applyAct]
      | _ => simp [ctrl,step]

def flag (q : FlagLoop.Phase) (H : Heads) : LocalResult FlagLoop.Phase :=
  match q with
  | .count acc =>
    match H .count with
    | .one => go1 (.pair acc (.ready .loadA)) .count (moving .right)
    | .blank => go (.done acc)
    | _ => go .malformed
  | .pair acc (.ready (.done v)) => go (.count (acc && v))
  | .pair _ (.ready .malformed) => go .malformed
  | .pair acc q => lift (FlagLoop.Phase.pair acc) (ctrl flagCode q H)
  | .done _ | .malformed => none

def header (q : Header.Phase) (H : Heads) : LocalResult Header.Phase :=
  match q with
  | .head (.ready .ready) => go (.flags (.count true))
  | .head (.ready .malformed) => go .malformed
  | .head q => lift Header.Phase.head (ctrl Header.code q H)
  | .flags q => lift Header.Phase.flags (flag q H)
  | .malformed => none

def single (q : RowSingle.Phase) (H : Heads) : LocalResult RowSingle.Phase :=
  match q with
  | .read (.ready .ready) => go .basis
  | .read (.ready .malformed) => go .malformed
  | .read q => lift RowSingle.Phase.read (ctrl RowRead.code q H)
  | .basis =>
    match H .basis with
    | .blank => go (.core (.ready (.rangeA false)))
    | .one => go1 .basisNext .basis (moving .right)
    | _ => go .malformed
  | .basisNext =>
    match H .basis with
    | .blank => go1 (.core (.ready (.rangeA true))) .basis (moving .left)
    | _ => go .malformed
  | .core (.ready (.done v)) => go (.done v)
  | .core (.ready .malformed) => go .malformed
  | .core q => lift RowSingle.Phase.core (ctrl RowCore.code q H)
  | .done _ | .malformed => none

def rows (q : RowLoop.Phase) (H : Heads) : LocalResult RowLoop.Phase :=
  match q with
  | .next acc =>
    if H .input = .blank then go (.done acc)
    else go (.row acc (.read (.ready .a)))
  | .row acc (.done v) => go (.next (acc || v))
  | .row _ .malformed => go .malformed
  | .row acc q => lift (RowLoop.Phase.row acc) (single q H)
  | .done _ | .malformed => none

def witness (q : WitnessFinal.Phase) (H : Heads) : LocalResult WitnessFinal.Phase :=
  match q with
  | .query (.ready .scan) => go .scan
  | .query (.ready .doneFalse) => go (.done false)
  | .query q => lift WitnessFinal.Phase.query (ctrl WitnessFinal.code q H)
  | .scan =>
    match H .h with
    | .one => go (.done true)
    | .zero => go1 .scan .h (moving .right)
    | _ => go (.done false)
  | .done _ => none

def table (q : CheckMachine.Phase) (H : Heads) : LocalResult CheckMachine.Phase :=
  match q with
  | .header .malformed | .header (.flags .malformed) => go (.done true)
  | .header (.flags (.done f)) => go (.rows f (.next false))
  | .header q => lift CheckMachine.Phase.header (header q H)
  | .rows _ .malformed => go (.done true)
  | .rows f (.done b) => go (.witness (.query (.ready (.lengthU (f && !b)))))
  | .rows f q => lift (CheckMachine.Phase.rows f) (rows q H)
  | .witness (.done v) => go (.done v)
  | .witness q => lift CheckMachine.Phase.witness (witness q H)
  | .done _ => none

theorem realize_tag {P Q C D : Type} (src : P → Memory → C) (dst : Q → Memory → D)
    (tag : P → Q) (wrap : C → D)
    (compat : ∀ p G, wrap (src p G) = dst (tag p) G)
    (g : Memory) (r : LocalResult P) :
    realize dst g (lift tag r) = (realize src g r).map wrap := by
  cases r with
  | none => rfl
  | some z =>
    rcases z with ⟨p,a⟩
    simp [realize,lift,compat]

theorem ctrl_lift {PC Q D : Type} (code : PC → Node PC) (q : Ctrl PC) (g : Memory)
    (dst : Q → Memory → D) (tag : Ctrl PC → Q) (wrap : Config PC → D)
    (compat : ∀ p G, wrap ⟨p,G⟩ = dst (tag p) G) :
    realize dst g (lift tag (ctrl code q (heads g))) = (step code ⟨q,g⟩).map wrap := by
  rw [realize_tag Config.mk dst tag wrap compat,ctrl_agrees]

theorem flag_agrees (q : FlagLoop.Phase) (g : Memory) :
    realize FlagLoop.Cfg.mk g (flag q (heads g)) = FlagLoop.transition ⟨q,g⟩ := by
  cases q with
  | count a =>
    cases e : (g .count).head <;> simp [flag,FlagLoop.transition,heads,e,FlagLoop.inPair,flagState]
  | pair a q =>
    have h := ctrl_lift flagCode q g FlagLoop.Cfg.mk (FlagLoop.Phase.pair a) (FlagLoop.inPair a) (by intros; rfl)
    cases q with
    | halted v => exact h
    | active op t f l => exact h
    | ready p =>
      cases p <;> first | rfl | exact h
  | done _ | malformed => rfl

theorem header_agrees (q : Header.Phase) (g : Memory) :
    realize Header.Cfg.mk g (header q (heads g)) = Header.transition ⟨q,g⟩ := by
  cases q with
  | malformed => rfl
  | flags q =>
    have h := realize_tag FlagLoop.Cfg.mk Header.Cfg.mk Header.Phase.flags Header.flagCfg
      (by intros; rfl) g (flag q (heads g))
    rw [flag_agrees] at h
    exact h
  | head q =>
    have h := ctrl_lift Header.code q g Header.Cfg.mk Header.Phase.head Header.headCfg (by intros; rfl)
    cases q with
    | active op t f l => exact h
    | halted v => exact h
    | ready p => cases p <;> first | rfl | exact h

theorem single_agrees (q : RowSingle.Phase) (g : Memory) :
    realize RowSingle.Cfg.mk g (single q (heads g)) = RowSingle.transition ⟨q,g⟩ := by
  cases q with
  | basis =>
    cases e : (g .basis).head <;> simp [single,RowSingle.transition,heads,e,RowSingle.coreCfg,RowCore.state]
  | basisNext =>
    cases e : (g .basis).head <;> simp [single,RowSingle.transition,heads,e,RowSingle.coreCfg,RowCore.state]
  | read q =>
    have h := ctrl_lift RowRead.code q g RowSingle.Cfg.mk RowSingle.Phase.read RowSingle.readCfg (by intros; rfl)
    cases q with
    | active op t f l => exact h
    | halted v => exact h
    | ready p => cases p <;> first | rfl | exact h
  | core q =>
    have h := ctrl_lift RowCore.code q g RowSingle.Cfg.mk RowSingle.Phase.core RowSingle.coreCfg (by intros; rfl)
    cases q with
    | active op t f l => exact h
    | halted v => exact h
    | ready p => cases p <;> first | rfl | exact h
  | malformed | done _ => rfl

theorem rows_agrees (q : RowLoop.Phase) (g : Memory) :
    realize RowLoop.Cfg.mk g (rows q (heads g)) = RowLoop.transition ⟨q,g⟩ := by
  cases q with
  | next a =>
    cases e : (g .input).head <;> simp [rows,RowLoop.transition,heads,e,RowLoop.inRow,RowLoop.startRow,RowSingle.readCfg,RowRead.state]
  | row a q =>
    have h := realize_tag RowSingle.Cfg.mk RowLoop.Cfg.mk (RowLoop.Phase.row a) (RowLoop.inRow a)
      (by intros; rfl) g (single q (heads g))
    rw [single_agrees] at h
    cases q <;> first | rfl | exact h
  | malformed | done _ => rfl

theorem witness_agrees (q : WitnessFinal.Phase) (g : Memory) :
    realize WitnessFinal.Cfg.mk g (witness q (heads g)) = WitnessFinal.transition ⟨q,g⟩ := by
  cases q with
  | scan =>
    cases e : (g .h).head <;> simp [witness,WitnessFinal.transition,heads,e]
  | query q =>
    have h := ctrl_lift WitnessFinal.code q g WitnessFinal.Cfg.mk WitnessFinal.Phase.query
      WitnessFinal.embed (by intros; rfl)
    cases q with
    | active op t f l => exact h
    | halted v => exact h
    | ready p => cases p <;> first | rfl | exact h
  | done _ => rfl

/-- A proof that the original machine's complete one-step rule factors
through a finite vector of scanned symbols and a vector of local actions.
The statement holds on every configuration, not merely reachable traces. -/
theorem table_agrees (q : CheckMachine.Phase) (g : Memory) :
    realize CheckMachine.Cfg.mk g (table q (heads g)) = CheckMachine.transition ⟨q,g⟩ := by
  cases q with
  | header q =>
    have h := realize_tag Header.Cfg.mk CheckMachine.Cfg.mk CheckMachine.Phase.header CheckMachine.headCfg
      (by intros; rfl) g (header q (heads g))
    rw [header_agrees] at h
    cases q with
    | malformed => rfl
    | head p => exact h
    | flags q => cases q <;> first | rfl | exact h
  | rows f q =>
    have h := realize_tag RowLoop.Cfg.mk CheckMachine.Cfg.mk (CheckMachine.Phase.rows f) (CheckMachine.rowsCfg f)
      (by intros; rfl) g (rows q (heads g))
    rw [rows_agrees] at h
    cases q <;> first | rfl | exact h
  | witness q =>
    have h := realize_tag WitnessFinal.Cfg.mk CheckMachine.Cfg.mk CheckMachine.Phase.witness CheckMachine.witCfg
      (by intros; rfl) g (witness q (heads g))
    rw [witness_agrees] at h
    cases q <;> first | rfl | exact h
  | done _ => rfl

#print axioms ctrl_agrees
#print axioms table_agrees
end ViramelisII.LocalTable
