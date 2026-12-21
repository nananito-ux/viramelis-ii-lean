module
public import Viramelis_II_SourceGateTM2

@[expose] public section
namespace ViramelisII.SourceLoopTM2
open FieldMachine (Sym)
open TM2Bridge (Idx Vars blankVars Stacks setTemp setHead bitSym)
open Controller (Slot Steps)
open Turing.TM2.Stmt
open BitLanguage SourceValidate

inductive Label
  | start (check : Bool)
  | headN (check : Bool)
  | headJ
  | headOut
  | gate (q : SourceGateTM2.Label)
  | moveOut
  | outCmp (q : SourceCompareTM2.Label)
  | verdict (ok : Bool)
  | drain (ok : Bool)
  | clean (q : TM2Bridge.Label)

noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def liveStack := SourceCompareTM2.liveStack
def outStack : Idx := .tape .root true

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))

def one (v : Vars) : Bool := decide (v.temp = Sym.one)
def zero (v : Vars) : Bool := decide (v.temp = Sym.zero)
def blank (v : Vars) : Bool := decide (v.temp = Sym.blank)

/-- Reusable label-only embedding of a finite stack statement. -/
def liftStmt {L : Type} (f : L → Label) :
    Turing.TM2.Stmt (fun _ : Idx => Sym) L Vars → Stmt
  | .push k a t => .push k a (liftStmt f t)
  | .peek k a t => .peek k a (liftStmt f t)
  | .pop k a t => .pop k a (liftStmt f t)
  | .load a t => .load a (liftStmt f t)
  | .branch a t u => .branch a (liftStmt f t) (liftStmt f u)
  | .goto a => .goto (fun v => f (a v))
  | .halt => .halt

def headerRead (inc next : Stmt) : Stmt :=
  pop .io setTemp (branch one inc (branch zero next (jump (.verdict false))))

def program : Label → Stmt
  | .start check => push liveStack (fun _ => .one) (push liveStack (fun _ => .one)
      (if check then jump (.headN check) else push liveStack (fun _ => .one) (jump (.headN check))))
  | .headN check => headerRead
      (if check then jump (.verdict false) else push liveStack (fun _ => .one) (jump (.headN false)))
      (jump .headJ)
  | .headJ => headerRead (push liveStack (fun _ => .one) (jump .headJ)) (jump .headOut)
  | .headOut => headerRead (push outStack (fun _ => .one) (jump .headOut)) (jump (.gate .ready))
  | .gate .ready => peek .io setTemp (branch blank
      (push .io (fun _ => .zero) (jump .moveOut))
      (jump (.gate (.run .first .compare))))
  | .gate .reject => jump (.verdict false)
  | .gate q => liftStmt Label.gate (SourceGateTM2.program q)
  | .moveOut => peek outStack setTemp (branch blank
      (jump (.outCmp .compare)) (pop outStack setTemp (push .io (fun _ => .one) (jump .moveOut))))
  | .outCmp (.done ok) => jump (.verdict ok)
  | .outCmp q => liftStmt Label.outCmp (SourceCompareTM2.program q)
  | .verdict ok => jump (.drain ok)
  | .drain ok => peek .io TM2Bridge.markPresent (branch one
      (pop .io setTemp (jump (.drain ok))) (jump (.clean (.clean 0 ok))))
  | .clean q => liftStmt Label.clean (TM2Bridge.program q)

def embed {L : Type} (f : L → Label) (c : Turing.TM2.Cfg (fun _ : Idx => Sym) L Vars) : Cfg :=
    ⟨c.l.map f,c.var,c.stk⟩

theorem lift_aux {L : Type} (f : L → Label) (t : Turing.TM2.Stmt (fun _ : Idx => Sym) L Vars)
    (v : Vars) (S : Stacks) :
    Turing.TM2.stepAux (liftStmt f t) v S = embed f (Turing.TM2.stepAux t v S) := by
  induction t generalizing v S with
  | push k a t ih => simp [liftStmt,ih]
  | peek k a t ih => simp [liftStmt,ih]
  | pop k a t ih => simp [liftStmt,ih]
  | load a t ih => simp [liftStmt,ih]
  | branch a t u ih1 ih2 => cases e : a v <;> simp [liftStmt,e,ih1,ih2]
  | goto a => rfl
  | halt => rfl

theorem halted_preserved {L : Type} {P : L → Turing.TM2.Stmt (fun _ : Idx => Sym) L Vars}
    {a b : Turing.TM2.Cfg (fun _ : Idx => Sym) L Vars} {t : Nat}
    (tr : Steps (Turing.TM2.step P) t a b) (e : a.l = none) :
    b.l = none := by
  cases tr with
  | nil => exact e
  | cons h _ =>
    rcases a with ⟨l,v,S⟩
    simp at e
    subst l
    simp at h

theorem lift_trace_active {L : Type}
    (P : L → Turing.TM2.Stmt (fun _ : Idx => Sym) L Vars) (f : L → Label)
    (agrees : ∀ q, P q ≠ .halt → program (f q) = liftStmt f (P q))
    {a b : Turing.TM2.Cfg (fun _ : Idx => Sym) L Vars} {t : Nat}
    (tr : Steps (Turing.TM2.step P) t a b) (endLabel : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed f a) (embed f b) := by
  induction tr with
  | nil => exact .nil _
  | @cons n a b c e tail ih =>
    refine .cons ?_ (ih endLabel)
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp at e
    | some l =>
      have hb : b = Turing.TM2.stepAux (P l) v S := (Option.some.inj e).symm
      by_cases hh : P l = .halt
      · have bl : b.l = none := by rw [hb,hh]; rfl
        have cl := halted_preserved tail bl
        simp [cl] at endLabel
      · subst b
        simp [embed,agrees l hh,lift_aux]

theorem lift_gate {a b : SourceGateTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step SourceGateTM2.program) t a b) (e : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed Label.gate a) (embed Label.gate b) := by
  apply lift_trace_active SourceGateTM2.program Label.gate _ tr e
  intro q h
  cases q with
  | ready => exact False.elim (h rfl)
  | reject => exact False.elim (h rfl)
  | run p q => rfl

theorem lift_out {a b : SourceCompareTM2.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step SourceCompareTM2.program) t a b) (e : b.l.isSome = true) :
    Steps (Turing.TM2.step program) t (embed Label.outCmp a) (embed Label.outCmp b) := by
  apply lift_trace_active SourceCompareTM2.program Label.outCmp _ tr e
  intro q h
  cases q with
  | done b => exact False.elim (h rfl)
  | _ => rfl

theorem lift_clean {a b : TM2Bridge.Cfg} {t : Nat}
    (tr : Steps (Turing.TM2.step TM2Bridge.program) t a b) :
    Steps (Turing.TM2.step program) t (embed Label.clean a) (embed Label.clean b) := by
  induction tr with
  | nil => exact .nil _
  | @cons n a b c e tail ih =>
    refine .cons ?_ ih
    rcases a with ⟨l,v,S⟩
    cases l with
    | none => simp at e
    | some l =>
      have hb : b = Turing.TM2.stepAux (TM2Bridge.program l) v S := (Option.some.inj e).symm
      subst b
      simp [embed,program,lift_aux]

def frameOut (out : Nat) : Stacks := fun i =>
  if i = outStack then List.replicate out .one else []

def mem (tail : List Sym) (live out : Nat) : Stacks :=
  SourceGateTM2.gateMem tail live (frameOut out)

def cfg (q : Label) (tail : List Sym) (live out : Nat) : Cfg :=
    ⟨some q,blankVars,mem tail live out⟩

theorem mem_io (tail : List Sym) (live out : Nat) : mem tail live out .io = tail := rfl
theorem mem_live (tail : List Sym) (live out : Nat) :
    mem tail live out liveStack = List.replicate live .one := rfl
theorem mem_out (tail : List Sym) (live out : Nat) :
    mem tail live out outStack = List.replicate out .one := rfl

theorem mem_update_io (tail next : List Sym) (live out : Nat) :
    Function.update (mem tail live out) .io next = mem next live out := by
  funext k
  cases k with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem mem_update_live (tail : List Sym) (live next out : Nat) :
    Function.update (mem tail live out) liveStack (List.replicate next .one) =
      mem tail next out := by
  funext k
  cases k with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem mem_update_out (tail : List Sym) (live out next : Nat) :
    Function.update (mem tail live out) outStack (List.replicate next .one) =
      mem tail live next := by
  funext k
  cases k with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem mem_bound (tail : List Sym) (live out B : Nat)
    (h₁ : tail.length ≤ B) (h₂ : live ≤ B) (h₃ : out ≤ B) :
    ∀ i, (mem tail live out i).length ≤ B := by
  intro i
  cases i with
  | io => exact h₁
  | tape j side =>
    cases j <;> cases side <;> simp [mem,SourceGateTM2.gateMem,SourceCompareTM2.overlay,
      SourceCompareTM2.mem,SourceCompareTM2.allowed,frameOut,outStack,SourceCompareTM2.liveStack,
      SourceCompareTM2.scratchStack] <;> omega

theorem gate_embed_cfg (p : SourceGateTM2.Position) (q : SourceCompareTM2.Label)
    (tail : List Sym) (live out : Nat) :
    embed Label.gate (SourceGateTM2.cfg p q tail live (frameOut out)) =
      cfg (.gate (.run p q)) tail live out := rfl

theorem gate_embed_final (q : SourceGateTM2.Label) (tail : List Sym) (live out : Nat) :
    embed Label.gate (SourceGateTM2.finalCfg q tail live (frameOut out)) =
      cfg (.gate q) tail live out := rfl

theorem gate_begin (x : Sym) (tail : List Sym) (live out : Nat) (hx : x ≠ .blank) :
    Turing.TM2.step program (cfg (.gate .ready) (x::tail) live out) =
      some (cfg (.gate (.run .first .compare)) (x::tail) live out) := by
  simp [program,cfg,mem_io,blank,setTemp,hx,jump]

theorem gate_reject_done (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg (.gate .reject) tail live out) =
      some (cfg (.verdict false) tail live out) := rfl

theorem gate_empty (live out : Nat) :
    Turing.TM2.step program (cfg (.gate .ready) [] live out) =
      some (cfg .moveOut [.zero] live out) := by
  simp [program,cfg,blank,setTemp,jump,mem_io,mem_update_io]

theorem moveOut_one (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg .moveOut tail live (out+1)) =
      some (cfg .moveOut (.one::tail) live out) := by
  simp [program,cfg,blank,setTemp,jump,mem_out,mem_io,mem_update_out,mem_update_io,List.replicate_succ]

theorem moveOut_zero (tail : List Sym) (live : Nat) :
    Turing.TM2.step program (cfg .moveOut tail live 0) =
      some (cfg (.outCmp .compare) tail live 0) := by
  simp [program,cfg,blank,setTemp,jump,mem_out]

theorem moveOut_run (out live : Nat) (tail : List Sym) :
    Steps (Turing.TM2.step program) (out+1)
      (cfg .moveOut tail live out)
      (cfg (.outCmp .compare) (List.replicate out .one ++ tail) live 0) := by
  induction out generalizing tail with
  | zero => exact .cons (moveOut_zero tail live) (.nil _)
  | succ out ih =>
    have p := Steps.cons (moveOut_one tail live out) (ih (.one::tail))
    simpa [List.replicate_succ',List.append_assoc] using p

theorem out_embed_cfg (q : SourceCompareTM2.Label) (tail : List Sym) (live : Nat) :
    embed Label.outCmp (SourceCompareTM2.framed (SourceCompareTM2.cfg q tail live 0) (frameOut 0)) =
      cfg (.outCmp q) tail live 0 := rfl

theorem out_done (b : Bool) (tail : List Sym) (live : Nat) :
    Turing.TM2.step program (cfg (.outCmp (.done b)) tail live 0) =
      some (cfg (.verdict b) tail live 0) := rfl

/-- At end of circuit, check the stored output reference against the final
live-wire count, not the initial header count. -/
theorem finish_output (live out : Nat) :
    ∃ t, Steps (Turing.TM2.step program) t
      (cfg (.gate .ready) [] live out) (cfg (.verdict (decide (out < live))) [] live 0) ∧
      t ≤ 3*out+5 := by
  have move := moveOut_run out live [.zero]
  have z := lift_out (SourceCompareTM2.framed_compareField out live [] (frameOut 0)) rfl
  rw [out_embed_cfg,out_embed_cfg] at z
  have p := Steps.cons (gate_empty live out) (move.thenDo z)
  have path := p.thenDo (.cons (out_done _ [] live) (.nil _))
  refine ⟨_,path,?_⟩
  omega

open SourceGateTM2 (field cost)

def raw (xs : List Nat) (j : Nat) : List Sym :=
  (toBits xs ++ List.replicate j true).map bitSym

theorem raw_cons (x : Nat) (xs : List Nat) (j : Nat) : raw (x::xs) j = field x (raw xs j) := by
  simp [raw,FixStream.toBits_cons,token,SourceGateTM2.field,bitSym,List.map_append,List.map_replicate,List.append_assoc]

theorem raw_nil (j : Nat) : raw [] j = List.replicate j .one := by
  simp [raw,toBits,bitSym,List.map_replicate]

theorem field_length (q : Nat) (tail : List Sym) : (field q tail).length = q+1+tail.length := by
  simp [SourceGateTM2.field]; omega

theorem begin_field (q : Nat) (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg (.gate .ready) (field q tail) live out) =
      some (cfg (.gate (.run .first .compare)) (field q tail) live out) := by
  cases q with
  | zero => exact gate_begin .zero tail live out (by decide)
  | succ q => exact gate_begin .one (field q tail) live out (by decide)

theorem begin_partial (q : Nat) (live out : Nat) :
    Turing.TM2.step program (cfg (.gate .ready) (List.replicate (q+1) .one) live out) =
      some (cfg (.gate (.run .first .compare)) (List.replicate (q+1) .one) live out) :=
  gate_begin .one (List.replicate q .one) live out (by decide)

theorem lift_gate_path {n : Nat} {tail rem : List Sym} {live live' out : Nat} {endQ : SourceGateTM2.Label}
    (p : Steps (Turing.TM2.step SourceGateTM2.program) n
      (SourceGateTM2.cfg .first .compare tail live (frameOut out))
      (SourceGateTM2.finalCfg endQ rem live' (frameOut out))) :
    Steps (Turing.TM2.step program) n
      (cfg (.gate (.run .first .compare)) tail live out) (cfg (.gate endQ) rem live' out) :=
  lift_gate p rfl

theorem gate_valid_path (a b c live out : Nat) (tail : List Sym)
    (ha : a < live) (hb : b < live) (hc : c < live) :
    Steps (Turing.TM2.step program) (cost a live + cost b live + cost c live + 4)
      (cfg (.gate .ready) (field a (field b (field c tail))) live out)
      (cfg (.gate .ready) tail (live+1) out) := by
  have p := lift_gate_path (SourceGateTM2.gate_valid a b c live tail (frameOut out) ha hb hc)
  exact .cons (begin_field a (field b (field c tail)) live out) p

theorem failed_field_path {q n live out : Nat} {tail rem : List Sym}
    (p : Steps (Turing.TM2.step SourceGateTM2.program) n
      (SourceGateTM2.cfg .first .compare (field q tail) live (frameOut out))
      (SourceGateTM2.finalCfg .reject rem live (frameOut out))) :
    Steps (Turing.TM2.step program) (n+2)
      (cfg (.gate .ready) (field q tail) live out) (cfg (.verdict false) rem live out) := by
  exact (Steps.cons (begin_field q tail live out) (lift_gate_path p)).thenDo
    (.cons (gate_reject_done rem live out) (.nil _))

theorem failed_partial_path (q live out : Nat) :
    Steps (Turing.TM2.step program) (cost (q+1) live+3)
      (cfg (.gate .ready) (List.replicate (q+1) .one) live out)
      (cfg (.verdict false) [] live out) := by
  have p := lift_gate_path (SourceGateTM2.gate_truncated_first (q+1) live (frameOut out))
  exact (Steps.cons (begin_partial q live out) p).thenDo
    (.cons (gate_reject_done [] live out) (.nil _))

theorem cost_le (q live : Nat) : cost q live ≤ 2*q+2 := by
  unfold SourceGateTM2.cost
  omega

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Validate the complete gate suffix of a source circuit. Includes
bad references, incomplete gate records, and unterminated unary fields. -/
theorem gate_loop (xs : List Nat) (j live out : Nat) :
    ∃ t rem live' out',
      Steps (Turing.TM2.step program) t
        (cfg (.gate .ready) (raw xs j) live out)
        (cfg (.verdict (if j = 0 then validTokens live out xs else false)) rem live' out') ∧
      t ≤ 4*(raw xs j).length+3*out+10 ∧
      rem.length ≤ (raw xs j).length ∧ live' ≤ live+(raw xs j).length ∧ out' ≤ out := by
  induction xs using SourceBits.readGates.induct generalizing live with
  | case1 =>
    rw [raw_nil]
    cases j with
    | zero =>
      obtain ⟨t,p,h⟩ := finish_output live out
      exact ⟨t,[],live,0,by simpa [validTokens] using p,by omega,by simp,by simp,by simp⟩
    | succ j =>
      refine ⟨_,[],live,out,by simpa using failed_partial_path j live out,?_,?_,?_,by omega⟩
      · have h := cost_le (j+1) live
        simp; omega
      · simp
      · simp
  | case2 a b c xs ih =>
    rw [raw_cons,raw_cons,raw_cons]
    let tail := raw xs j
    have la := cost_le a live
    have lb := cost_le b live
    have lc := cost_le c live
    by_cases ha : a < live
    · by_cases hb : b < live
      · by_cases hc : c < live
        · obtain ⟨t,rem,k,o,p,ht,hr,hk,ho⟩ := ih (live+1)
          have v := gate_valid_path a b c live out tail ha hb hc
          have p' := v.thenDo p
          refine ⟨cost a live + cost b live + cost c live + 4 + t,rem,k,o,?_,?_,?_,?_,ho⟩
          · simpa [validTokens,ha,hb,hc,tail] using p'
          · simp only [field_length]
            dsimp [tail] at *
            omega
          · simp only [field_length]; dsimp [tail] at *; omega
          · simp only [field_length]; dsimp [tail] at *; omega
        · have p := failed_field_path (out:=out)
              (SourceGateTM2.gate_reject_third a b c live tail (frameOut out) ha hb hc)
          refine ⟨_,tail,live,out,by simpa [validTokens,hc,tail] using p,?_,?_,?_,by omega⟩ <;>
            simp only [field_length] <;> dsimp [tail] at * <;> omega
      · have p := failed_field_path (out:=out)
            (SourceGateTM2.gate_reject_second a b live (field c tail) (frameOut out) ha hb)
        refine ⟨_,field c tail,live,out,by simpa [validTokens,hb,tail] using p,?_,?_,?_,by omega⟩ <;>
          simp only [field_length] <;> dsimp [tail] at * <;> omega
    · have p := failed_field_path (out:=out)
          (SourceGateTM2.gate_reject_first a live (field b (field c tail)) (frameOut out) ha)
      refine ⟨_,field b (field c tail),live,out,by simpa [validTokens,ha,tail] using p,?_,?_,?_,by omega⟩ <;>
        simp only [field_length] <;> dsimp [tail] at * <;> omega
  | case3 ys h0 h1 =>
    match ys with
    | [] => exact False.elim (h0 rfl)
    | [a] =>
      rw [raw_cons,raw_nil]
      have la := cost_le a live
      have lj := cost_le j live
      by_cases ha : a < live
      · have p := failed_field_path (out:=out)
            (SourceGateTM2.gate_truncated_second a j live (frameOut out) ha)
        refine ⟨_,[],live,out,by simpa [validTokens] using p,?_,?_,?_,by omega⟩ <;>
          simp [field_length] <;> omega
      · have p := failed_field_path (out:=out)
            (SourceGateTM2.gate_reject_first a live (List.replicate j .one) (frameOut out) ha)
        refine ⟨_,List.replicate j .one,live,out,by simpa [validTokens] using p,?_,?_,?_,by omega⟩ <;>
          simp [field_length] <;> omega
    | [a,b] =>
      rw [raw_cons,raw_cons,raw_nil]
      have la := cost_le a live
      have lb := cost_le b live
      have lj := cost_le j live
      by_cases ha : a < live
      · by_cases hb : b < live
        · have p := failed_field_path (out:=out)
              (SourceGateTM2.gate_truncated_third a b j live (frameOut out) ha hb)
          refine ⟨_,[],live,out,by simpa [validTokens] using p,?_,?_,?_,by omega⟩ <;>
            simp [field_length] <;> omega
        · have p := failed_field_path (out:=out)
              (SourceGateTM2.gate_reject_second a b live (List.replicate j .one) (frameOut out) ha hb)
          refine ⟨_,List.replicate j .one,live,out,by simpa [validTokens] using p,?_,?_,?_,by omega⟩ <;>
            simp [field_length] <;> omega
      · have p := failed_field_path (out:=out)
            (SourceGateTM2.gate_reject_first a live (field b (List.replicate j .one)) (frameOut out) ha)
        refine ⟨_,field b (List.replicate j .one),live,out,by simpa [validTokens] using p,?_,?_,?_,by omega⟩ <;>
          simp [field_length] <;> omega
    | a::b::c::xs => exact False.elim (h1 a b c xs rfl)

def liveBase (check : Bool) : Nat := if check then 2 else 3

theorem start_step (check : Bool) (tail : List Sym) :
    Turing.TM2.step program (cfg (.start check) tail 0 0) =
      some (cfg (.headN check) tail (liveBase check) 0) := by
  cases check <;> simp [program,cfg,jump,liveBase,mem_live]
  · exact mem_update_live tail 0 3 0
  · exact mem_update_live tail 0 2 0

def countPhase (second : Bool) : Label := if second then .headJ else .headN false
def countNext (second : Bool) : Label := if second then .headOut else .headJ

theorem count_one (second : Bool) (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg (countPhase second) (.one::tail) live out) =
      some (cfg (countPhase second) tail (live+1) out) := by
  cases second <;> simp [countPhase,program,cfg,headerRead,one,setTemp,jump,mem_io,
    mem_update_io,mem_live,← List.replicate_succ,mem_update_live]

theorem count_zero (second : Bool) (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg (countPhase second) (.zero::tail) live out) =
      some (cfg (countNext second) tail live out) := by
  cases second <;> simp [countPhase,countNext,program,cfg,headerRead,one,zero,setTemp,jump,mem_io,mem_update_io]

theorem count_eof (second : Bool) (live out : Nat) :
    Turing.TM2.step program (cfg (countPhase second) [] live out) =
      some (cfg (.verdict false) [] live out) := by
  cases second <;> simp [countPhase,program,cfg,headerRead,one,zero,setTemp,jump,mem_io,mem_update_io]

theorem count_field (second : Bool) (q live out : Nat) (tail : List Sym) :
    Steps (Turing.TM2.step program) (q+1) (cfg (countPhase second) (field q tail) live out)
      (cfg (countNext second) tail (live+q) out) := by
  induction q generalizing live with
  | zero => exact .cons (count_zero second tail live out) (.nil _)
  | succ q ih =>
    have p := Steps.cons (count_one second (field q tail) live out) (ih (live+1))
    simpa [field,List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem count_partial (second : Bool) (q live out : Nat) :
    Steps (Turing.TM2.step program) (q+1)
      (cfg (countPhase second) (List.replicate q .one) live out)
      (cfg (.verdict false) [] (live+q) out) := by
  induction q generalizing live with
  | zero => exact .cons (count_eof second live out) (.nil _)
  | succ q ih =>
    have p := Steps.cons (count_one second (List.replicate q .one) live out) (ih (live+1))
    simpa [List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem out_one (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg .headOut (.one::tail) live out) =
      some (cfg .headOut tail live (out+1)) := by
  simp [program,cfg,headerRead,one,setTemp,jump,mem_io,mem_update_io,mem_out,
    ← List.replicate_succ,mem_update_out]

theorem out_zero (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg .headOut (.zero::tail) live out) =
      some (cfg (.gate .ready) tail live out) := by
  simp [program,cfg,headerRead,one,zero,setTemp,jump,mem_io,mem_update_io]

theorem out_eof (live out : Nat) :
    Turing.TM2.step program (cfg .headOut [] live out) =
      some (cfg (.verdict false) [] live out) := by
  simp [program,cfg,headerRead,one,zero,setTemp,jump,mem_io,mem_update_io]

theorem out_field (q live out : Nat) (tail : List Sym) :
    Steps (Turing.TM2.step program) (q+1)
      (cfg .headOut (field q tail) live out) (cfg (.gate .ready) tail live (out+q)) := by
  induction q generalizing out with
  | zero => exact .cons (out_zero tail live out) (.nil _)
  | succ q ih =>
    have p := Steps.cons (out_one (field q tail) live out) (ih (out+1))
    simpa [field,List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem out_partial (q live out : Nat) :
    Steps (Turing.TM2.step program) (q+1)
      (cfg .headOut (List.replicate q .one) live out)
      (cfg (.verdict false) [] live (out+q)) := by
  induction q generalizing out with
  | zero => exact .cons (out_eof live out) (.nil _)
  | succ q ih =>
    have p := Steps.cons (out_one (List.replicate q .one) live out) (ih (out+1))
    simpa [List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem checkN_zero (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg (.headN true) (.zero::tail) live out) =
      some (cfg .headJ tail live out) := by
  simp [program,cfg,headerRead,one,zero,setTemp,jump,mem_io,mem_update_io]

theorem checkN_one (tail : List Sym) (live out : Nat) :
    Turing.TM2.step program (cfg (.headN true) (.one::tail) live out) =
      some (cfg (.verdict false) tail live out) := by
  simp [program,cfg,headerRead,one,setTemp,jump,mem_io,mem_update_io]

theorem checkN_eof (live out : Nat) :
    Turing.TM2.step program (cfg (.headN true) [] live out) =
      some (cfg (.verdict false) [] live out) := by
  simp [program,cfg,headerRead,one,zero,setTemp,jump,mem_io,mem_update_io]

theorem first_count (check : Bool) (n : Nat) (tail : List Sym) (h : check = false ∨ n = 0) :
    Steps (Turing.TM2.step program) (n+2)
      (cfg (.start check) (field n tail) 0 0)
      (cfg .headJ tail (liveBase check+n) 0) := by
  cases check
  · have p := count_field false n 3 0 tail
    exact .cons (start_step false (field n tail)) p
  · have hn : n = 0 := by simpa using h
    subst n
    exact .cons (start_step true (field 0 tail)) (.cons (checkN_zero tail 2 0) (.nil _))

theorem header_complete (check : Bool) (n m o : Nat) (tail : List Sym)
    (h : check = false ∨ n = 0) :
    Steps (Turing.TM2.step program) (n+m+o+4)
      (cfg (.start check) (field n (field m (field o tail))) 0 0)
      (cfg (.gate .ready) tail (liveCount check n m) o) := by
  have p := first_count check n (field m (field o tail)) h
  have q := count_field true m (liveBase check+n) 0 (field o tail)
  have r := out_field o (liveBase check+n+m) 0 tail
  have e : liveBase check+n+m = liveCount check n m := by
    cases check
    · rfl
    · have hn : n = 0 := by simpa using h
      subst n
      rfl
  have path := (p.thenDo q).thenDo r
  rw [← e]
  simpa [countPhase,countNext,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using path

theorem first_reject (n : Nat) (tail : List Sym) :
    Steps (Turing.TM2.step program) 2
      (cfg (.start true) (.one::field n tail) 0 0)
      (cfg (.verdict false) (field n tail) 2 0) :=
  .cons (start_step true (.one::field n tail)) (.cons (checkN_one (field n tail) 2 0) (.nil _))

theorem first_partial_fix (q : Nat) :
    Steps (Turing.TM2.step program) (q+2)
      (cfg (.start false) (List.replicate q .one) 0 0)
      (cfg (.verdict false) [] (3+q) 0) :=
  .cons (start_step false (List.replicate q .one)) (count_partial false q 3 0)

theorem first_partial_check (q : Nat) :
    ∃ tail, Steps (Turing.TM2.step program) 2
      (cfg (.start true) (List.replicate q .one) 0 0)
      (cfg (.verdict false) tail 2 0) ∧ tail.length ≤ q := by
  cases q with
  | zero => exact ⟨[],.cons (start_step true []) (.cons (checkN_eof 2 0) (.nil _)),by simp⟩
  | succ q => exact ⟨List.replicate q .one,.cons (start_step true (.one::List.replicate q .one))
      (.cons (checkN_one (List.replicate q .one) 2 0) (.nil _)),by simp⟩

theorem bad_first (check : Bool) (n : Nat) (tail : List Sym)
    (h : ¬ (check = false ∨ n = 0)) :
    ∃ rem, Steps (Turing.TM2.step program) 2
      (cfg (.start check) (field n tail) 0 0) (cfg (.verdict false) rem 2 0) ∧
      rem.length ≤ (field n tail).length := by
  cases check with
  | false => simp at h
  | true =>
    cases n with
    | zero => simp at h
    | succ n =>
      refine ⟨field n tail, first_reject n tail,?_⟩
      simp only [field_length]; omega

set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Single input circuit validation, including malformed headers, invalid
gate references, trailing partial tokens and invalid output reference. -/
theorem validate_raw_tokens (check : Bool) (xs : List Nat) (j : Nat) :
    ∃ t rem live out,
      Steps (Turing.TM2.step program) t
        (cfg (.start check) (raw xs j) 0 0)
        (cfg (.verdict (if j = 0 then validSourceTokens check xs else false)) rem live out) ∧
      t ≤ 8*(raw xs j).length+20 ∧
      rem.length ≤ (raw xs j).length ∧ live ≤ (raw xs j).length+3 ∧ out ≤ (raw xs j).length := by
  match xs with
  | [] =>
    rw [raw_nil]
    cases check
    · refine ⟨_,[],3+j,0,by simpa [validSourceTokens] using first_partial_fix j,?_,?_,?_,?_⟩ <;>
        simp <;> omega
    · obtain ⟨rem,p,h⟩ := first_partial_check j
      refine ⟨_,rem,2,0,by simpa [validSourceTokens] using p,?_,?_,?_,?_⟩ <;>
        simp <;> omega
  | [n] =>
    rw [raw_cons,raw_nil]
    by_cases h : check = false ∨ n=0
    · have p := first_count check n (List.replicate j .one) h
      have q := count_partial true j (liveBase check+n) 0
      have path := p.thenDo q
      refine ⟨n+2+(j+1),[],liveBase check+n+j,0,by simpa [validSourceTokens,countPhase] using path,?_,?_,?_,?_⟩ <;>
        simp [field_length,liveBase] <;> first | omega | split <;> omega
    · obtain ⟨rem,p,hr⟩ := bad_first check n (List.replicate j .one) h
      refine ⟨_,rem,2,0,by simpa [validSourceTokens] using p,?_,hr,?_,?_⟩ <;>
        simp [field_length]
  | [n,m] =>
    rw [raw_cons,raw_cons,raw_nil]
    by_cases h : check = false ∨ n=0
    · have p := first_count check n (field m (List.replicate j .one)) h
      have q := count_field true m (liveBase check+n) 0 (List.replicate j .one)
      have r := out_partial j (liveBase check+n+m) 0
      have path := (p.thenDo q).thenDo r
      refine ⟨n+2+(m+1)+(j+1),[],liveBase check+n+m,j,?_,?_,?_,?_,?_⟩
      · simpa [validSourceTokens,countPhase,countNext] using path
      all_goals simp [field_length,liveBase] <;> first | omega | split <;> omega
    · obtain ⟨rem,p,hr⟩ := bad_first check n (field m (List.replicate j .one)) h
      refine ⟨_,rem,2,0,by simpa [validSourceTokens] using p,?_,hr,?_,?_⟩ <;>
        simp [field_length]
  | n::m::o::xs =>
    rw [raw_cons,raw_cons,raw_cons]
    let tail := raw xs j
    by_cases h : check = false ∨ n=0
    · have p := header_complete check n m o tail h
      obtain ⟨t,rem,k,out,path,ht,hr,hk,ho⟩ := gate_loop xs j (liveCount check n m) o
      have all := p.thenDo path
      refine ⟨n+m+o+4+t,rem,k,out,?_,?_,?_,?_,?_⟩
      · have cond : (if check then decide (n=0) else true) = true := by
          cases check <;> simp_all
        simpa [validSourceTokens,cond,tail] using all
      · simp only [field_length]; omega
      · simp only [field_length]; omega
      · simp only [field_length]
        cases check <;> simp [liveCount] at hk <;> omega
      · simp only [field_length]; omega
    · obtain ⟨rem,p,hr⟩ := bad_first check n (field m (field o tail)) h
      have cond : (if check then decide (n=0) else true) = false := by
        cases check <;> simp_all
      refine ⟨2,rem,2,0,by simpa [validSourceTokens,cond,tail] using p,?_,hr,?_,?_⟩ <;>
        simp [field_length]

theorem validate_run (check : Bool) (s : List Bool) :
    ∃ t rem live out,
      Steps (Turing.TM2.step program) t
        (cfg (.start check) (s.map bitSym) 0 0)
        (cfg (.verdict (validateRaw check s)) rem live out) ∧
      t ≤ 8*s.length+20 ∧ rem.length ≤ s.length ∧ live ≤ s.length+3 ∧ out ≤ s.length := by
  obtain ⟨xs,j,rfl⟩ := FixStream.raw_form s
  rw [validateRaw_encoded]
  obtain ⟨t,rem,live,out,p,ht,hr,hl,ho⟩ := validate_raw_tokens check xs j
  refine ⟨t,rem,live,out,p,?_,?_,?_,?_⟩
  · simpa [raw] using ht
  · simpa [raw] using hr
  · simpa [raw] using hl
  · simpa [raw] using ho

def loading (q : Label) (S : Stacks) : Cfg := ⟨some q,blankVars,S⟩

theorem drain_one (ok : Bool) (S : Stacks) (x : Sym) (xs : List Sym) :
    Turing.TM2.step program (loading (.drain ok) (Function.update S .io (x::xs))) =
      some (loading (.drain ok) (Function.update S .io xs)) := by
  simp [program,loading,TM2Bridge.markPresent,one,setTemp,jump]

theorem drain_empty (ok : Bool) (S : Stacks) :
    Turing.TM2.step program (loading (.drain ok) (Function.update S .io [])) =
      some (embed Label.clean (TM2Bridge.loading (.clean 0 ok) (Function.update S .io []))) := by
  simp [program,loading,TM2Bridge.markPresent,one,jump,embed,TM2Bridge.loading]

theorem drain_run (ok : Bool) (S : Stacks) (xs : List Sym) :
    Steps (Turing.TM2.step program) (xs.length+1)
      (loading (.drain ok) (Function.update S .io xs))
      (embed Label.clean (TM2Bridge.loading (.clean 0 ok) (Function.update S .io []))) := by
  induction xs with
  | nil => exact .cons (drain_empty ok S) (.nil _)
  | cons x xs ih => exact .cons (drain_one ok S x xs) ih

theorem cleanup_run (ok : Bool) (tail : List Sym) (live out B : Nat)
    (_h₁ : tail.length ≤ B) (h₂ : live ≤ B) (h₃ : out ≤ B) :
    ∃ t, Steps (Turing.TM2.step program) t
      (cfg (.verdict ok) tail live out) (⟨none,blankVars,TM2Bridge.outputStacks ok⟩ : Cfg) ∧
      t ≤ tail.length+22*(B+1)+3 := by
  have p := drain_run ok (mem tail live out) tail
  rw [mem_update_io,mem_update_io] at p
  have h : ∀ i, (mem [] live out i).length ≤ B := mem_bound [] live out B (by simp) h₂ h₃
  obtain ⟨t,z,ht⟩ := TM2Bridge.cleanRun 22 (by decide) ok (mem [] live out) B h
  rw [TM2Bridge.prefixClear_end (mem [] live out) rfl] at z
  have clean := lift_clean z
  have emit := lift_clean (Steps.cons (TM2Bridge.emit ok) (.nil _))
  have start : Turing.TM2.step program (cfg (.verdict ok) tail live out) =
      some (loading (.drain ok) (mem tail live out)) := rfl
  have path := Steps.cons start ((p.thenDo clean).thenDo emit)
  refine ⟨_,path,?_⟩
  omega

theorem fullRun (check : Bool) (s : List Bool) :
    ∃ t, Steps (Turing.TM2.step program) t
      (cfg (.start check) (s.map bitSym) 0 0)
      (⟨none,blankVars,TM2Bridge.outputStacks (validateRaw check s)⟩ : Cfg) ∧
      t ≤ 40*s.length+150 := by
  obtain ⟨t,rem,live,out,p,ht,hr,hl,ho⟩ := validate_run check s
  obtain ⟨q,z,hq⟩ := cleanup_run (validateRaw check s) rem live out (s.length+3) (by omega) hl (by omega)
  exact ⟨t+q,p.thenDo z,by omega⟩

noncomputable abbrev validatorMachine (check : Bool) : Turing.FinTM2 where
  K := Idx
  k₀ := .io
  k₁ := .io
  Γ := fun _ => Sym
  Λ := Label
  main := .start check
  σ := Vars
  initialState := blankVars
  m := program

theorem standard_init (check : Bool) (s : List Sym) :
    Turing.initList (validatorMachine check) s = cfg (.start check) s 0 0 := by
  change (⟨some (.start check),blankVars,_⟩ : Cfg) = _
  congr 1
  funext k
  cases k with
  | io => rfl
  | tape j side => cases j <;> cases side <;> rfl

theorem standard_halt (check b : Bool) :
    Turing.haltList (validatorMachine check) [bitSym b] =
      (⟨none,blankVars,TM2Bridge.outputStacks b⟩ : Cfg) := by
  change (⟨none,blankVars,_⟩ : Cfg) = _
  congr 1
  funext k
  cases k <;> rfl

def sourceInput (s : List Bool) : List Sym := s.map bitSym

theorem standard_outputs (check : Bool) (s : List Bool) :
    Nonempty (Turing.TM2OutputsInTime (validatorMachine check) (sourceInput s)
      (some [bitSym (validateRaw check s)]) (40*(sourceInput s).length+150)) := by
  obtain ⟨t,tr,cost⟩ := fullRun check s
  have e := TM2Bridge.steps_iter tr
  constructor
  refine ⟨⟨t,?_⟩,?_⟩
  · change (flip bind (Turing.TM2.step program))^[t] (some (Turing.initList (validatorMachine check) _)) =
      some (Turing.haltList (validatorMachine check) _)
    rw [standard_init,standard_halt]
    exact e
  · simpa [sourceInput] using cost

noncomputable def validatePoly (check : Bool) :
    Turing.TM2ComputableInPolyTime sourceInput TM2Bridge.checkOutput (validateRaw check) where
  tm := validatorMachine check
  inputAlphabet := Equiv.refl Sym
  outputAlphabet := Equiv.refl Sym
  time := Polynomial.C 40 * Polynomial.X + Polynomial.C 150
  outputsFun s := by
    have H := standard_outputs check s
    change Turing.TM2OutputsInTime (validatorMachine check) (List.map (id : Sym → Sym) (sourceInput s))
      (some (List.map (id : Sym → Sym) [bitSym (validateRaw check s)]))
      ((Polynomial.C 40 * Polynomial.X + Polynomial.C 150 : Polynomial Nat).eval (sourceInput s).length)
    rw [List.map_id,List.map_id]
    simpa using Classical.choice H

#print axioms validatePoly
#print axioms fullRun
#print axioms header_complete
#print axioms gate_loop
#print axioms finish_output
end ViramelisII.SourceLoopTM2
