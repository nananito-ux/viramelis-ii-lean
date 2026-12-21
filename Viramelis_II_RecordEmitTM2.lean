module
public import Viramelis_II_RecordCountTM2

@[expose] public section
namespace ViramelisII.RecordEmitTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA bit word)

inductive Idx | wire | index | scratch | revOut
  deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

inductive Tag | zero | one | two | three
noncomputable instance : Fintype Tag := derive_fintype% Tag
def Tag.code : Tag → Nat
  | .zero => 0
  | .one => 1
  | .two => 2
  | .three => 3

inductive Label
  | copyWire (tag : Tag) | restoreWire (tag : Tag) | emitTag (tag : Tag)
  | copyIndex | restoreIndex | finish | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))
def pushOne (t : Stmt) : Stmt := push .revOut (fun _ => .one) t
def pushZero (t : Stmt) : Stmt := push .revOut (fun _ => .zero) t

def emitTag (r : Tag) : Stmt :=
  let finish := pushZero (jump .copyIndex)
  pushZero (match r with
    | .zero => finish
    | .one => pushOne finish
    | .two => pushOne (pushOne finish)
    | .three => pushOne (pushOne (pushOne finish)))

def program : Label → Stmt
  | .copyWire tag => peek .wire setA (branch emptyA (jump (.restoreWire tag))
      (pop .wire setA (push .scratch Vars.a (pushOne (jump (.copyWire tag))))))
  | .restoreWire tag => peek .scratch setA (branch emptyA (jump (.emitTag tag))
      (move .scratch .wire (.restoreWire tag)))
  | .emitTag tag => emitTag tag
  | .copyIndex => peek .index setA (branch emptyA (jump .restoreIndex)
      (pop .index setA (push .scratch Vars.a (pushOne (jump .copyIndex)))))
  | .restoreIndex => peek .scratch setA (branch emptyA (jump .finish) (move .scratch .index .restoreIndex))
  | .finish => pushZero (push .revOut (fun _ => .fence) (jump .done))
  | .done => .halt

def mem (w i s : Nat) (out : List Sym) : Idx → List Sym
  | .wire => List.replicate w .one
  | .index => List.replicate i .one
  | .scratch => List.replicate s .one
  | .revOut => out
def cfg (q : Label) (w i s : Nat) (out : List Sym) : Cfg := ⟨some q,blankVars,mem w i s out⟩

@[simp] theorem mem_w (w i s : Nat) (out : List Sym) : mem w i s out .wire = List.replicate w .one := rfl
@[simp] theorem mem_i (w i s : Nat) (out : List Sym) : mem w i s out .index = List.replicate i .one := rfl
@[simp] theorem mem_s (w i s : Nat) (out : List Sym) : mem w i s out .scratch = List.replicate s .one := rfl
@[simp] theorem mem_o (w i s : Nat) (out : List Sym) : mem w i s out .revOut = out := rfl
@[simp] theorem upd_w (w i s x : Nat) (out : List Sym) :
    Function.update (mem w i s out) .wire (List.replicate x .one) = mem x i s out := by funext j; cases j <;> rfl
@[simp] theorem upd_i (w i s x : Nat) (out : List Sym) :
    Function.update (mem w i s out) .index (List.replicate x .one) = mem w x s out := by funext j; cases j <;> rfl
@[simp] theorem upd_s (w i s x : Nat) (out : List Sym) :
    Function.update (mem w i s out) .scratch (List.replicate x .one) = mem w i x out := by funext j; cases j <;> rfl
@[simp] theorem upd_o (w i s : Nat) (out next : List Sym) :
    Function.update (mem w i s out) .revOut next = mem w i s next := by funext j; cases j <;> rfl
@[simp] theorem head_marks (n : Nat) : (List.replicate (n+1) Sym.one).head?.getD Sym.blank = .one := rfl

theorem copyWire_one (tag : Tag) (w i s : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.copyWire tag) (w+1) i s out) =
      some (cfg (.copyWire tag) w i (s+1) (.one::out)) := by
  simp [program,cfg,jump,setA,emptyA,blankVars,pushOne,← List.replicate_succ]
theorem copyWire_end (tag : Tag) (i s : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.copyWire tag) 0 i s out) = some (cfg (.restoreWire tag) 0 i s out) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]
theorem restoreWire_one (tag : Tag) (w i s : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.restoreWire tag) w i (s+1) out) =
      some (cfg (.restoreWire tag) (w+1) i s out) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,← List.replicate_succ]
theorem restoreWire_end (tag : Tag) (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.restoreWire tag) w i 0 out) = some (cfg (.emitTag tag) w i 0 out) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]
theorem tag_step (tag : Tag) (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg (.emitTag tag) w i 0 out) =
      some (cfg .copyIndex w i 0 (.zero::List.replicate tag.code .one++ .zero::out)) := by
  cases tag <;> simp [program,emitTag,cfg,jump,pushZero,pushOne,Tag.code,List.replicate_succ]
theorem copyIndex_one (w i s : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .copyIndex w (i+1) s out) =
      some (cfg .copyIndex w i (s+1) (.one::out)) := by
  simp [program,cfg,jump,setA,emptyA,blankVars,pushOne,← List.replicate_succ]
theorem copyIndex_end (w s : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .copyIndex w 0 s out) = some (cfg .restoreIndex w 0 s out) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]
theorem restoreIndex_one (w i s : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .restoreIndex w i (s+1) out) =
      some (cfg .restoreIndex w (i+1) s out) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,← List.replicate_succ]
theorem restoreIndex_end (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .restoreIndex w i 0 out) = some (cfg .finish w i 0 out) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]
theorem finish_step (w i : Nat) (out : List Sym) :
    Turing.TM2.step program (cfg .finish w i 0 out) = some (cfg .done w i 0 (.fence::.zero::out)) := by
  simp [program,cfg,jump,pushZero]

theorem copyWire_run (tag : Tag) (w i s : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (w+1) (cfg (.copyWire tag) w i s out)
      (cfg (.restoreWire tag) 0 i (s+w) (List.replicate w .one++out)) := by
  induction w generalizing s out with
  | zero => simpa using Steps.cons (copyWire_end tag i s out) (Steps.nil _)
  | succ w ih =>
    have H := Steps.cons (copyWire_one tag w i s out) (ih (s+1) (.one::out))
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem restoreWire_run (tag : Tag) (w i s : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (s+1) (cfg (.restoreWire tag) w i s out)
      (cfg (.emitTag tag) (w+s) i 0 out) := by
  induction s generalizing w with
  | zero => simpa using Steps.cons (restoreWire_end tag w i out) (Steps.nil _)
  | succ s ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      Steps.cons (restoreWire_one tag w i s out) (ih (w+1))

theorem copyIndex_run (w i s : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (i+1) (cfg .copyIndex w i s out)
      (cfg .restoreIndex w 0 (s+i) (List.replicate i .one++out)) := by
  induction i generalizing s out with
  | zero => simpa using Steps.cons (copyIndex_end w s out) (Steps.nil _)
  | succ i ih =>
    simpa [List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      Steps.cons (copyIndex_one w i s out) (ih (s+1) (.one::out))

theorem restoreIndex_run (w i s : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (s+1) (cfg .restoreIndex w i s out)
      (cfg .finish w (i+s) 0 out) := by
  induction s generalizing i with
  | zero => simpa using Steps.cons (restoreIndex_end w i out) (Steps.nil _)
  | succ s ih =>
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using
      Steps.cons (restoreIndex_one w i s out) (ih (i+1))

/-- Emit a three-field record into a reverse accumulator, with original
wire and index counters restored and scratch empty. -/
theorem emit_run (tag : Tag) (w i : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (2*w+2*i+6) (cfg (.copyWire tag) w i 0 out)
      (cfg .done w i 0 (.fence::.zero::List.replicate i .one++
        (.zero::List.replicate tag.code .one++(.zero::List.replicate w .one++out)))) := by
  have H := copyWire_run tag w i 0 out
  simp only [Nat.zero_add] at H
  have E := restoreWire_run tag 0 i w (List.replicate w .one++out)
  simp only [Nat.zero_add] at E
  let mid := .zero::List.replicate tag.code Sym.one++(.zero::List.replicate w .one++out)
  have T := Steps.cons (tag_step tag w i (List.replicate w .one++out)) (copyIndex_run w i 0 mid)
  simp only [Nat.zero_add] at T
  have I := restoreIndex_run w 0 i (List.replicate i .one++mid)
  simp only [Nat.zero_add] at I
  have F := Steps.cons (finish_step w i (List.replicate i .one++mid)) (Steps.nil _)
  have R := (((H.thenDo E).thenDo T).thenDo I).thenDo F
  convert R using 1 <;> first | rfl | omega


theorem emit_record (tag : Tag) (w i : Nat) (out : List Sym) :
    Steps (Turing.TM2.step program) (2*w+2*i+6) (cfg (.copyWire tag) w i 0 out)
      (cfg .done w i 0 (.fence::(word (BitLanguage.toBits [w,tag.code,i])).reverse++out)) := by
  simpa [BitLanguage.toBits,BitLanguage.token,word,bit,List.reverse_append,List.reverse_cons,List.append_assoc] using
    emit_run tag w i out

def vertexTag : NumericPhysical.VertexKind → Tag
  | .terminal => .zero
  | .middle => .one
  | .extra => .two

def flagTag : NumericPhysical.FlagKind → Tag
  | .left => .zero
  | .direct => .one
  | .cross => .two
  | .right => .three

theorem emit_vertex (v : NumericPhysical.VertexCode) (out : List Sym) :
    Steps (Turing.TM2.step program) (2*v.wire+2*v.index+6)
      (cfg (.copyWire (vertexTag v.kind)) v.wire v.index 0 out)
      (cfg .done v.wire v.index 0 (.fence::(word (RecordEncoding.key RecordEncoding.vertexFields v)).reverse++out)) := by
  rcases v with ⟨w,k,i⟩
  cases k <;> exact emit_record _ w i out

theorem emit_flag (v : NumericPhysical.FlagCode) (out : List Sym) :
    Steps (Turing.TM2.step program) (2*v.wire+2*v.index+6)
      (cfg (.copyWire (flagTag v.kind)) v.wire v.index 0 out)
      (cfg .done v.wire v.index 0 (.fence::(word (RecordEncoding.key RecordEncoding.flagFields v)).reverse++out)) := by
  rcases v with ⟨w,k,i⟩
  cases k <;> exact emit_record _ w i out

#print axioms emit_vertex
#print axioms emit_flag
#print axioms emit_run
end ViramelisII.RecordEmitTM2
