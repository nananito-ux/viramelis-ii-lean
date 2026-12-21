module
public import Viramelis_II_TerminalFilterTM2
public import Viramelis_II_PathShade

@[expose] public section
namespace ViramelisII.ShadeDecodeTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA fenceA bit word records)

def lastTwo (prev last : Bool) : List Bool → Bool × Bool
  | [] => (prev,last)
  | b::bs => lastTwo last b bs

theorem lastTwo_append (p q : Bool) (xs ys : List Bool) :
    lastTwo p q (xs++ys) = lastTwo (lastTwo p q xs).1 (lastTwo p q xs).2 ys := by
  induction xs generalizing p q with
  | nil => rfl
  | cons b xs ih => exact ih q b

def decodeShade (w : List Bool) : Bool := (lastTwo false false w).1

theorem endpoint_shade (e : DataRealization.Endpoint NumericRegistry.Code) :
    decodeShade (RecordEncoding.key RecordEncoding.endpointFields e) = e.2 := by
  rcases e with ⟨⟨r,b⟩,c⟩
  unfold decodeShade RecordEncoding.key RecordEncoding.endpointFields BitLanguage.toBits
  rw [List.flatMap_append,lastTwo_append]
  cases b <;> cases c <;> rfl

inductive Idx | input | scratch | revOut | output
  deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx
inductive Label
  | start | scan (prev last : Bool) | restore | reverseOut | done
noncomputable instance : Fintype Label := derive_fintype% Label

abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def move (a b : Idx) (l : Label) : Stmt := pop a setA (push b Vars.a (jump l))
def oneA (v : Vars) : Bool := decide (v.a = .one)

def program : Label → Stmt
  | .start => peek .input setA (branch emptyA (jump .restore) (jump (.scan false false)))
  | .scan prev last =>
    pop .input setA (push .scratch Vars.a (branch fenceA
      (push .revOut (fun _ => bit prev) (jump .start))
      (branch oneA (jump (.scan last true)) (jump (.scan last false)))))
  | .restore => peek .scratch setA (branch emptyA (jump .reverseOut) (move .scratch .input .restore))
  | .reverseOut => peek .revOut setA (branch emptyA (jump .done) (move .revOut .output .reverseOut))
  | .done => .halt

def mem (inp scratch out res : List Sym) : Idx → List Sym
  | .input => inp
  | .scratch => scratch
  | .revOut => out
  | .output => res

def cfg (q : Label) (inp scratch out res : List Sym) : Cfg := ⟨some q,blankVars,mem inp scratch out res⟩

@[simp] theorem mem_input (a b c d : List Sym) : mem a b c d .input = a := rfl
@[simp] theorem mem_scratch (a b c d : List Sym) : mem a b c d .scratch = b := rfl
@[simp] theorem mem_out (a b c d : List Sym) : mem a b c d .revOut = c := rfl
@[simp] theorem mem_res (a b c d : List Sym) : mem a b c d .output = d := rfl
@[simp] theorem upd_input (a b c d x : List Sym) : Function.update (mem a b c d) .input x = mem x b c d := by
  funext i; cases i <;> rfl
@[simp] theorem upd_scratch (a b c d x : List Sym) : Function.update (mem a b c d) .scratch x = mem a x c d := by
  funext i; cases i <;> rfl
@[simp] theorem upd_out (a b c d x : List Sym) : Function.update (mem a b c d) .revOut x = mem a b x d := by
  funext i; cases i <;> rfl
@[simp] theorem upd_res (a b c d x : List Sym) : Function.update (mem a b c d) .output x = mem a b c x := by
  funext i; cases i <;> rfl

theorem start_empty (ss out res : List Sym) :
    Turing.TM2.step program (cfg .start [] ss out res) = some (cfg .restore [] ss out res) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem start_record (x : List Bool) (tail ss out res : List Sym) :
    Turing.TM2.step program (cfg .start (word x++.fence::tail) ss out res) =
      some (cfg (.scan false false) (word x++.fence::tail) ss out res) := by
  cases x with
  | nil => simp [program,cfg,jump,setA,emptyA,blankVars,word]
  | cons b x => cases b <;> simp [program,cfg,jump,setA,emptyA,blankVars,word,bit]

theorem scan_bit (p q b : Bool) (tail ss out res : List Sym) :
    Turing.TM2.step program (cfg (.scan p q) (bit b::tail) ss out res) =
      some (cfg (.scan q b) tail (bit b::ss) out res) := by
  cases b <;> simp [program,cfg,jump,setA,fenceA,oneA,bit,blankVars]

theorem scan_end (p q : Bool) (tail ss out res : List Sym) :
    Turing.TM2.step program (cfg (.scan p q) (.fence::tail) ss out res) =
      some (cfg .start tail (.fence::ss) (bit p::out) res) := by
  simp [program,cfg,jump,setA,fenceA,blankVars]

theorem restore_one (tail ss out res : List Sym) (a : Sym) (h : a ≠ .blank) :
    Turing.TM2.step program (cfg .restore tail (a::ss) out res) =
      some (cfg .restore (a::tail) ss out res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars,h]

theorem restore_end (tail out res : List Sym) :
    Turing.TM2.step program (cfg .restore tail [] out res) = some (cfg .reverseOut tail [] out res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem reverse_one (tail out res : List Sym) (b : Bool) :
    Turing.TM2.step program (cfg .reverseOut tail [] (bit b::out) res) =
      some (cfg .reverseOut tail [] out (bit b::res)) := by
  cases b <;> simp [program,cfg,jump,move,setA,emptyA,blankVars,bit]

theorem reverse_end (tail res : List Sym) :
    Turing.TM2.step program (cfg .reverseOut tail [] [] res) = some (cfg .done tail [] [] res) := by
  simp [program,cfg,jump,move,setA,emptyA,blankVars]

theorem scan_run (x : List Bool) (p q : Bool) (tail ss out res : List Sym) :
    Steps (Turing.TM2.step program) x.length
      (cfg (.scan p q) (word x++tail) ss out res)
      (cfg (.scan (lastTwo p q x).1 (lastTwo p q x).2) tail ((word x).reverse++ss) out res) := by
  induction x generalizing p q ss with
  | nil => simpa [word,lastTwo] using Steps.nil (cfg (.scan p q) tail ss out res)
  | cons a xs ih =>
    simpa [word,lastTwo,List.reverse_cons,List.append_assoc] using
      Steps.cons (scan_bit p q a (word xs++tail) ss out res) (ih q a (bit a::ss))

theorem record_run (x : List Bool) (tail ss out res : List Sym) :
    Steps (Turing.TM2.step program) (x.length+2) (cfg .start (word x++.fence::tail) ss out res)
      (cfg .start tail (.fence::(word x).reverse++ss) (bit (decodeShade x)::out) res) := by
  have H := Steps.cons (start_record x tail ss out res) (scan_run x false false (.fence::tail) ss out res)
  have E := Steps.cons (scan_end (lastTwo false false x).1 (lastTwo false false x).2 tail ((word x).reverse++ss) out res)
    (Steps.nil _)
  have F := H.thenDo E
  simpa [decodeShade,Nat.add_assoc] using F

theorem all_run (xs : List (List Bool)) (ss out res : List Sym) :
    Steps (Turing.TM2.step program) ((records xs).length+xs.length+1)
      (cfg .start (records xs) ss out res)
      (cfg .restore [] ((records xs).reverse++ss) ((word (xs.map decodeShade)).reverse++out) res) := by
  induction xs generalizing ss out with
  | nil => simpa [records,word] using Steps.cons (start_empty ss out res) (Steps.nil _)
  | cons x xs ih =>
    have H := (record_run x (records xs) ss out res).thenDo
      (ih (.fence::(word x).reverse++ss) (bit (decodeShade x)::out))
    convert H using 1 <;>
      simp [RecordLookupTM2.records_cons,word,List.reverse_append,List.reverse_cons,List.append_assoc]; omega

theorem restore_run (tail ss out res : List Sym) (h : ∀ a ∈ ss, a ≠ .blank) :
    Steps (Turing.TM2.step program) (ss.length+1) (cfg .restore tail ss out res)
      (cfg .reverseOut (ss.reverse++tail) [] out res) := by
  induction ss generalizing tail with
  | nil => simpa using Steps.cons (restore_end tail out res) (Steps.nil _)
  | cons a ss ih =>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (restore_one tail ss out res a (h a List.mem_cons_self))
        (ih (a::tail) (fun b hb => h b (List.mem_cons_of_mem _ hb)))

theorem reverse_run (tail : List Sym) (xs : List Bool) (res : List Sym) :
    Steps (Turing.TM2.step program) (xs.length+1) (cfg .reverseOut tail [] (word xs) res)
      (cfg .done tail [] [] ((word xs).reverse++res)) := by
  induction xs generalizing res with
  | nil => simpa [word] using Steps.cons (reverse_end tail res) (Steps.nil _)
  | cons b xs ih =>
    simpa [word,List.reverse_cons,List.append_assoc,Nat.add_assoc] using
      Steps.cons (reverse_one tail (word xs) res b) (ih (bit b::res))

theorem decode_run (xs : List (List Bool)) :
    ∃ t ≤ 4*(records xs).length+3,
      Steps (Turing.TM2.step program) t (cfg .start (records xs) [] [] [])
        (cfg .done (records xs) [] [] (word (xs.map decodeShade))) := by
  have H := all_run xs [] [] []
  simp only [List.append_nil] at H
  have E := restore_run [] (records xs).reverse (word (xs.map decodeShade)).reverse []
    (by simpa using RecordLookupTM2.records_nonblank xs)
  rw [List.reverse_reverse,List.append_nil] at E
  have F := reverse_run (records xs) (xs.map decodeShade).reverse []
  rw [RecordLookupTM2.word_reverse,List.reverse_reverse,List.append_nil] at F
  simp only [List.length_reverse,List.length_map] at E F
  have G := (H.thenDo E).thenDo F
  have hl := RecordInsertTM2.records_length_ge xs
  exact ⟨_,by omega,G⟩

theorem terminal_shades_run (q : NumericRegistry.Code → EdgePair Nat)
    (all : List (DataRealization.Endpoint NumericRegistry.Code)) (v : Nat) :
    let data := records ((DataRealization.terminals q all v).map (RecordEncoding.key RecordEncoding.endpointFields))
    ∃ t ≤ 4*data.length+3,
      Steps (Turing.TM2.step program) t (cfg .start data [] [] [])
        (cfg .done data [] [] (word (PathShade.shades q all v))) := by
  have H := decode_run ((DataRealization.terminals q all v).map (RecordEncoding.key RecordEncoding.endpointFields))
  simpa [List.map_map,Function.comp_def,endpoint_shade,PathShade.shades] using H

#print axioms terminal_shades_run
#print axioms decode_run
end ViramelisII.ShadeDecodeTM2
