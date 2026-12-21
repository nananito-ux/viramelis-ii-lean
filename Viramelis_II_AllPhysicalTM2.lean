module
public import Viramelis_II_WirePhysicalTM2

@[expose] public section
namespace ViramelisII.AllPhysicalTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars setA emptyA bit word records)
open MachineFrame
open WirePhysicalTM2 (Store annTable wireQuery termTable shadeWord maskWord vertexOutput flagOutput)
open NumericRegistry NumericPhysical RecordEncoding DataRealization TerminalFilterTM2

local instance : Inhabited Sym := ⟨.blank⟩

inductive Idx
  | core (s : Store)
  | pending
  deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def placeMap : StackMap Store Idx :=
    ⟨.core,(fun | .core i => some i | .pending => none),
      by intro i; rfl,by intro g i h; cases g <;> simp_all⟩

inductive ClearSlot | query | terminals | shades | adjacency | wire
noncomputable instance : Fintype ClearSlot := derive_fintype% ClearSlot
def target : ClearSlot → Idx
  | .query => .core .query
  | .terminals => .core .terminals
  | .shades => .core .shades
  | .adjacency => .core .adjacency
  | .wire => .core .wire

inductive Label
  | start | loadWire | run (q : WirePhysicalTM2.Label) | clear (s : ClearSlot) | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def zeroA (v : Vars) : Bool := decide (v.a = .zero)
def oneA (v : Vars) : Bool := decide (v.a = .one)
def clearNext : ClearSlot → Label
  | .query => .clear .terminals
  | .terminals => .clear .shades
  | .shades => .clear .adjacency
  | .adjacency => .clear .wire
  | .wire => .start
def program : Label → Stmt
  | .start => peek .pending setA (branch emptyA (jump .done)
      (push (.core .query) (fun _ => .zero) (jump .loadWire)))
  | .loadWire => pop .pending setA (branch zeroA (jump (.run (.filter .start)))
      (branch oneA (push (.core .query) (fun _ => .one)
        (push (.core .wire) (fun _ => .one) (jump .loadWire))) (jump .bad)))
  | .run .done => jump (.clear .query)
  | .run q => liftStmt placeMap Label.run (WirePhysicalTM2.program q)
  | .clear s => peek (target s) setA (branch emptyA (jump (clearNext s)) (pop (target s) setA (jump (.clear s))))
  | .done | .bad => .halt

def memFrame (pending : List Sym) (S : Store → List Sym) : Idx → List Sym
  | .core s => S s
  | .pending => pending
def mem (pending ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) : Idx → List Sym :=
  memFrame pending (WirePhysicalTM2.mem ann query ts shades adj w vs fs [] [] [])
def cfg (q : Label) (pending ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) : Cfg :=
    ⟨some q,blankVars,mem pending ann query ts shades adj w vs fs⟩

@[simp] theorem pending_mem (pending ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) :
    mem pending ann query ts shades adj w vs fs .pending = pending := rfl
@[simp] theorem query_mem (pending ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) :
    mem pending ann query ts shades adj w vs fs (.core .query) = query := rfl
@[simp] theorem wire_mem (pending ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) :
    mem pending ann query ts shades adj w vs fs (.core .wire) = List.replicate w .one := rfl

@[simp] theorem update_pending (pending ann query ts shades adj next : List Sym) (w : Nat) (vs fs : List Sym) :
    Function.update (mem pending ann query ts shades adj w vs fs) .pending next =
      mem next ann query ts shades adj w vs fs := by funext g; cases g <;> rfl
@[simp] theorem update_query (pending ann query ts shades adj next : List Sym) (w : Nat) (vs fs : List Sym) :
    Function.update (mem pending ann query ts shades adj w vs fs) (.core .query) next =
      mem pending ann next ts shades adj w vs fs := by funext g; cases g with
      | core s => cases s <;> rfl
      | pending => rfl
@[simp] theorem update_wire (pending ann query ts shades adj : List Sym) (w n : Nat) (vs fs : List Sym) :
    Function.update (mem pending ann query ts shades adj w vs fs) (.core .wire) (List.replicate n .one) =
      mem pending ann query ts shades adj n vs fs := by funext g; cases g with
      | core s => cases s <;> rfl
      | pending => rfl
@[simp] theorem update_ts (pending ann query ts shades adj next : List Sym) (w : Nat) (vs fs : List Sym) :
    Function.update (mem pending ann query ts shades adj w vs fs) (.core .terminals) next =
      mem pending ann query next shades adj w vs fs := by funext g; cases g with
      | core s => cases s <;> rfl
      | pending => rfl
@[simp] theorem update_shades (pending ann query ts shades adj next : List Sym) (w : Nat) (vs fs : List Sym) :
    Function.update (mem pending ann query ts shades adj w vs fs) (.core .shades) next =
      mem pending ann query ts next adj w vs fs := by funext g; cases g with
      | core s => cases s <;> rfl
      | pending => rfl
@[simp] theorem update_adj (pending ann query ts shades adj next : List Sym) (w : Nat) (vs fs : List Sym) :
    Function.update (mem pending ann query ts shades adj w vs fs) (.core .adjacency) next =
      mem pending ann query ts shades next w vs fs := by funext g; cases g with
      | core s => cases s <;> rfl
      | pending => rfl

theorem physical_embed (q : WirePhysicalTM2.Label) (pending ann query ts shades adj : List Sym)
    (w : Nat) (vs fs : List Sym) :
    embed placeMap Label.run (memFrame pending (fun _ => []))
      (WirePhysicalTM2.cfg q ann query ts shades adj w vs fs) =
      cfg (.run q) pending ann query ts shades adj w vs fs := by
  unfold MachineFrame.embed WirePhysicalTM2.cfg cfg
  congr 1
  funext g
  cases g <;> rfl

theorem physical_prog (q : WirePhysicalTM2.Label) :
    program (.run q) = liftStmt placeMap Label.run (WirePhysicalTM2.program q) ∨ WirePhysicalTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

def field (w : Nat) (tail : List Sym) : List Sym := List.replicate w .one++ .zero::tail
theorem wireQuery_eq (w : Nat) : wireQuery w = field w [] := by
  simp [wireQuery,wireKey,field,word,BitLanguage.toBits,BitLanguage.token,bit]

theorem start_empty (ann vs fs : List Sym) :
    Turing.TM2.step program (cfg .start [] ann [] [] [] [] 0 vs fs) =
      some (cfg .done [] ann [] [] [] [] 0 vs fs) := by
  simp [program,cfg,jump,setA,emptyA,blankVars]

theorem start_field (w : Nat) (tail ann vs fs : List Sym) :
    Turing.TM2.step program (cfg .start (field w tail) ann [] [] [] [] 0 vs fs) =
      some (cfg .loadWire (field w tail) ann [.zero] [] [] [] 0 vs fs) := by
  cases w <;> simp [program,cfg,jump,setA,emptyA,blankVars,field,List.replicate_succ]

theorem load_one (tail ann query vs fs : List Sym) (w : Nat) :
    Turing.TM2.step program (cfg .loadWire (.one::tail) ann query [] [] [] w vs fs) =
      some (cfg .loadWire tail ann (.one::query) [] [] [] (w+1) vs fs) := by
  simp [program,cfg,jump,setA,oneA,zeroA,blankVars,← List.replicate_succ]

theorem load_zero (tail ann query vs fs : List Sym) (w : Nat) :
    Turing.TM2.step program (cfg .loadWire (.zero::tail) ann query [] [] [] w vs fs) =
      some (cfg (.run (.filter .start)) tail ann query [] [] [] w vs fs) := by
  simp [program,cfg,jump,setA,oneA,zeroA,blankVars]

theorem load_run (n w : Nat) (tail ann query vs fs : List Sym) :
    Steps (Turing.TM2.step program) (n+1)
      (cfg .loadWire (field n tail) ann query [] [] [] w vs fs)
      (cfg (.run (.filter .start)) tail ann (List.replicate n .one++query) [] [] [] (w+n) vs fs) := by
  induction n generalizing query w with
  | zero => simpa [field] using Steps.cons (load_zero tail ann query vs fs w) (Steps.nil _)
  | succ n ih =>
    have H := Steps.cons (load_one (field n tail) ann query vs fs w) (ih (w+1) (.one::query))
    have R : List.replicate n Sym.one ++ Sym.one::query = List.replicate (n+1) .one++query := by
      rw [List.replicate_succ',List.append_assoc]; rfl
    rw [R] at H
    simpa [field,List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using H

theorem read_wire (w : Nat) (tail ann vs fs : List Sym) :
    Steps (Turing.TM2.step program) (w+2)
      (cfg .start (field w tail) ann [] [] [] [] 0 vs fs)
      (cfg (.run (.filter .start)) tail ann (wireQuery w) [] [] [] w vs fs) := by
  have H := Steps.cons (start_field w tail ann vs fs) (load_run w 0 tail ann [.zero] vs fs)
  simpa [wireQuery_eq,field] using H

theorem clear_step (pending ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) :
    Turing.TM2.step program (cfg (.run .done) pending ann query ts shades adj w vs fs) =
      some (cfg (.clear .query) pending ann query ts shades adj w vs fs) := rfl

def raw (q : Label) (S : Idx → List Sym) : Cfg := ⟨some q,blankVars,S⟩
theorem clear_one (s : ClearSlot) (S : Idx → List Sym) (a : Sym) (xs : List Sym)
    (h : S (target s) = a::xs) (hne : a ≠ .blank) :
    Turing.TM2.step program (raw (.clear s) S) =
      some (raw (.clear s) (Function.update S (target s) xs)) := by
  simp [program,raw,jump,setA,emptyA,blankVars,h,hne]

theorem clear_empty (s : ClearSlot) (S : Idx → List Sym) (h : S (target s) = []) :
    Turing.TM2.step program (raw (.clear s) S) = some (raw (clearNext s) S) := by
  simp [program,raw,jump,setA,emptyA,blankVars,h]

theorem clear_run (s : ClearSlot) (S : Idx → List Sym) (h : ∀ a ∈ S (target s), a ≠ .blank) :
    Steps (Turing.TM2.step program) ((S (target s)).length+1)
      (raw (.clear s) S) (raw (clearNext s) (Function.update S (target s) [])) := by
  generalize e : S (target s) = xs at *
  induction xs generalizing S with
  | nil =>
    have E := Steps.cons (clear_empty s S e) (Steps.nil _)
    have hS : Function.update S (target s) [] = S := by rw [← e,Function.update_eq_self]
    simpa [hS] using E
  | cons a xs ih =>
    have H := Steps.cons (clear_one s S a xs e (h a List.mem_cons_self))
      (ih (Function.update S (target s) xs) (by simp) (fun b hb => h b (List.mem_cons_of_mem _ hb)))
    simpa [Function.update_idem] using H

theorem field_nonblank (w : Nat) : ∀ a ∈ field w [], a ≠ .blank := by
  intro a ha
  simp [field] at ha
  rcases ha with ⟨_,rfl⟩ | rfl <;> decide

theorem clear_all (pending ann : List Sym) (w : Nat) (ts : List (List Bool)) (shades adj : List Bool) (vs fs : List Sym) :
    Steps (Turing.TM2.step program) ((wireQuery w).length+(records ts).length+
      (word shades).length+(word adj).length+w+5)
      (cfg (.clear .query) pending ann (wireQuery w) (records ts) (word shades) (word adj) w vs fs)
      (cfg .start pending ann [] [] [] [] 0 vs fs) := by
  have A := clear_run .query (mem pending ann (wireQuery w) (records ts) (word shades) (word adj) w vs fs)
    (by simpa [target,wireQuery_eq] using field_nonblank w)
  have B := clear_run .terminals (mem pending ann [] (records ts) (word shades) (word adj) w vs fs)
    (by simpa [target,mem,memFrame,WirePhysicalTM2.mem] using RecordLookupTM2.records_nonblank ts)
  have C := clear_run .shades (mem pending ann [] [] (word shades) (word adj) w vs fs)
    (by simpa [target,mem,memFrame,WirePhysicalTM2.mem] using RecordLookupTM2.word_nonblank shades)
  have D := clear_run .adjacency (mem pending ann [] [] [] (word adj) w vs fs)
    (by simpa [target,mem,memFrame,WirePhysicalTM2.mem] using RecordLookupTM2.word_nonblank adj)
  have E := clear_run .wire (mem pending ann [] [] [] [] w vs fs)
    (by intro a ha; simp [target] at ha; obtain ⟨_,rfl⟩ := ha; decide)
  simp only [target,clearNext,update_query,query_mem] at A
  simp only [target,clearNext,update_ts] at B
  simp only [target,clearNext,update_shades] at C
  simp only [target,clearNext,update_adj] at D
  have ee : Function.update (mem pending ann [] [] [] [] w vs fs) (.core .wire) [] =
    mem pending ann [] [] [] [] 0 vs fs := update_wire pending ann [] [] [] [] w 0 vs fs
  simp only [target,clearNext,wire_mem,List.length_replicate,ee] at E
  have F := (((A.thenDo B).thenDo C).thenDo D).thenDo E
  convert F using 1 <;> first | rfl | simp [mem,memFrame,WirePhysicalTM2.mem] ; omega

theorem term_length_le (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) :
    (termTable q all w).length ≤ (annTable q all).length := by
  have H := RecordFilterTM2.filtered_length (annotated q all) (wireKey w)
  rw [filtered_terminals] at H
  exact H

theorem shade_length_le (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) :
    (shadeWord q all w).length ≤ (termTable q all w).length := by
  have H := RecordInsertTM2.records_length_ge ((terminals q all w).map (key endpointFields))
  simpa [shadeWord,PathShade.shades,termTable] using H

theorem mask_length_le (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) :
    (maskWord q all w).length ≤ (shadeWord q all w).length := by
  simp [maskWord,PathShade.adjacent_length]

theorem passBound_mono {w W n N : Nat} (hw : w ≤ W) (hn : n ≤ N) :
    PathEmitTM2.passBound w n ≤ PathEmitTM2.passBound W N := by
  unfold PathEmitTM2.passBound
  apply Nat.add_le_add
  · exact Nat.mul_le_mul (by omega) (by omega)
  · omega

def wireBudget (W L : Nat) := 14*L + 3*W + 7*(PathEmitTM2.passBound W L+1)+23

theorem process_wire (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w W : Nat) (hw : w ≤ W)
    (tail vs fs : List Sym) :
    ∃ t ≤ wireBudget W (annTable q all).length,
      Steps (Turing.TM2.step program) t
        (cfg .start (field w tail) (annTable q all) [] [] [] [] 0 vs fs)
        (cfg .start tail (annTable q all) [] [] [] [] 0 (vertexOutput q all w vs) (flagOutput q all w fs)) := by
  obtain ⟨t,ht,H⟩ := WirePhysicalTM2.wire_run q all w vs fs
  have E := lift_trace placeMap Label.run (memFrame tail (fun _ => [])) WirePhysicalTM2.program program physical_prog H rfl
  rw [physical_embed,physical_embed] at E
  have R := read_wire w tail (annTable q all) vs fs
  have C := clear_all tail (annTable q all) w ((terminals q all w).map (key endpointFields))
    (shadeWord q all w) (maskWord q all w) (vertexOutput q all w vs) (flagOutput q all w fs)
  have F := (R.thenDo E).thenDo (Steps.cons
    (clear_step tail (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w))
      (word (maskWord q all w)) w (vertexOutput q all w vs) (flagOutput q all w fs)) C)
  have hterm := term_length_le q all w
  have hs := shade_length_le q all w
  have hm := mask_length_le q all w
  have hB := passBound_mono hw (Nat.le_trans hm (Nat.le_trans hs hterm))
  refine ⟨w+2+t+((wireQuery w).length+(termTable q all w).length+(word (shadeWord q all w)).length+
    (word (maskWord q all w)).length+w+5+1),?_,?_⟩
  · simp only [RecordLookupTM2.word_length,wireQuery_eq,field,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    unfold wireBudget
    omega
  · exact F

def wireInputs : List Nat → List Sym
  | [] => []
  | w::ws => field w (wireInputs ws)

theorem all_run (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (W : Nat)
    (hw : ∀ w ∈ ws, w ≤ W) (vs fs : List Sym) :
    ∃ t ≤ ws.length*wireBudget W (annTable q all).length+1,
      Steps (Turing.TM2.step program) t (cfg .start (wireInputs ws) (annTable q all) [] [] [] [] 0 vs fs)
        (cfg .done [] (annTable q all) [] [] [] [] 0
          (RangeEmitTM2.pushRows ((numericVertices q all ws).map (key vertexFields)) vs)
          (RangeEmitTM2.pushRows ((numericFlags q all ws).map (key flagFields)) fs)) := by
  induction ws generalizing vs fs with
  | nil =>
    refine ⟨1,by simp,?_⟩
    simpa [wireInputs,numericVertices,numericFlags,RangeEmitTM2.pushRows_nil] using
      Steps.cons (start_empty (annTable q all) vs fs) (Steps.nil _)
  | cons w ws ih =>
    obtain ⟨t,ht,H⟩ := process_wire q all w W (hw w List.mem_cons_self) (wireInputs ws) vs fs
    obtain ⟨s,hs,S⟩ := ih (fun u hu => hw u (List.mem_cons_of_mem _ hu)) (vertexOutput q all w vs) (flagOutput q all w fs)
    have E := H.thenDo S
    refine ⟨t+s,?_,?_⟩
    · simp [Nat.add_mul]; omega
    · simpa [wireInputs,numericVertices,numericFlags,vertexOutput,flagOutput,PathEmitTM2.pushRows_append] using E

#print axioms process_wire
#print axioms all_run
end ViramelisII.AllPhysicalTM2
