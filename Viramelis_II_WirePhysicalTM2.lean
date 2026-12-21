module
public import Viramelis_II_MachineFrame

@[expose] public section
namespace ViramelisII.WirePhysicalTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars word records)
open MachineFrame
open NumericRegistry NumericPhysical RecordEncoding
open TerminalFilterTM2
open DataRealization
local instance : Inhabited Sym := ⟨.blank⟩

inductive Store
  | ann | query | terminals | shades | adjacency | wire | vOut | fOut | tmp0 | tmp1 | tmp2
  deriving DecidableEq
noncomputable instance : Fintype Store := derive_fintype% Store

def filterPlace : RecordFilterTM2.Idx → Store
  | .data => .ann
  | .key => .query
  | .dataScratch => .tmp0
  | .keyScratch => .tmp1
  | .outRev => .tmp2
  | .result => .terminals
def filterBack : Store → Option RecordFilterTM2.Idx
  | .ann => some .data
  | .query => some .key
  | .tmp0 => some .dataScratch
  | .tmp1 => some .keyScratch
  | .tmp2 => some .outRev
  | .terminals => some .result
  | _ => none
def filterMap : StackMap RecordFilterTM2.Idx Store :=
  ⟨filterPlace,filterBack,by intro i; cases i <;> rfl,
    by intro g i h; cases g <;> simp [filterBack] at h <;> subst i <;> rfl⟩

def shadePlace : ShadeDecodeTM2.Idx → Store
  | .input => .terminals
  | .scratch => .tmp0
  | .revOut => .tmp1
  | .output => .shades
def shadeBack : Store → Option ShadeDecodeTM2.Idx
  | .terminals => some .input
  | .tmp0 => some .scratch
  | .tmp1 => some .revOut
  | .shades => some .output
  | _ => none
def shadeMap : StackMap ShadeDecodeTM2.Idx Store :=
  ⟨shadePlace,shadeBack,by intro i; cases i <;> rfl,
    by intro g i h; cases g <;> simp [shadeBack] at h <;> subst i <;> rfl⟩

def adjPlace : ShadeDecodeTM2.Idx → Store
  | .input => .shades
  | .scratch => .tmp0
  | .revOut => .tmp1
  | .output => .adjacency
def adjBack : Store → Option ShadeDecodeTM2.Idx
  | .shades => some .input
  | .tmp0 => some .scratch
  | .tmp1 => some .revOut
  | .adjacency => some .output
  | _ => none
def adjMap : StackMap ShadeDecodeTM2.Idx Store :=
  ⟨adjPlace,adjBack,by intro i; cases i <;> rfl,
    by intro g i h; cases g <;> simp [adjBack] at h <;> subst i <;> rfl⟩

def pathPlace (flag : Bool) : RangeEmitTM2.Idx → Store
  | .mask => .adjacency
  | .saved => .tmp0
  | .core .wire => .wire
  | .core .index => .tmp1
  | .core .scratch => .tmp2
  | .core .revOut => if flag then .fOut else .vOut
def pathBack (flag : Bool) : Store → Option RangeEmitTM2.Idx
  | .adjacency => some .mask
  | .tmp0 => some .saved
  | .wire => some (.core .wire)
  | .tmp1 => some (.core .index)
  | .tmp2 => some (.core .scratch)
  | .fOut => if flag then some (.core .revOut) else none
  | .vOut => if flag then none else some (.core .revOut)
  | _ => none
def pathMap (flag : Bool) : StackMap RangeEmitTM2.Idx Store :=
  ⟨pathPlace flag,pathBack flag,by
    intro i; cases flag <;> cases i with
    | core i => cases i <;> rfl
    | mask => rfl
    | saved => rfl,
    by intro g i h; cases flag <;> cases g <;> simp [pathBack] at h <;> subst i <;> rfl⟩

inductive Label
  | filter (q : RecordFilterTM2.Label)
  | shade (q : ShadeDecodeTM2.Label)
  | adj (q : PathAdjacentTM2.Label)
  | path (flag : Bool) (q : PathEmitTM2.Label)
  | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Store => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Store => Sym) Label Vars

def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def vertexStart : Label := .path false (.run .terminal (.scan PathEmitSpec.terminalPass))
def flagStart : Label := .path true (.run .left (.scan PathEmitSpec.leftPass))
def program : Label → Stmt
  | .filter .done => jump (.shade .start)
  | .filter q => liftStmt filterMap Label.filter (RecordFilterTM2.program q)
  | .shade .done => jump (.adj .start)
  | .shade q => liftStmt shadeMap Label.shade (ShadeDecodeTM2.program q)
  | .adj .done => jump vertexStart
  | .adj q => liftStmt adjMap Label.adj (PathAdjacentTM2.program q)
  | .path false .done => jump flagStart
  | .path true .done => jump .done
  | .path flag q => liftStmt (pathMap flag) (Label.path flag) (PathEmitTM2.program q)
  | .done => .halt

def mem (ann query ts shades adj : List Sym) (w : Nat) (vs fs t0 t1 t2 : List Sym) : Store → List Sym
  | .ann => ann
  | .query => query
  | .terminals => ts
  | .shades => shades
  | .adjacency => adj
  | .wire => List.replicate w .one
  | .vOut => vs
  | .fOut => fs
  | .tmp0 => t0
  | .tmp1 => t1
  | .tmp2 => t2

def cfg (q : Label) (ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) : Cfg :=
    ⟨some q,blankVars,mem ann query ts shades adj w vs fs [] [] []⟩

theorem filter_embed (q : RecordFilterTM2.Label) (ann query ts shades adj : List Sym)
    (w : Nat) (vs fs ds ks out : List Sym) :
    embed filterMap Label.filter (mem [] [] [] shades adj w vs fs [] [] [])
      (RecordFilterTM2.cfg q ann query ds ks out ts) =
      ⟨some (.filter q),blankVars,mem ann query ts shades adj w vs fs ds ks out⟩ := by
  unfold MachineFrame.embed RecordFilterTM2.cfg
  congr 1
  funext g
  cases g <;> rfl

theorem shade_embed (q : ShadeDecodeTM2.Label) (ann query ts shades adj : List Sym)
    (w : Nat) (vs fs ss out : List Sym) :
    embed shadeMap Label.shade (mem ann query [] [] adj w vs fs [] [] [])
      (ShadeDecodeTM2.cfg q ts ss out shades) =
      ⟨some (.shade q),blankVars,mem ann query ts shades adj w vs fs ss out []⟩ := by
  unfold MachineFrame.embed ShadeDecodeTM2.cfg
  congr 1
  funext g
  cases g <;> rfl

theorem adj_embed (q : PathAdjacentTM2.Label) (ann query ts shades adj : List Sym)
    (w : Nat) (vs fs ss out : List Sym) :
    embed adjMap Label.adj (mem ann query ts [] [] w vs fs [] [] [])
      (PathAdjacentTM2.cfg q shades ss out adj) =
      ⟨some (.adj q),blankVars,mem ann query ts shades adj w vs fs ss out []⟩ := by
  unfold MachineFrame.embed PathAdjacentTM2.cfg
  congr 1
  funext g
  cases g <;> rfl

theorem vertex_embed (q : PathEmitTM2.Label) (ann query ts shades adj : List Sym)
    (w : Nat) (vs fs : List Sym) :
    embed (pathMap false) (Label.path false) (mem ann query ts shades [] 0 [] fs [] [] [])
      (PathEmitTM2.cfg q adj w vs) =
      cfg (.path false q) ann query ts shades adj w vs fs := by
  unfold MachineFrame.embed PathEmitTM2.cfg cfg
  congr 1
  funext g
  cases g <;> rfl
theorem flag_embed (q : PathEmitTM2.Label) (ann query ts shades adj : List Sym)
    (w : Nat) (vs fs : List Sym) :
    embed (pathMap true) (Label.path true) (mem ann query ts shades [] 0 vs [] [] [] [])
      (PathEmitTM2.cfg q adj w fs) =
      cfg (.path true q) ann query ts shades adj w vs fs := by
  unfold MachineFrame.embed PathEmitTM2.cfg cfg
  congr 1
  funext g
  cases g <;> rfl

theorem filter_prog (q : RecordFilterTM2.Label) :
    program (.filter q) = liftStmt filterMap Label.filter (RecordFilterTM2.program q) ∨ RecordFilterTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem shade_prog (q : ShadeDecodeTM2.Label) :
    program (.shade q) = liftStmt shadeMap Label.shade (ShadeDecodeTM2.program q) ∨ ShadeDecodeTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem adj_prog (q : PathAdjacentTM2.Label) :
    program (.adj q) = liftStmt adjMap Label.adj (PathAdjacentTM2.program q) ∨ PathAdjacentTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem path_prog (flag : Bool) (q : PathEmitTM2.Label) :
    program (.path flag q) = liftStmt (pathMap flag) (Label.path flag) (PathEmitTM2.program q) ∨ PathEmitTM2.program q = .halt := by
  cases flag <;> cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem filter_step (ann query ts : List Sym) (w : Nat) (vs fs : List Sym) :
    Turing.TM2.step program (cfg (.filter .done) ann query ts [] [] w vs fs) =
      some (cfg (.shade .start) ann query ts [] [] w vs fs) := rfl
theorem shade_step (ann query ts shades : List Sym) (w : Nat) (vs fs : List Sym) :
    Turing.TM2.step program (cfg (.shade .done) ann query ts shades [] w vs fs) =
      some (cfg (.adj .start) ann query ts shades [] w vs fs) := rfl
theorem adj_step (ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) :
    Turing.TM2.step program (cfg (.adj .done) ann query ts shades adj w vs fs) =
      some (cfg vertexStart ann query ts shades adj w vs fs) := rfl
theorem vertex_step (ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) :
    Turing.TM2.step program (cfg (.path false .done) ann query ts shades adj w vs fs) =
      some (cfg flagStart ann query ts shades adj w vs fs) := rfl
theorem flag_step (ann query ts shades adj : List Sym) (w : Nat) (vs fs : List Sym) :
    Turing.TM2.step program (cfg (.path true .done) ann query ts shades adj w vs fs) =
      some (cfg .done ann query ts shades adj w vs fs) := rfl

def annTable (q : Code → EdgePair Nat) (all : List (Endpoint Code)) : List Sym :=
  RecordFilterTM2.rows (annotated q all)
def termTable (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) : List Sym :=
  records ((terminals q all w).map (key endpointFields))
def shadeWord (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) : List Bool :=
  PathShade.shades q all w
def maskWord (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) : List Bool :=
  PathShade.adjacent (shadeWord q all w)
def wireQuery (w : Nat) : List Sym := word (wireKey w)

theorem filter_run (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) (vs fs : List Sym) :
    ∃ t ≤ 4*(annTable q all).length+4,
      Steps (Turing.TM2.step program) t
        (cfg (.filter .start) (annTable q all) (wireQuery w) [] [] [] w vs fs)
        (cfg (.shade .start) (annTable q all) (wireQuery w) (termTable q all w) [] [] w vs fs) := by
  obtain ⟨t,ht,H⟩ := terminal_filter_run q all w
  have E := lift_trace filterMap Label.filter (mem [] [] [] [] [] w vs fs [] [] [])
    RecordFilterTM2.program program filter_prog H rfl
  rw [filter_embed,filter_embed] at E
  have F := E.thenDo (Steps.cons (filter_step (annTable q all) (wireQuery w) (termTable q all w) w vs fs) (Steps.nil _))
  exact ⟨t+1,by exact Nat.add_le_add_right ht 1,F⟩

theorem shade_run (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) (vs fs : List Sym) :
    ∃ t ≤ 4*(termTable q all w).length+4,
      Steps (Turing.TM2.step program) t
        (cfg (.shade .start) (annTable q all) (wireQuery w) (termTable q all w) [] [] w vs fs)
        (cfg (.adj .start) (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w)) [] w vs fs) := by
  obtain ⟨t,ht,H⟩ := ShadeDecodeTM2.terminal_shades_run q all w
  have E := lift_trace shadeMap Label.shade (mem (annTable q all) (wireQuery w) [] [] [] w vs fs [] [] [])
    ShadeDecodeTM2.program program shade_prog H rfl
  rw [shade_embed,shade_embed] at E
  have F := E.thenDo (Steps.cons (shade_step (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w)) w vs fs) (Steps.nil _))
  exact ⟨t+1,by exact Nat.add_le_add_right ht 1,F⟩

theorem adj_run (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) (vs fs : List Sym) :
    ∃ t ≤ 3*(shadeWord q all w).length+4,
      Steps (Turing.TM2.step program) t
        (cfg (.adj .start) (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w)) [] w vs fs)
        (cfg vertexStart (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w))
          (word (maskWord q all w)) w vs fs) := by
  obtain ⟨t,ht,H⟩ := PathAdjacentTM2.adjacent_run (shadeWord q all w)
  have E := lift_trace adjMap Label.adj (mem (annTable q all) (wireQuery w) (termTable q all w) [] [] w vs fs [] [] [])
    PathAdjacentTM2.program program adj_prog H rfl
  rw [adj_embed,adj_embed] at E
  have F := E.thenDo (Steps.cons (adj_step (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w)) (word (maskWord q all w)) w vs fs) (Steps.nil _))
  exact ⟨t+1,by exact Nat.add_le_add_right ht 1,F⟩

def vertexOutput (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) (vs : List Sym) : List Sym :=
  RangeEmitTM2.pushRows ((localVertexCodes w (chainLength q all w) (numericColour q all w)).map (key vertexFields)) vs
def flagOutput (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) (fs : List Sym) : List Sym :=
  RangeEmitTM2.pushRows ((localFlagCodes w (chainLength q all w) (numericColour q all w)).map (key flagFields)) fs

theorem vertex_run (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) (vs fs : List Sym) :
    ∃ t ≤ 3*(PathEmitTM2.passBound w (maskWord q all w).length+1)+1,
      Steps (Turing.TM2.step program) t
        (cfg vertexStart (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w))
          (word (maskWord q all w)) w vs fs)
        (cfg flagStart (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w))
          (word (maskWord q all w)) w (vertexOutput q all w vs) fs) := by
  obtain ⟨t,ht,H⟩ := PathEmitTM2.vertices_run w (maskWord q all w) vs
  have Hq : PathShade.vertices w (maskWord q all w) = localVertexCodes w (chainLength q all w) (numericColour q all w) :=
    PathShade.vertex_codes_agree q all w
  rw [Hq] at H
  have E := lift_trace (pathMap false) (Label.path false)
    (mem (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w)) [] 0 [] fs [] [] [])
    PathEmitTM2.program program (path_prog false) H rfl
  rw [vertex_embed,vertex_embed] at E
  have F := E.thenDo (Steps.cons (vertex_step (annTable q all) (wireQuery w) (termTable q all w)
    (word (shadeWord q all w)) (word (maskWord q all w)) w (vertexOutput q all w vs) fs) (Steps.nil _))
  exact ⟨t+1,by exact Nat.add_le_add_right ht 1,F⟩

theorem flag_run (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) (vs fs : List Sym) :
    ∃ t ≤ 4*(PathEmitTM2.passBound w (maskWord q all w).length+1)+1,
      Steps (Turing.TM2.step program) t
        (cfg flagStart (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w))
          (word (maskWord q all w)) w vs fs)
        (cfg .done (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w))
          (word (maskWord q all w)) w vs (flagOutput q all w fs)) := by
  obtain ⟨t,ht,H⟩ := PathEmitTM2.flags_run w (maskWord q all w) fs
  have Hq : PathShade.flags w (maskWord q all w) = localFlagCodes w (chainLength q all w) (numericColour q all w) :=
    PathShade.flag_codes_agree q all w
  rw [Hq] at H
  have E := lift_trace (pathMap true) (Label.path true)
    (mem (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w)) [] 0 vs [] [] [] [])
    PathEmitTM2.program program (path_prog true) H rfl
  rw [flag_embed,flag_embed] at E
  have F := E.thenDo (Steps.cons (flag_step (annTable q all) (wireQuery w) (termTable q all w)
    (word (shadeWord q all w)) (word (maskWord q all w)) w vs (flagOutput q all w fs)) (Steps.nil _))
  exact ⟨t+1,by exact Nat.add_le_add_right ht 1,F⟩

/-- All physical path records for one wire, starting from the annotated
endpoint table, using the actual finite filter, decode, adjacency and emit
controllers. Input table/query and wire count are unchanged. -/
theorem wire_run (q : Code → EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) (vs fs : List Sym) :
    ∃ t ≤ 4*(annTable q all).length+4*(termTable q all w).length+3*(shadeWord q all w).length+
      7*(PathEmitTM2.passBound w (maskWord q all w).length+1)+14,
      Steps (Turing.TM2.step program) t
        (cfg (.filter .start) (annTable q all) (wireQuery w) [] [] [] w vs fs)
        (cfg .done (annTable q all) (wireQuery w) (termTable q all w) (word (shadeWord q all w))
          (word (maskWord q all w)) w (vertexOutput q all w vs) (flagOutput q all w fs)) := by
  obtain ⟨a,ha,A⟩ := filter_run q all w vs fs
  obtain ⟨b,hb,B⟩ := shade_run q all w vs fs
  obtain ⟨c,hc,C⟩ := adj_run q all w vs fs
  obtain ⟨d,hd,D⟩ := vertex_run q all w vs fs
  obtain ⟨e,he,E⟩ := flag_run q all w (vertexOutput q all w vs) fs
  exact ⟨a+b+c+d+e,by omega,((((A.thenDo B).thenDo C).thenDo D).thenDo E)⟩

#print axioms wire_run
end ViramelisII.WirePhysicalTM2
