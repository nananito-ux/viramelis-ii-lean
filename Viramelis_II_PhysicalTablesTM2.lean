module
public import Viramelis_II_MarkBankOrderTM2

@[expose] public section
namespace ViramelisII.PhysicalTablesTM2
open FieldMachine (Sym)
open Controller (Steps)
open Turing.TM2.Stmt
open RecordLookupTM2 (Vars blankVars records)
open MachineFrame
open NumericRegistry (Code)
open NumericPhysical (VertexCode FlagCode numericVertices numericFlags)
open RecordEncoding (key registryFields vertexFields flagFields)
open DataRealization (Endpoint)
open WirePhysicalTM2 (annTable)
local instance : Inhabited Sym := ⟨.blank⟩

inductive Tab | reg | vertex | flag
 deriving DecidableEq
noncomputable instance : Fintype Tab := derive_fintype% Tab

inductive Idx
 | physical (r : AllPhysicalTM2.Idx)
 | annRaw | regRaw | copyScratch
 | normForward | normScratch | normCore (r : RecordUniqueTM2.Idx)
 | table (t : Tab)
 deriving DecidableEq
noncomputable instance : Fintype Idx := derive_fintype% Idx

def physicalMap : StackMap AllPhysicalTM2.Idx Idx :=
 ⟨Idx.physical,fun | .physical r => some r | _ => none,
 by intro r; rfl,by intro g i h; cases g <;> simp at h; subst i; rfl⟩
def reversePlace : StackCopyTM2.Idx → Idx
 | .input => .annRaw
 | .output => .physical (.core .ann)
 | .scratch => .copyScratch
def reverseBack : Idx → Option StackCopyTM2.Idx
 | .annRaw => some .input
 | .physical (.core .ann) => some .output
 | .copyScratch => some .scratch
 | _ => none
def reverseMap : StackMap StackCopyTM2.Idx Idx :=
 ⟨reversePlace,reverseBack,by intro i; cases i <;> rfl,
  by intro g i h; cases g with
     | physical r => cases r with
        | pending => simp [reverseBack] at h
        | core r => cases r <;> simp [reverseBack] at h; subst i; rfl
     | annRaw | copyScratch => simp [reverseBack] at h; subst i; rfl
     | _ => simp [reverseBack] at h⟩

def rawIdx : Tab → Idx
 | .reg => .regRaw
 | .vertex => .physical (.core .vOut)
 | .flag => .physical (.core .fOut)

def normPlace (t : Tab) : TableNormalizeTM2.Idx → Idx
 | .raw => rawIdx t
 | .forward => .normForward
 | .scratch => .normScratch
 | .core (.core .data) => .table t
 | .core r => .normCore r
def normBack (t : Tab) (i : Idx) : Option TableNormalizeTM2.Idx :=
 if i=rawIdx t then some .raw else
 match i with
 | .normForward => some .forward
 | .normScratch => some .scratch
 | .table u => if t=u then some (.core (.core .data)) else none
 | .normCore (.core .data) => none
 | .normCore r => some (.core r)
 | _ => none
def normMap (t : Tab) : StackMap TableNormalizeTM2.Idx Idx :=
 ⟨normPlace t,normBack t,
  by intro i; cases t <;> cases i with
    | core r => cases r with
      | pending => rfl
      | core r => cases r <;> rfl
    | _ => rfl,
  by intro g i h
     by_cases e:g=rawIdx t
     · subst g; simp [normBack] at h; subst i; rfl
     · simp only [normBack,e,ite_false] at h
       cases g with
       | table u => by_cases q:t=u
                    · subst u; simp at h; subst i; rfl
                    · simp [q] at h
       | normCore r => cases r with
          | pending => simp at h; subst i; rfl
          | core r => cases r <;> simp at h <;> subst i <;> rfl
       | normForward | normScratch => simp at h; subst i; rfl
       | _ => simp at h⟩

inductive Label
 | reverse (q : StackCopyTM2.Label)
 | physical (q : AllPhysicalTM2.Label)
 | normalize (t : Tab) (q : TableNormalizeTM2.Label)
 | done
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def startNorm (t : Tab) : Label := .normalize t (.reverse .reverse)
def afterNorm : Tab → Label
 | .reg => startNorm .vertex
 | .vertex => startNorm .flag
 | .flag => .done

def program : Label → Stmt
 | .reverse .done => jump (.physical .start)
 | .reverse q => liftStmt reverseMap Label.reverse (StackCopyTM2.program q)
 | .physical .done => jump (startNorm .reg)
 | .physical q => liftStmt physicalMap Label.physical (AllPhysicalTM2.program q)
 | .normalize t .done => jump (afterNorm t)
 | .normalize t q => liftStmt (normMap t) (Label.normalize t) (TableNormalizeTM2.program q)
 | .done => .halt
structure Frame where
 annRaw : List Sym
 ann : List Sym
 wires : List Sym
 regRaw : List Sym
 vRaw : List Sym
 fRaw : List Sym
 regTable : List Sym
 vTable : List Sym
 fTable : List Sym
def raw (f : Frame) : Tab → List Sym
 | .reg => f.regRaw
 | .vertex => f.vRaw
 | .flag => f.fRaw
def table (f : Frame) : Tab → List Sym
 | .reg => f.regTable
 | .vertex => f.vTable
 | .flag => f.fTable
def put (f : Frame) (t : Tab) (r s : List Sym) : Frame :=
 match t with
 | .reg => {f with regRaw:=r,regTable:=s}
 | .vertex => {f with vRaw:=r,vTable:=s}
 | .flag => {f with fRaw:=r,fTable:=s}
def mem (f : Frame) : Idx → List Sym
 | .physical r => AllPhysicalTM2.mem f.wires f.ann [] [] [] [] 0 f.vRaw f.fRaw r
 | .annRaw => f.annRaw
 | .regRaw => f.regRaw
 | .table t => table f t
 | _ => []
def state (q : Label) (f : Frame) : Cfg := ⟨some q,blankVars,mem f⟩

theorem reverse_prog (q : StackCopyTM2.Label) :
    program (.reverse q)=liftStmt reverseMap Label.reverse (StackCopyTM2.program q) ∨ StackCopyTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem physical_prog (q : AllPhysicalTM2.Label) :
    program (.physical q)=liftStmt physicalMap Label.physical (AllPhysicalTM2.program q) ∨ AllPhysicalTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem normalize_prog (t : Tab) (q : TableNormalizeTM2.Label) :
    program (.normalize t q)=liftStmt (normMap t) (Label.normalize t) (TableNormalizeTM2.program q) ∨
      TableNormalizeTM2.program q=.halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem reverse_embed (q : StackCopyTM2.Label) (f : Frame) (r a : List Sym) :
    embed reverseMap Label.reverse (mem f) (StackCopyTM2.cfg q r [] a) =
      state (.reverse q) {f with annRaw:=r,ann:=a} := by
  unfold embed state mem StackCopyTM2.cfg
  congr 1
  funext k
  cases k with
  | physical i => cases i with
    | pending => rfl
    | core r => cases r <;> rfl
  | _ => rfl
theorem physical_embed (q : AllPhysicalTM2.Label) (f : Frame) (ws ann vs fs : List Sym) :
    embed physicalMap Label.physical (mem f) (AllPhysicalTM2.cfg q ws ann [] [] [] [] 0 vs fs) =
      state (.physical q) {f with wires:=ws,ann:=ann,vRaw:=vs,fRaw:=fs} := by
  unfold embed state mem AllPhysicalTM2.cfg
  congr 1
  funext k; cases k <;> rfl
theorem normalize_embed (t : Tab) (q : TableNormalizeTM2.Label) (f : Frame) (r s : List Sym) :
    embed (normMap t) (Label.normalize t) (mem f) (TableNormalizeTM2.state q r [] [] s) =
      state (.normalize t q) (put f t r s) := by
  unfold embed state
  congr 1
  funext k
  cases t <;> cases k with
  | physical i => cases i with
    | pending => rfl
    | core r => cases r <;> rfl
  | table t => cases t <;> rfl
  | normCore r => cases r with
    | pending => rfl
    | core r => cases r <;> rfl
  | _ => rfl

theorem clean_rows (xs : List (List Bool × List Bool)) : StackCopyTM2.clean (RecordFilterTM2.rows xs) := by
  induction xs with
  | nil => simp [StackCopyTM2.clean,RecordFilterTM2.rows]
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    intro a ha
    rw [RecordFilterTM2.rows_cons] at ha
    simp only [List.mem_append,List.mem_cons] at ha
    rcases ha with h|h|h|h|h
    · exact RecordOrderTM2.clean_word k a h
    · subst a; decide
    · exact RecordOrderTM2.clean_word v a h
    · subst a; decide
    · exact ih a h

theorem reverse_stage (f : Frame) (a : List Sym) (h : f.annRaw=a.reverse) (ha : StackCopyTM2.clean a) (he : f.ann=[]) :
    Steps (Turing.TM2.step program) (a.length+2) (state (.reverse .reverse) f)
      (state (.physical .start) {f with annRaw:=[],ann:=a}) := by
  have H := StackCopyTM2.reverse_run a.reverse [] [] (by intro x hx; exact ha x (by simpa using hx))
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at H
  have E := lift_trace reverseMap Label.reverse (mem f) StackCopyTM2.program program reverse_prog H rfl
  rw [reverse_embed,reverse_embed] at E
  have heq : {f with annRaw:=a.reverse,ann:=[]} = f := by cases f; simp_all
  rw [heq] at E
  let g := {f with annRaw:=[],ann:=a}
  have J : Turing.TM2.step program (state (.reverse .done) g)=some (state (.physical .start) g) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))
theorem physical_stage (f : Frame) (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (W : Nat)
    (h : f.wires=AllPhysicalTM2.wireInputs ws) (ha : f.ann=annTable q all) (hw : ∀ w∈ws,w≤W) :
    let vs := (records ((numericVertices q all ws).map (key vertexFields))).reverse++f.vRaw
    let fs := (records ((numericFlags q all ws).map (key flagFields))).reverse++f.fRaw
    ∃ t≤ws.length*AllPhysicalTM2.wireBudget W (annTable q all).length+2,
      Steps (Turing.TM2.step program) t (state (.physical .start) f)
        (state (startNorm .reg) {f with wires:=[],vRaw:=vs,fRaw:=fs}) := by
  obtain ⟨t,ht,H⟩ := AllPhysicalTM2.all_run q all ws W hw f.vRaw f.fRaw
  have E := lift_trace physicalMap Label.physical (mem f) AllPhysicalTM2.program program physical_prog H rfl
  rw [physical_embed,physical_embed,← h,← ha] at E
  let g := {f with wires:=[],vRaw:=(records ((numericVertices q all ws).map (key vertexFields))).reverse++f.vRaw,fRaw:=(records ((numericFlags q all ws).map (key flagFields))).reverse++f.fRaw}
  have J : Turing.TM2.step program (state (.physical .done) g)=some (state (startNorm .reg) g) := rfl
  exact ⟨t+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩
theorem norm_stage (t : Tab) (f : Frame) (xs : List (List Bool)) (h : raw f t=(records xs).reverse) (he : table f t=[]) :
    ∃ n≤(records xs).length*(9*(records xs).length+14)+7, Steps (Turing.TM2.step program) n
      (state (startNorm t) f) (state (afterNorm t) (put f t [] (records (Indexed.unique xs)))) := by
  obtain ⟨n,hn,H⟩ := TableNormalizeTM2.normalize xs
  have E := lift_trace (normMap t) (Label.normalize t) (mem f) TableNormalizeTM2.program program (normalize_prog t) H rfl
  rw [normalize_embed,normalize_embed] at E
  have id : put f t (records xs).reverse []=f := by rw [← h,← he]; cases f; cases t <;> rfl
  rw [id] at E
  have J : Turing.TM2.step program (state (.normalize t .done) (put f t [] (records (Indexed.unique xs)))) =
      some (state (afterNorm t) (put f t [] (records (Indexed.unique xs)))) := rfl
  exact ⟨n+1,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

#print axioms reverse_stage
#print axioms physical_stage
#print axioms norm_stage
end ViramelisII.PhysicalTablesTM2
