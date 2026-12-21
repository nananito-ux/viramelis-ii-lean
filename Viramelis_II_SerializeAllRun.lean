module
public import Viramelis_II_SerializeAllTM2

@[expose] public section
namespace ViramelisII.SerializeAllTM2
open FieldMachine (Sym)
open Controller (Steps)
open MachineFrame
open NumericRegistry (Code)
open NumericPhysical (VertexCode FlagCode flagEnds serializeTokens)
open DataRealization (Endpoint logicalVertex terminals)
open RecordEncoding (key vertexFields flagFields registryFields)
open RecordLookupTM2 (records word)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated)
open EndpointResolveSpec (swapped)
open GateEmitTM2 (rfield)
open RegSerializeSpec
open WireRanksTM2 (accum accum_append)
open SerializeTokenSpec
local instance : Inhabited Sym := ⟨.blank⟩

def initial (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (fs : List FlagCode) (rs : List Code) : Frame :=
 ⟨rows (annotated q all),[],records (vs.map (key vertexFields)),records (fs.map (key flagFields)),
  records (rs.map (key registryFields)),[],[],0,0,0,zeroRow⟩

theorem flagAcc_eq (vs : List VertexCode) (fs : List FlagCode) (out : List Sym) :
    FlagSerializeTM2.outAcc vs fs out=accum (fs.flatMap (flagTokens vs)) out := by
  induction fs generalizing out with
  | nil => rfl
  | cons f fs ih => rw [FlagSerializeTM2.outAcc,ih,List.flatMap_cons,accum_append]; rfl

theorem clean_accum (xs : List Nat) (out : List Sym) (h : ClearSlotsTM2.clean out) :
    ClearSlotsTM2.clean (accum xs out) := by
  induction xs generalizing out with
  | nil => exact h
  | cons n xs ih => exact ih _ (rfield_clean n out h)

theorem prep_stage (check : Bool) (f : Frame) (xs : List (List Bool × List Bool))
    (ha : f.ann=rows xs) (hs : f.swap=[]) :
    ∃ t≤7*f.ann.length+9, Steps (Turing.TM2.step (program check)) t
      (state (.prep (.copy false .copy)) f)
      (state (.header (.count false (.count .start))) {f with swap:=rows (PairSwapTM2.swap xs)}) := by
  obtain ⟨t,ht,H⟩ := SwapPrepTM2.prepare_run xs
  rw [← ha] at H
  have E := lift_trace prepMap Label.prep (mem f) SwapPrepTM2.program (program check) (prep_prog check) H rfl
  rw [prep_embed,prep_embed] at E
  have id : {f with swap:=[]} = f := by cases f; simp_all
  rw [id] at E
  let g := {f with swap:=rows (PairSwapTM2.swap xs)}
  have J : Turing.TM2.step (program check) (state (.prep .done) g)=some (state (.header (.count false (.count .start))) g) := rfl
  exact ⟨t+1,by rw [ha]; omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem header_stage (check : Bool) (f : Frame) (vs : List VertexCode) (fs : List FlagCode)
    (hv : f.vs=records (vs.map (key vertexFields))) (hf : f.fs=records (fs.map (key flagFields))) :
    ∃ t≤7*f.vs.length+2*f.fs.length+vs.length+fs.length+23, Steps (Turing.TM2.step (program check)) t
      (state (.header (.count false (.count .start))) f)
      (state (.flags .start) {f with acc:=accum (headerTokens vs fs) f.acc}) := by
  obtain ⟨t,ht,H⟩ := HeaderSerializeTM2.header_run vs fs f.acc
  rw [← hv,← hf] at H
  have E := lift_trace headerMap Label.header (mem f) HeaderSerializeTM2.program (program check) (header_prog check) H rfl
  rw [header_embed,header_embed] at E
  let g := {f with acc:=accum (headerTokens vs fs) f.acc}
  have J : Turing.TM2.step (program check) (state (.header .done) g)=some (state (.flags .start) g) := rfl
  exact ⟨t+1,by rw [hv,hf]; omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem flag_stage (check : Bool) (f : Frame) (vs : List VertexCode) (fs : List FlagCode) (B : Nat)
    (hv : f.vs=records (vs.map (key vertexFields))) (hf : f.fs=records (fs.map (key flagFields)))
    (hw : f.fw≤B) (hk : f.fk≤B) (hi : f.fi≤B) (hb : 3≤B) (hfs : ∀ a∈fs,a.wire≤B ∧ a.index+1≤B) :
    ∃ t w k i,t≤fs.length*(40*B+10*f.vs.length+100)+2 ∧
       Steps (Turing.TM2.step (program check)) t
        (state (.flags .start) f)
        (state (.regs .start) {f with fs:=[],fw:=w,fk:=k,fi:=i,acc:=accum (fs.flatMap (flagTokens vs)) f.acc}) := by
  obtain ⟨t,w,k,i,ht,_,_,_,H⟩ := FlagSerializeTM2.flags_run vs fs f.fw f.fk f.fi B f.acc hw hk hi hb hfs
  rw [← hv,← hf,flagAcc_eq] at H
  have E := lift_trace flagMap Label.flags (mem f) FlagSerializeTM2.program (program check) (flags_prog check) H rfl
  rw [flags_embed,flags_embed] at E
  let g := {f with fs:=[],fw:=w,fk:=k,fi:=i,acc:=accum (fs.flatMap (flagTokens vs)) f.acc}
  have J : Turing.TM2.step (program check) (state (.flags .done) g)=some (state (.regs .start) g) := rfl
  exact ⟨t+1,w,k,i,by rw [hv]; omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem reg_stage (check : Bool) (f : Frame) (q : Code→EdgePair Nat) (all : List (Endpoint Code))
    (vs : List VertexCode) (rs : List Code) (B : Nat)
    (ha : f.ann=rows (annotated q all)) (hs : f.swap=rows (swapped q all))
    (hv : f.vs=records (vs.map (key vertexFields))) (hr : f.rs=records (rs.map (key registryFields)))
    (hx : ∀ a,RegSerializeTM2.values f.rx a≤B) (hB : ∀ r∈rs,∀ a,RegSerializeTM2.values (RegSerializeTM2.raw r) a≤B)
    (he : ∀ r∈rs,∀ b c,ep r b c∈all) (hw : ∀ e∈all,logicalVertex q e≤B)
    (ht : ∀ e∈all,(terminals q all (logicalVertex q e)).length≤B) (hc : ClearSlotsTM2.clean f.acc) :
    let O := f.acc.length+rs.length*(4*(vs.length+1)+2)
    ∃ t y,t≤rs.length*RegSerializeTM2.rowBudget q all vs B O+2 ∧
      Steps (Turing.TM2.step (program check)) t (state (.regs .start) f)
        (state (.reverse .reverse) {f with rs:=[],rx:=y,acc:=accum (rs.flatMap (regTokens q all vs check)) f.acc}) := by
  obtain ⟨t,y,ht',H⟩ := RegSerializeTM2.registers_run check q all vs rs f.rx f.acc B hx hB he hw ht hc
  rw [← hr] at H
  have A (out : List Sym) : RegSerializeTM2.frame q all vs out=regFrame {f with acc:=out} := by
    simp [RegSerializeTM2.frame,regFrame,ha,hs,hv]
  rw [A,A] at H
  have E := lift_trace regMap Label.regs (mem f) (RegSerializeTM2.program check) (program check) (regs_prog check) H rfl
  rw [regs_embed,regs_embed] at E
  let g := {f with rs:=[],rx:=y,acc:=accum (rs.flatMap (regTokens q all vs check)) f.acc}
  have J : Turing.TM2.step (program check) (state (.regs .done) g)=some (state (.reverse .reverse) g) := rfl
  exact ⟨t+1,y,by omega,E.thenDo (Steps.cons J (Steps.nil _))⟩

theorem reverse_stage (check : Bool) (f : Frame) (hc : ClearSlotsTM2.clean f.acc) (hr : f.result=[]) :
    Steps (Turing.TM2.step (program check)) (f.acc.length+2) (state (.reverse .reverse) f)
      (state .done {f with acc:=[],result:=f.acc.reverse}) := by
  have H := StackCopyTM2.reverse_run f.acc [] [] hc
  simp only [List.append_nil] at H
  have E := lift_trace reverseMap Label.reverse (mem f) StackCopyTM2.program (program check) (reverse_prog check) H rfl
  rw [reverse_embed,reverse_embed] at E
  have id : {f with result:=[]} = f := by cases f; simp_all
  rw [id] at E
  let g := {f with acc:=[],result:=f.acc.reverse}
  have J : Turing.TM2.step (program check) (state (.reverse .done) g)=some (state .done g) := rfl
  exact E.thenDo (Steps.cons J (Steps.nil _))

def headerOut (vs : List VertexCode) (fs : List FlagCode) := accum (headerTokens vs fs) []
def flagOut (vs : List VertexCode) (fs : List FlagCode) := accum (fs.flatMap (flagTokens vs)) (headerOut vs fs)
def fullOut (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (fs : List FlagCode) (rs : List Code) (check : Bool) :=
  accum (rs.flatMap (regTokens q all vs check)) (flagOut vs fs)
def budget (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (fs : List FlagCode) (rs : List Code) (check : Bool) (B : Nat) :=
  1+(7*(rows (annotated q all)).length+9)+
  (7*(records (vs.map (key vertexFields))).length+2*(records (fs.map (key flagFields))).length+vs.length+fs.length+23)+
  (fs.length*(40*B+10*(records (vs.map (key vertexFields))).length+100)+2)+
  (rs.length*RegSerializeTM2.rowBudget q all vs B ((flagOut vs fs).length+rs.length*(4*(vs.length+1)+2))+2)+
  (fullOut q all vs fs rs check).length+2
theorem serialize_run (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (vs : List VertexCode)
    (fs : List FlagCode) (rs : List Code) (check : Bool) (B : Nat)
    (hb : 3≤B) (hf : ∀ f∈fs,f.wire≤B ∧ f.index+1≤B)
    (hr : ∀ r∈rs,∀ a,RegSerializeTM2.values (RegSerializeTM2.raw r) a≤B)
    (he : ∀ r∈rs,∀ b c,ep r b c∈all) (hw : ∀ e∈all,logicalVertex q e≤B)
    (ht : ∀ e∈all,(terminals q all (logicalVertex q e)).length≤B) :
    ∃ t f,t≤budget q all vs fs rs check B ∧
      f.result=word (BitLanguage.toBits (serializeTokens vs fs rs ⟨0,.terminal,0⟩ flagEnds
           (NumericGraph.physicalRegister q all) (NumericGraph.stored check))) ∧
      Steps (Turing.TM2.step (program check)) t (initialState (initial q all vs fs rs)) (state .done f) := by
  let f0 := initial q all vs fs rs
  have A := init_stage check f0 rfl rfl rfl rfl
  obtain ⟨a,ha,H⟩ := prep_stage check f0 (annotated q all) rfl rfl
  let f1 := {f0 with swap:=rows (swapped q all)}
  obtain ⟨b,hb',I⟩ := header_stage check f1 vs fs rfl rfl
  let f2 := {f1 with acc:=headerOut vs fs}
  obtain ⟨c,w,k,i,hc,J⟩ := flag_stage check f2 vs fs B rfl rfl (by change 0≤B; omega) (by change 0≤B; omega) (by change 0≤B; omega) hb hf
  let f3 := {f2 with fs:=[],fw:=w,fk:=k,fi:=i,acc:=flagOut vs fs}
  have hclean : ClearSlotsTM2.clean f3.acc := clean_accum _ _ (clean_accum _ _ (by simp [ClearSlotsTM2.clean]))
  have hrow : ∀ a,RegSerializeTM2.values f3.rx a≤B := by
    intro a; cases a <;> first | exact Nat.zero_le _ | change 1≤B; omega
  obtain ⟨d,y,hd,K⟩ := reg_stage check f3 q all vs rs B rfl rfl rfl rfl hrow hr he hw ht hclean
  let f4 := {f3 with rs:=[],rx:=y,acc:=fullOut q all vs fs rs check}
  have hclean' : ClearSlotsTM2.clean f4.acc := clean_accum _ _ hclean
  have L := reverse_stage check f4 hclean' rfl
  let f5 := {f4 with acc:=[],result:=f4.acc.reverse}
  refine ⟨1+a+b+c+d+(f4.acc.length+2),f5,?_,?_,?_⟩
  · unfold budget
    dsimp [f4,f3,f2,f1,f0,initial] at ha hb' hc hd ⊢
    omega
  · change (fullOut q all vs fs rs check).reverse=_
    unfold fullOut flagOut headerOut
    rw [serialize_accum,List.reverse_reverse]
  · exact (((((A.thenDo H).thenDo I).thenDo J).thenDo K).thenDo L)
#print axioms serialize_run
end ViramelisII.SerializeAllTM2
