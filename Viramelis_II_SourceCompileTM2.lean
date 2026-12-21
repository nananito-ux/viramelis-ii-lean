module
public import Viramelis_II_CompilerHeaderTM2
public import Viramelis_II_MachineFrame

@[expose] public section
namespace ViramelisII.SourceCompileTM2
open FieldMachine (Sym)
open Controller (Steps Slot)
open TM2Bridge (Idx Vars blankVars Stacks setTemp)
open RebasedRefTM2 (baseStack kStack scratchStack outStack offsetStack setOffset)
open CompilerHeaderTM2 (nStack jStack refStack)
open MachineFrame
open Turing.TM2.Stmt
open GateEmitTM2 (field gateInputs gateAcc accumulation refSize remap rfield)
open SourceBits (Code Gate)
local instance : Inhabited Sym := ⟨.blank⟩

def blankFrame : Stacks := fun _ => []
def savedFrame (n j o : Nat) : Stacks
  | .tape .c true => List.replicate n .one
  | .tape .d true => List.replicate j .one
  | .tape .u true => List.replicate o .one
  | _ => []

def idMap : StackMap Idx Idx := ⟨id,some,by intro i; rfl,by intro g i h; simpa using h.symm⟩

inductive Label
  | header (q : CompilerHeaderTM2.Label)
  | gates (q : GateEmitTM2.Label)
  | moveRef | output (q : RebasedRefTM2.Label) | pickZero | pickOut | done | bad
noncomputable instance : Fintype Label := derive_fintype% Label
abbrev Stmt := Turing.TM2.Stmt (fun _ : Idx => Sym) Label Vars
abbrev Cfg := Turing.TM2.Cfg (fun _ : Idx => Sym) Label Vars
def jump (l : Label) : Stmt := .load (fun _ => blankVars) (.goto (fun _ => l))
def one (v : Vars) : Bool := decide (v.temp = Sym.one)
def zero (v : Vars) : Bool := decide (v.temp = Sym.zero)
def blank (v : Vars) : Bool := decide (v.temp = Sym.blank)

def program : Label → Stmt
  | .header .done => jump (.gates .next)
  | .header .bad => jump .bad
  | .header q => liftStmt idMap Label.header (CompilerHeaderTM2.program q)
  | .gates .done => push .io (fun _ => .zero) (jump .moveRef)
  | .gates .bad => jump .bad
  | .gates q => liftStmt idMap Label.gates (GateEmitTM2.program q)
  | .moveRef => peek refStack setTemp (branch blank (jump (.output .scan))
      (pop refStack setTemp (push .io (fun _ => .one) (jump .moveRef))))
  | .output .done => jump .pickZero
  | .output .bad => jump .bad
  | .output q => liftStmt idMap Label.output (RebasedRefTM2.program q)
  | .pickZero => pop outStack setTemp (branch zero (jump .pickOut) (jump .bad))
  | .pickOut => peek outStack setTemp (branch one
      (pop outStack setTemp (push refStack (fun _ => .one) (jump .pickOut))) (jump .done))
  | .done | .bad => .halt

def state (q : Label) (tail : List Sym) (base k n j o offset : Nat) (acc : List Sym) : Cfg :=
    ⟨some q,blankVars,RebasedRefTM2.mem tail base k 0 acc (setOffset (savedFrame n j o) offset)⟩
def headerState (q : CompilerHeaderTM2.Label) (tail : List Sym) (n j o base offset : Nat) : Cfg :=
    ⟨some (.header q),blankVars,CompilerHeaderTM2.mem tail n j o base offset blankFrame⟩

theorem header_embed (q : CompilerHeaderTM2.Label) (tail : List Sym) (n j o base offset : Nat) :
    embed idMap Label.header blankFrame (CompilerHeaderTM2.cfg q tail n j o base offset blankFrame) =
      headerState q tail n j o base offset := rfl
theorem gate_embed (q : GateEmitTM2.Label) (tail : List Sym) (base k n j o offset : Nat) (acc : List Sym) :
    embed idMap Label.gates blankFrame (GateEmitTM2.cfg q tail base k acc (setOffset (savedFrame n j o) offset)) =
      state (.gates q) tail base k n j o offset acc := rfl
theorem out_embed (q : RebasedRefTM2.Label) (tail : List Sym) (base k n j o offset : Nat) (acc : List Sym) :
    embed idMap Label.output blankFrame (RebasedRefTM2.cfg q tail base k 0 acc (setOffset (savedFrame n j o) offset)) =
      state (.output q) tail base k n j o offset acc := rfl

theorem header_prog (q : CompilerHeaderTM2.Label) :
    program (.header q) = liftStmt idMap Label.header (CompilerHeaderTM2.program q) ∨ CompilerHeaderTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem gate_prog (q : GateEmitTM2.Label) :
    program (.gates q) = liftStmt idMap Label.gates (GateEmitTM2.program q) ∨ GateEmitTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl
theorem out_prog (q : RebasedRefTM2.Label) :
    program (.output q) = liftStmt idMap Label.output (RebasedRefTM2.program q) ∨ RebasedRefTM2.program q = .halt := by
  cases q <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem header_gate_step (tail : List Sym) (n j o base offset : Nat) :
    Turing.TM2.step program (headerState .done tail n j o base offset) =
      some (state (.gates .next) tail base 0 n j o offset []) := by
  simp [program,headerState,state,jump]
  funext k
  cases k with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl

@[simp] theorem frame_ref (n j o offset : Nat) : setOffset (savedFrame n j o) offset refStack = List.replicate o .one := rfl
@[simp] theorem frame_ref_update (n j o offset x : Nat) :
    Function.update (setOffset (savedFrame n j o) offset) refStack (List.replicate x .one) =
      setOffset (savedFrame n j x) offset := by
  funext k
  cases k with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl
@[simp] theorem mem_ref (tail : List Sym) (base k scratch : Nat) (acc : List Sym) (frame : Stacks) :
    RebasedRefTM2.mem tail base k scratch acc frame refStack = frame refStack := rfl
@[simp] theorem mem_ref_update (tail : List Sym) (base k scratch x : Nat) (acc : List Sym) (frame : Stacks) :
    Function.update (RebasedRefTM2.mem tail base k scratch acc frame) refStack (List.replicate x .one) =
      RebasedRefTM2.mem tail base k scratch acc (Function.update frame refStack (List.replicate x .one)) := by
  funext z; cases z with
  | io => rfl
  | tape s b => cases s <;> cases b <;> rfl

theorem gate_done (base k n j o offset : Nat) (acc : List Sym) :
    Turing.TM2.step program (state (.gates .done) [] base k n j o offset acc) =
      some (state .moveRef [.zero] base k n j o offset acc) := by
  simp [program,state,jump,RebasedRefTM2.mem_io,RebasedRefTM2.mem_upd_io]
theorem move_one (tail : List Sym) (base k n j o offset : Nat) (acc : List Sym) :
    Turing.TM2.step program (state .moveRef tail base k n j (o+1) offset acc) =
      some (state .moveRef (.one::tail) base k n j o offset acc) := by
  simp [program,state,jump,setTemp,blank,RebasedRefTM2.mem_io,RebasedRefTM2.mem_upd_io,
    RebasedRefTM2.head_marks]
theorem move_zero (tail : List Sym) (base k n j offset : Nat) (acc : List Sym) :
    Turing.TM2.step program (state .moveRef tail base k n j 0 offset acc) =
      some (state (.output .scan) tail base k n j 0 offset acc) := by simp [program,state,jump,setTemp,blank]
theorem move_run (o base k n j offset : Nat) (tail acc : List Sym) :
    Steps (Turing.TM2.step program) (o+1)
      (state .moveRef tail base k n j o offset acc)
      (state (.output .scan) (List.replicate o .one++tail) base k n j 0 offset acc) := by
  induction o generalizing tail with
  | zero => simpa using Steps.cons (move_zero tail base k n j offset acc) (Steps.nil _)
  | succ o ih =>
    simpa [List.replicate_succ',List.append_assoc] using
      (Steps.cons (move_one tail base k n j o offset acc) (ih (.one::tail)))

theorem out_done (base k n j offset : Nat) (acc : List Sym) :
    Turing.TM2.step program (state (.output .done) [] base k n j 0 offset acc) =
      some (state .pickZero [] base k n j 0 offset acc) := rfl
theorem pick_zero (base k n j offset : Nat) (acc : List Sym) :
    Turing.TM2.step program (state .pickZero [] base k n j 0 offset (.zero::acc)) =
      some (state .pickOut [] base k n j 0 offset acc) := by
  simp [program,state,jump,setTemp,zero,RebasedRefTM2.mem_out,RebasedRefTM2.mem_upd_out]
theorem pick_one (base k n j o offset : Nat) (acc : List Sym) :
    Turing.TM2.step program (state .pickOut [] base k n j o offset (.one::acc)) =
      some (state .pickOut [] base k n j (o+1) offset acc) := by
  simp [program,state,jump,setTemp,one,RebasedRefTM2.mem_out,RebasedRefTM2.mem_upd_out,← List.replicate_succ]
theorem pick_end (base k n j o offset : Nat) (acc : List Sym)
    (h : acc.head?.getD .blank ≠ .one) :
    Turing.TM2.step program (state .pickOut [] base k n j o offset acc) =
      some (state .done [] base k n j o offset acc) := by
  simp [program,state,jump,setTemp,one,RebasedRefTM2.mem_out,h]
theorem pick_run (q base k n j o offset : Nat) (acc : List Sym) (h : acc.head?.getD .blank ≠ .one) :
    Steps (Turing.TM2.step program) (q+1)
      (state .pickOut [] base k n j o offset (List.replicate q .one++acc))
      (state .done [] base k n j (o+q) offset acc) := by
  induction q generalizing o with
  | zero => simpa using Steps.cons (pick_end base k n j o offset acc h) (Steps.nil _)
  | succ q ih =>
    have H := Steps.cons (pick_one base k n j o offset (List.replicate q .one++acc)) (ih (o+1))
    have E : o+1+q = o+(q+1) := by omega
    rw [E] at H
    simpa [List.replicate_succ] using H

theorem accumulation_head (gs : List SourceWireRanks.NumericGate) (acc : List Sym)
    (h : acc.head?.getD .blank ≠ .one) :
    (accumulation gs acc).head?.getD .blank ≠ .one := by
  induction gs generalizing acc with
  | nil => exact h
  | cons g gs ih => exact ih (gateAcc g acc) (by simp [gateAcc])

theorem output_run (base k n j o offset : Nat) (acc : List Sym)
    (h : acc.head?.getD .blank ≠ .one) :
    let out := RebasedRef.reference base k (remap offset) o
    ∃ t ≤ 3*o+2*(k+base+offset)+out+15,
      Steps (Turing.TM2.step program) t
        (state (.gates .done) [] base k n j o offset acc)
        (state .done [] base k n j out offset acc) := by
  let out := RebasedRef.reference base k (remap offset) o
  have H := Steps.cons (gate_done base k n j o offset acc) (move_run o base k n j offset [.zero] acc)
  obtain ⟨t,A,ht⟩ := RebasedRefTM2.rebased_ref_run o base k offset [] acc (savedFrame n j 0)
  have E := lift_trace idMap Label.output blankFrame RebasedRefTM2.program program out_prog A rfl
  rw [out_embed,out_embed] at E
  have F := H.thenDo E
  have G := F.thenDo (Steps.cons (out_done base k n j offset (rfield out acc)) (Steps.nil _))
  simp only [rfield,List.cons_append] at G
  have J := G.thenDo (Steps.cons (pick_zero base k n j offset (List.replicate out .one++acc))
    (pick_run out base k n j 0 offset acc h))
  simp only [Nat.zero_add] at J
  exact ⟨o+1+1+t+1+(out+1+1),by omega,J⟩

def sourceInput (c : Code) : List Sym :=
    field c.exMinusOne (field c.universals (field c.output (gateInputs c.gates)))
theorem sourceInput_eq (c : Code) : sourceInput c = RecordLookupTM2.word (SourceBits.encodeSource c) := by
  have H (gs : List Gate) : gateInputs gs = RecordLookupTM2.word (BitLanguage.toBits (gs.flatMap SourceBits.gateTokens)) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      simp [gateInputs,GateEmitTM2.gateInput,field,SourceBits.gateTokens,BitLanguage.toBits,BitLanguage.token,
        RecordLookupTM2.word,RecordLookupTM2.bit,List.append_assoc] at *
      rw [ih]
  simp [sourceInput,H,SourceBits.encodeSource,SourceBits.tokens,field,BitLanguage.toBits,BitLanguage.token,
    RecordLookupTM2.word,RecordLookupTM2.bit,List.append_assoc]

/-- Valid-mode raw header, chronological gate table, and rebased output ID
in a single actual finite controller. Source-format validation is a
separate already verified machine. No dependent gate objects are used. -/
theorem source_run (check : Bool) (c : Code) (h : check=true → c.exMinusOne=0) :
    let n := c.exMinusOne
    let j := c.universals
    let o := c.output
    let k := c.gates.length
    let base := SourceWireRanks.genBase n j
    let offset := if check then 3 else 2+n
    let gs := RebasedRef.gates base 0 (remap offset) c.gates
    let out := RebasedRef.reference base k (remap offset) o
    ∃ t ≤ n+j+4*o+2*refSize c.gates+k*(8*(base+k)+6*offset+40)+2*(k+base+offset)+out+21,
      Steps (Turing.TM2.step program) t (headerState (.start check) (sourceInput c) 0 0 0 0 0)
        (state .done [] base k n j out offset (accumulation gs [])) := by
  let n := c.exMinusOne
  let j := c.universals
  let o := c.output
  let k := c.gates.length
  let base := SourceWireRanks.genBase n j
  let off := if check then 3 else 2+n
  let gs := RebasedRef.gates base 0 (remap off) c.gates
  let acc := accumulation gs []
  let out := RebasedRef.reference base k (remap off) o
  have A := CompilerHeaderTM2.header_run check n j o (gateInputs c.gates) blankFrame h
  have B := lift_trace idMap Label.header blankFrame CompilerHeaderTM2.program program header_prog A rfl
  rw [header_embed,header_embed] at B
  obtain ⟨t,ht,C⟩ := GateEmitTM2.gate_loop c.gates base 0 off [] (savedFrame n j o)
  have D := lift_trace idMap Label.gates blankFrame GateEmitTM2.program program gate_prog C rfl
  rw [gate_embed,gate_embed] at D
  have E := (B.thenDo (Steps.cons (header_gate_step (gateInputs c.gates) n j o base off) D))
  obtain ⟨u,hu,F⟩ := output_run base k n j o off acc (accumulation_head gs [] (by decide))
  simp only [Nat.zero_add] at E
  have G := E.thenDo F
  refine ⟨n+j+o+4+(t+1)+u,?_,?_⟩
  · change t ≤ 2*refSize c.gates + k*(8*(base+0+k)+6*off+40)+1 at ht
    simp only [Nat.add_zero] at ht
    dsimp only [n,j,o,k,base,off,out] at *
    omega
  · exact G


theorem input_gate_length (gs : List Gate) : (gateInputs gs).length = refSize gs+3*gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp [gateInputs,GateEmitTM2.gateInput,field,refSize,List.length_append,List.length_replicate,List.length_cons] at *
    omega

theorem input_length (c : Code) :
    (sourceInput c).length = c.exMinusOne+c.universals+c.output+refSize c.gates+3*c.gates.length+3 := by
  simp [sourceInput,field,List.length_append,List.length_replicate,List.length_cons,input_gate_length]
  omega

theorem reference_bound (base k offset q : Nat) :
    RebasedRef.reference base k (remap offset) q ≤ base+k+q+offset := by
  unfold RebasedRef.reference remap
  split
  · omega
  · split <;> omega

/-- Uniform quadratic time in the actual unary source encoding length
for the header, source gate table, and rebased output ID. This is only
the source circuit stage, not the whole graph reduction. -/
theorem source_run_poly (check : Bool) (c : Code) (h : check=true → c.exMinusOne=0) :
    let n := c.exMinusOne
    let j := c.universals
    let o := c.output
    let k := c.gates.length
    let base := SourceWireRanks.genBase n j
    let offset := if check then 3 else 2+n
    let gs := RebasedRef.gates base 0 (remap offset) c.gates
    let out := RebasedRef.reference base k (remap offset) o
    ∃ t ≤ 200*((sourceInput c).length+1)^2,
      Steps (Turing.TM2.step program) t (headerState (.start check) (sourceInput c) 0 0 0 0 0)
        (state .done [] base k n j out offset (accumulation gs [])) := by
  obtain ⟨t,ht,H⟩ := source_run check c h
  refine ⟨t,?_,H⟩
  let M := (sourceInput c).length+1
  let n := c.exMinusOne
  let j := c.universals
  let o := c.output
  let k := c.gates.length
  let base := SourceWireRanks.genBase n j
  let off := if check then 3 else 2+n
  let out := RebasedRef.reference base k (remap off) o
  have hM : 1 ≤ M := by dsimp [M]; omega
  have hL : n+j+o+refSize c.gates+3*k+3+1 = M := by dsimp [M,n,j,o,k]; rw [input_length]
  have hn : n ≤ M := by omega
  have hj : j ≤ M := by omega
  have ho : o ≤ M := by omega
  have hk : k ≤ M := by omega
  have hr : refSize c.gates ≤ M := by omega
  have hb : base ≤ 5*M := by dsimp [base,SourceWireRanks.genBase]; omega
  have hf : off ≤ 3*M := by dsimp [off]; split <;> omega
  have hout : out ≤ 10*M := by have v := reference_bound base k off o; dsimp [out]; omega
  change t ≤ n+j+4*o+2*refSize c.gates+k*(8*(base+k)+6*off+40)+2*(k+base+off)+out+21 at ht
  have hm : 8*(base+k)+6*off+40 ≤ 106*M := by omega
  have hk' : k*(8*(base+k)+6*off+40) ≤ M*(106*M) := Nat.mul_le_mul hk hm
  have ht' : t ≤ M*(106*M)+57*M := by omega
  have Hsq : M ≤ M*M := by simpa using Nat.mul_le_mul_left M hM
  have Hbound : M*(106*M)+57*M ≤ 200*M^2 := by
    rw [Nat.mul_left_comm M 106 M,Nat.pow_two]
    omega
  exact Nat.le_trans ht' Hbound

#print axioms source_run_poly
#print axioms source_run
end ViramelisII.SourceCompileTM2
