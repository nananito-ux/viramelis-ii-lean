module
public import Viramelis_II_Controller

@[expose] public section
namespace ViramelisII.RawFlag
open Controller
open FieldMachine (Sym Tape syms marks front)
open ClearMachine (blanks)
open TapeStream (bits)

/-- The extra row work tapes are not touched by header or flag processing. -/
def Frame (g G : Memory) : Prop :=
  G .c = g .c ∧ G .d = g .d ∧ G .basis = g .basis

theorem Frame.refl (g : Memory) : Frame g g := ⟨rfl,rfl,rfl⟩

theorem Frame.thenDo {g G K : Memory} (a : Frame g G) (b : Frame G K) : Frame g K :=
  ⟨b.1.trans a.1,b.2.1.trans a.2.1,b.2.2.trans a.2.2⟩

theorem encoded (a : List Unit) (r : List Bool) :
    syms (bits a r) = marks a.length ++ .zero :: syms r := by
  induction a with
  | nil => rfl
  | cons x a ih =>
    change Sym.one :: syms (bits a r) = _
    rw [ih]
    rfl

def returnPC (f : Option (Bool × List Bool)) : FlagPC :=
  match f with | none => .malformed | some (v,_) => .done v

/-- Two raw delimited fields are read, tested against the bound and
witnesses, then the temporary tapes are restored to all blank on success.
The exact input suffix survives in both the success and range-error cases. -/
theorem rawPair (g : Memory) (a b n : List Unit) (u h r : List Bool) (l : List Sym)
    (pa pb pn pu ph : Nat)
    (gi : g .input = ⟨l,syms (bits a (bits b r))⟩)
    (ga : g .a = front (blanks pa)) (gb : g .b = front (blanks pb))
    (gn : g .vertices = front (syms (List.replicate n.length true) ++ QueryMachine.pad pn))
    (gu : g .u = front (syms u ++ QueryMachine.pad pu))
    (gh : g .h = front (syms h ++ QueryMachine.pad ph)) :
    let result := TapeStream.flags n u h [()] (bits a (bits b r)) true
    ∃ k G, Steps (step flagCode) k (flagState .loadA g) (flagState (returnPC result) G) ∧
      k ≤ 10*(a.length+b.length)+40 ∧
      G .input = ⟨.zero :: (marks b.length ++ .zero :: (marks a.length ++ l)),syms r⟩ ∧
      G .vertices = g .vertices ∧ G .u = g .u ∧ G .h = g .h ∧ G .count = g .count ∧ G .root = g .root ∧ Frame g G ∧
      (result.isSome = true →
        G .a = front (blanks (a.length+(pa-a.length))) ∧
        G .b = front (blanks (b.length+(pb-b.length)))) := by
  let i1 : Tape := ⟨.zero::(marks a.length++l),syms (bits b r)⟩
  let i2 : Tape := ⟨.zero::(marks b.length++i1.left),syms r⟩
  let A := front (marks a.length ++ blanks (pa-a.length))
  let B := front (marks b.length ++ blanks (pb-b.length))
  let G1 := put2 g .input .a i1 A
  let G2 := put2 G1 .input .b i2 B
  have x := load_call flagCode FlagPC.loadA _ _ .input .a (by decide)
    rfl g a.length pa l (syms (bits b r)) (by rw [gi,encoded]) ga
  have y := load_call flagCode FlagPC.loadB _ _ .input .b (by decide)
    rfl G1 b.length pb i1.left (syms r)
    (by simp [G1,i1,put2,put,encoded]) (by simpa [G1,put2,put] using gb)
  have readPair : Steps (step flagCode) ((2*a.length+4)+(2*b.length+4))
      (flagState .loadA g) (flagState .rangeA G2) :=
    x.thenDo y
  have origN : G2 .vertices = g .vertices := by simp [G2,G1,put2,put]
  have origU : G2 .u = g .u := by simp [G2,G1,put2,put]
  have origH : G2 .h = g .h := by simp [G2,G1,put2,put]
  have origC : G2 .count = g .count := by simp [G2,G1,put2,put]
  have origR : G2 .root = g .root := by simp [G2,G1,put2,put]
  have origF : Frame g G2 := by simp [Frame,G2,G1,put2,put]
  have origI : G2 .input = i2 := by simp [G2,put2,put]
  have inA : G2 .a = A := by simp [G2,G1,put2,put]
  have inB : G2 .b = B := by simp [G2,put2,put]
  obtain ⟨j,query,cb⟩ := flagQueries G2 a b n u h (pa-a.length) (pb-b.length) pn pu ph
    (by simpa [A,blanks,QueryMachine.pad] using inA)
    (by simpa [B,blanks,QueryMachine.pad] using inB)
    (origN.trans gn) (origU.trans gu) (origH.trans gh)
  have sem : TapeStream.flags n u h [()] (bits a (bits b r)) true =
      if TapeGraphShape.less a n && TapeGraphShape.less b n then
        some (TapeMoves.flag u h a b,r) else none := by
    simp [TapeStream.flags,TapeStream.field_bits]
  dsimp only
  rw [sem]
  by_cases ok : (TapeGraphShape.less a n && TapeGraphShape.less b n) = true
  · rw [ite_eq_left ok] at query ⊢
    let v := TapeMoves.flag u h a b
    let G3 := put G2 .a (front (blanks (a.length+(pa-a.length))))
    let G4 := put G3 .b (front (blanks (b.length+(pb-b.length))))
    have eA := clear_call flagCode (FlagPC.result v) _ _ .a rfl G2
      a.length (pa-a.length) inA
    have eB := clear_call flagCode (FlagPC.clearB v) _ _ .b rfl G3
      b.length (pb-b.length) (by simpa [G3,put] using inB)
    have all : Steps (step flagCode)
        (((2*a.length+4)+(2*b.length+4))+j+(2*a.length+4)+(2*b.length+4))
        (flagState .loadA g) (flagState (.done v) G4) :=
      ((readPair.thenDo query).thenDo eA).thenDo eB
    refine ⟨_,G4,all,by omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [G4,G3,put,i2,i1] using origI
    · simpa [G4,G3,put] using origN
    · simpa [G4,G3,put] using origU
    · simpa [G4,G3,put] using origH
    · simpa [G4,G3,put] using origC
    · simpa [G4,G3,put] using origR
    · simpa [Frame,G4,G3,put] using origF
    · intro _
      simp [G4,G3,put]
  · rw [ite_eq_right ok] at query ⊢
    refine ⟨_,G2,readPair.thenDo query,by omega,origI,origN,origU,origH,origC,origR,origF,?_⟩
    simp

private theorem tailSym (k : Nat) :
    syms (List.replicate k true) = marks k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ]
    change Sym.one :: syms (List.replicate k true) = _
    rw [ih]
    rfl

theorem missingA (g : Memory) (k p : Nat) (l : List Sym)
    (gi : g .input = ⟨l,syms (List.replicate k true)⟩)
    (ga : g .a = front (blanks p)) :
    ∃ G, Steps (step flagCode) (2*k+4) (flagState .loadA g)
      (flagState .malformed G) := by
  have x := load_bad_call flagCode FlagPC.loadA _ _ .input .a (by decide)
    rfl g k p l (by rw [gi,tailSym]) ga
  exact ⟨_,x⟩

theorem missingB (g : Memory) (a : List Unit) (k pa pb : Nat) (l : List Sym)
    (gi : g .input = ⟨l,syms (bits a (List.replicate k true))⟩)
    (ga : g .a = front (blanks pa)) (gb : g .b = front (blanks pb)) :
    ∃ G, Steps (step flagCode) ((2*a.length+4)+(2*k+4)) (flagState .loadA g)
      (flagState .malformed G) := by
  let i1 : Tape := ⟨.zero::(marks a.length++l),syms (List.replicate k true)⟩
  let A := front (marks a.length ++ blanks (pa-a.length))
  let G1 := put2 g .input .a i1 A
  have x := load_call flagCode FlagPC.loadA _ _ .input .a (by decide)
    rfl g a.length pa l (syms (List.replicate k true)) (by rw [gi,encoded]) ga
  have y := load_bad_call flagCode FlagPC.loadB _ _ .input .b (by decide)
    rfl G1 k pb i1.left (by simp [G1,i1,put2,put,tailSym])
    (by simpa [G1,put2,put] using gb)
  exact ⟨_,x.thenDo y⟩

theorem bits_length (a : List Unit) (r : List Bool) :
    (bits a r).length = a.length+1+r.length := by
  induction a with
  | nil => simp [bits]; omega
  | cons x a ih => simp [bits,ih]; omega

/-- Exhaustive raw-input result and a length-only bound for the single-pair
routine. This still does not iterate over the header's count. -/
theorem arbitraryPair (g : Memory) (n : List Unit) (u h s : List Bool)
    (l : List Sym) (pa pb pn pu ph : Nat)
    (gi : g .input = ⟨l,syms s⟩)
    (ga : g .a = front (blanks pa)) (gb : g .b = front (blanks pb))
    (gn : g .vertices = front (syms (List.replicate n.length true) ++ QueryMachine.pad pn))
    (gu : g .u = front (syms u ++ QueryMachine.pad pu))
    (gh : g .h = front (syms h ++ QueryMachine.pad ph)) :
    ∃ k G, Steps (step flagCode) k (flagState .loadA g)
        (flagState (returnPC (TapeStream.flags n u h [()] s true)) G) ∧ k ≤ 10*s.length+40 := by
  obtain ⟨xs,j,rfl⟩ := TapeStream.raw_form s
  match xs with
  | [] =>
    obtain ⟨G,tr⟩ := missingA g j pa l gi ga
    refine ⟨2*j+4,G,?_,?_⟩
    · simpa [TapeStream.encodePrefix,TapeStream.flags,TapeStream.field_partial,returnPC] using tr
    · simp [TapeStream.encodePrefix]
      omega
  | [a] =>
    obtain ⟨G,tr⟩ := missingB g a j pa pb l gi ga gb
    refine ⟨(2*a.length+4)+(2*j+4),G,?_,?_⟩
    · simpa [TapeStream.encodePrefix,TapeStream.flags,TapeStream.field_bits,
        TapeStream.field_partial,returnPC] using tr
    · simp [TapeStream.encodePrefix,bits_length]
      omega
  | a::b::xs =>
    let r := TapeStream.encodePrefix xs (List.replicate j true)
    obtain ⟨k,G,tr,time,_⟩ := rawPair g a b n u h r l pa pb pn pu ph gi ga gb gn gu gh
    have e : (TapeStream.encodePrefix (a::b::xs) (List.replicate j true)).length =
        a.length+1+(b.length+1+r.length) := by
      change (bits a (bits b r)).length = _
      simp [bits_length]
    exact ⟨k,G,tr,by omega⟩

#print axioms arbitraryPair
#print axioms rawPair
end ViramelisII.RawFlag
