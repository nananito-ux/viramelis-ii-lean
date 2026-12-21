module
public import Viramelis_II_Verifier

@[expose] public section
namespace ViramelisII
namespace GraphNumbering
open Indexed
variable {P F R : Type} [DecidableEq P] [DecidableEq F] [DecidableEq R]
variable (vs : Table P) (fs : Table F) (rs : Table R)
variable (root : P) (ends : F → P × P) (reg : R → EdgePair P) (stored : R → Bool)

abbrev compiled := serialize vs fs.entries rs.entries root ends reg stored

omit [DecidableEq R] in
@[simp] theorem compiled_flag (i : Fin fs.entries.length) :
    (compiled vs fs rs root ends reg stored).flag
      ⟨i.val, by simp⟩ = pair vs (ends (fs.read i)) :=
  numbered_flag_exact vs fs rs.entries root ends reg stored i

omit [DecidableEq F] in
@[simp] theorem compiled_pair (i : Fin rs.entries.length) :
    (compiled vs fs rs root ends reg stored).pair
      ⟨i.val, by simp⟩ = edgePair vs (reg (rs.read i)) := by
  exact congrArg Prod.fst (numbered_pair_exact vs fs.entries rs root ends reg stored i)

/-- Count casts between the index of a source list and that of its image. -/
def sourceIndex {A B : Type} {xs : List A} {f : A → B} (i : Fin (xs.map f).length) :
    Fin xs.length := ⟨i.val, by rw [← List.length_map f]; exact i.isLt⟩

def rowIndex {A B : Type} {xs : List A} {f : A → B} (i : Fin xs.length) :
    Fin (xs.map f).length := ⟨i.val, by rw [List.length_map]; exact i.isLt⟩

def sourceSetting (b : (compiled vs fs rs root ends reg stored).Setting) : R → Bool :=
  fun r => b (rowIndex (rs.write r))

def encodedSetting (b : R → Bool) : (compiled vs fs rs root ends reg stored).Setting :=
  fun i => b (rs.read (sourceIndex i))

omit [DecidableEq F] in
@[simp] theorem source_encoded (b : R → Bool) :
    sourceSetting vs fs rs root ends reg stored (encodedSetting vs fs rs root ends reg stored b) = b := by
  funext r
  exact congrArg b (rs.read_write r)

omit [DecidableEq F] in
@[simp] theorem source_prescribed :
    sourceSetting vs fs rs root ends reg stored (compiled vs fs rs root ends reg stored).prescribed = stored := by
  funext r
  unfold sourceSetting NumberedGraph.prescribed
  exact (congrArg Prod.snd
    (numbered_pair_exact vs fs.entries rs root ends reg stored (rs.write r))).trans
      (congrArg stored (rs.read_write r))

omit [DecidableEq R] in
theorem zeroFlags_encode (w : Bits P) :
    ZeroFlags (compiled vs fs rs root ends reg stored).flag (w ∘ vs.read) ↔ ZeroFlags ends w := by
  constructor
  · intro hn f
    have hh := hn (rowIndex (fs.write f))
    change edgeParity (w ∘ vs.read)
      ((compiled vs fs rs root ends reg stored).flag ⟨(fs.write f).val,_⟩) = false at hh
    simpa only [compiled_flag, parity_preserved, Table.read_write] using hh
  · intro hp i
    let j : Fin fs.entries.length := sourceIndex i
    have hcast : i = ⟨j.val, by simp⟩ := Fin.ext rfl
    rw [hcast,compiled_flag,parity_preserved]
    exact hp (fs.read j)

theorem settings_transport (b : (compiled vs fs rs root ends reg stored).Setting) :
    FlagCover.SettingsAccepted (compiled vs fs rs root ends reg stored).root
      (compiled vs fs rs root ends reg stored).pair b
      (ZeroFlags (compiled vs fs rs root ends reg stored).flag) ↔
    FlagCover.SettingsAccepted root reg (sourceSetting vs fs rs root ends reg stored b)
      (ZeroFlags ends) := by
  let g := compiled vs fs rs root ends reg stored
  constructor
  · intro hn u h hu hh zu zh nz
    have r₁ : (u ∘ vs.read) g.root = false := by change u (vs.read (vs.write root)) = false; simpa using hu
    have r₂ : (h ∘ vs.read) g.root = false := by change h (vs.read (vs.write root)) = false; simpa using hh
    obtain ⟨v,hv⟩ := nz
    obtain ⟨i,hi⟩ := hn (u ∘ vs.read) (h ∘ vs.read) r₁ r₂
      ((zeroFlags_encode vs fs rs root ends reg stored u).mpr zu)
      ((zeroFlags_encode vs fs rs root ends reg stored h).mpr zh)
      ⟨vs.write v, by change h (vs.read (vs.write v)) = true; simpa using hv⟩
    let j : Fin rs.entries.length := sourceIndex i
    have hcast : i = ⟨j.val, by simp⟩ := Fin.ext rfl
    rw [hcast,compiled_pair] at hi
    refine ⟨rs.read j, ?_⟩
    have eqi : rowIndex (rs.write (rs.read j)) = i := by
      apply Fin.ext
      change (rs.write (rs.read j)).val = i.val
      rw [Table.write_read]
      rfl
    unfold sourceSetting
    rw [eqi,hcast]
    simpa [separates, edgePair, pair, edgeParity] using hi
  · intro hp u h hu hh zu zh nz
    let u' : Bits P := u ∘ vs.write
    let h' : Bits P := h ∘ vs.write
    have wu : u' ∘ vs.read = u := numbered_word_roundtrip vs u
    have wh : h' ∘ vs.read = h := numbered_word_roundtrip vs h
    obtain ⟨v,hv⟩ := nz
    obtain ⟨r,hr⟩ := hp u' h' hu hh
      ((zeroFlags_encode vs fs rs root ends reg stored u').mp (wu ▸ zu))
      ((zeroFlags_encode vs fs rs root ends reg stored h').mp (wh ▸ zh))
      ⟨vs.read v, by change h (vs.write (vs.read v)) = true; simpa using hv⟩
    refine ⟨rowIndex (rs.write r), ?_⟩
    change separates (g.pair ⟨(rs.write r).val,_⟩) (b (rowIndex (rs.write r))) u h
    rw [compiled_pair, Table.read_write, ← wu, ← wh]
    simpa [sourceSetting, separates, edgePair, pair, edgeParity] using hr

end GraphNumbering

namespace MarkProgram
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi) [DecidableEq V] [DecidableEq p.Registry]
variable (js : List J) (hj : ∀ j, j ∈ js)

/-- End-to-end FIX correctness in the two-basis support model. The Boolean
verifier on the actual numeric output has the source circuit's quantifiers. -/
theorem compiled_fix_iff :
    let g := p.numberedGraph js hj (fun _ => false)
    (∃ b : Vector Bool g.data.length, ∀ u h : Vector Bool g.count,
      g.verify b u h = false) ↔ ∃ x, ∀ y, phi x y = true := by
  let vs := p.vertexNumbers js hj
  let fs := p.flagNumbers js hj
  let rs := p.registerNumbers js hj
  let root := (p.enumeratedCover js hj).rep p.a
  let flags := (p.enumeratedCover js hj).flags
  let pairs := p.enumeratedPair js hj
  let stored : p.Registry → Bool := fun _ => false
  let g := GraphNumbering.compiled vs fs rs root flags pairs stored
  change (∃ b : Vector Bool g.data.length, ∀ u h : Vector Bool g.count,
      g.verify b u h = false) ↔ ∃ x, ∀ y, phi x y = true
  rw [g.verify_fix_iff]
  have target :=
    (FlagCover.all_layers_iff flags root pairs).symm.trans (p.enumerated_graph_synthesis_iff js hj)
  refine Iff.trans ?_ target
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨_,(GraphNumbering.settings_transport vs fs rs root flags pairs stored b).mp hb⟩
  · rintro ⟨b,hb⟩
    let enc := GraphNumbering.encodedSetting vs fs rs root flags pairs stored b
    refine ⟨enc,(GraphNumbering.settings_transport vs fs rs root flags pairs stored enc).mpr ?_⟩
    simpa only [enc, GraphNumbering.source_encoded] using hb

end MarkProgram

namespace MarkProgram
variable {J V : Type} {psi : (J → Bool) → Bool}
variable (p : MarkProgram 0 J V (fun _ => psi)) [DecidableEq V] [DecidableEq p.Registry]
variable (js : List J) (hj : ∀ j, j ∈ js)

/-- End-to-end CHECK correctness: the displayed prescribed table has a
verified bad witness exactly when the source circuit is not a tautology. -/
theorem compiled_check_iff :
    let g := p.numberedCheck js hj
    (∃ u h : Vector Bool g.count, g.verify (Vector.ofFn g.prescribed) u h = true) ↔
      ¬ ∀ y, psi y = true := by
  let vs := p.vertexNumbers js hj
  let fs := p.flagNumbers js hj
  let rs := p.registerNumbers js hj
  let root := (p.enumeratedCover js hj).rep p.a
  let flags := (p.enumeratedCover js hj).flags
  let pairs := p.enumeratedPair js hj
  let g := GraphNumbering.compiled vs fs rs root flags pairs p.checkBasis
  change (∃ u h : Vector Bool g.count, g.verify (Vector.ofFn g.prescribed) u h = true) ↔
      ¬ ∀ y, psi y = true
  rw [g.verify_check_iff]
  apply not_congr
  have ht := GraphNumbering.settings_transport vs fs rs root flags pairs p.checkBasis g.prescribed
  rw [GraphNumbering.source_prescribed] at ht
  exact ht.trans ((DataRealization.settings_iff p.pair _ (p.mem_endpointList js hj) p.a p.checkBasis).trans
    p.check_logical_iff)

end MarkProgram
end ViramelisII
