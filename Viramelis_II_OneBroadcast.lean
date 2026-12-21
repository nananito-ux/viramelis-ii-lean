module
public import Viramelis_II_CheckReduction

@[expose] public section
namespace ViramelisII

/-- All recorded data outcomes, including the control outcome. The latter is
observed first; remaining bases depend only on this observed bit. -/
def branchAllows {P R : Type} (pair : R → EdgePair P) (controlSite : R)
    (basis : Bool → R → Bool) (u : Bits P) (out : Bits R) : Prop :=
  allows (basis (out controlSite)) (fun r => edgeParity u (pair r).1)
    (fun r => edgeParity u (pair r).2) out

/-- Offset correction is determined by the public reference for the flag
transcript. In particular only the corrected control bit enters the branch. -/
def outcomeShift {P R : Type} (pair : R → EdgePair P) (x : Bits P) (out : Bits R) : Bits R :=
  fun r => Bool.xor (edgeParity x (pair r).1) (out r)

def transcriptBasis {P R : Type} (pair : R → EdgePair P) (controlSite : R)
    (basis : Bool → R → Bool) (x : Bits P) (s : Bool) (r : R) : Bool :=
  toggleBasis x (pair r) (basis (Bool.xor (edgeParity x (pair controlSite).1) s) r)

private theorem local_xor_undo (a b : Bool) : Bool.xor a (Bool.xor a b) = b := by
  cases a <;> cases b <;> decide

private theorem local_xor_diff (a b : Bool) : Bool.xor a b = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem outcome_shift_twice {P R : Type} (pair : R → EdgePair P) (x : Bits P) (out : Bits R) :
    outcomeShift pair x (outcomeShift pair x out) = out :=
  funext fun r => local_xor_undo (edgeParity x (pair r).1) (out r)

theorem branch_shift_iff {P R : Type} (pair : R → EdgePair P) (c : R)
    (basis : Bool → R → Bool) (x u : Bits P) (out : Bits R) :
    branchAllows pair c (transcriptBasis pair c basis x) (shiftWord x u) (outcomeShift pair x out) ↔
      branchAllows pair c basis u out := by
  simp only [branchAllows, allows, transcriptBasis, outcomeShift, local_xor_undo, parity_shift, toggleBasis]
  exact forall_congr' fun r =>
    site_shift (edgeParity x (pair r).1) (edgeParity x (pair r).2) (basis (out c) r)
      (edgeParity u (pair r).1) (edgeParity u (pair r).2) (out r)

/-- The support relation is not vacuous: measuring in a mismatched basis
permits the first bit as an outcome too. -/
theorem branch_support_nonempty {P R : Type} (pair : R → EdgePair P) (c : R)
    (basis : Bool → R → Bool) (u : Bits P) :
    ∃ out, branchAllows pair c basis u out :=
  ⟨fun r => edgeParity u (pair r).1, fun _ _ => rfl⟩

namespace MarkProgram
variable {n : Nat} {J V : Type} {phi : (Fin (n+1) → Bool) → (J → Bool) → Bool}
variable (p : MarkProgram n J V phi)

def cSite : p.Registry := .inl ()

def adaptiveBasis (s : Bool) : p.Registry → Bool :=
  p.pack false (fun _ => false) (fun _ => true) (fun _ => s)

theorem adaptiveBasis_control (s : Bool) : p.adaptiveBasis s p.cSite = false := rfl

theorem adaptive_separation {h : Bits V} (ha : h p.a = false) (hn : ∃ v, h v = true) (u : Bits V) :
    ∃ r, separates (p.pair r) (p.adaptiveBasis (edgeParity u (p.a,p.b)) r) u h := by
  obtain hc | ⟨r, hr | hr⟩ | ⟨l,hl⟩ := p.adaptive ha hn u
  · exact ⟨p.cSite,hc⟩
  · exact ⟨.inr (.inl (r,false)),hr⟩
  · exact ⟨.inr (.inl (r,true)),hr⟩
  · exact ⟨.inr (.inr l),hl⟩

section
variable [DecidableEq V] [DecidableEq p.Registry]
variable (all : List (DataRealization.Endpoint p.Registry)) (hall : ∀ e, e ∈ all)

abbrev PhysicalWord := Bits (DataRealization.Phys p.pair all)
abbrev physCover := FlagPaths.cover (DataRealization.chainLength p.pair all)
  (DataRealization.terminalColour p.pair all)
abbrev physPair := DataRealization.physicalRegister p.pair all hall

theorem zero_control_parities (u : p.PhysicalWord all) (hu : ZeroFlags (p.physCover all).flags u) :
    let G := p.physCover all
    let pair := p.physPair all hall
    edgeParity u (pair p.cSite).1 = edgeParity (G.descend u) (p.a,p.b) ∧
    edgeParity u (pair p.cSite).2 = edgeParity (G.descend u) (p.a,p.b) := by
  dsimp only
  rw [← (p.physCover all).pull_descend hu]
  have hm := DataRealization.mapped_register p.pair all hall p.cSite
  exact ⟨by rw [(p.physCover all).edge_preserved]; exact congrArg (fun r => edgeParity ((p.physCover all).descend u) r.1) hm,
    by rw [(p.physCover all).edge_preserved]; exact congrArg (fun r => edgeParity ((p.physCover all).descend u) r.2) hm⟩

theorem zero_control_outcome (u : p.PhysicalWord all) (hu : ZeroFlags (p.physCover all).flags u)
    (out : Bits p.Registry) (ho : branchAllows (p.physPair all hall) p.cSite p.adaptiveBasis u out) :
    out p.cSite = edgeParity ((p.physCover all).descend u) (p.a,p.b) := by
  have hc := ho p.cSite
  change siteAllows false (edgeParity u (p.physPair all hall p.cSite).1)
    (edgeParity u (p.physPair all hall p.cSite).2) (out p.cSite) at hc
  obtain ⟨h₁,h₂⟩ := p.zero_control_parities all hall u hu
  rw [h₁,h₂] at hc
  exact (control_outcome p.a p.b ((p.physCover all).descend u) _).mp hc

/-- On the zero flag transcript no outcome record has positive support
for distinct rooted messages. -/
theorem one_broadcast_zero_disjoint (u v : p.PhysicalWord all)
    (huz : ZeroFlags (p.physCover all).flags u) (hvz : ZeroFlags (p.physCover all).flags v)
    (hua : u ((p.physCover all).rep p.a) = false) (hva : v ((p.physCover all).rep p.a) = false)
    (hne : u ≠ v) :
    ¬ ∃ out, branchAllows (p.physPair all hall) p.cSite p.adaptiveBasis u out ∧
      branchAllows (p.physPair all hall) p.cSite p.adaptiveBasis v out := by
  rintro ⟨out,ho,ho'⟩
  let G := p.physCover all
  let pair := p.physPair all hall
  let h := shiftWord u v
  have hh0 : ZeroFlags G.flags h := by
    intro f
    change edgeParity (shiftWord u v) (G.flags f) = false
    rw [parity_shift, huz f, hvz f]
    rfl
  have hhroot : G.descend h p.a = false := by change Bool.xor _ _ = false; rw [hua,hva]; rfl
  have hnon : ∃ w, G.descend h w = true := by
    apply Classical.byContradiction
    intro hnone
    apply hne
    funext w
    have hc := congrFun (G.pull_descend hh0) w
    have hfalse : G.descend h (G.proj w) = false := by
      cases hb : G.descend h (G.proj w)
      · rfl
      · exact (hnone ⟨_,hb⟩).elim
    exact (local_xor_diff _ _).mp (hc.symm.trans hfalse)
  have hc := p.zero_control_outcome all hall u huz out ho
  obtain ⟨r,hr⟩ := p.adaptive_separation hhroot hnon (G.descend u)
  have hm := DataRealization.mapped_register p.pair all hall r
  change G.mapRegister (pair r) = p.pair r at hm
  have hh := (G.separation_preserved (pair r) (p.adaptiveBasis (out p.cSite) r)
    (G.descend u) (G.descend h)).mpr (by rwa [hm,hc])
  rw [G.pull_descend huz, G.pull_descend hh0] at hh
  have hsep := (graph_pair_separation (fun r => (pair r).1) (fun r => (pair r).2)
    (p.adaptiveBasis (out p.cSite)) u h).mpr ⟨r,hh⟩
  apply hsep
  refine ⟨out,ho,?_⟩
  have he : (fun w => Bool.xor (u w) (h w)) = v := shift_twice u v
  rw [he]
  exact ho'

/-- The measured control setting is fixed before the extra bit is known. -/
theorem transcript_control_setting (x : p.PhysicalWord all) (s : Bool) :
    transcriptBasis (p.physPair all hall) p.cSite p.adaptiveBasis x s p.cSite =
      toggleBasis x (p.physPair all hall p.cSite) false := rfl

/-- Exact, nonadaptive within each branch, on every attainable flag transcript. -/
theorem one_broadcast_transcript_disjoint (x u v : p.PhysicalWord all)
    (hx : x ((p.physCover all).rep p.a) = false)
    (hua : u ((p.physCover all).rep p.a) = false) (hva : v ((p.physCover all).rep p.a) = false)
    (huf : SameFlags (p.physCover all).flags x u) (hvf : SameFlags (p.physCover all).flags x v)
    (hne : u ≠ v) :
    let b := transcriptBasis (p.physPair all hall) p.cSite p.adaptiveBasis x
    ¬ ∃ out, branchAllows (p.physPair all hall) p.cSite b u out ∧
      branchAllows (p.physPair all hall) p.cSite b v out := by
  intro b
  rintro ⟨out,ho,ho'⟩
  let pair := p.physPair all hall
  have h₁ := (zeroFlags_shift_iff (p.physCover all).flags x u).mpr huf
  have h₂ := (zeroFlags_shift_iff (p.physCover all).flags x v).mpr hvf
  have h₃ : shiftWord x u ≠ shiftWord x v := by
    intro he
    apply hne
    simpa only [shift_twice] using congrArg (shiftWord x) he
  apply p.one_broadcast_zero_disjoint all hall (shiftWord x u) (shiftWord x v) h₁ h₂
    ((shift_root x u _ hx).trans hua) ((shift_root x v _ hx).trans hva) h₃
  refine ⟨outcomeShift pair x out,?_ ,?_⟩
  · apply (branch_shift_iff pair p.cSite p.adaptiveBasis x (shiftWord x u) (outcomeShift pair x out)).mp
    simpa only [shift_twice, outcome_shift_twice] using ho
  · apply (branch_shift_iff pair p.cSite p.adaptiveBasis x (shiftWord x v) (outcomeShift pair x out)).mp
    simpa only [shift_twice, outcome_shift_twice] using ho'

/-- Realizability and an exact deterministic decoder for each attainable
transcript, without imposing an efficiency bound on the final decoding. -/
theorem one_broadcast_decoder (x : p.PhysicalWord all)
    (hx : x ((p.physCover all).rep p.a) = false) :
    let M := {u : p.PhysicalWord all //
      u ((p.physCover all).rep p.a) = false ∧ SameFlags (p.physCover all).flags x u}
    let b := transcriptBasis (p.physPair all hall) p.cSite p.adaptiveBasis x
    (∀ m : M, ∃ out, branchAllows (p.physPair all hall) p.cSite b m.val out) ∧
    ∃ decode : Bits p.Registry → M, ∀ m out,
      branchAllows (p.physPair all hall) p.cSite b m.val out → decode out = m := by
  intro M b
  letI : Nonempty M := ⟨⟨x,hx,fun _ => rfl⟩⟩
  refine ⟨fun m => branch_support_nonempty _ _ _ m.val,?_⟩
  apply (decoder_iff _).mpr
  intro m m' hne
  exact p.one_broadcast_transcript_disjoint all hall x m.val m'.val hx m.property.1 m'.property.1
    m.property.2 m'.property.2 (fun he => hne (Subtype.ext he))

end
end MarkProgram
end ViramelisII
