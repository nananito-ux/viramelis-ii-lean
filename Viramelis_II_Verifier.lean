module
public import Viramelis_II_Serialization

@[expose] public section
namespace ViramelisII
namespace NumberedGraph

abbrev Word (g : NumberedGraph) := Fin g.count → Bool
abbrev Setting (g : NumberedGraph) := Fin g.data.length → Bool
def flag (g : NumberedGraph) (i : Fin g.flags.length) := g.flags.get i
def pair (g : NumberedGraph) (i : Fin g.data.length) := (g.data.get i).1
def prescribed (g : NumberedGraph) : g.Setting := fun i => (g.data.get i).2

theorem neg_true (v : Bool) : (!v) = true ↔ v = false := by cases v <;> decide

def validPair (g : NumberedGraph) (u h : g.Word) : Bool :=
  !u g.root && !h g.root &&
  g.flags.all (fun e => !edgeParity u e && !edgeParity h e) &&
  (fiList g.count).any h

def separatesB {P : Type} (p : EdgePair P) (b : Bool) (u h : Bits P) : Bool :=
  edgeParity h p.1 && edgeParity h p.2 &&
    (b == Bool.xor (edgeParity u p.1) (edgeParity u p.2))

theorem separatesB_spec {P : Type} (p : EdgePair P) (b : Bool) (u h : Bits P) :
    separatesB p b u h = true ↔ separates p b u h := by
  simp [separatesB,separates,and_assoc]

theorem validPair_spec (g : NumberedGraph) (u h : g.Word) :
    g.validPair u h = true ↔
      u g.root = false ∧ h g.root = false ∧ ZeroFlags g.flag u ∧ ZeroFlags g.flag h ∧
        ∃ v, h v = true := by
  simp only [validPair, Bool.and_eq_true, neg_true, List.all_eq_true,
    List.any_eq_true]
  constructor
  · rintro ⟨⟨⟨hu,hh⟩,hf⟩,⟨v,_,hit⟩⟩
    exact ⟨hu,hh,fun i => (hf (g.flag i) (List.getElem_mem i.isLt)).1,
      fun i => (hf (g.flag i) (List.getElem_mem i.isLt)).2, v,hit⟩
  · rintro ⟨hu,hh,hfu,hfh,v,hit⟩
    refine ⟨⟨⟨hu,hh⟩,?_⟩,⟨v,mem_fiList v,hit⟩⟩
    intro e he
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp he
    exact hi ▸ And.intro (hfu i) (hfh i)

/-- A bad case gives two rooted, distinct messages in the normalized layer
with overlapping outcomes. Zero flag difference is encoded by h. -/
def badCase (g : NumberedGraph) (b : g.Setting) (u h : g.Word) : Bool :=
  g.validPair u h && !(fiList g.data.length).any (fun i => separatesB (g.pair i) (b i) u h)

theorem badCase_spec (g : NumberedGraph) (b : g.Setting) (u h : g.Word) :
    g.badCase b u h = true ↔
      u g.root = false ∧ h g.root = false ∧ ZeroFlags g.flag u ∧ ZeroFlags g.flag h ∧
      (∃ v, h v = true) ∧ ¬ ∃ i, separates (g.pair i) (b i) u h := by
  simp only [badCase, Bool.and_eq_true, neg_true, ← Bool.not_eq_true, List.any_eq_true,
    mem_fiList, true_and, separatesB_spec, validPair_spec, and_assoc]

theorem accept_iff (g : NumberedGraph) (b : g.Setting) :
    (∀ u h, g.badCase b u h = false) ↔
      FlagCover.SettingsAccepted g.root g.pair b (ZeroFlags g.flag) := by
  classical
  constructor
  · intro test u h hu hh zu zh nz
    apply Classical.byContradiction
    intro no
    have yes := (g.badCase_spec b u h).mpr ⟨hu,hh,zu,zh,nz,no⟩
    rw [test u h] at yes
    contradiction
  · intro accept u h
    cases hp : g.badCase b u h
    · rfl
    · obtain ⟨hu,hh,zu,zh,nz,no⟩ := (g.badCase_spec b u h).mp hp
      exact False.elim (no (accept u h hu hh zu zh nz))

theorem check_certificate_iff (g : NumberedGraph) :
    (∃ u h, g.badCase g.prescribed u h = true) ↔
      ¬ FlagCover.SettingsAccepted g.root g.pair g.prescribed (ZeroFlags g.flag) := by
  rw [← g.accept_iff]
  classical
  constructor
  · rintro ⟨u,h,yes⟩ all
    rw [all u h] at yes
    contradiction
  · intro hn
    apply Classical.byContradiction
    intro no
    apply hn
    intro u h
    cases t : g.badCase g.prescribed u h
    · rfl
    · exact False.elim (no ⟨u,h,t⟩)

theorem fix_quantifiers_iff (g : NumberedGraph) :
    (∃ b, ∀ u h, g.badCase b u h = false) ↔
      ∃ b, FlagCover.SettingsAccepted g.root g.pair b (ZeroFlags g.flag) :=
  exists_congr (fun b => g.accept_iff b)

theorem all_transcripts_iff (g : NumberedGraph) (b : g.Setting) :
    (∀ u h, g.badCase b u h = false) ↔
      ∀ x₀ : g.Word, x₀ g.root = false →
        FlagCover.LayerAccepted g.flag g.root g.pair x₀
          (fun i => toggleBasis x₀ (g.pair i) (b i)) := by
  rw [g.accept_iff]
  constructor
  · intro h x₀ hx
    exact (FlagCover.transcript_settings_iff _ _ _ x₀ hx b).mpr h
  · intro h
    exact (FlagCover.transcript_settings_iff _ _ _ (fun _ => false) rfl b).mp (h _ rfl)

theorem failure_overlap (g : NumberedGraph) (b : g.Setting) (u h : g.Word)
    (bad : g.badCase b u h = true) :
    ∃ o, allows b (fun j => edgeParity u (g.pair j).1) (fun j => edgeParity u (g.pair j).2) o ∧
      allows b (fun j => edgeParity (shiftWord u h) (g.pair j).1)
        (fun j => edgeParity (shiftWord u h) (g.pair j).2) o := by
  classical
  apply Classical.byContradiction
  intro none
  have hh := (graph_pair_separation (fun j => (g.pair j).1) (fun j => (g.pair j).2) b u h).mp none
  exact ((g.badCase_spec b u h).mp bad).2.2.2.2.2 hh

/-- Number of bits in the two universally quantified words, and number
of bits in the outer existential setting. -/
def wordBits (g : NumberedGraph) := 2*g.count
abbrev settingBits (g : NumberedGraph) := g.data.length

theorem vector_get_ofFn {α : Type} {n : Nat} (f : Fin n → α) :
    (Vector.ofFn f).get = f := by
  funext i
  change (Vector.ofFn f)[i.val] = f i
  simp

/-- The witness is executable on arrays with statically checked lengths. -/
def verify (g : NumberedGraph) (b : Vector Bool g.data.length)
    (u h : Vector Bool g.count) : Bool := g.badCase b.get u.get h.get

theorem verify_check_iff (g : NumberedGraph) :
    (∃ u h : Vector Bool g.count, g.verify (Vector.ofFn g.prescribed) u h = true) ↔
      ¬ FlagCover.SettingsAccepted g.root g.pair g.prescribed (ZeroFlags g.flag) := by
  rw [← g.check_certificate_iff]
  constructor
  · rintro ⟨u,h,yes⟩
    exact ⟨u.get,h.get,by simpa [verify,vector_get_ofFn] using yes⟩
  · rintro ⟨u,h,yes⟩
    exact ⟨Vector.ofFn u,Vector.ofFn h,by simpa [verify,vector_get_ofFn] using yes⟩

theorem verify_fix_iff (g : NumberedGraph) :
    (∃ b : Vector Bool g.data.length, ∀ u h : Vector Bool g.count,
      g.verify b u h = false) ↔
      ∃ b, FlagCover.SettingsAccepted g.root g.pair b (ZeroFlags g.flag) := by
  rw [← g.fix_quantifiers_iff]
  constructor
  · rintro ⟨b,good⟩
    exact ⟨b.get,fun u h => by simpa [verify,vector_get_ofFn] using good (Vector.ofFn u) (Vector.ofFn h)⟩
  · rintro ⟨b,good⟩
    exact ⟨Vector.ofFn b,fun u h => by simpa [verify,vector_get_ofFn] using good u.get h.get⟩

/-- Count candidate row tests, not machine instructions. Short-circuiting
can only decrease this budget. Each site i is visited at most once;
looking up its row in the linked list costs at most p cells. -/
def scanBudget (g : NumberedGraph) := 2+g.flags.length+g.count+g.data.length
def linkedCellBudget (g : NumberedGraph) :=
  g.scanBudget + g.data.length*g.data.length

theorem scanBudget_components (g : NumberedGraph) :
    (fiList g.count).length + g.flags.length + (fiList g.data.length).length + 2 =
      g.scanBudget := by
  simp [fiList,scanBudget]
  omega

example :
    let g : NumberedGraph := ⟨2,0,[],[]⟩
    g.verify (Vector.ofFn g.prescribed) #v[false,false] #v[false,true] = true := by
  decide

example :
    let g : NumberedGraph := ⟨2,0,[(0,1)],[]⟩
    g.verify (Vector.ofFn g.prescribed) #v[false,false] #v[false,true] = false := by
  decide

end NumberedGraph
end ViramelisII
