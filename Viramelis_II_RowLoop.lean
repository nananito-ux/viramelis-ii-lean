module
public import Viramelis_II_RowSingle

@[expose] public section
namespace ViramelisII.RowLoop
open Controller
open FieldMachine (Sym Tape syms marks front)
open TapeDirect (U)
open TapeStream (bits)

inductive Phase where
  | next (acc : Bool)
  | row (acc : Bool) (q : RowSingle.Phase)
  | done (acc : Bool)
  | malformed

structure Cfg where
  phase : Phase
  mem : Memory

def next (acc : Bool) (g : Memory) : Cfg := ⟨.next acc,g⟩
def inRow (acc : Bool) (p : RowSingle.Cfg) : Cfg := ⟨.row acc p.phase,p.mem⟩
def startRow (g : Memory) := RowSingle.readCfg (RowRead.state .a g)

def transition (p : Cfg) : Option Cfg :=
  match p.phase with
  | .next acc =>
    if (p.mem .input).head = .blank then some ⟨.done acc,p.mem⟩
    else some (inRow acc (startRow p.mem))
  | .row acc (.done v) => some (next (acc || v) p.mem)
  | .row _ .malformed => some ⟨.malformed,p.mem⟩
  | .row acc q => (RowSingle.transition ⟨q,p.mem⟩).map (inRow acc)
  | .done _ | .malformed => none

theorem liftRow (acc : Bool) {x y : RowSingle.Cfg} {k : Nat}
    (tr : Steps RowSingle.transition k x y) :
    Steps transition k (inRow acc x) (inRow acc y) := by
  apply tr.map (inRow acc)
  intro x y e
  rcases x with ⟨q,g⟩
  cases q with
  | done v => simp [RowSingle.transition] at e
  | malformed => simp [RowSingle.transition] at e
  | _ => simp [transition,inRow,e]

def target (result : Option Bool) : Phase :=
  match result with | none => .malformed | some v => .done v

/-- Decompose the semantic stream scan into one raw row and its suffix.
No result is inferred for an incomplete row. -/
theorem rowsStep (n : U) (u h s : List Bool) (acc : Bool) (ne : s ≠ []) :
    TapeStream.rows n u h s acc = (do
      let (v,tail) ← RowSingle.evalOne n u h s
      TapeStream.rows n u h tail (acc || v)) := by
  obtain ⟨xs,j,rfl⟩ := TapeStream.raw_form s
  match xs with
  | [] =>
    have jpos : j ≠ 0 := by intro e; subst j; exact ne rfl
    cases j with
    | zero => contradiction
    | succ j =>
      rw [TapeStream.rows]
      simp [TapeStream.encodePrefix,TapeStream.read_partial,
        RowSingle.evalOne,RowRead.parse,TapeStream.field_partial]
  | [a] | [a,b] | [a,b,c] | [a,b,c,d] =>
    rw [TapeStream.rows]
    simp [TapeStream.encodePrefix,TapeStream.read_bits,TapeStream.read_partial,
      RowSingle.evalOne,RowRead.parse,TapeStream.field_bits,TapeStream.field_partial]
  | a::b::c::d::q::xs =>
    rw [TapeStream.rows]
    simp [TapeStream.encodePrefix,TapeStream.read_bits,RowSingle.evalOne,
      RowRead.parse,TapeStream.field_bits,RowCore.valid]
    split <;> rename_i good
    · cases TapeDirect.basisValue q <;> rfl
    · rfl

/-- EOF is accepted only between rows. The controller checks every row,
including malformed input after a separating row was already encountered.
The linear-time bound charges each complete row only for bits consumed. -/
theorem loop (g : Memory) (n r : U) (u h s : List Bool) (acc : Bool)
    (sh : RowRead.Initial g n r u h s) :
    ∃ t G, Steps transition t (next acc g) ⟨target (TapeStream.rows n u h s acc),G⟩ ∧
      t ≤ 112*s.length+1 ∧
      (∀ v, TapeStream.rows n u h s acc = some v →
        Nonempty (RowRead.Initial G n r u h [])) := by
  by_cases empty : s = []
  · subst s
    have e : transition (next acc g) = some ⟨.done acc,g⟩ := by
      simp [transition,next,sh.ip,syms,Tape.head]
    rw [TapeStream.rows]
    exact ⟨1,g,.cons e (.nil _),by simp,by intro v _; exact ⟨sh⟩⟩
  · have begin : transition (next acc g) = some (inRow acc (startRow g)) := by
      cases s with
      | nil => exact False.elim (empty rfl)
      | cons x s => cases x <;> simp [transition,next,sh.ip,syms,Tape.head]
    obtain ⟨t,G,tr,budget,out⟩ := RowSingle.oneRow g n r u h s sh
    have sem := rowsStep n u h s acc empty
    cases e : RowSingle.evalOne n u h s with
    | none =>
      rw [e] at tr out sem
      have fail : transition (inRow acc ⟨.malformed,G⟩) = some ⟨.malformed,G⟩ := rfl
      have path := (Steps.cons begin (liftRow acc tr)).thenDo (Steps.cons fail (.nil _))
      have sz : 1 ≤ s.length := by cases s <;> simp_all
      exact ⟨t+2,G,by simpa [sem,target] using path,by omega,by simp [sem]⟩
    | some p =>
      rcases p with ⟨v,tail⟩
      rw [e] at tr out sem
      obtain ⟨⟨shape⟩,short,charge⟩ := out v tail rfl
      obtain ⟨j,G',tr',cost,out'⟩ := loop G n r u h tail (acc || v) shape
      have ret : transition (inRow acc ⟨.done v,G⟩) = some (next (acc || v) G) := rfl
      have path := (Steps.cons begin (liftRow acc tr)).thenDo (Steps.cons ret tr')
      refine ⟨(t+1)+(j+1),G',?_,by omega,?_⟩
      · simpa [sem] using path
      · simpa [sem] using out'
termination_by s.length

#print axioms rowsStep
#print axioms loop
end ViramelisII.RowLoop
