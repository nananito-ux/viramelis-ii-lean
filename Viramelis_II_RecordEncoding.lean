module
public import Viramelis_II_NumericTotal

@[expose] public section
namespace ViramelisII.RecordEncoding
open NumericPhysical NumericRegistry

def vertexTag : VertexKind → Nat
  | .terminal => 0
  | .middle => 1
  | .extra => 2

def flagTag : FlagKind → Nat
  | .left => 0
  | .direct => 1
  | .cross => 2
  | .right => 3

def vertexFields (v : VertexCode) : List Nat := [v.wire,vertexTag v.kind,v.index]
def flagFields (f : FlagCode) : List Nat := [f.wire,flagTag f.kind,f.index]

theorem vertexTag_inj : Function.Injective vertexTag := by
  intro a b h; cases a <;> cases b <;> simp_all [vertexTag]

theorem flagTag_inj : Function.Injective flagTag := by
  intro a b h; cases a <;> cases b <;> simp_all [flagTag]

theorem vertexFields_inj : Function.Injective vertexFields := by
  intro a b h
  rcases a with ⟨w,k,i⟩
  rcases b with ⟨v,l,j⟩
  simp [vertexFields] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [h₁,vertexTag_inj h₂,h₃]

theorem flagFields_inj : Function.Injective flagFields := by
  intro a b h
  rcases a with ⟨w,k,i⟩
  rcases b with ⟨v,l,j⟩
  simp [flagFields] at h
  obtain ⟨h₁,h₂,h₃⟩ := h
  rw [h₁,flagTag_inj h₂,h₃]

def bitField (b : Bool) : Nat := if b then 1 else 0
theorem bitField_inj : Function.Injective bitField := by intro a b h; cases a <;> cases b <;> simp_all [bitField]

/-- Six fixed fields, making comparison independent of the variant.
Distinct duplicate relation copies have distinct final fields. -/
def registryFields : Code → List Nat
  | .control => [0,0,0,0,0,0]
  | .relation ((a,b),(c,d)) copy => [1,a,b,c,d,bitField copy]
  | .mark none => [2,0,0,0,0,0]
  | .mark (some (i,b)) => [3,i,bitField b,0,0,0]

theorem registryFields_length (r : Code) : (registryFields r).length = 6 := by
  cases r with
  | control => rfl
  | relation r b => rcases r with ⟨⟨a,c⟩,⟨d,e⟩⟩; rfl
  | mark l => cases l with
    | none => rfl
    | some l => obtain ⟨i,b⟩ := l; rfl

theorem registryFields_inj : Function.Injective registryFields := by
  intro p q eq
  cases p with
  | control =>
    cases q with
    | control => rfl
    | relation r b => rcases r with ⟨⟨a,c⟩,⟨d,e⟩⟩; simp [registryFields] at eq
    | mark l =>
      cases l with
      | none => simp [registryFields] at eq
      | some l => obtain ⟨i,b⟩ := l; simp [registryFields] at eq
  | relation r b =>
    rcases r with ⟨⟨a,c⟩,⟨d,e⟩⟩
    cases q with
    | control => simp [registryFields] at eq
    | relation r h =>
      rcases r with ⟨⟨a',c'⟩,⟨d',e'⟩⟩
      simp [registryFields] at eq
      obtain ⟨ha,hc,hd,he,hb⟩ := eq
      rw [ha,hc,hd,he,bitField_inj hb]
    | mark l =>
      cases l with
      | none => simp [registryFields] at eq
      | some l => obtain ⟨i,h⟩ := l; simp [registryFields] at eq
  | mark l =>
    cases l with
    | none =>
      cases q with
      | control => simp [registryFields] at eq
      | relation r b => rcases r with ⟨⟨a,c⟩,⟨d,e⟩⟩; simp [registryFields] at eq
      | mark l =>
        cases l with
        | none => rfl
        | some l => obtain ⟨i,b⟩ := l; simp [registryFields] at eq
    | some l =>
      obtain ⟨i,b⟩ := l
      cases q with
      | control => simp [registryFields] at eq
      | relation r b => rcases r with ⟨⟨a,c⟩,⟨d,e⟩⟩; simp [registryFields] at eq
      | mark l =>
        cases l with
        | none => simp [registryFields] at eq
        | some l =>
          obtain ⟨j,c⟩ := l
          simp [registryFields] at eq
          obtain ⟨hi,hb⟩ := eq
          rw [hi,bitField_inj hb]

def endpointFields (e : DataRealization.Endpoint Code) : List Nat :=
    registryFields e.1.1 ++ [bitField e.1.2,bitField e.2]

theorem endpointFields_inj : Function.Injective endpointFields := by
  intro e d eq
  rcases e with ⟨⟨r,b⟩,c⟩
  rcases d with ⟨⟨s,t⟩,u⟩
  have E := congrArg (List.take 6) eq
  simp [endpointFields,registryFields_length] at E
  obtain rfl := registryFields_inj E
  simp [endpointFields] at eq
  obtain ⟨h₁,h₂⟩ := eq
  rw [bitField_inj h₁,bitField_inj h₂]

theorem toBits_inj : Function.Injective BitLanguage.toBits := by
  intro x y h
  have E := congrArg (fun s => BitLanguage.scanTokens s 0) h
  simpa only [BitLanguage.scan_encode,Option.some.injEq] using E

def key {A : Type} (fields : A → List Nat) (a : A) : List Bool :=
  BitLanguage.toBits (fields a)

theorem key_inj {A : Type} (fields : A → List Nat) (inj : Function.Injective fields) :
    Function.Injective (key fields) := fun _ _ h => inj (toBits_inj h)

theorem key_index {A : Type} [DecidableEq A] (fields : A → List Nat) (inj : Function.Injective fields)
    (xs : List A) (a : A) : (xs.map (key fields)).idxOf (key fields a) = xs.idxOf a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = a
    · subst x; simp
    · have h' : key fields x ≠ key fields a := fun e => h (key_inj fields inj e)
      simp [List.idxOf_cons,h,h',ih]

theorem key_unique {A : Type} [DecidableEq A] (fields : A → List Nat) (inj : Function.Injective fields)
    (xs : List A) : Indexed.unique (xs.map (key fields)) = (Indexed.unique xs).map (key fields) :=
  unique_map _ (key_inj _ inj) xs

#print axioms key_index
#print axioms key_unique
#print axioms registryFields_inj
#print axioms endpointFields_inj
end ViramelisII.RecordEncoding
