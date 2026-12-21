module
public import Viramelis_II_RecordEncoding

@[expose] public section
namespace ViramelisII.LayoutSizeSpec
open NumericRegistry NumericPhysical RecordEncoding
open DataRealization (Endpoint logicalVertex terminals chainLength)
open SourceWireRanks

theorem flatMap_length_bound {A C : Type} (xs : List A) (f : A→List C) (B : Nat)
    (h : ∀ a∈xs,(f a).length≤B) : (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have H := h a (by simp)
    have I := ih (fun x hx=>h x (by simp [hx]))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem registry_count (n : Nat) (rels : List (EdgePair Nat)) :
    (registry n rels).length=2*rels.length+2*n+4 := by
  simp [registry,labels,listProduct_length,boolList]
  omega

theorem rel_count (ws : List Nat) (gs : List NumericGate) (A S M out : Nat) :
    (rawRelations ws gs A S M out).length≤ws.length+2*gs.length+1 := by
  have H := List.length_filter_le (fun z : Nat => decide (z≠A ∧ z≠S)) ws
  have I := flatMap_length_bound gs.reverse (gateRelations A S) 2 (by intro g _; exact Nat.le_refl _)
  simp only [rawRelations,guards,constraintTable,List.length_append,List.length_map,List.length_cons,List.length_nil]
  simp only [List.length_reverse] at I
  omega

theorem endpoints_count (rs : List Code) : (NumericGraph.endpoints rs).length=4*rs.length := by
  simp [NumericGraph.endpoints,listProduct_length,boolList]
  omega

theorem terminal_count (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (w : Nat) :
    (terminals q all w).length≤all.length := List.length_filter_le _ _

theorem local_vertex_count (w L : Nat) (col : Nat→Bool) : (localVertexCodes w L col).length≤3*L+1 := by
  have H := List.length_filterMap_le (fun i : Nat => if col i=col (i+1) then none else some (VertexCode.mk w .extra i)) (List.range L)
  simp only [List.length_range] at H
  simp [localVertexCodes]
  omega

theorem local_flag_count (w L : Nat) (col : Nat→Bool) : (localFlagCodes w L col).length≤4*L := by
  have H := List.length_filterMap_le (fun i : Nat => if col i=col (i+1) then some (FlagCode.mk w .direct i) else none) (List.range L)
  have I := List.length_filterMap_le (fun i : Nat => if col i=col (i+1) then none else some (FlagCode.mk w .cross i)) (List.range L)
  have J := List.length_filterMap_le (fun i : Nat => if col i=col (i+1) then none else some (FlagCode.mk w .right i)) (List.range L)
  simp only [List.length_range] at H I J
  simp [localFlagCodes]
  omega

theorem vertex_count (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) :
    (numericVertices q all ws).length≤ws.length*(3*all.length+1) := by
  apply flatMap_length_bound
  intro w _
  have H := local_vertex_count w (chainLength q all w) (numericColour q all w)
  have I := terminal_count q all w
  have L : chainLength q all w≤all.length := by unfold chainLength; omega
  omega
theorem flag_count (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) :
    (numericFlags q all ws).length≤ws.length*(4*all.length) := by
  apply flatMap_length_bound
  intro w _
  have H := local_flag_count w (chainLength q all w) (numericColour q all w)
  have I := terminal_count q all w
  have L : chainLength q all w≤all.length := by unfold chainLength; omega
  omega

theorem local_vertex_values (w L : Nat) (col : Nat→Bool) (v : VertexCode)
    (hv : v∈localVertexCodes w L col) : v.wire=w ∧ v.index≤L := by
  simp only [localVertexCodes,List.mem_append,List.mem_map,List.mem_filterMap,List.mem_range] at hv
  rcases hv with (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)|⟨i,hi,H⟩
  · exact ⟨rfl,by change i≤L; omega⟩
  · exact ⟨rfl,by change i≤L; omega⟩
  · split at H
    · simp at H
    · simp at H; subst v; exact ⟨rfl,by change i≤L; omega⟩
theorem local_flag_values (w L : Nat) (col : Nat→Bool) (f : FlagCode)
    (hf : f∈localFlagCodes w L col) : f.wire=w ∧ f.index+1≤L := by
  simp only [localFlagCodes,List.mem_append,List.mem_map,List.mem_filterMap,List.mem_range] at hf
  rcases hf with ((⟨i,hi,rfl⟩|⟨i,hi,H⟩)|⟨i,hi,H⟩)|⟨i,hi,H⟩
  · exact ⟨rfl,by change i+1≤L; omega⟩
  · split at H
    · simp at H; subst f; exact ⟨rfl,by change i+1≤L; omega⟩
    · simp at H
  · split at H
    · simp at H
    · simp at H; subst f; exact ⟨rfl,by change i+1≤L; omega⟩
  · split at H
    · simp at H
    · simp at H; subst f; exact ⟨rfl,by change i+1≤L; omega⟩
theorem vertex_values (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat)
    (B : Nat) (hw : ∀ w∈ws,w≤B) (ht : all.length≤B) (v : VertexCode) (hv : v∈numericVertices q all ws) :
    v.wire≤B ∧ v.index≤B := by
  obtain ⟨w,hw',H⟩ := List.mem_flatMap.mp hv
  obtain ⟨e,hi⟩ := local_vertex_values _ _ _ _ H
  rw [e]
  have h := terminal_count q all w
  unfold chainLength at hi
  exact ⟨hw w hw',by omega⟩
theorem flag_values (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat)
    (B : Nat) (hw : ∀ w∈ws,w≤B) (ht : all.length≤B) (f : FlagCode) (hf : f∈numericFlags q all ws) :
    f.wire≤B ∧ f.index+1≤B := by
  obtain ⟨w,hw',H⟩ := List.mem_flatMap.mp hf
  obtain ⟨e,hi⟩ := local_flag_values _ _ _ _ H
  rw [e]
  have h := terminal_count q all w
  unfold chainLength at hi
  exact ⟨hw w hw',by omega⟩

#print axioms registry_count
#print axioms rel_count
#print axioms vertex_count
#print axioms flag_count
#print axioms vertex_values
#print axioms flag_values
end ViramelisII.LayoutSizeSpec
