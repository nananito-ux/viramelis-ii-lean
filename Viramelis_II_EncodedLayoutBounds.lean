module
public import Viramelis_II_LayoutSizeSpec
public import Viramelis_II_TerminalFilterTM2

@[expose] public section
namespace ViramelisII.EncodedLayoutBounds
open NumericRegistry NumericPhysical RecordEncoding LayoutSizeSpec
open DataRealization (Endpoint logicalVertex)
open RecordLookupTM2 (word records)
open RecordFilterTM2 (rows)
open TerminalFilterTM2 (annotated wireKey)

theorem unary_key_bound (xs : List Nat) (B : Nat) (h : ∀ a∈xs,a≤B) :
    (BitLanguage.toBits xs).length≤xs.length*(B+1) := by
  apply flatMap_length_bound
  intro a ha
  have H := h a ha
  simp [BitLanguage.token]
  omega

theorem records_bound (xs : List (List Bool)) (M : Nat) (h : ∀ a∈xs,a.length≤M) :
    (records xs).length≤xs.length*(M+1) := by
  induction xs with
  | nil => simp [records]
  | cons a xs ih =>
    have H := h a (by simp)
    have I := ih (fun b hb=>h b (by simp [hb]))
    rw [RecordLookupTM2.records_cons]
    simp only [List.length_append,List.length_cons,RecordLookupTM2.word_length,Nat.add_mul,Nat.one_mul]
    omega
theorem rows_bound (xs : List (List Bool×List Bool)) (M N : Nat)
    (h : ∀ a∈xs,a.1.length≤M ∧ a.2.length≤N) : (rows xs).length≤xs.length*(M+N+2) := by
  induction xs with
  | nil => simp [rows]
  | cons a xs ih =>
    obtain ⟨k,v⟩ := a
    obtain ⟨H,I⟩ := h (k,v) (by simp)
    change k.length≤M at H
    change v.length≤N at I
    have J := ih (fun a ha=>h a (by simp [ha]))
    rw [RecordFilterTM2.rows_cons]
    simp only [List.length_append,List.length_cons,RecordLookupTM2.word_length,Nat.add_mul,Nat.one_mul]
    omega
theorem length_registry_key (r : Code) (B : Nat) (h : ∀ a∈registryFields r,a≤B) :
    (key registryFields r).length≤6*(B+1) := by
  have H := unary_key_bound (registryFields r) B h
  rw [registryFields_length] at H
  exact H

theorem length_endpoint_key (e : Endpoint Code) (B : Nat) (hb : 1≤B)
    (h : ∀ a∈registryFields e.1.1,a≤B) : (key endpointFields e).length≤8*(B+1) := by
  have H : ∀ a∈endpointFields e,a≤B := by
    intro a ha
    simp only [endpointFields,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at ha
    rcases ha with ha|rfl|rfl
    · exact h a ha
    · cases e.1.2 <;> simp [bitField,hb]
    · cases e.2 <;> simp [bitField,hb]
  have J := unary_key_bound (endpointFields e) B H
  have hl : (endpointFields e).length=8 := by simp [endpointFields,registryFields_length]
  rw [hl] at J
  exact J

theorem vertex_key_bound (v : VertexCode) (B : Nat) (hb : 2≤B)
    (hw : v.wire≤B) (hi : v.index≤B) : (key vertexFields v).length≤3*(B+1) := by
  have H : ∀ a∈vertexFields v,a≤B := by
    intro a ha
    simp [vertexFields] at ha
    rcases ha with rfl|rfl|rfl
    · exact hw
    · cases v.kind <;> simp [vertexTag] <;> omega
    · exact hi
  exact unary_key_bound _ _ H

theorem flag_key_bound (v : FlagCode) (B : Nat) (hb : 3≤B)
    (hw : v.wire≤B) (hi : v.index≤B) : (key flagFields v).length≤3*(B+1) := by
  have H : ∀ a∈flagFields v,a≤B := by
    intro a ha
    simp [flagFields] at ha
    rcases ha with rfl|rfl|rfl
    · exact hw
    · cases v.kind <;> simp [flagTag] <;> omega
    · exact hi
  exact unary_key_bound _ _ H

theorem ann_bound (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (B : Nat) (hb : 1≤B)
    (hw : ∀ e∈all,logicalVertex q e≤B) (hr : ∀ e∈all,∀ a∈registryFields e.1.1,a≤B) :
    (rows (annotated q all)).length≤all.length*(9*(B+1)+2) := by
  have H := rows_bound (annotated q all) (B+1) (8*(B+1)) (by
    intro a ha
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    refine ⟨?_,length_endpoint_key e B hb (hr e he)⟩
    have H := hw e he
    simp [wireKey,BitLanguage.toBits,BitLanguage.token]
    omega)
  simp only [annotated,List.length_map] at H
  calc
    _ ≤ all.length*(B+1+8*(B+1)+2) := H
    _ = _ := by congr 1; omega

theorem reg_table_bound (rs : List Code) (B : Nat) (h : ∀ r∈rs,∀ a∈registryFields r,a≤B) :
    (records (rs.map (key registryFields))).length≤rs.length*(6*(B+1)+1) := by
  have H := records_bound (rs.map (key registryFields)) (6*(B+1)) (by
    intro a ha; obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact length_registry_key r B (h r hr))
  simpa only [List.length_map] using H

theorem vertex_table_bound (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (B : Nat)
    (hb : 2≤B) (hw : ∀ w∈ws,w≤B) (ht : all.length≤B) :
    (records ((numericVertices q all ws).map (key vertexFields))).length≤
      ws.length*(3*all.length+1)*(3*(B+1)+1) := by
  have H := records_bound ((numericVertices q all ws).map (key vertexFields)) (3*(B+1)) (by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hw',hi⟩ := vertex_values q all ws B hw ht v hv
    exact vertex_key_bound v B hb hw' hi)
  simp only [List.length_map] at H
  exact H.trans (Nat.mul_le_mul_right _ (vertex_count q all ws))
theorem flag_table_bound (q : Code→EdgePair Nat) (all : List (Endpoint Code)) (ws : List Nat) (B : Nat)
    (hb : 3≤B) (hw : ∀ w∈ws,w≤B) (ht : all.length≤B) :
    (records ((numericFlags q all ws).map (key flagFields))).length≤
      ws.length*(4*all.length)*(3*(B+1)+1) := by
  have H := records_bound ((numericFlags q all ws).map (key flagFields)) (3*(B+1)) (by
    intro a ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hw',hi⟩ := flag_values q all ws B hw ht v hv
    exact flag_key_bound v B hb hw' (by omega))
  simp only [List.length_map] at H
  exact H.trans (Nat.mul_le_mul_right _ (flag_count q all ws))

#print axioms ann_bound
#print axioms reg_table_bound
#print axioms vertex_table_bound
#print axioms flag_table_bound
end ViramelisII.EncodedLayoutBounds
