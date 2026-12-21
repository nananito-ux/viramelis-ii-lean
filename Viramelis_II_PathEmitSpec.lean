module
public import Viramelis_II_RangeEmitTM2

@[expose] public section
namespace ViramelisII.PathEmitSpec
open RangeEmitTM2
open NumericPhysical
open RecordEncoding

def keyRows (p : Pass) (w i : Nat) (a : List Bool) : List (List Bool) :=
  ((List.range a.length).filterMap fun k =>
    if selected p.mode (a[k]?.getD true) then some (row p w (i+k)) else none) ++
  (if p.extra then [row p w (i+a.length)] else [])

theorem maskedRows_eq (p : Pass) (w i : Nat) (a : List Bool) :
    maskedRows p w i a = keyRows p w i a := by
  induction a generalizing i with
  | nil => simp [maskedRows,keyRows]
  | cons b a ih =>
    rw [maskedRows,ih]
    simp only [keyRows,List.length_cons,List.range_succ_eq_map,List.filterMap_cons,List.filterMap_map,
      Function.comp_def,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Nat.add_zero]
    have H : (fun k : Nat => if selected p.mode (a[k]?.getD true) then some (row p w (i+1+k)) else none) =
      fun k => if selected p.mode (a[k]?.getD true) then some (row p w (i+(k+1))) else none := by
      funext k
      rw [show i+1+k = i+(k+1) by omega]
    rw [H]
    rw [show i+1+a.length = i+(a.length+1) by omega]
    split <;> simp

def terminalPass : Pass := ⟨.zero,.all,true⟩
def middlePass : Pass := ⟨.one,.all,false⟩
def extraPass : Pass := ⟨.two,.zeros,false⟩
def leftPass : Pass := ⟨.zero,.all,false⟩
def directPass : Pass := ⟨.one,.ones,false⟩
def crossPass : Pass := ⟨.two,.zeros,false⟩
def rightPass : Pass := ⟨.three,.zeros,false⟩

theorem filterMap_some_map {A B : Type} (xs : List A) (f : A → B) :
    xs.filterMap (fun x => some (f x)) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [ih]

theorem map_filterMap {A B C : Type} (xs : List A) (f : A → Option B) (g : B → C) :
    (xs.filterMap f).map g = xs.filterMap (fun i => (f i).map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h,ih]

theorem terminal_rows (w : Nat) (a : List Bool) :
    maskedRows terminalPass w 0 a =
      ((List.range (a.length+1)).map fun i => key vertexFields ⟨w,.terminal,i⟩) := by
  rw [maskedRows_eq]
  simp [keyRows,terminalPass,selected,filterMap_some_map,row,key,vertexFields,vertexTag,RecordEmitTM2.Tag.code,
    List.range_succ,List.map_append]

theorem middle_rows (w : Nat) (a : List Bool) :
    maskedRows middlePass w 0 a =
      ((List.range a.length).map fun i => key vertexFields ⟨w,.middle,i⟩) := by
  rw [maskedRows_eq]
  simp [keyRows,middlePass,selected,filterMap_some_map,row,key,vertexFields,vertexTag,RecordEmitTM2.Tag.code]

theorem extra_rows (w : Nat) (a : List Bool) :
    maskedRows extraPass w 0 a =
      ((List.range a.length).filterMap fun i => if a[i]?.getD true then none else
        some (VertexCode.mk w .extra i)).map (key vertexFields) := by
  rw [maskedRows_eq,map_filterMap]
  simp only [keyRows,extraPass,selected,Nat.zero_add,Bool.false_eq_true,ite_false,List.append_nil]
  apply PathShade.filterMap_agree
  intro i _
  cases h : a[i]?.getD true <;> simp [row,key,vertexFields,vertexTag,RecordEmitTM2.Tag.code]

theorem left_rows (w : Nat) (a : List Bool) :
    maskedRows leftPass w 0 a =
      ((List.range a.length).map fun i => key flagFields ⟨w,.left,i⟩) := by
  rw [maskedRows_eq]
  simp [keyRows,leftPass,selected,filterMap_some_map,row,key,flagFields,flagTag,RecordEmitTM2.Tag.code]

theorem direct_rows (w : Nat) (a : List Bool) :
    maskedRows directPass w 0 a =
      ((List.range a.length).filterMap fun i => if a[i]?.getD true then
        some (FlagCode.mk w .direct i) else none).map (key flagFields) := by
  rw [maskedRows_eq,map_filterMap]
  simp only [keyRows,directPass,selected,Nat.zero_add,Bool.false_eq_true,ite_false,List.append_nil]
  apply PathShade.filterMap_agree
  intro i _
  cases h : a[i]?.getD true <;> simp [row,key,flagFields,flagTag,RecordEmitTM2.Tag.code]

theorem cross_rows (w : Nat) (a : List Bool) :
    maskedRows crossPass w 0 a =
      ((List.range a.length).filterMap fun i => if a[i]?.getD true then none else
        some (FlagCode.mk w .cross i)).map (key flagFields) := by
  rw [maskedRows_eq,map_filterMap]
  simp only [keyRows,crossPass,selected,Nat.zero_add,Bool.false_eq_true,ite_false,List.append_nil]
  apply PathShade.filterMap_agree
  intro i _
  cases h : a[i]?.getD true <;> simp [row,key,flagFields,flagTag,RecordEmitTM2.Tag.code]

theorem right_rows (w : Nat) (a : List Bool) :
    maskedRows rightPass w 0 a =
      ((List.range a.length).filterMap fun i => if a[i]?.getD true then none else
        some (FlagCode.mk w .right i)).map (key flagFields) := by
  rw [maskedRows_eq,map_filterMap]
  simp only [keyRows,rightPass,selected,Nat.zero_add,Bool.false_eq_true,ite_false,List.append_nil]
  apply PathShade.filterMap_agree
  intro i _
  cases h : a[i]?.getD true <;> simp [row,key,flagFields,flagTag,RecordEmitTM2.Tag.code]

theorem vertex_rows (w : Nat) (a : List Bool) :
    maskedRows terminalPass w 0 a ++ maskedRows middlePass w 0 a ++ maskedRows extraPass w 0 a =
      (PathShade.vertices w a).map (key vertexFields) := by
  simp only [PathShade.vertices,List.map_append,List.map_map,Function.comp_def,terminal_rows,middle_rows,extra_rows]

theorem flag_rows (w : Nat) (a : List Bool) :
    maskedRows leftPass w 0 a ++ maskedRows directPass w 0 a ++ maskedRows crossPass w 0 a ++ maskedRows rightPass w 0 a =
      (PathShade.flags w a).map (key flagFields) := by
  simp only [PathShade.flags,List.map_append,List.map_map,Function.comp_def,left_rows,direct_rows,cross_rows,right_rows]

#print axioms vertex_rows
#print axioms flag_rows
end ViramelisII.PathEmitSpec
