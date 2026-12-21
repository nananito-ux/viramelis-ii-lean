module
public import Viramelis_II_SourceCompiler

@[expose] public section
namespace ViramelisII.BitLanguage

/-- Unary fields are used deliberately: the graph is explicit, so vertex
count and endpoint magnitudes are bounded by explicit input size. -/
def token (n : Nat) : List Bool := List.replicate n true ++ [false]

def toBits (xs : List Nat) : List Bool := xs.flatMap token

def scanTokens : List Bool → Nat → Option (List Nat)
  | [], n => if n = 0 then some [] else none
  | true :: xs, n => scanTokens xs (n+1)
  | false :: xs, n => (scanTokens xs 0).map (n :: ·)

theorem scan_replicate (k n : Nat) (tail : List Bool) :
    scanTokens (List.replicate k true ++ tail) n = scanTokens tail (n+k) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,scanTokens,ih]
    congr 1
    omega

theorem scan_encode (xs : List Nat) : scanTokens (toBits xs) 0 = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [toBits,List.flatMap_cons,token,List.append_assoc,scan_replicate]
    change (scanTokens (toBits xs) 0).map ((0+x) :: ·) = _
    rw [ih,Nat.zero_add]
    rfl

def vertex (n x : Nat) : Option (Fin n) := if h : x < n then some ⟨x,h⟩ else none

def bit (x : Nat) : Option Bool :=
  match x with | 0 => some false | 1 => some true | _ => none

def bitToken (b : Bool) : Nat := if b then 1 else 0

def flagTokens {n : Nat} (e : Fin n × Fin n) : List Nat := [e.1.val,e.2.val]

def rowTokens {n : Nat} (r : EdgePair (Fin n) × Bool) : List Nat :=
  [r.1.1.1.val,r.1.1.2.val,r.1.2.1.val,r.1.2.2.val,bitToken r.2]

def graphTokens (g : NumberedGraph) : List Nat :=
  [g.count,g.root.val,g.flags.length] ++ g.flags.flatMap flagTokens ++ g.data.flatMap rowTokens

def encode (g : NumberedGraph) : List Bool := toBits (graphTokens g)

def readFlags (n : Nat) : Nat → List Nat → Option (List (Fin n × Fin n) × List Nat)
  | 0, xs => some ([],xs)
  | k+1, x::y::xs => do
    let a ← vertex n x
    let b ← vertex n y
    let (es, rest) ← readFlags n k xs
    pure ((a,b)::es,rest)
  | _, _ => none

def readRows (n : Nat) : List Nat → Option (List (EdgePair (Fin n) × Bool))
  | [] => some []
  | a::b::c::d::s::xs => do
    let aa ← vertex n a
    let bb ← vertex n b
    let cc ← vertex n c
    let dd ← vertex n d
    let ss ← bit s
    let es ← readRows n xs
    pure ((((aa,bb),(cc,dd)),ss)::es)
  | _ => none

def readGraph : List Nat → Option NumberedGraph
  | n::r::k::xs => do
    let root ← vertex n r
    let (fs,rest) ← readFlags n k xs
    let ds ← readRows n rest
    pure ⟨n,root,fs,ds⟩
  | _ => none

def decode (s : List Bool) : Option NumberedGraph :=
  (scanTokens s 0).bind readGraph

theorem vertex_read {n : Nat} (i : Fin n) : vertex n i.val = some i := by
  simp [vertex,i.isLt]

theorem bit_read (b : Bool) : bit (bitToken b) = some b := by cases b <;> rfl

theorem flags_read {n : Nat} (flags : List (Fin n × Fin n)) (rest : List Nat) :
    readFlags n flags.length (flags.flatMap flagTokens ++ rest) = some (flags,rest) := by
  induction flags with
  | nil => rfl
  | cons f fs ih =>
    simp [readFlags,flagTokens,vertex_read,ih]

theorem rows_read {n : Nat} (rows : List (EdgePair (Fin n) × Bool)) :
    readRows n (rows.flatMap rowTokens) = some rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [readRows,rowTokens,vertex_read,bit_read,ih]

theorem decode_encode (g : NumberedGraph) : decode (encode g) = some g := by
  obtain ⟨n,r,fs,ds⟩ := g
  simp [decode,encode,scan_encode,graphTokens,readGraph,vertex_read,flags_read,rows_read]

theorem replicate_snoc (n : Nat) :
    List.replicate (n+1) true = List.replicate n true ++ [true] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact congrArg (true :: ·) ih

theorem scan_sound (bits : List Bool) (n : Nat) (xs : List Nat)
    (h : scanTokens bits n = some xs) :
    toBits xs = List.replicate n true ++ bits := by
  induction bits generalizing n xs with
  | nil =>
    simp only [scanTokens] at h
    split at h
    · simp_all [toBits]
    · contradiction
  | cons b bits ih =>
    cases b
    · simp only [scanTokens] at h
      cases he : scanTokens bits 0 with
      | none => simp [he] at h
      | some ts =>
        simp only [he,Option.map_some,Option.some.injEq] at h
        subst xs
        have ht := ih 0 ts he
        simp only [List.replicate_zero,List.nil_append] at ht
        simp only [toBits,List.flatMap_cons,token,List.append_assoc,List.cons_append,List.nil_append]
        change List.replicate n true ++ false :: toBits ts = _
        rw [ht]
    · have ht := ih (n+1) xs h
      rw [ht,replicate_snoc,List.append_assoc]
      rfl

theorem vertex_sound {n x : Nat} {v : Fin n} (h : vertex n x = some v) : v.val = x := by
  unfold vertex at h
  split at h
  · have hh := Option.some.inj h
    rw [← hh]
  · contradiction

theorem bit_sound {x : Nat} {b : Bool} (h : bit x = some b) : bitToken b = x := by
  cases x with
  | zero => simp [bit] at h; subst b; rfl
  | succ x =>
    cases x with
    | zero => simp [bit] at h; subst b; rfl
    | succ x => simp [bit] at h

theorem flags_sound {n : Nat} (k : Nat) (xs : List Nat)
    (fs : List (Fin n × Fin n)) (rest : List Nat)
    (h : readFlags n k xs = some (fs,rest)) :
    fs.length = k ∧ fs.flatMap flagTokens ++ rest = xs := by
  induction k generalizing xs fs rest with
  | zero =>
    simp only [readFlags,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    match xs with
    | x::y::xs =>
      cases hx : vertex n x with
      | none => simp [readFlags,hx] at h
      | some a =>
        cases hy : vertex n y with
        | none => simp [readFlags,hx,hy] at h
        | some b =>
          cases he : readFlags n k xs with
          | none => simp [readFlags,hx,hy,he] at h
          | some p =>
            obtain ⟨es,tail⟩ := p
            simp only [readFlags,hx,hy,he,pure] at h
            rcases h with ⟨rfl,rfl⟩
            obtain ⟨hl,ht⟩ := ih _ _ _ he
            simp [flagTokens,hl,vertex_sound hx,vertex_sound hy,ht]
    | [] => simp [readFlags] at h
    | [_] => simp [readFlags] at h

theorem rows_sound {n : Nat} (xs : List Nat) (ds : List (EdgePair (Fin n) × Bool))
    (h : readRows n xs = some ds) : ds.flatMap rowTokens = xs := by
  induction xs using readRows.induct generalizing ds with
  | case1 => simp [readRows] at h; subst ds; rfl
  | case2 a b c d s xs ih =>
    cases ha : vertex n a <;> cases hb : vertex n b <;>
      cases hc : vertex n c <;> cases hd : vertex n d <;> cases hs : bit s <;>
      cases ht : readRows n xs <;> simp [readRows,ha,hb,hc,hd,hs,ht] at h
    subst ds
    simp [rowTokens,vertex_sound ha,vertex_sound hb,vertex_sound hc,vertex_sound hd,
      bit_sound hs, ih _ ht]
  | case3 ys h0 h1 =>
    have he : readRows n ys = none := by
      unfold readRows
      split
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 _ _ _ _ _ _ rfl)
      · rfl
    simp [he] at h

theorem readGraph_sound (xs : List Nat) (g : NumberedGraph)
    (h : readGraph xs = some g) : graphTokens g = xs := by
  match xs with
  | n::r::k::xs =>
    cases hr : vertex n r with
    | none => simp [readGraph,hr] at h
    | some root =>
      cases hf : readFlags n k xs with
      | none => simp [readGraph,hr,hf] at h
      | some p =>
        obtain ⟨fs,rest⟩ := p
        cases hd : readRows n rest with
        | none => simp [readGraph,hr,hf,hd] at h
        | some ds =>
          simp [readGraph,hr,hf,hd] at h
          subst g
          obtain ⟨hfl,hft⟩ := flags_sound _ _ _ _ hf
          simp [graphTokens,vertex_sound hr,hfl,rows_sound _ _ hd,hft]
  | [] => simp [readGraph] at h
  | [_] => simp [readGraph] at h
  | [_,_] => simp [readGraph] at h

theorem encode_decode (bs : List Bool) (g : NumberedGraph) (h : decode bs = some g) :
    encode g = bs := by
  unfold decode at h
  cases hs : scanTokens bs 0 with
  | none => simp [hs] at h
  | some xs =>
    simp [hs] at h
    rw [encode,readGraph_sound xs g h,scan_sound bs 0 xs hs]
    rfl

def FixLanguage (s : List Bool) : Prop :=
  ∃ g, decode s = some g ∧ SourceCompiler.FixYes g

def CheckLanguage (s : List Bool) : Prop :=
  ∃ g, decode s = some g ∧ ¬ SourceCompiler.CheckNo g

theorem fix_encoded (g : NumberedGraph) :
    FixLanguage (encode g) ↔ SourceCompiler.FixYes g := by
  simp [FixLanguage,decode_encode]

theorem check_encoded (g : NumberedGraph) :
    CheckLanguage (encode g) ↔ ¬ SourceCompiler.CheckNo g := by
  simp [CheckLanguage,decode_encode]

theorem malformed (s : List Bool) (hn : decode s = none) :
    ¬ FixLanguage s ∧ ¬ CheckLanguage s := by simp [FixLanguage,CheckLanguage,hn]

theorem count_tokens (g : NumberedGraph) :
    (graphTokens g).length = 3+2*g.flags.length+5*g.data.length := by
  have hf : ∀ fs : List (Fin g.count × Fin g.count),
    (fs.flatMap flagTokens).length = 2*fs.length := by
    intro fs
    induction fs with
    | nil => rfl
    | cons h t ih => simp [flagTokens,ih]; omega
  have hd : ∀ ds : List (EdgePair (Fin g.count) × Bool),
    (ds.flatMap rowTokens).length = 5*ds.length := by
    intro ds
    induction ds with
    | nil => rfl
    | cons h t ih => simp [rowTokens,ih]; omega
  simp [graphTokens,hf,hd]; omega

def magnitude (g : NumberedGraph) := g.count+g.flags.length+g.data.length+1

theorem bounded_tokens (g : NumberedGraph) :
    ∀ x ∈ graphTokens g, x ≤ magnitude g := by
  intro x hx
  simp only [graphTokens,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  have hh : (x = g.count ∨ x = g.root.val ∨ x = g.flags.length) ∨
      x ∈ g.flags.flatMap flagTokens ∨ x ∈ g.data.flatMap rowTokens := by grind
  rcases hh with (rfl|rfl|rfl)|hf|hd
  · unfold magnitude; omega
  · have hh := g.root.isLt
    unfold magnitude; omega
  · unfold magnitude; omega
  · obtain ⟨f,_,h⟩ := List.mem_flatMap.mp hf
    simp [flagTokens] at h
    have h₁ := f.1.isLt
    have h₂ := f.2.isLt
    unfold magnitude
    rcases h with rfl|rfl <;> omega
  · obtain ⟨r,_,h⟩ := List.mem_flatMap.mp hd
    simp [rowTokens] at h
    have h₁ := r.1.1.1.isLt
    have h₂ := r.1.1.2.isLt
    have h₃ := r.1.2.1.isLt
    have h₄ := r.1.2.2.isLt
    unfold magnitude
    rcases h with rfl|rfl|rfl|rfl|rfl
    all_goals first | omega | cases r.2 <;> simp [bitToken]

theorem encoded_length_bound (xs : List Nat) (B : Nat) (hb : ∀ x ∈ xs, x ≤ B) :
    (toBits xs).length ≤ xs.length*(B+1) := by
  induction xs with
  | nil => simp [toBits]
  | cons x xs ih =>
    have hx := hb x List.mem_cons_self
    have ht := ih (fun y hy => hb y (List.mem_cons_of_mem _ hy))
    change (token x ++ toBits xs).length ≤ (xs.length+1)*(B+1)
    simp only [token,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.succ_mul]
    omega

theorem graph_length_bound (g : NumberedGraph) :
    (encode g).length ≤ (3+2*g.flags.length+5*g.data.length)*(magnitude g+1) := by
  unfold encode
  rw [← count_tokens g]
  exact encoded_length_bound _ _ (bounded_tokens g)

theorem code_tokens_lower (xs : List Nat) : xs.length ≤ (toBits xs).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change xs.length+1 ≤ (token x ++ toBits xs).length
    simp only [token,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    omega

theorem decoded_shape_bounds (s : List Bool) (g : NumberedGraph) (h : decode s = some g) :
    g.count ≤ s.length ∧ 3+2*g.flags.length+5*g.data.length ≤ s.length := by
  rw [← encode_decode s g h]
  constructor
  · have he : encode g = token g.count ++
        toBits (g.root.val :: g.flags.length :: (g.flags.flatMap flagTokens ++ g.data.flatMap rowTokens)) := rfl
    rw [he]
    simp [token]
  · have hl := code_tokens_lower (graphTokens g)
    rw [count_tokens g] at hl
    exact hl

theorem decoded_witness_bounds {s : List Bool} {g : NumberedGraph} (h : decode s = some g) :
    g.wordBits ≤ 2*s.length ∧ g.settingBits ≤ s.length := by
  obtain ⟨hv,hr⟩ := decoded_shape_bounds s g h
  simp only [NumberedGraph.wordBits,NumberedGraph.settingBits]
  omega

theorem fix_article (g : NumberedGraph) : FixLanguage (encode g) ↔
    ∃ b, FlagCover.SettingsAccepted g.root g.pair b (ZeroFlags g.flag) := by
  rw [fix_encoded]
  exact g.verify_fix_iff

theorem check_article (g : NumberedGraph) : CheckLanguage (encode g) ↔
    FlagCover.SettingsAccepted g.root g.pair g.prescribed (ZeroFlags g.flag) := by
  rw [check_encoded,SourceCompiler.CheckNo,g.verify_check_iff]
  exact Classical.not_not

theorem compiler_fix_encoded {n : Nat} {J V : Type} [DecidableEq J]
    (p : MuxCircuit (Sum (Fin (n+1)) J ⊕ Bool) V) (out : V) (js : List J)
    (hj : ∀ j, j ∈ js) :
    FixLanguage (encode (SourceCompiler.compileFix p out js hj).graph) ↔
      ∃ x, ∀ y, p.extend (sourceBits x y) out = true := by
  rw [fix_encoded]
  exact (SourceCompiler.compileFix p out js hj).equivalence

theorem compiler_check_encoded {J V : Type} [DecidableEq J]
    (p : MuxCircuit (J ⊕ Bool) V) (out : V) (js : List J) (hj : ∀ j, j ∈ js) :
    CheckLanguage (encode (SourceCompiler.compileCheck p out js hj).graph) ↔
      ∀ y, p.extend (checkInput y) out = true := by
  rw [check_encoded,(SourceCompiler.compileCheck p out js hj).equivalence]
  exact Classical.not_not

end ViramelisII.BitLanguage
