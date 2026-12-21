module
public import Viramelis_II_FixRewrite

@[expose] public section
namespace ViramelisII.FixStream
open BitLanguage FixRewrite

inductive Phase
  | vertices | root | count | flagA | flagB
  | rowStart | rowA | rowB | rowC | rowD | basis0 | basis1 | bad
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  count : Nat
  settings : List Bool
  out : List Bool
  deriving DecidableEq, Repr

def emit (s : State) (p : Phase) (b : Bool) : State :=
  {s with phase := p,out := s.out ++ [b]}

def putBasis (s : State) : State :=
  match s.settings with
  | [] => {s with phase := .bad}
  | b::bs => {s with phase := .rowStart, settings := bs, out := s.out ++ token (bitToken b)}

/-- Read one source bit, update finite control, a unary flag counter, and
the two settings/output tapes. The natural counter in this proof-state is
realized as a stack of marks in the standard machine. -/
def step (s : State) (b : Bool) : State :=
  match s.phase with
  | .vertices => emit s (if b then .vertices else .root) b
  | .root => emit s (if b then .root else .count) b
  | .count =>
    if b then {emit s .count b with count := s.count+1}
    else emit s (if s.count = 0 then .rowStart else .flagA) false
  | .flagA => emit s (if b then .flagA else .flagB) b
  | .flagB =>
    if b then emit s .flagB true
    else {emit s (if s.count ≤ 1 then .rowStart else .flagA) false with count := s.count-1}
  | .rowStart => emit s (if b then .rowA else .rowB) b
  | .rowA => emit s (if b then .rowA else .rowB) b
  | .rowB => emit s (if b then .rowB else .rowC) b
  | .rowC => emit s (if b then .rowC else .rowD) b
  | .rowD => emit s (if b then .rowD else .basis0) b
  | .basis0 => if b then {s with phase := .basis1} else putBasis s
  | .basis1 => if b then {s with phase := .bad} else putBasis s
  | .bad => s

def run (s : State) (bits : List Bool) : State := bits.foldl step s

def final (s : State) : Option (List Bool) :=
  if s.phase = .rowStart ∧ s.settings = [] then some s.out else none

def initial (b : List Bool) : State := ⟨.vertices,0,b,[]⟩

def transform (s b : List Bool) : List Bool := (final (run (initial b) s)).getD []

theorem run_append (s : State) (xs ys : List Bool) :
    run s (xs++ys) = run (run s xs) ys := by simp [run,List.foldl_append]

theorem run_cons (s : State) (b : Bool) (xs : List Bool) :
    run s (b::xs) = run (step s b) xs := rfl

theorem bad_absorbs (s : State) (bits : List Bool) (h : s.phase = .bad) :
    run s bits = s := by
  induction bits with
  | nil => rfl
  | cons b bits ih => rw [run_cons,show step s b = s by simp [step,h],ih]

theorem bad_final (s : State) (bits : List Bool) (h : s.phase = .bad) :
    final (run s bits) = none := by rw [bad_absorbs s bits h]; simp [final,h]

theorem true_phase_not_start (s : State) : (step s true).phase ≠ .rowStart := by
  rcases s with ⟨p,k,b,o⟩; cases p <;> simp [step,emit]

theorem trailing_bad (s : State) (n : Nat) :
    final (run s (List.replicate (n+1) true)) = none := by
  induction n generalizing s with
  | zero => simp [run,final,true_phase_not_start]
  | succ n ih => simpa [List.replicate_succ,run_cons] using ih (step s true)

theorem true_copy (p : Phase) (k q : Nat) (bs out : List Bool)
    (hp : p = .vertices ∨ p = .root ∨ p = .flagA ∨ p = .flagB ∨
      p = .rowA ∨ p = .rowB ∨ p = .rowC ∨ p = .rowD) :
    run ⟨p,k,bs,out⟩ (List.replicate q true) =
      ⟨p,k,bs,out ++ List.replicate q true⟩ := by
  induction q generalizing out with
  | zero => simp [run]
  | succ q ih =>
    have e : step ⟨p,k,bs,out⟩ true = ⟨p,k,bs,out++[true]⟩ := by
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    simp [List.replicate_succ,run_cons,e,ih,List.append_assoc]

theorem true_count (k q : Nat) (bs out : List Bool) :
    run ⟨.count,k,bs,out⟩ (List.replicate q true) =
      ⟨.count,k+q,bs,out ++ List.replicate q true⟩ := by
  induction q generalizing k out with
  | zero => simp [run]
  | succ q ih =>
    simp [List.replicate_succ,run_cons,step,emit,ih,List.append_assoc,Nat.add_assoc,Nat.add_left_comm]
    omega

theorem token_copy (p p' : Phase) (k q : Nat) (bs out : List Bool)
    (hp : p = .vertices ∨ p = .root ∨ p = .flagA ∨ p = .rowA ∨
      p = .rowB ∨ p = .rowC ∨ p = .rowD)
    (next : (step ⟨p,k,bs,out⟩ false).phase = p') :
    run ⟨p,k,bs,out⟩ (token q) = ⟨p',k,bs,out ++ token q⟩ := by
  have hc : p = .vertices ∨ p = .root ∨ p = .flagA ∨ p = .flagB ∨
      p = .rowA ∨ p = .rowB ∨ p = .rowC ∨ p = .rowD := by
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  rw [token,run_append,true_copy p k q bs out hc]
  change step ⟨p,k,bs,out ++ List.replicate q true⟩ false = _
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [step,emit] at next <;> subst p' <;> simp [step,emit,List.append_assoc]

theorem token_count (k q : Nat) (bs out : List Bool) :
    run ⟨.count,k,bs,out⟩ (token q) =
      ⟨if k+q = 0 then .rowStart else .flagA,k+q,bs,out ++ token q⟩ := by
  rw [token,run_append,true_count]
  change step ⟨.count,k+q,bs,out ++ List.replicate q true⟩ false = _
  simp [step,emit,List.append_assoc]

theorem token_flagB (k q : Nat) (bs out : List Bool) :
    run ⟨.flagB,k,bs,out⟩ (token q) =
      ⟨if k ≤ 1 then .rowStart else .flagA,k-1,bs,out ++ token q⟩ := by
  rw [token,run_append,true_copy .flagB k q bs out (by simp)]
  change step ⟨.flagB,k,bs,out ++ List.replicate q true⟩ false = _
  simp [step,emit,List.append_assoc]

theorem token_rowStart (k q : Nat) (bs out : List Bool) :
    run ⟨.rowStart,k,bs,out⟩ (token q) =
      ⟨.rowB,k,bs,out ++ token q⟩ := by
  cases q with
  | zero => rfl
  | succ q =>
    change run (step ⟨.rowStart,k,bs,out⟩ true) (token q) = _
    simpa [step,emit,token,List.replicate_succ,List.append_assoc] using
      token_copy .rowA .rowB k q bs (out++[true]) (by simp) rfl

theorem token_basis (k q : Nat) (bs out : List Bool) :
    run ⟨.basis0,k,bs,out⟩ (token q) =
      if q ≤ 1 then putBasis ⟨.basis0,k,bs,out⟩ else ⟨.bad,k,bs,out⟩ := by
  cases q with
  | zero => rfl
  | succ q =>
    cases q with
    | zero => cases bs <;> simp [token,run,step,putBasis,bitToken]
    | succ q =>
      change run (step (step ⟨.basis0,k,bs,out⟩ true) true) (token q) = _
      rw [bad_absorbs _ _ rfl]
      rfl

theorem toBits_cons (x : Nat) (xs : List Nat) : toBits (x::xs) = token x ++ toBits xs := rfl

theorem output_step (s : State) (b : Bool) : (step s b).out.length ≤ s.out.length+2 := by
  rcases s with ⟨p,k,bs,out⟩
  cases p <;> cases b <;> simp [step,emit,putBasis,token,bitToken] <;>
    try (cases bs <;> simp <;> rename_i z _ <;> cases z <;> simp) <;> omega

theorem output_run (s : State) (bits : List Bool) :
    (run s bits).out.length ≤ s.out.length+2*bits.length := by
  induction bits generalizing s with
  | nil => simp [run]
  | cons b bits ih =>
    have e := output_step s b
    have z := ih (step s b)
    rw [run_cons]
    simp only [List.length_cons]
    omega

theorem run_tokens_cons (s : State) (x : Nat) (xs : List Nat) :
    run s (toBits (x::xs)) = run (run s (token x)) (toBits xs) := by
  rw [toBits_cons,run_append]

theorem copy_vertices (k q : Nat) (bs out : List Bool) :
    run ⟨.vertices,k,bs,out⟩ (token q) = ⟨.root,k,bs,out++token q⟩ :=
  token_copy .vertices .root k q bs out (by simp) rfl

theorem copy_root (k q : Nat) (bs out : List Bool) :
    run ⟨.root,k,bs,out⟩ (token q) = ⟨.count,k,bs,out++token q⟩ :=
  token_copy .root .count k q bs out (by simp) rfl

theorem copy_flagA (k q : Nat) (bs out : List Bool) :
    run ⟨.flagA,k,bs,out⟩ (token q) = ⟨.flagB,k,bs,out++token q⟩ :=
  token_copy .flagA .flagB k q bs out (by simp) rfl

theorem copy_rowB (k q : Nat) (bs out : List Bool) :
    run ⟨.rowB,k,bs,out⟩ (token q) = ⟨.rowC,k,bs,out++token q⟩ :=
  token_copy .rowB .rowC k q bs out (by simp) rfl

theorem copy_rowC (k q : Nat) (bs out : List Bool) :
    run ⟨.rowC,k,bs,out⟩ (token q) = ⟨.rowD,k,bs,out++token q⟩ :=
  token_copy .rowC .rowD k q bs out (by simp) rfl

theorem copy_rowD (k q : Nat) (bs out : List Bool) :
    run ⟨.rowD,k,bs,out⟩ (token q) = ⟨.basis0,k,bs,out++token q⟩ :=
  token_copy .rowD .basis0 k q bs out (by simp) rfl

theorem rows_stream (xs : List Nat) (bs out : List Bool) :
    final (run ⟨.rowStart,0,bs,out⟩ (toBits xs)) =
      (patchRows xs bs).map (fun ys => out ++ toBits ys) := by
  induction xs using readRows.induct generalizing bs out with
  | case1 => cases bs <;> simp [toBits,run,final,patchRows]
  | case2 a b c d q xs ih =>
    rw [run_tokens_cons,token_rowStart,run_tokens_cons,copy_rowB,
      run_tokens_cons,copy_rowC,run_tokens_cons,copy_rowD,run_tokens_cons,token_basis]
    by_cases valid : q ≤ 1
    · simp only [valid,ite_true]
      cases bs with
      | nil => simp [putBasis,patchRows,bad_final]
      | cons x bs =>
        simp only [putBasis]
        rw [ih]
        cases p : patchRows xs bs <;>
          simp [patchRows,valid,p,toBits_cons,List.append_assoc]
    · cases bs <;> simp [valid,patchRows,bad_final]
  | case3 ys h0 h1 =>
    have e : patchRows ys bs = none := by
      unfold patchRows
      split
      · exact False.elim (h0 rfl)
      · exact False.elim (h1 _ _ _ _ _ _ rfl)
      · rfl
    rw [e]
    match ys with
    | [] => exact False.elim (h0 rfl)
    | [a] => rw [run_tokens_cons,token_rowStart]; rfl
    | [a,b] => rw [run_tokens_cons,token_rowStart,run_tokens_cons,copy_rowB]; rfl
    | [a,b,c] => rw [run_tokens_cons,token_rowStart,run_tokens_cons,copy_rowB,run_tokens_cons,copy_rowC]; rfl
    | [a,b,c,d] => rw [run_tokens_cons,token_rowStart,run_tokens_cons,copy_rowB,run_tokens_cons,copy_rowC,run_tokens_cons,copy_rowD]; rfl
    | a::b::c::d::q::xs => exact False.elim (h1 a b c d q xs rfl)

theorem flags_stream (k : Nat) (xs : List Nat) (bs out : List Bool) :
    final (run ⟨if k = 0 then .rowStart else .flagA,k,bs,out⟩ (toBits xs)) =
      (patchFlags k xs bs).map (fun ys => out ++ toBits ys) := by
  induction k generalizing xs out with
  | zero => exact rows_stream xs bs out
  | succ k ih =>
    match xs with
    | [] => simp [toBits,run,final,patchFlags]
    | [a] => simp only [Nat.succ_ne_zero,ite_false,run_tokens_cons,copy_flagA]; rfl
    | a::b::xs =>
      simp only [Nat.succ_ne_zero,ite_false,run_tokens_cons,copy_flagA,token_flagB]
      have h : k+1 ≤ 1 ↔ k = 0 := by omega
      simp only [h,Nat.add_sub_cancel]
      rw [ih]
      cases p : patchFlags k xs bs <;> simp [patchFlags,p,toBits_cons,List.append_assoc]

theorem tokens_stream (xs : List Nat) (bs : List Bool) :
    final (run (initial bs) (toBits xs)) = (patchTokens xs bs).map toBits := by
  match xs with
  | [] => rfl
  | [n] => rw [initial,run_tokens_cons,copy_vertices]; rfl
  | [n,r] => rw [initial,run_tokens_cons,copy_vertices,run_tokens_cons,copy_root]; rfl
  | n::r::k::xs =>
    rw [initial,run_tokens_cons,copy_vertices,run_tokens_cons,copy_root,run_tokens_cons,token_count]
    simp only [Nat.zero_add,List.nil_append]
    rw [flags_stream]
    cases p : patchFlags k xs bs <;> simp [patchTokens,p,toBits_cons,List.append_assoc]

theorem raw_form (s : List Bool) : ∃ xs j, s = toBits xs ++ List.replicate j true := by
  induction s with
  | nil => exact ⟨[],0,rfl⟩
  | cons b s ih =>
    obtain ⟨xs,j,rfl⟩ := ih
    cases b
    · exact ⟨0::xs,j,by rfl⟩
    · cases xs with
      | nil => exact ⟨[],j+1,by rfl⟩
      | cons x xs =>
        exact ⟨(x+1)::xs,j,by rfl⟩

theorem scan_suffix (xs : List Nat) (tail : List Bool) :
    scanTokens (toBits xs ++ tail) 0 = (scanTokens tail 0).map (xs++·) := by
  induction xs with
  | nil => cases e : scanTokens tail 0 <;> simp [toBits,e]
  | cons x xs ih =>
    rw [toBits_cons,List.append_assoc]
    unfold token
    rw [List.append_assoc,scan_replicate]
    simp only [List.singleton_append,Nat.zero_add,scanTokens]
    rw [ih]
    cases e : scanTokens tail 0 <;> rfl

theorem scan_partial (j n : Nat) : scanTokens (List.replicate j true) n =
    if n+j = 0 then some [] else none := by
  rw [show List.replicate j true = List.replicate j true ++ [] by simp,scan_replicate]
  rfl

theorem transform_eq (s b : List Bool) : transform s b = rewrite s b := by
  obtain ⟨xs,j,rfl⟩ := raw_form s
  cases j with
  | zero => simp [transform,rewrite,tokens_stream,scan_encode]
  | succ j =>
    have h : scanTokens (toBits xs ++ List.replicate (j+1) true) 0 = none := by
      rw [scan_suffix,scan_partial]
      simp
    rw [transform,run_append,trailing_bad,rewrite,h]
    rfl

theorem settings_step (s : State) (b : Bool) :
    (step s b).settings.length ≤ s.settings.length := by
  rcases s with ⟨p,k,bs,out⟩
  cases p <;> cases b <;> simp [step,emit,putBasis] <;> cases bs <;> simp

theorem count_step (s : State) (b : Bool) :
    (step s b).count ≤ s.count+1 := by
  rcases s with ⟨p,k,bs,out⟩
  cases p <;> cases b <;> simp [step,emit,putBasis] <;>
    try (cases bs <;> simp) <;> omega
  all_goals omega

theorem settings_run (s : State) (bits : List Bool) :
    (run s bits).settings.length ≤ s.settings.length := by
  induction bits generalizing s with
  | nil => simp [run]
  | cons b bits ih => rw [run_cons]; exact Nat.le_trans (ih (step s b)) (settings_step s b)

theorem count_run (s : State) (bits : List Bool) :
    (run s bits).count ≤ s.count+bits.length := by
  induction bits generalizing s with
  | nil => simp [run]
  | cons b bits ih =>
    rw [run_cons]
    have a := count_step s b
    have z := ih (step s b)
    simp only [List.length_cons]
    omega

theorem rewrite_size (s b : List Bool) : (rewrite s b).length ≤ 2*s.length := by
  rw [← transform_eq]
  have z := output_run (initial b) s
  unfold transform final
  split
  · simpa [initial] using z
  · simp

#print axioms rewrite_size
#print axioms transform_eq
#print axioms output_run
end ViramelisII.FixStream
