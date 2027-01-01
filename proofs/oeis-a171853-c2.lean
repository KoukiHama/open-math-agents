import OMAStatements.S_oeis_a171853_c2
import Mathlib

namespace OMA.P_oeis_a171853_c2

open OMA.S_oeis_a171853_c2 PowerSeries

/-- Peakless Motzkin paths from height `h`. -/
def W (h : ℕ) (p : List Step) : Prop := IsMotzkin h p ∧ NoPeak p

lemma W_nil (h : ℕ) : W h [] ↔ h = 0 := by simp [W, IsMotzkin, NoPeak]

lemma W_UU (h : ℕ) (r : List Step) : W h (Step.U :: Step.U :: r) ↔ W (h + 1) (Step.U :: r) := by
  simp [W, IsMotzkin, NoPeak]

lemma W_UH (h : ℕ) (r : List Step) : W h (Step.U :: Step.H :: r) ↔ W (h + 1) (Step.H :: r) := by
  simp [W, IsMotzkin, NoPeak]

lemma W_UD (h : ℕ) (r : List Step) : ¬ W h (Step.U :: Step.D :: r) := by simp [W, NoPeak]

lemma W_U1 (h : ℕ) : ¬ W h [Step.U] := by simp [W, IsMotzkin]

lemma W_H (h : ℕ) (p : List Step) : W h (Step.H :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPeak]

lemma W_D0 (p : List Step) : ¬ W 0 (Step.D :: p) := by simp [W, IsMotzkin]

lemma W_D (h : ℕ) (p : List Step) : W (h + 1) (Step.D :: p) ↔ W h p := by
  simp [W, IsMotzkin, NoPeak]

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H) ++
      (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · simp only [List.disjoint_left, List.mem_append, List.mem_map]
      rintro a (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) ⟨c, -, hc⟩ <;> simp at hc

/-- The sum of `f` over all step lists of length `n`. -/
def SW (f : List Step → ℕ) (n : ℕ) : ℕ := ((ws n).map f).sum

lemma SW_succ (f : List Step → ℕ) (n : ℕ) : SW f (n + 1) =
    SW (fun p => f (Step.U :: p)) n + SW (fun p => f (Step.H :: p)) n +
      SW (fun p => f (Step.D :: p)) n := by
  simp [SW, ws, List.map_map, Function.comp_def]
  omega

lemma SW_zero_fun (n : ℕ) : SW (fun _ => 0) n = 0 := by simp [SW]

lemma SW_add (f gc : List Step → ℕ) (n : ℕ) : SW (fun p => f p + gc p) n = SW f n + SW gc n := by
  simp [SW, List.sum_map_add]

lemma SW_congr (f gc : List Step → ℕ) (h : ∀ p, f p = gc p) (n : ℕ) : SW f n = SW gc n := by
  rw [show f = gc from funext h]


open Classical in
/-- The number of peakless paths of length `m` from height `h`. -/
noncomputable def gc (m h : ℕ) : ℕ := SW (fun p => if W h p then 1 else 0) m

open Classical in
/-- Those that start with an up step. -/
noncomputable def gU (m h : ℕ) : ℕ := SW (fun p => if W h (Step.U :: p) then 1 else 0) m


lemma g_zero (h : ℕ) : gc 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [gc, SW, ws, W_nil, hh]


lemma gU_zero (h : ℕ) : gU 0 h = 0 := by
  classical
  simp [gU, SW, ws, W_U1]


lemma g_succ (m h : ℕ) :
    gc (m + 1) h = gU m h + gc m h + (if h = 0 then 0 else gc m (h - 1)) := by
  classical
  rw [gc, SW_succ]
  have eH : SW (fun p => if W h (Step.H :: p) then 1 else 0) m =
      SW (fun p => if W h p then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W h p
    · rw [if_pos ((W_H h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_H h p).1 e)), if_neg hp]
  have eD : SW (fun p => if W h (Step.D :: p) then 1 else 0) m =
      (if h = 0 then 0 else gc m (h - 1)) := by
    rcases h with _ | h
    · rw [if_pos rfl, SW_congr _ (fun _ => 0) (fun p => if_neg (W_D0 p)), SW_zero_fun]
    · rw [if_neg (show h + 1 ≠ 0 by omega), show h + 1 - 1 = h by omega, gc]
      apply SW_congr; intro p
      by_cases hp : W h p
      · rw [if_pos ((W_D h p).2 hp), if_pos hp]
      · rw [if_neg (fun e => hp ((W_D h p).1 e)), if_neg hp]
  rw [eH, eD]
  rfl

lemma gU_succ (m h : ℕ) : gU (m + 1) h + gc m h = gc (m + 1) (h + 1) := by
  classical
  rw [gU, gc, gc, SW_succ, SW_succ]
  have e1 : SW (fun p => if W h (Step.U :: Step.U :: p) then 1 else 0) m =
      SW (fun p => if W (h + 1) (Step.U :: p) then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W (h + 1) (Step.U :: p)
    · rw [if_pos ((W_UU h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_UU h p).1 e)), if_neg hp]
  have e2 : SW (fun p => if W h (Step.U :: Step.H :: p) then 1 else 0) m =
      SW (fun p => if W (h + 1) (Step.H :: p) then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W (h + 1) (Step.H :: p)
    · rw [if_pos ((W_UH h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_UH h p).1 e)), if_neg hp]
  have e3 : SW (fun p => if W h (Step.U :: Step.D :: p) then 1 else 0) m = 0 := by
    rw [SW_congr _ (fun _ => 0) (fun p => if_neg (W_UD h p)), SW_zero_fun]
  have e4 : SW (fun p => if W (h + 1) (Step.D :: p) then 1 else 0) m =
      SW (fun p => if W h p then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W h p
    · rw [if_pos ((W_D h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_D h p).1 e)), if_neg hp]
  rw [e1, e2, e3, e4]
  omega


/-- The generating function of the peakless paths from height `h`. -/
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (gc m h : ℚ)


noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e0 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma g_one (h : ℕ) : gc 1 h = gc 0 h + (if h = 0 then 0 else gc 0 (h - 1)) := by
  rw [g_succ, gU_zero, zero_add]

lemma g_two (m h : ℕ) :
    (gc (m + 2) h : ℚ) = gc (m + 1) (h + 1) + gc (m + 1) h +
      (if h = 0 then 0 else (gc (m + 1) (h - 1) : ℚ)) - gc m h := by
  have e1 := g_succ (m + 1) h
  have e2 : (gU (m + 1) h : ℚ) + gc m h = gc (m + 1) (h + 1) := by exact_mod_cast gU_succ m h
  have e1' : (gc (m + 2) h : ℚ) = gU (m + 1) h + gc (m + 1) h +
      (if h = 0 then 0 else (gc (m + 1) (h - 1) : ℚ)) := by
    rw [e1]; push_cast; split_ifs <;> simp
  rw [e1']
  linear_combination e2

lemma t2 (n : ℕ) (f : ℚ⟦X⟧) : coeff n (2 * f) = 2 * coeff n f := by
  rw [← map_ofNat C 2, coeff_C_mul]

lemma Φ_rec (h : ℕ) :
    Φ h = e0 h + X * (Φ (h + 1) + Φ h + c2 h * Φ (h - 1) - X * Φ h) := by
  ext n
  rcases n with _ | _ | m
  · by_cases hh : h = 0 <;> simp [Φ, e0, g_zero, hh]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff 1 (e0 h) = 0 := by
      unfold e0
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_one]
    by_cases h0 : h = 0 <;> simp [c2, h0, g_zero]
  · rw [map_add, coeff_succ_X_mul]
    have hδ : coeff (m + 2) (e0 h) = 0 := by
      unfold e0
      split_ifs <;> simp
    rw [hδ]
    simp only [Φ, coeff_mk]
    rw [g_two]
    by_cases h0 : h = 0 <;> simp [c2, h0, coeff_succ_X_mul]


lemma uniq (D : ℕ → ℚ⟦X⟧)
    (hD : ∀ h, D h = X * (D (h + 1) + D h + c2 h * D (h - 1) - X * D h)) :
    ∀ h, D h = 0 := by
  have hd : ∀ n : ℕ, ∀ h, X ^ n ∣ D h := by
    intro n
    induction n with
    | zero => intro h; simp
    | succ n ih =>
      intro h
      rw [hD h, pow_succ, mul_comm (X ^ n) X]
      apply mul_dvd_mul_left
      exact dvd_sub (dvd_add (dvd_add (ih (h + 1)) (ih h)) (Dvd.dvd.mul_left (ih (h - 1)) _))
        (Dvd.dvd.mul_left (ih h) _)
  intro h
  ext n
  have := (X_pow_dvd_iff.1 (hd (n + 1) h)) n (by omega)
  simpa using this

lemma S_sq : S ^ 2 = R := by
  rw [S, sq, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
    ← map_mul, ← binomialSeries_add, show (1 / 2 + 1 / 2 : ℚ) = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
  ring

lemma S_const : constantCoeff S = 1 := by
  have hR : constantCoeff (R - 1) = 0 := by simp [R]
  have hf : constantCoeff (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) = 0 := by
    simp [binomialSeries_constantCoeff]
  have h := constantCoeff_subst_eq_zero hR _ hf
  rw [S, show PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) =
      1 + (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ) - 1) by ring,
    ← coe_substAlgHom (.of_constantCoeff_zero' hR), map_add, map_one, coe_substAlgHom, map_add,
    map_one, add_eq_left]
  exact h

lemma S_one : coeff 1 S = -1 := by
  have h := congrArg (coeff 1) S_sq
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp [Finset.sum_range_succ, R, coeff_X_pow, S_const, ← map_ofNat C] at h
  linarith

/-- The numerator 1 - x + x^2 - S divided by x^2. -/
noncomputable def M : ℚ⟦X⟧ := PowerSeries.mk fun n => coeff (n + 2) (1 - X + X ^ 2 - S)

lemma X2M : X ^ 2 * M = 1 - X + X ^ 2 - S := by
  ext n
  rcases n with _ | _ | n
  · simp [S_const]
  · simp [S_one, coeff_X_pow_mul', coeff_X_pow, coeff_X]
  · simp [coeff_X_pow_mul', M]

/-- The series of the peakless Motzkin paths. -/
noncomputable def P : ℚ⟦X⟧ := M * (2 : ℚ⟦X⟧)⁻¹

lemma hQ : (2 : ℚ⟦X⟧) * (2 : ℚ⟦X⟧)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [← map_ofNat C])

lemma PQ : P * 2 = M := by
  unfold P
  linear_combination M * hQ

lemma S_eq : S = (1 - X + X ^ 2) - 2 * X ^ 2 * P := by
  linear_combination X2M + X ^ 2 * PQ

lemma Pq : X ^ 2 * P ^ 2 - (1 - X + X ^ 2) * P + 1 = 0 := by
  have h4 : (4 * X ^ 2) * (X ^ 2 * P ^ 2 - (1 - X + X ^ 2) * P + 1) = 0 := by
    have hs := S_sq
    rw [S_eq, R] at hs
    linear_combination hs
  rcases mul_eq_zero.1 h4 with h' | h'
  · exfalso
    have := congrArg (coeff 2) h'
    simp [← map_ofNat C, coeff_X_pow] at this
  · exact h'


lemma Φ_eq (h : ℕ) : Φ h = P * (X * P) ^ h := by
  have e2 : ∀ h, P * (X * P) ^ h = e0 h + X * (P * (X * P) ^ (h + 1) + P * (X * P) ^ h +
      c2 h * (P * (X * P) ^ (h - 1)) - X * (P * (X * P) ^ h)) := by
    intro h
    rcases h with _ | k
    · simp only [e0, c2, if_true, zero_mul, add_zero, pow_zero, mul_one]
      linear_combination -Pq
    · simp only [e0, c2, if_neg (show k + 1 ≠ 0 by omega), one_mul, zero_add,
        show k + 1 - 1 = k by omega]
      linear_combination (-(X * P * (X * P) ^ k)) * Pq
  have := uniq (fun h => Φ h - P * (X * P) ^ h) (fun h => by
    have e1 := Φ_rec h
    have e3 := e2 h
    linear_combination e1 - e3)
  exact sub_eq_zero.1 (this h)


lemma np_cons (x : Step) (Y : List Step) :
    NoPeak (x :: Y) ↔ NoPeak Y ∧ ¬ (x = Step.U ∧ Y.head? = some Step.D) := by
  rcases Y with _ | ⟨y, Y⟩
  · cases x <;> simp [NoPeak]
  · cases x <;> cases y <;> simp [NoPeak]

lemma np_append : ∀ (A B : List Step), NoPeak (A ++ B) ↔
    NoPeak A ∧ NoPeak B ∧ ¬ (A.getLast? = some Step.U ∧ B.head? = some Step.D)
  | [], B => by simp [NoPeak]
  | [x], B => by
    rw [List.singleton_append, np_cons, np_cons]
    simp [NoPeak]
  | x :: x' :: A, B => by
    rw [List.cons_append, np_cons, np_append (x' :: A) B, np_cons x (x' :: A)]
    simp only [List.cons_append, List.head?_cons, List.getLast?_cons_cons]
    tauto

lemma np_rep (s : Step) : ∀ n : ℕ, NoPeak (List.replicate n s)
  | 0 => by simp [NoPeak]
  | n + 1 => by
    rw [List.replicate_succ, np_cons]
    refine ⟨np_rep s n, ?_⟩
    rintro ⟨rfl, h⟩
    cases n <;> simp [List.replicate_succ] at h

lemma trap_succ (i j : ℕ) : trap (i + 1) j = Step.U :: (trap i j ++ [Step.D]) := by
  unfold trap
  rw [show List.replicate (i + 1) Step.D = List.replicate i Step.D ++ [Step.D] from
    List.replicate_succ', List.replicate_succ]
  simp

lemma motz_hrep : ∀ (j h : ℕ) (B : List Step),
    IsMotzkin h (List.replicate j Step.H ++ B) ↔ IsMotzkin h B
  | 0, h, B => by simp
  | j + 1, h, B => by
    simp only [List.replicate_succ, List.cons_append, IsMotzkin]
    exact motz_hrep j h B

lemma motz_trap : ∀ (i j h : ℕ) (B : List Step), IsMotzkin h (trap i j ++ B) ↔ IsMotzkin h B
  | 0, j, h, B => by
    simp only [trap, List.replicate_zero, List.nil_append, List.append_nil]
    exact motz_hrep j h B
  | i + 1, j, h, B => by
    rw [trap_succ]
    simp only [List.cons_append, List.append_assoc, List.nil_append, IsMotzkin]
    rw [motz_trap i j (h + 1) (Step.D :: B)]
    simp [IsMotzkin]

lemma pre_iff : ∀ (A : List Step) (h : ℕ) (M B : List Step),
    (∀ h', IsMotzkin h' M ↔ IsMotzkin h' B) → (IsMotzkin h (A ++ M) ↔ IsMotzkin h (A ++ B))
  | [], h, M, B, hM => by simpa using hM h
  | Step.U :: A, h, M, B, hM => by
    simp only [List.cons_append, IsMotzkin]
    exact pre_iff A (h + 1) M B hM
  | Step.H :: A, h, M, B, hM => by
    simp only [List.cons_append, IsMotzkin]
    exact pre_iff A h M B hM
  | Step.D :: A, 0, M, B, hM => by simp [IsMotzkin]
  | Step.D :: A, h + 1, M, B, hM => by
    simp only [List.cons_append, IsMotzkin]
    exact pre_iff A h M B hM

lemma trap_head (l j : ℕ) : (trap (l + 1) j).head? = some Step.U := by
  simp [trap, List.replicate_succ]

lemma trap_last (l j : ℕ) : (trap (l + 1) j).getLast? = some Step.D := by
  simp [trap, List.getLast?_append, List.getLast?_replicate]

lemma trap_np (l j : ℕ) : NoPeak (trap l (j + 1)) := by
  rw [trap, np_append, np_append]
  refine ⟨⟨np_rep _ _, np_rep _ _, ?_⟩, np_rep _ _, ?_⟩
  · rintro ⟨_, h⟩
    simp [List.replicate_succ] at h
  · rintro ⟨h, _⟩
    simp [List.getLast?_append, List.getLast?_replicate] at h

lemma marked_len (A B : List Step) (l j : ℕ) :
    (marked A B l j).length = A.length + B.length + 2 * (l + 1) + (j + 1) := by
  simp only [marked, trap, List.length_append, List.length_replicate]
  ring

lemma marked_motz (A B : List Step) (l j : ℕ) :
    IsMotzkin 0 (marked A B l j) ↔ IsMotzkin 0 (A ++ B) := by
  rw [marked, List.append_assoc]
  exact pre_iff A 0 _ B (fun h' => motz_trap _ _ h' B)

lemma marked_np (A B : List Step) (l j : ℕ) :
    NoPeak (marked A B l j) ↔ NoPeak A ∧ NoPeak B := by
  rw [marked, np_append, np_append, trap_head]
  have hl : (A ++ trap (l + 1) (j + 1)).getLast? = some Step.D := by
    rw [List.getLast?_append, trap_last]
    rfl
  rw [hl]
  have := trap_np (l + 1) j
  simp only [this, Option.some.injEq, reduceCtorEq, and_false, false_and, not_false_eq_true,
    and_true, true_and]

open Classical in
/-- The pairs (A, B), both peakless, whose concatenation is a Motzkin path of length N. -/
noncomputable def QS (N : ℕ) : Finset (List Step × List Step) :=
  ((Finset.range (N + 1)).biUnion (fun k => (ws k).toFinset ×ˢ (ws (N - k)).toFinset)).filter
    (fun ab => IsMotzkin 0 (ab.1 ++ ab.2) ∧ NoPeak ab.1 ∧ NoPeak ab.2)

lemma mem_QS (N : ℕ) (A B : List Step) : (A, B) ∈ QS N ↔
    (A ++ B).length = N ∧ IsMotzkin 0 (A ++ B) ∧ NoPeak A ∧ NoPeak B := by
  classical
  simp only [QS, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product,
    List.mem_toFinset, mem_ws, List.length_append]
  constructor
  · rintro ⟨⟨k, _, h1, h2⟩, h3⟩
    exact ⟨by omega, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨⟨A.length, by omega, rfl, by omega⟩, h3⟩

open Classical in
/-- The peakless Motzkin paths of length N. -/
noncomputable def Dy (N : ℕ) : Finset (List Step) := (ws N).toFinset.filter (fun p => W 0 p)

lemma card_Dy (N : ℕ) : (Dy N).card = gc N 0 := by
  classical
  rw [Dy, gc, SW, Finset.card_filter, List.sum_toFinset _ (nodup_ws N)]

/-- The splits of the peakless Motzkin paths of length N. -/
noncomputable def PS (N : ℕ) : Finset (List Step × List Step) :=
  (Dy N).biUnion (fun p => (Finset.range (N + 1)).image (fun k => (p.take k, p.drop k)))

lemma mem_PS (N : ℕ) (A B : List Step) :
    (A, B) ∈ PS N ↔ (A ++ B).length = N ∧ W 0 (A ++ B) := by
  classical
  simp only [PS, Dy, Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, mem_ws,
    Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨p, ⟨hl, hd⟩, k, _, rfl, rfl⟩
    simp only [List.take_append_drop]
    exact ⟨hl, hd⟩
  · rintro ⟨hl, hd⟩
    refine ⟨A ++ B, ⟨hl, hd⟩, A.length, ?_, by simp, by simp⟩
    simp only [List.length_append] at hl
    omega

lemma card_PS (N : ℕ) : (PS N).card = (N + 1) * gc N 0 := by
  classical
  rw [PS, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (g := fun _ => N + 1), Finset.sum_const, smul_eq_mul, card_Dy,
      mul_comm]
    intro p hp
    have hl : p.length = N := by
      simp only [Dy, Finset.mem_filter, List.mem_toFinset, mem_ws] at hp
      exact hp.1
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro k hk k' hk' e
    have e1 := congrArg (fun q : List Step × List Step => q.1.length) e
    simp only [List.length_take] at e1
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    omega
  · intro p _ p' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro ab h1 h2
    simp only [Finset.mem_image] at h1 h2
    obtain ⟨k, _, rfl⟩ := h1
    obtain ⟨k', _, e⟩ := h2
    apply hne
    have e1 := congrArg (fun q : List Step × List Step => q.1 ++ q.2) e
    simp only [List.take_append_drop] at e1
    exact e1.symm

/-- A peak at the junction of A and B. -/
def J (ab : List Step × List Step) : Prop :=
  ab.1.getLast? = some Step.U ∧ ab.2.head? = some Step.D

open Classical in
lemma QS_noJ (N : ℕ) : (QS N).filter (fun ab => ¬ J ab) = PS N := by
  classical
  ext ⟨A, B⟩
  rw [Finset.mem_filter, mem_QS, mem_PS, W, np_append, J]
  tauto

lemma J_ne (A B : List Step) (h : J (A, B)) : ∃ A' B', A = A' ++ [Step.U] ∧ B = Step.D :: B' := by
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  refine ⟨A.dropLast, B.tail, ?_, ?_⟩
  · rw [List.getLast?_eq_some_iff] at h1
    obtain ⟨ys, rfl⟩ := h1
    simp
  · rcases B with _ | ⟨b, B⟩
    · simp at h2
    · simp only [List.head?_cons, Option.some.injEq] at h2
      subst h2
      rfl

lemma motz_UD (A B : List Step) :
    IsMotzkin 0 (A ++ [Step.U] ++ Step.D :: B) ↔ IsMotzkin 0 (A ++ B) := by
  rw [List.append_assoc]
  exact pre_iff A 0 _ B (fun h' => by simp [IsMotzkin])

open Classical in
lemma QS_J (N : ℕ) : (QS (N + 2)).filter (fun ab => J ab) =
    (QS N).image (fun ab => (ab.1 ++ [Step.U], Step.D :: ab.2)) := by
  classical
  ext ⟨A, B⟩
  rw [Finset.mem_filter, mem_QS, Finset.mem_image]
  constructor
  · rintro ⟨⟨hl, hm, ha, hb⟩, hj⟩
    obtain ⟨A', B', rfl, rfl⟩ := J_ne A B hj
    refine ⟨(A', B'), ?_, rfl⟩
    rw [mem_QS]
    rw [motz_UD] at hm
    rw [np_append] at ha
    rw [np_cons] at hb
    simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
    exact ⟨by omega, hm, ha.1, hb.1⟩
  · rintro ⟨⟨A', B'⟩, h, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    rw [mem_QS] at h
    obtain ⟨hl, hm, ha, hb⟩ := h
    refine ⟨⟨?_, (motz_UD A' B').2 hm, ?_, ?_⟩, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢
      omega
    · rw [np_append]
      exact ⟨ha, by simp [NoPeak], by simp⟩
    · rw [np_cons]
      exact ⟨hb, by simp⟩
    · simp [J]

open Classical in
lemma QS_J_small (N : ℕ) (hN : N < 2) : (QS N).filter (fun ab => J ab) = ∅ := by
  classical
  ext ⟨A, B⟩
  simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro h hj
  rw [mem_QS] at h
  obtain ⟨A', B', rfl, rfl⟩ := J_ne A B hj
  simp only [List.length_append, List.length_cons, List.length_nil] at h
  omega

open Classical in
lemma card_QS (N : ℕ) : (QS N).card = (N + 1) * gc N 0 +
    (if 2 ≤ N then (QS (N - 2)).card else 0) := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (fun ab => J ab), QS_noJ, card_PS,
    add_comm]
  congr 1
  rcases Nat.lt_or_ge N 2 with hN | hN
  · rw [QS_J_small N hN, if_neg (by omega)]
    rfl
  · obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
    rw [QS_J, if_pos hN, Finset.card_image_of_injective, show M + 2 - 2 = M by omega]
    intro x y e
    simp only [Prod.mk.injEq, List.append_cancel_right_eq, List.cons.injEq, true_and] at e
    exact Prod.ext e.1 e.2

/-- The main set for paths of length n + 3, as a finite set. -/
noncomputable def TT (n : ℕ) : Finset ((List Step × List Step) × (ℕ × ℕ)) :=
  (Finset.HasAntidiagonal.antidiagonal n).biUnion (fun uN => (Finset.range (uN.1 / 2 + 1)).biUnion
    (fun l => (QS uN.2).image (fun ab => (ab, (l, uN.1 - 2 * l)))))

lemma mem_TT (n : ℕ) (q : (List Step × List Step) × (ℕ × ℕ)) : q ∈ TT n ↔
    (marked q.1.1 q.1.2 q.2.1 q.2.2).length = n + 3 ∧
      IsMotzkin 0 (marked q.1.1 q.1.2 q.2.1 q.2.2) ∧ NoPeak (marked q.1.1 q.1.2 q.2.1 q.2.2) := by
  obtain ⟨⟨A, B⟩, ⟨l, j⟩⟩ := q
  simp only [TT, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_range,
    Finset.mem_image, marked_motz, marked_np, marked_len]
  constructor
  · rintro ⟨⟨u, N⟩, hum, l', hl', ⟨A', B'⟩, hab, e⟩
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := e
    rw [mem_QS] at hab
    simp only [List.length_append] at hab
    simp only at hum hl'
    exact ⟨by omega, hab.2.1, hab.2.2⟩
  · rintro ⟨hl, hm, ha, hb⟩
    refine ⟨⟨2 * l + j, n - 2 * l - j⟩, (by simp only; omega), l, (by simp only; omega),
      ⟨A, B⟩, ?_, ?_⟩
    · rw [mem_QS]
      simp only [List.length_append]
      exact ⟨by omega, hm, ha, hb⟩
    · simp only [Prod.mk.injEq, true_and]
      omega

lemma card_TT (n : ℕ) : (TT n).card = ∑ uN ∈ Finset.HasAntidiagonal.antidiagonal n,
    (uN.1 / 2 + 1) * (QS uN.2).card := by
  classical
  rw [TT, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun uN _ => ?_)
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => (QS uN.2).card), Finset.sum_const, smul_eq_mul,
        Finset.card_range]
      intro l _
      exact Finset.card_image_of_injective _ (fun x y e => (Prod.mk.injEq _ _ _ _ ▸ e).1)
    · intro l _ l' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1
      obtain ⟨_, _, e⟩ := h2
      exact hne (congrArg (fun q : (List Step × List Step) × (ℕ × ℕ) => q.2.1) e).symm
  · intro uN huN uN' huN' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q h1 h2
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at h1 h2
    have hu := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 huN)
    have hu' := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 huN')
    obtain ⟨l, hl, ⟨A, B⟩, hab, rfl⟩ := h1
    obtain ⟨l', hl', ⟨A', B'⟩, hab', e⟩ := h2
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl⟩, rfl, e2⟩ := e
    rw [mem_QS] at hab hab'
    apply hne
    ext <;> omega

lemma a_small (n : ℕ) (hn : n < 3) : a n = 0 := by
  rw [a, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨q, hl, _⟩
  rw [marked_len] at hl
  omega

lemma a_eq (n : ℕ) : a (n + 3) = (TT n).card := by
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight (fun q => (mem_TT n q).symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe]

lemma coeff_P (N : ℕ) : coeff N P = (gc N 0 : ℚ) := by
  have h := Φ_eq 0
  rw [pow_zero, mul_one] at h
  rw [← h, Φ, coeff_mk]

/-- The series of the pair counts. -/
noncomputable def Qs : ℚ⟦X⟧ := PowerSeries.mk fun N => ((QS N).card : ℚ)

/-- The series of (N + 1) times the numbers of peakless Motzkin paths. -/
noncomputable def Dp : ℚ⟦X⟧ := P + X * d⁄dX ℚ P

lemma coeff_Dp (N : ℕ) : coeff N Dp = ((N : ℚ) + 1) * coeff N P := by
  have t : ∀ i : ℕ, coeff i (X * d⁄dX ℚ P) = i * coeff i P := by
    intro i
    cases i <;> simp [coeff_derivative, mul_comm]
  rw [Dp, map_add, t]
  ring

lemma Qs_rec : Qs * (1 - X ^ 2) = Dp := by
  have e : Qs = Dp + X ^ 2 * Qs := by
    ext N
    rw [map_add, coeff_X_pow_mul', coeff_Dp, coeff_P, Qs, coeff_mk, card_QS]
    split_ifs with h
    · rw [coeff_mk]
      push_cast
      ring
    · push_cast
      ring
  linear_combination e

lemma hDp : S * Dp = P * (1 - X ^ 2) := by
  have h1 := congrArg (d⁄dX ℚ) Pq
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, map_zero, Derivation.map_one_eq_zero, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, map_neg] at h1
  rw [S_eq, Dp]
  linear_combination (-X) * h1

lemma Qs_S : Qs * S = P := by
  have w : (1 - X ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  apply mul_right_cancel₀ w
  have h1 := Qs_rec
  have h2 := hDp
  linear_combination S * h1 + h2

/-- The series of u/2 + 1. -/
noncomputable def Ls : ℚ⟦X⟧ := PowerSeries.mk fun u => ((u / 2 + 1 : ℕ) : ℚ)

lemma hL : Ls * ((1 - X) * (1 - X ^ 2)) = 1 := by
  have e : Ls * ((1 - X) * (1 - X ^ 2)) = Ls - X * Ls - X ^ 2 * Ls + X ^ 3 * Ls := by ring
  rw [e]
  ext n
  simp only [map_add, map_sub, coeff_X_pow_mul', Ls, coeff_mk, coeff_one]
  rw [show (X : ℚ⟦X⟧) * PowerSeries.mk (fun u => ((u / 2 + 1 : ℕ) : ℚ)) =
    X ^ 1 * PowerSeries.mk (fun u => ((u / 2 + 1 : ℕ) : ℚ)) by rw [pow_one], coeff_X_pow_mul']
  rcases n with _ | _ | _ | n
  · norm_num
  · norm_num
  · norm_num
  · have hk : (n + 3) / 2 + n / 2 = (n + 2) / 2 + (n + 1) / 2 := by omega
    have hk' := congrArg (Nat.cast (R := ℚ)) hk
    push_cast at hk'
    simp only [show 1 ≤ n + 3 by omega, show 2 ≤ n + 3 by omega, show 3 ≤ n + 3 by omega,
      if_true, coeff_mk, show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega,
      show n + 3 - 3 = n by omega, show n + 1 + 1 + 1 = n + 3 by omega, if_neg (show n + 3 ≠ 0 by omega)]
    push_cast
    linarith

lemma g_P : g = P := by
  have h2 : g * 2 = M := by
    ext n
    rw [← map_ofNat C 2, mul_comm, coeff_C_mul, g, M, coeff_mk, coeff_mk, coeff_C_mul]
    ring
  have w : (2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    rw [← map_ofNat C 2, constantCoeff_C, map_zero] at this
    norm_num at this
  exact mul_right_cancel₀ w (h2.trans PQ.symm)

lemma G_eq : G = X ^ 3 * (Ls * Qs) := by
  have hD : constantCoeff ((1 + X) * (1 - X + X ^ 2 - 2 * X ^ 2 * g) * (1 - X) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    simp
  rw [G, eq_comm, PowerSeries.eq_mul_inv_iff_mul_eq hD, g_P]
  have h1 := hL
  have h2 := Qs_S
  have h3 := S_eq
  linear_combination (X ^ 3 * Qs * S) * h1 + X ^ 3 * h2 - (X ^ 3 * Ls * Qs * (1 + X) * (1 - X) ^ 2) * h3

lemma a_eq_coeff (n : ℕ) : (a n : ℚ) = coeff n G := by
  rcases Nat.lt_or_ge n 3 with hn | hn
  · rw [a_small n hn, G_eq, coeff_X_pow_mul', if_neg (by omega)]
    simp
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [a_eq, card_TT, G_eq, coeff_X_pow_mul, coeff_mul]
    push_cast
    refine Finset.sum_congr rfl (fun uN _ => ?_)
    rw [Ls, Qs, coeff_mk, coeff_mk]
    push_cast
    ring

/-- The former edition's numbers. -/
noncomputable def pa (n : ℕ) : ℚ :=
  coeff n
    ((-X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 - X ^ 5 + (X - X ^ 2 + X ^ 3) * S)
      * (2 - 6 * X + 4 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 6 + 2 * X ^ 7 : PowerSeries ℚ)⁻¹)

lemma pa_eq (n : ℕ) : pa n = coeff n G := by
  have hQ : constantCoeff (2 - 6 * X + 4 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 6 + 2 * X ^ 7 : PowerSeries ℚ)
      ≠ 0 := by
    simp [← map_ofNat C]
  have hD : constantCoeff ((1 + X) * (1 - X + X ^ 2 - 2 * X ^ 2 * g) * (1 - X) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    simp
  have hDen : ((1 + X) * (1 - X + X ^ 2 - 2 * X ^ 2 * g) * (1 - X) ^ 2 : ℚ⟦X⟧) *
      ((1 + X) * (1 - X + X ^ 2 - 2 * X ^ 2 * g) * (1 - X) ^ 2 : ℚ⟦X⟧)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hD
  have hSs := S_sq
  have hSK : S = 1 - X + X ^ 2 - 2 * X ^ 2 * g := by rw [g_P]; exact S_eq
  rw [R] at hSs
  have k : G = (-X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 - X ^ 5 + (X - X ^ 2 + X ^ 3) * S)
      * (2 - 6 * X + 4 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 6 + 2 * X ^ 7 : PowerSeries ℚ)⁻¹ := by
    rw [PowerSeries.eq_mul_inv_iff_mul_eq hQ, G]
    linear_combination
      (-(X ^ 3 * g * ((1 + X) * (1 - X + X ^ 2 - 2 * X ^ 2 * g) * (1 - X) ^ 2)⁻¹
        * (2 * (1 - X) ^ 2 * (1 + X))) - X) * hSs
      + (X ^ 3 * g * ((1 + X) * (1 - X + X ^ 2 - 2 * X ^ 2 * g) * (1 - X) ^ 2)⁻¹
        * (2 * (1 - X) ^ 2 * (1 + X)) * S + X * S) * hSK
      + (2 * X ^ 3 * g * S) * hDen
  rw [pa, k]

noncomputable abbrev Dv := d⁄dX ℚ

lemma ode (S V T : ℚ⟦X⟧) (q : T = V * S) :
    2 * S ^ 2 * V * Dv T = (2 * S ^ 2 * Dv V + V * Dv (S ^ 2)) * T := by
  rw [q]; simp; ring

theorem pa_rec : ∀ n : ℕ, 8 ≤ n →
    (-(n : ℚ) + 1) * pa n + (3 * (n : ℚ) - 5) * pa (n - 1) + (-(n : ℚ) + 7) * pa (n - 2)
      + (-7) * pa (n - 3) + (-5) * pa (n - 4) + (-7) * pa (n - 5) + (n : ℚ) * pa (n - 6)
      + (-3 * (n : ℚ) + 16) * pa (n - 7) + ((n : ℚ) - 6) * pa (n - 8) = 0 := by
  have u : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])
  have s : S ^ 2 = R := by
    rw [S, ← coe_substAlgHom u, ← map_pow, sq, ← binomialSeries_add,
      show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
      binomialSeries_nat, pow_one, map_add, map_one, substAlgHom_X]
    ring
  intro n hn
  obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
  unfold pa
  generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
  -- The coefficient of this differential equation gives the recurrence.
  have q :
      -C 4 * Dv A * X + C 12 * Dv A * X ^ 2 - C 4 * Dv A * X ^ 3 + C 4 * Dv A * X ^ 7
        - C 12 * Dv A * X ^ 8 + C 4 * Dv A * X ^ 9 + C 4 * A - C 8 * A * X + C 20 * A * X ^ 2
        - C 28 * A * X ^ 3 - C 20 * A * X ^ 4 - C 28 * A * X ^ 5 + C 24 * A * X ^ 6
        - C 20 * A * X ^ 7 + C 8 * A * X ^ 8 =
      -C 8 * X ^ 3 - C 8 * X ^ 4 := by
    refine mul_left_cancel₀ (a := (-1 + 3 * X - X ^ 2 + X ^ 3 - 3 * X ^ 4 + X ^ 5 : ℚ⟦X⟧))
      (ne_of_apply_ne constantCoeff (by simp [map_ofNat])) ?_
    have h := ode S (X - X ^ 2 + X ^ 3)
      (A * (2 - 6 * X + 4 * X ^ 3 + 4 * X ^ 4 - 6 * X ^ 6 + 2 * X ^ 7) - (-X + 2 * X ^ 2 + X ^ 3 + 2 * X ^ 4 - X ^ 5))
      (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
    -- Differentiate numerals as constant series before normalizing the coefficients.
    simp [s, R, ← map_ofNat C] at h
    simp only [map_ofNat] at h ⊢
    linear_combination h
  have c := congrArg (coeff (k + 8)) q
  rcases k with _ | k <;> simp [coeff_mul_X_pow', coeff_derivative] at c ⊢ <;> linear_combination 1 / 4 * c

theorem core_result :
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 8 ≤ n →
      (-(n : ℚ) + 1) * (a n : ℚ) + (3 * (n : ℚ) - 5) * (a (n - 1) : ℚ)
        + (-(n : ℚ) + 7) * (a (n - 2) : ℚ) + (-7) * (a (n - 3) : ℚ) + (-5) * (a (n - 4) : ℚ)
        + (-7) * (a (n - 5) : ℚ) + (n : ℚ) * (a (n - 6) : ℚ)
        + (-3 * (n : ℚ) + 16) * (a (n - 7) : ℚ) + ((n : ℚ) - 6) * (a (n - 8) : ℚ) = 0) := by
  refine ⟨a_eq_coeff, fun n hn => ?_⟩
  simp only [a_eq_coeff, ← pa_eq]
  exact pa_rec n hn

end OMA.P_oeis_a171853_c2

open OMA.S_oeis_a171853_c2 OMA.P_oeis_a171853_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171853_c2.main := core_result
