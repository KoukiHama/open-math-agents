import OMAStatements.S_oeis_a171854_c2
import Mathlib

namespace OMA.P_oeis_a171854_c2

open OMA.S_oeis_a171854_c2 PowerSeries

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

/-- The radicand 1 - 2x - x^2 - 2x^3 + x^4 = (1 + x + x^2)(1 - 3x + x^2). -/
noncomputable def R : PowerSeries ℚ := 1 - 2 * X - X ^ 2 - 2 * X ^ 3 + X ^ 4

/-- Its square root with constant term 1: (1 + X)^(1/2) evaluated at R - 1. -/
noncomputable def S : PowerSeries ℚ := (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)).subst (R - 1)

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


lemma coeff_P (N : ℕ) : coeff N P = (gc N 0 : ℚ) := by
  have h := Φ_eq 0
  rw [pow_zero, mul_one] at h
  rw [← h, Φ, coeff_mk]


/-- The series of (N + 1) times the numbers of peakless Motzkin paths. -/
noncomputable def Dp : ℚ⟦X⟧ := P + X * d⁄dX ℚ P

lemma coeff_Dp (N : ℕ) : coeff N Dp = ((N : ℚ) + 1) * coeff N P := by
  have t : ∀ i : ℕ, coeff i (X * d⁄dX ℚ P) = i * coeff i P := by
    intro i
    cases i <;> simp [coeff_derivative, mul_comm]
  rw [Dp, map_add, t]
  ring


lemma hDp : S * Dp = P * (1 - X ^ 2) := by
  have h1 := congrArg (d⁄dX ℚ) Pq
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, derivative_X,
    smul_eq_mul, map_zero, Derivation.map_one_eq_zero, nsmul_eq_mul, Nat.cast_ofNat, Nat.reduceSub,
    pow_one, map_neg] at h1
  rw [S_eq, Dp]
  linear_combination (-X) * h1


/-- The equation of the entry's g has only one power series solution. -/
lemma T_uniq (T : ℚ⟦X⟧) (hT : T = 1 + X * T + X ^ 2 * T * (T - 1)) : T = P := by
  have hP : P = 1 + X * P + X ^ 2 * P * (P - 1) := by linear_combination -Pq
  have hd : ∀ n : ℕ, X ^ n ∣ T - P := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : T - P = X * ((T - P) + X * ((T - P) * (T + P - 1))) := by
        linear_combination hT - hP
      rw [e, pow_succ, mul_comm (X ^ n) X]
      exact mul_dvd_mul_left X (dvd_add ih (Dvd.dvd.mul_left (Dvd.dvd.mul_right ih _) _))
  have : T - P = 0 := by
    ext n
    have := (X_pow_dvd_iff.1 (hd (n + 1))) n (by omega)
    simpa using this
  exact sub_eq_zero.1 this


lemma motz_shift : ∀ (C : List Step) (k h : ℕ) (B : List Step), IsMotzkin k C →
    (IsMotzkin (h + k) (C ++ B) ↔ IsMotzkin h B)
  | [], k, h, B, hC => by
    simp only [IsMotzkin] at hC
    subst hC
    simp
  | Step.U :: C, k, h, B, hC => by
    simp only [IsMotzkin, List.cons_append] at hC ⊢
    rw [show h + k + 1 = h + (k + 1) by omega]
    exact motz_shift C (k + 1) h B hC
  | Step.H :: C, k, h, B, hC => by
    simp only [IsMotzkin, List.cons_append] at hC ⊢
    exact motz_shift C k h B hC
  | Step.D :: C, 0, h, B, hC => by simp [IsMotzkin] at hC
  | Step.D :: C, k + 1, h, B, hC => by
    simp only [IsMotzkin, List.cons_append] at hC ⊢
    exact motz_shift C k h B hC

lemma not_motz_U : ∀ (C : List Step) (k : ℕ), ¬ IsMotzkin k (C ++ [Step.U])
  | [], k => by simp [IsMotzkin]
  | Step.U :: C, k => by
    simp only [List.cons_append, IsMotzkin]
    exact not_motz_U C (k + 1)
  | Step.H :: C, k => by
    simp only [List.cons_append, IsMotzkin]
    exact not_motz_U C k
  | Step.D :: C, 0 => by simp [IsMotzkin]
  | Step.D :: C, k + 1 => by
    simp only [List.cons_append, IsMotzkin]
    exact not_motz_U C k

lemma motz_last (C : List Step) (hC : IsMotzkin 0 C) : C.getLast? ≠ some Step.U := by
  intro h
  rw [List.getLast?_eq_some_iff] at h
  obtain ⟨ys, rfl⟩ := h
  exact not_motz_U ys 0 hC

lemma motz_head (C B : List Step) (hC : IsMotzkin 0 C) :
    (C ++ Step.D :: B).head? = some Step.D ↔ C = [] := by
  rcases C with _ | ⟨c, C⟩
  · simp
  · cases c
    · simp
    · simp
    · simp [IsMotzkin] at hC

lemma lad_len (A B C : List Step) :
    (lad A B C).length = A.length + B.length + C.length + 2 := by
  simp only [lad, List.length_append, List.length_cons]
  ring

lemma lad_iff (A B C : List Step) :
    (IsMotzkin 0 (lad A B C) ∧ NoPeak (lad A B C) ∧ IsMotzkin 0 C ∧
      ¬ (A.getLast? = some Step.U ∧ B.head? = some Step.D)) ↔
    (W 0 (A ++ B) ∧ (W 0 C ∧ C ≠ [])) := by
  constructor
  · rintro ⟨hm, hn, hC, hj⟩
    have hm' : IsMotzkin 0 (A ++ B) := by
      rw [lad] at hm
      refine (pre_iff A 0 _ B (fun h' => ?_)).1 hm
      simp only [IsMotzkin]
      rw [show h' + 1 = h' + 1 + 0 by omega, motz_shift C 0 (h' + 1) _ hC]
      simp [IsMotzkin]
    rw [lad, np_append, np_cons, np_append, np_cons, motz_head C B hC] at hn
    obtain ⟨hA, ⟨⟨hC', hB', _⟩, hne⟩, _⟩ := hn
    refine ⟨⟨hm', ?_⟩, ⟨hC, hC'⟩, fun e => hne ⟨rfl, e⟩⟩
    rw [np_append]
    exact ⟨hA, hB'.1, hj⟩
  · rintro ⟨⟨hm, hn⟩, ⟨hC, hC'⟩, hne⟩
    rw [np_append] at hn
    obtain ⟨hA, hB, hj⟩ := hn
    refine ⟨?_, ?_, hC, hj⟩
    · rw [lad]
      refine (pre_iff A 0 _ B (fun h' => ?_)).2 hm
      simp only [IsMotzkin]
      rw [show h' + 1 = h' + 1 + 0 by omega, motz_shift C 0 (h' + 1) _ hC]
      simp [IsMotzkin]
    · rw [lad, np_append, np_cons, np_append, np_cons, motz_head C B hC]
      refine ⟨hA, ⟨⟨hC', ⟨hB, by simp⟩, ?_⟩, fun h => hne h.2⟩, by simp⟩
      rintro ⟨h, _⟩
      exact motz_last C hC h

open Classical in
/-- The nonempty peakless Motzkin paths of length c. -/
noncomputable def Dyp (c : ℕ) : Finset (List Step) := if c = 0 then ∅ else Dy c

lemma mem_Dyp (c : ℕ) (C : List Step) : C ∈ Dyp c ↔ C.length = c ∧ W 0 C ∧ C ≠ [] := by
  classical
  unfold Dyp
  split_ifs with h
  · subst h
    simp only [Finset.notMem_empty, false_iff, not_and]
    intro hl _ hne
    exact hne (List.eq_nil_of_length_eq_zero hl)
  · simp only [Dy, Finset.mem_filter, List.mem_toFinset, mem_ws]
    constructor
    · rintro ⟨hl, hw⟩
      refine ⟨hl, hw, fun e => h ?_⟩
      rw [← hl, e]
      rfl
    · rintro ⟨hl, hw, _⟩
      exact ⟨hl, hw⟩

lemma card_Dyp (c : ℕ) : (Dyp c).card = if c = 0 then 0 else gc c 0 := by
  classical
  unfold Dyp
  split_ifs
  · rfl
  · exact card_Dy c

/-- The ladder triples of total length n + 2, as a finite set. -/
noncomputable def TT (n : ℕ) : Finset ((List Step × List Step) × List Step) :=
  (Finset.HasAntidiagonal.antidiagonal n).biUnion (fun Nc => PS Nc.1 ×ˢ Dyp Nc.2)

lemma mem_TT (n : ℕ) (q : (List Step × List Step) × List Step) : q ∈ TT n ↔
    (lad q.1.1 q.1.2 q.2).length = n + 2 ∧ IsMotzkin 0 (lad q.1.1 q.1.2 q.2) ∧
      NoPeak (lad q.1.1 q.1.2 q.2) ∧ IsMotzkin 0 q.2 ∧
      ¬ (q.1.1.getLast? = some Step.U ∧ q.1.2.head? = some Step.D) := by
  obtain ⟨⟨A, B⟩, C⟩ := q
  simp only [TT, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product]
  have key := lad_iff A B C
  constructor
  · rintro ⟨⟨N, c⟩, hNc, hab, hc⟩
    simp only at hNc hab hc
    rw [mem_PS] at hab
    rw [mem_Dyp] at hc
    have k2 := key.2 ⟨hab.2, hc.2⟩
    refine ⟨?_, k2⟩
    rw [lad_len]
    simp only [List.length_append] at hab
    omega
  · rintro ⟨hl, rest⟩
    have k1 := key.1 rest
    rw [lad_len] at hl
    refine ⟨⟨(A ++ B).length, C.length⟩, ?_, ?_, ?_⟩
    · simp only [List.length_append]
      omega
    · rw [mem_PS]
      exact ⟨rfl, k1.1⟩
    · rw [mem_Dyp]
      exact ⟨rfl, k1.2⟩

lemma card_TT (n : ℕ) : (TT n).card = ∑ Nc ∈ Finset.HasAntidiagonal.antidiagonal n,
    (Nc.1 + 1) * gc Nc.1 0 * (if Nc.2 = 0 then 0 else gc Nc.2 0) := by
  classical
  rw [TT, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun Nc _ => ?_)
    rw [Finset.card_product, card_PS, card_Dyp]
  · intro Nc hNc Nc' hNc' hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨⟨A, B⟩, C⟩ h1 h2
    rw [Finset.mem_product, mem_PS, mem_Dyp] at h1 h2
    have hu := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hNc)
    have hu' := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_coe.1 hNc')
    apply hne
    simp only at h1 h2
    ext <;> omega

lemma a_small (n : ℕ) (hn : n < 2) : a n = 0 := by
  rw [a, Nat.card_eq_zero]
  left
  constructor
  rintro ⟨q, hl, _⟩
  rw [lad_len] at hl
  omega

lemma a_eq (n : ℕ) : a (n + 2) = (TT n).card := by
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight (fun q => (mem_TT n q).symm)),
    Nat.card_eq_fintype_card, Fintype.card_coe]

lemma coeff_P0 : coeff 0 P = 1 := by
  rw [coeff_P, g_zero]
  simp

lemma hSP : S * P = 1 - X ^ 2 * P ^ 2 := by
  linear_combination P * S_eq - Pq

lemma F_coeff (n : ℕ) : (a n : ℚ) = coeff n (X ^ 2 * (Dp * (P - 1))) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rw [a_small n hn, coeff_X_pow_mul', if_neg (by omega)]
    simp
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [a_eq, card_TT, coeff_X_pow_mul, coeff_mul]
    push_cast
    refine Finset.sum_congr rfl (fun Nc _ => ?_)
    rw [coeff_Dp, coeff_P, map_sub, coeff_one, coeff_P]
    split_ifs with h
    · simp [h, g_zero]
    · simp

lemma G_eq (F G : ℚ⟦X⟧) (hF : F = 1 + X * F + X ^ 2 * F * (F - 1))
    (hG : G * (1 - X ^ 2 * F ^ 2) = X ^ 2 * (1 - X ^ 2) * F ^ 2 * (F - 1)) :
    G = X ^ 2 * (Dp * (P - 1)) := by
  rw [T_uniq F hF] at hG
  have w : (1 - X ^ 2 * P ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  apply mul_right_cancel₀ w
  have h1 := hDp
  have h2 := hSP
  rw [hG]
  linear_combination (-X ^ 2 * (P - 1) * P) * h1 + (X ^ 2 * Dp * (P - 1)) * h2

theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

-- The former edition's theorem (its proof, by @ivillar).
set_option maxHeartbeats 3000000 in
theorem pa_rec : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * (1 - X ^ 2 * T ^ 2) = X ^ 2 * (1 - X ^ 2) * T ^ 2 * (T - 1) →
    ∀ n : ℕ, 7 ≤ n →
      (17858 + 6149 * (n : ℚ) - 1390 * (n : ℚ) ^ 2) * coeff n G + (-20107 - 25542 * (n : ℚ) + 4884 * (n : ℚ) ^ 2) * coeff (n - 1) G +
        (-2249 - 6110 * (n : ℚ) + 60 * (n : ℚ) ^ 2) * coeff (n - 2) G + (-115735 + 49134 * (n : ℚ) - 5080 * (n : ℚ) ^ 2) * coeff (n - 3) G +
        (-98877 + 66210 * (n : ℚ) - 8476 * (n : ℚ) ^ 2) * coeff (n - 4) G + (-109281 + 41338 * (n : ℚ) - 3652 * (n : ℚ) ^ 2) * coeff (n - 5) G +
        (69951 - 30139 * (n : ℚ) + 2878 * (n : ℚ) ^ 2) * coeff (n - 6) G = 0 := by
  intro T G hT hG n hn
  have hP : (X^2*(X^2 - 3*X + 1)*(X^2 + X + 1))*G^2 +
      ((X - 1)^2*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1))*G +
      (-X^3*(X - 1)^2*(X + 1)^2) = 0 := by
    let L : ℚ⟦X⟧ := 1-X^2*T^2
    have nz : L ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      simp [L] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    let R : ℚ⟦X⟧ := X^2*(1-X^2)*T^2*(T-1)
    linear_combination
      (-X^2*(X - 1)^2*(X + 1)^2*(T^4*X^6 - 2*T^4*X^5 - T^4*X^4 - 2*T^4*X^3 + T^4*X^2 - T^3*X^6 +
        2*T^3*X^5 + T^3*X^4 + 2*T^3*X^3 - T^3*X^2 - T^2*X^4 + T^2*X^3 + T^2*X^2 + 2*T^2*X - T^2 -
        T*X^3 + T*X^2 - T*X - X)) * hT +
      (((X - 1)^2*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1))*L + (X^2*(X^2 - 3*X + 1)*(X^2 + X +
        1))*(G*L+R)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((2*X^2*(X^2 - 3*X + 1)*(X^2 + X + 1))*G +
      ((X - 1)^2*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) : ℚ⟦X⟧) ≠ 0 := by
    have h0 : constantCoeff G = 0 := by simpa using congrArg constantCoeff hG
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(X - 1)*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(X^3 + 2*X - 1) * derivative ℚ G =
      (X^9 - 3*X^8 - 3*X^7 - 2*X^6 + 6*X^5 - 16*X^4 + 3*X^3 - 3*X^2 + 7*X - 2)*G +
      (-X^3*(X - 1)^2*(X + 1)^2*(X^2 + X - 5)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(X - 1)*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(X^3 + 2*X - 1)) * dp -
      (2*(X^2 - 3*X + 1)*(X^2 + X + 1)*(4*X^5 + 2*X^3 - X^2 - 1)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (-1390 * X ^ 2 + 4884 * X ^ 3 + 60 * X ^ 4 - 5080 * X ^ 5 - 8476 * X ^ 6 - 3652 * X ^ 7 + 2878 * X ^ 8) * derivative ℚ (derivative ℚ G) + (4759 * X - 10890 * X ^ 2 - 5810 * X ^ 3 + 13574 * X ^ 4 - 10074 * X ^ 5 + 1166 * X ^ 6 + 7275 * X ^ 7) * derivative ℚ G + (17858 - 40765 * X - 14229 * X ^ 2 - 14053 * X ^ 3 + 30347 * X ^ 4 + 6109 * X ^ 5 - 7275 * X ^ 6) * G =
      23795 * X ^ 3 + 16511 * X ^ 4 - 11479 * X ^ 5 - 7275 * X ^ 6 := by
    have hq : ((X - 1)*(X + 1)*(X^3 + 2*X - 1) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (2*X*(1439*X^2 + 1052*X - 695)) * dr +
      (-18627*X^2 - 11854*X + 8929) * r
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e

theorem core_result : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * (1 - X ^ 2 * T ^ 2) = X ^ 2 * (1 - X ^ 2) * T ^ 2 * (T - 1) →
    (∀ n : ℕ, (a n : ℚ) = coeff n G) ∧
    (∀ n : ℕ, 7 ≤ n →
      (17858 + 6149 * (n : ℚ) - 1390 * (n : ℚ) ^ 2) * (a n : ℚ)
        + (-20107 - 25542 * (n : ℚ) + 4884 * (n : ℚ) ^ 2) * (a (n - 1) : ℚ)
        + (-2249 - 6110 * (n : ℚ) + 60 * (n : ℚ) ^ 2) * (a (n - 2) : ℚ)
        + (-115735 + 49134 * (n : ℚ) - 5080 * (n : ℚ) ^ 2) * (a (n - 3) : ℚ)
        + (-98877 + 66210 * (n : ℚ) - 8476 * (n : ℚ) ^ 2) * (a (n - 4) : ℚ)
        + (-109281 + 41338 * (n : ℚ) - 3652 * (n : ℚ) ^ 2) * (a (n - 5) : ℚ)
        + (69951 - 30139 * (n : ℚ) + 2878 * (n : ℚ) ^ 2) * (a (n - 6) : ℚ) = 0) := by
  intro T G hT hG
  have hc : ∀ n : ℕ, (a n : ℚ) = coeff n G := fun n => by
    rw [F_coeff, G_eq T G hT hG]
  refine ⟨hc, fun n hn => ?_⟩
  simp only [hc]
  exact pa_rec T G hT hG n hn

end OMA.P_oeis_a171854_c2

open OMA.S_oeis_a171854_c2 OMA.P_oeis_a171854_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171854_c2.main := core_result
