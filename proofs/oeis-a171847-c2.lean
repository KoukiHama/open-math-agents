import OMAStatements.S_oeis_a171847_c2
import Mathlib

namespace OMA.P_oeis_a171847_c2

open OMA.S_oeis_a171847_c2 PowerSeries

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

lemma SW_add (f g : List Step → ℕ) (n : ℕ) : SW (fun p => f p + g p) n = SW f n + SW g n := by
  simp [SW, List.sum_map_add]

lemma SW_congr (f g : List Step → ℕ) (h : ∀ p, f p = g p) (n : ℕ) : SW f n = SW g n := by
  rw [show f = g from funext h]


open Classical in
/-- The number of peakless paths of length `m` from height `h`. -/
noncomputable def g (m h : ℕ) : ℕ := SW (fun p => if W h p then 1 else 0) m

open Classical in
/-- Those that start with an up step. -/
noncomputable def gU (m h : ℕ) : ℕ := SW (fun p => if W h (Step.U :: p) then 1 else 0) m


lemma g_zero (h : ℕ) : g 0 h = if h = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> simp [g, SW, ws, W_nil, hh]


lemma gU_zero (h : ℕ) : gU 0 h = 0 := by
  classical
  simp [gU, SW, ws, W_U1]


lemma g_succ (m h : ℕ) :
    g (m + 1) h = gU m h + g m h + (if h = 0 then 0 else g m (h - 1)) := by
  classical
  rw [g, SW_succ]
  have eH : SW (fun p => if W h (Step.H :: p) then 1 else 0) m =
      SW (fun p => if W h p then 1 else 0) m := by
    apply SW_congr; intro p
    by_cases hp : W h p
    · rw [if_pos ((W_H h p).2 hp), if_pos hp]
    · rw [if_neg (fun e => hp ((W_H h p).1 e)), if_neg hp]
  have eD : SW (fun p => if W h (Step.D :: p) then 1 else 0) m =
      (if h = 0 then 0 else g m (h - 1)) := by
    rcases h with _ | h
    · rw [if_pos rfl, SW_congr _ (fun _ => 0) (fun p => if_neg (W_D0 p)), SW_zero_fun]
    · rw [if_neg (show h + 1 ≠ 0 by omega), show h + 1 - 1 = h by omega, g]
      apply SW_congr; intro p
      by_cases hp : W h p
      · rw [if_pos ((W_D h p).2 hp), if_pos hp]
      · rw [if_neg (fun e => hp ((W_D h p).1 e)), if_neg hp]
  rw [eH, eD]
  rfl

lemma gU_succ (m h : ℕ) : gU (m + 1) h + g m h = g (m + 1) (h + 1) := by
  classical
  rw [gU, g, g, SW_succ, SW_succ]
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
noncomputable def Φ (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (g m h : ℚ)


noncomputable def c2 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 0 else 1
noncomputable def e0 (h : ℕ) : ℚ⟦X⟧ := if h = 0 then 1 else 0

lemma g_one (h : ℕ) : g 1 h = g 0 h + (if h = 0 then 0 else g 0 (h - 1)) := by
  rw [g_succ, gU_zero, zero_add]

lemma g_two (m h : ℕ) :
    (g (m + 2) h : ℚ) = g (m + 1) (h + 1) + g (m + 1) h +
      (if h = 0 then 0 else (g (m + 1) (h - 1) : ℚ)) - g m h := by
  have e1 := g_succ (m + 1) h
  have e2 : (gU (m + 1) h : ℚ) + g m h = g (m + 1) (h + 1) := by exact_mod_cast gU_succ m h
  have e1' : (g (m + 2) h : ℚ) = gU (m + 1) h + g (m + 1) h +
      (if h = 0 then 0 else (g (m + 1) (h - 1) : ℚ)) := by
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


lemma SW_mul (c : ℕ) (f : List Step → ℕ) (n : ℕ) :
    SW (fun p => c * f p) n = c * SW f n := by
  simp [SW, List.sum_map_mul_left]


/-- The area with integer weights: a U step from height h counts h + 1, an H step at height h
counts h, a D step from height h + 1 counts h. -/
def ms : ℕ → List Step → ℕ
  | _, [] => 0
  | h, Step.U :: p => (h + 1) + ms (h + 1) p
  | h, Step.H :: p => h + ms h p
  | 0, Step.D :: p => ms 0 p
  | h + 1, Step.D :: p => h + ms h p

theorem area2_eq : ∀ (p : List Step) (h : ℕ), IsMotzkin h p →
    area2 h p = 2 * ms h p + h
  | [], h, hp => by
    simp only [IsMotzkin] at hp
    subst hp
    simp [area2, ms]
  | Step.U :: p, h, hp => by
    have := area2_eq p (h + 1) hp
    simp only [area2, ms, this]
    ring
  | Step.H :: p, h, hp => by
    have := area2_eq p h hp
    simp only [area2, ms, this]
    ring
  | Step.D :: _, 0, hp => by simp [IsMotzkin] at hp
  | Step.D :: p, h + 1, hp => by
    have := area2_eq p h hp
    simp only [area2, ms, this]
    ring

open Classical in
lemma a_eq_SW (n : ℕ) : a n = (SW (fun p => if W 0 p then ms 0 p else 0) n : ℚ) := by
  have hs : {p : List Step | p.length = n ∧ IsMotzkin 0 p ∧ NoPeak p} =
      ↑((ws n).toFinset.filter (fun p => IsMotzkin 0 p ∧ NoPeak p)) := by
    ext p
    simp [mem_ws]
  rw [a, hs, finsum_mem_coe_finset, Finset.sum_filter, List.sum_toFinset _ (nodup_ws n)]
  unfold SW
  rw [Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply]
  by_cases hp : IsMotzkin 0 p ∧ NoPeak p
  · rw [if_pos hp, if_pos (show W 0 p from hp), area2_eq p 0 hp.1]
    push_cast
    ring
  · rw [if_neg hp, if_neg (show ¬ W 0 p from hp)]
    simp

open Classical in
/-- The total statistic over the peakless paths of length `m` from height `h`. -/
noncomputable def t (m h : ℕ) : ℕ := SW (fun p => if W h p then ms h p else 0) m

open Classical in
/-- The same for the paths that start with an up step. -/
noncomputable def tU (m h : ℕ) : ℕ :=
  SW (fun p => if W h (Step.U :: p) then ms h (Step.U :: p) else 0) m

lemma t_zero (h : ℕ) : t 0 h = 0 := by
  classical
  simp [t, SW, ws, ms]

lemma tU_zero (h : ℕ) : tU 0 h = 0 := by
  classical
  simp [tU, SW, ws, W_U1]

open Classical in
lemma SW_H' (m h : ℕ) : SW (fun p => if W h (Step.H :: p) then ms h (Step.H :: p) else 0) m =
    h * g m h + t m h := by
  rw [g, t, ← SW_mul, ← SW_add]
  apply SW_congr; intro p
  by_cases hp : W h p
  · rw [if_pos ((W_H h p).2 hp), if_pos hp, if_pos hp]
    simp [ms]
  · rw [if_neg (fun e => hp ((W_H h p).1 e)), if_neg hp, if_neg hp, mul_zero]

lemma t_succ (m h : ℕ) : t (m + 1) h = tU m h + (h * g m h + t m h) +
    (if h = 0 then 0 else (h - 1) * g m (h - 1) + t m (h - 1)) := by
  classical
  rw [t, SW_succ, SW_H']
  have eD : SW (fun p => if W h (Step.D :: p) then ms h (Step.D :: p) else 0) m =
      (if h = 0 then 0 else (h - 1) * g m (h - 1) + t m (h - 1)) := by
    rcases h with _ | h
    · rw [if_pos rfl, SW_congr _ (fun _ => 0) (fun p => if_neg (W_D0 p)), SW_zero_fun]
    · rw [if_neg (show h + 1 ≠ 0 by omega), show h + 1 - 1 = h by omega, g, t, ← SW_mul,
        ← SW_add]
      apply SW_congr; intro p
      by_cases hp : W h p
      · rw [if_pos ((W_D h p).2 hp), if_pos hp, if_pos hp]
        simp [ms]
      · rw [if_neg (fun e => hp ((W_D h p).1 e)), if_neg hp, if_neg hp, mul_zero]
  rw [eD]
  rfl

lemma tU_succ (m h : ℕ) : tU (m + 1) h =
    ((h + 1) * gU m (h + 1) + tU m (h + 1)) + ((h + 1 + (h + 1)) * g m (h + 1) + t m (h + 1)) := by
  classical
  have eU : SW (fun p => if W h (Step.U :: Step.U :: p) then ms h (Step.U :: Step.U :: p)
      else 0) m = (h + 1) * gU m (h + 1) + tU m (h + 1) := by
    rw [tU, gU, ← SW_mul, ← SW_add]
    apply SW_congr; intro p
    by_cases hp : W (h + 1) (Step.U :: p)
    · rw [if_pos ((W_UU h p).2 hp), if_pos hp, if_pos hp]
      conv_lhs => rw [ms]
      ring
    · rw [if_neg (fun e => hp ((W_UU h p).1 e)), if_neg hp, if_neg hp, mul_zero]
  have eH : SW (fun p => if W h (Step.U :: Step.H :: p) then ms h (Step.U :: Step.H :: p)
      else 0) m = (h + 1 + (h + 1)) * g m (h + 1) + t m (h + 1) := by
    rw [t, g, ← SW_mul, ← SW_add]
    apply SW_congr; intro p
    by_cases hp : W (h + 1) p
    · rw [if_pos ((W_UH h p).2 ((W_H (h + 1) p).2 hp)), if_pos hp, if_pos hp]
      simp [ms]
      ring
    · rw [if_neg (fun e => hp ((W_H (h + 1) p).1 ((W_UH h p).1 e))), if_neg hp, if_neg hp,
        mul_zero]
  have eD : SW (fun p => if W h (Step.U :: Step.D :: p) then ms h (Step.U :: Step.D :: p)
      else 0) m = 0 := by
    rw [SW_congr _ (fun _ => 0) (fun p => if_neg (W_UD h p)), SW_zero_fun]
  rw [tU, SW_succ, eU, eH, eD, add_zero]

lemma t_one (h : ℕ) : t 1 h = 0 := by
  rw [t_succ, tU_zero, t_zero, g_zero]
  rcases h with _ | _ | h <;> simp [t_zero, g_zero]

lemma t_two (m h : ℕ) :
    (t (m + 2) h : ℚ) = t (m + 1) (h + 1) + t (m + 1) h +
      (if h = 0 then 0 else (t (m + 1) (h - 1) : ℚ)) - t m h + (h : ℚ) * g (m + 1) (h + 1) +
      (h : ℚ) * g (m + 1) h + (if h = 0 then 0 else ((h : ℚ) - 1) * g (m + 1) (h - 1)) -
      2 * (h : ℚ) * g m h + g (m + 1) (h + 1) - g m h := by
  have e1 := t_succ (m + 1) h
  have e2 := tU_succ m h
  have e3 := t_succ m (h + 1)
  have e4 := g_succ m (h + 1)
  simp only [show h + 1 - 1 = h by omega, if_neg (show h + 1 ≠ 0 by omega)] at e3 e4
  have e2' : (tU (m + 1) h : ℚ) = ((h : ℚ) + 1) * gU m (h + 1) + tU m (h + 1) +
      (((h : ℚ) + 1 + (h + 1)) * g m (h + 1) + t m (h + 1)) := by
    rw [e2]; push_cast; ring
  have e3' : (t (m + 1) (h + 1) : ℚ) = tU m (h + 1) + (((h : ℚ) + 1) * g m (h + 1) + t m (h + 1))
      + ((h : ℚ) * g m h + t m h) := by
    rw [e3]; push_cast; ring
  have e4' : (g (m + 1) (h + 1) : ℚ) = gU m (h + 1) + g m (h + 1) + g m h := by
    rw [e4]; push_cast; ring
  rcases h with _ | k
  · have e1' : (t (m + 2) 0 : ℚ) = tU (m + 1) 0 + ((0 : ℚ) * g (m + 1) 0 + t (m + 1) 0) := by
      rw [e1]; simp
    simp only [if_true, Nat.cast_zero] at e2' e3' e4' ⊢
    rw [e1']
    linear_combination e2' - e3' - e4'
  · have e1' : (t (m + 2) (k + 1) : ℚ) = tU (m + 1) (k + 1) + (((k : ℚ) + 1) * g (m + 1) (k + 1)
        + t (m + 1) (k + 1)) + ((k : ℚ) * g (m + 1) k + t (m + 1) k) := by
      rw [e1]; simp only [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega]
      push_cast; ring
    simp only [if_neg (show k + 1 ≠ 0 by omega), show k + 1 - 1 = k by omega]
    push_cast at e2' e3' e4' ⊢
    rw [e1']
    linear_combination e2' - e3' - ((k : ℚ) + 2) * e4'

/-- The generating function of the totals from height `h`. -/
noncomputable def T (h : ℕ) : ℚ⟦X⟧ := PowerSeries.mk fun m => (t m h : ℚ)

lemma T_rec (h : ℕ) :
    T h = X * (T (h + 1) + T h + c2 h * T (h - 1) - X * T h + C (h : ℚ) * Φ (h + 1)
      + C (h : ℚ) * Φ h + c2 h * (C ((h : ℚ) - 1) * Φ (h - 1)) - X * (C (2 * (h : ℚ)) * Φ h)
      + Φ (h + 1) - X * Φ h) := by
  ext n
  rcases n with _ | _ | m
  · simp [T, t_zero]
  · rw [coeff_succ_X_mul]
    simp only [T, Φ, coeff_mk, zero_add, t_one, map_add, map_sub, coeff_C_mul, coeff_zero_X_mul,
      Nat.cast_zero]
    unfold c2
    rcases h with _ | _ | h <;> simp [t_zero, g_zero]
  · rw [coeff_succ_X_mul]
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, T, Φ, coeff_mk]
    rw [t_two]
    by_cases h0 : h = 0
    · subst h0; simp [c2]
    · have hc : ∀ F : ℚ⟦X⟧, coeff (m + 1) (c2 h * ((C (h : ℚ) - C 1) * F)) =
          ((h : ℚ) - 1) * coeff (m + 1) F := fun F => by
        simp only [c2, if_neg h0, one_mul, ← map_sub, coeff_C_mul]
      rw [hc]
      simp only [c2, if_neg h0, one_mul, coeff_mk]

/-- The inverse of 1 - (xP)^2. -/
noncomputable def Ir : ℚ⟦X⟧ := (1 - (X * P) ^ 2)⁻¹

lemma hIr : (1 - (X * P) ^ 2) * Ir = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp)

/-- The quadratic part of the closed form. -/
noncomputable def G2 : ℚ⟦X⟧ := P * ((X * P) ^ 2 + X * P + 1 - 2 * X * (X * P)) * Ir

/-- The linear part of the closed form. -/
noncomputable def B2 : ℚ⟦X⟧ := (G2 * (1 + (X * P) ^ 2) - 2 * P) * Ir

/-- The constant part of the closed form. -/
noncomputable def A2 : ℚ⟦X⟧ := P * X * (X * P) * (B2 + G2)

/-- Twice the totals from height `h`, in closed form. -/
noncomputable def Tc (h : ℕ) : ℚ⟦X⟧ :=
  (A2 + B2 * (h : ℚ⟦X⟧) + G2 * (h : ℚ⟦X⟧) ^ 2) * (X * P) ^ h

lemma Tc_rec (h : ℕ) : Tc h = X * (Tc (h + 1) + Tc h + c2 h * Tc (h - 1) - X * Tc h
    + 2 * ((h : ℚ⟦X⟧) * (P * (X * P) ^ (h + 1))) + 2 * ((h : ℚ⟦X⟧) * (P * (X * P) ^ h))
    + c2 h * (2 * (((h : ℚ⟦X⟧) - 1) * (P * (X * P) ^ (h - 1))))
    - X * (2 * (2 * (h : ℚ⟦X⟧)) * (P * (X * P) ^ h))) := by
  have w : ((1 - (X * P) ^ 2) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  rcases h with _ | k
  · simp only [Tc, c2, if_true, zero_mul, add_zero, pow_zero, mul_one, pow_one, Nat.cast_zero,
      Nat.cast_one, mul_zero, zero_add, one_pow, sub_zero]
    apply mul_right_cancel₀ w
    unfold A2 B2 G2
    linear_combination
      (P^2 * X^2 * (P^2 * X^2 - P * X^2 + P * X - P + 1) * (Ir * P^6 * X^6 - 2 * Ir * P^5 * X^6 +
          Ir * P^5 * X^5 + Ir * P^4 * X^4 - Ir * P^2 * X^2 + 2 * Ir * P * X^2 - Ir * P * X
          - Ir - 4 * P^2 * X^2 + 4 * P * X^2 - 2 * P * X)) * hIr
      + (-2 * P^3 * X^3 * (2 * P * X - 2 * X + 1)) * Pq
  · simp only [Tc, c2, if_neg (show k + 1 ≠ 0 by omega), one_mul, show k + 1 - 1 = k by omega]
    push_cast
    apply mul_right_cancel₀ w
    unfold A2 B2 G2
    linear_combination
      (P * X * (X * P) ^ k * (Ir * P^10 * X^10 - 3 * Ir * P^9 * X^10 + 2 * Ir * P^9 * X^9 - Ir *
          P^9 * X^8 + 2 * Ir * P^8 * X^10 - 3 * Ir * P^8 * X^9 + Ir * P^8 * X^8 * k + 7 *
          Ir * P^8 * X^8 - Ir * P^8 * X^7 - 3 * Ir * P^7 * X^8 * k - 8 * Ir * P^7 * X^8 +
          2 * Ir * P^7 * X^7 * k + 5 * Ir * P^7 * X^7 - Ir * P^7 * X^6 * k - 2 * Ir * P^7
          * X^6 + 2 * Ir * P^6 * X^8 * k + 2 * Ir * P^6 * X^8 - 3 * Ir * P^6 * X^7 * k - 3
          * Ir * P^6 * X^7 + 5 * Ir * P^6 * X^6 * k + 5 * Ir * P^6 * X^6 - Ir * P^6 * X^5
          * k - Ir * P^6 * X^5 - 3 * Ir * P^5 * X^6 * k + 2 * Ir * P^5 * X^6 + 2 * Ir *
          P^5 * X^5 * k - Ir * P^5 * X^5 - Ir * P^5 * X^4 * k - 2 * Ir * P^4 * X^6 + 3 *
          Ir * P^4 * X^5 - 7 * Ir * P^4 * X^4 + Ir * P^4 * X^3 + 3 * Ir * P^3 * X^4 * k +
          8 * Ir * P^3 * X^4 - 2 * Ir * P^3 * X^3 * k - 5 * Ir * P^3 * X^3 + Ir * P^3 *
          X^2 * k + 2 * Ir * P^3 * X^2 - 2 * Ir * P^2 * X^4 * k - 2 * Ir * P^2 * X^4 + 3 *
          Ir * P^2 * X^3 * k + 3 * Ir * P^2 * X^3 - 5 * Ir * P^2 * X^2 * k - 6 * Ir * P^2
          * X^2 + Ir * P^2 * X * k + Ir * P^2 * X + 3 * Ir * P * X^2 * k + Ir * P * X^2 -
          2 * Ir * P * X * k - Ir * P * X + Ir * P * k + Ir * P - Ir * k + P^6 * X^6 * k^2
          + 3 * P^6 * X^6 * k - 2 * P^6 * X^6 - 3 * P^5 * X^6 * k^2 - 7 * P^5 * X^6 * k +
          4 * P^5 * X^6 + 2 * P^5 * X^5 * k^2 + 4 * P^5 * X^5 * k - 4 * P^5 * X^5 - P^5 *
          X^4 * k^2 - P^5 * X^4 * k + 4 * P^5 * X^4 + 2 * P^4 * X^6 * k^2 + 2 * P^4 * X^6
          * k - 4 * P^4 * X^6 - 3 * P^4 * X^5 * k^2 - 3 * P^4 * X^5 * k + 6 * P^4 * X^5 +
          4 * P^4 * X^4 * k^2 - 2 * P^4 * X^4 * k - 18 * P^4 * X^4 - P^4 * X^3 * k^2 - P^4
          * X^3 * k + 2 * P^4 * X^3 + 16 * P^3 * X^4 * k + 20 * P^3 * X^4 - 10 * P^3 * X^3
          * k - 12 * P^3 * X^3 + 4 * P^3 * X^2 * k + 4 * P^3 * X^2 - 2 * P^2 * X^4 * k^2 -
          6 * P^2 * X^4 * k - 4 * P^2 * X^4 + 3 * P^2 * X^3 * k^2 + 9 * P^2 * X^3 * k + 6
          * P^2 * X^3 - 4 * P^2 * X^2 * k^2 - 16 * P^2 * X^2 * k - 8 * P^2 * X^2 + P^2 * X
          * k^2 + 3 * P^2 * X * k + 2 * P^2 * X + 3 * P * X^2 * k^2 + 3 * P * X^2 * k - 2
          * P * X * k^2 - 2 * P * X * k + P * k^2 + P * k - k^2 + k)) * hIr
      + (P * X * (X * P) ^ k * (P^4 * X^4 * k^2 + P^4 * X^4 * k - 4 * P^4 * X^4 - 2 * P^3 * X^4 *
          k^2 - 2 * P^3 * X^4 * k + 4 * P^3 * X^4 + P^3 * X^3 * k^2 + P^3 * X^3 * k - 2 *
          P^3 * X^3 - 4 * P^2 * X^2 * k - 4 * P^2 * X^2 + 2 * P * X^2 * k^2 + 6 * P * X^2
          * k + 4 * P * X^2 - P * X * k^2 - 3 * P * X * k - 2 * P * X - k^2 - k)) * Pq

/-- The extra part of the closed form from the half-units of the up steps. -/
noncomputable def Bd : ℚ⟦X⟧ := 2 * X ^ 2 * P ^ 2 * (P - 1) * Ir

/-- Its contribution to twice the totals from height `h`. -/
noncomputable def Td (h : ℕ) : ℚ⟦X⟧ := Bd * ((h : ℚ⟦X⟧) + 1) * (X * P) ^ h

lemma Td_rec (h : ℕ) : Td h = X * (Td (h + 1) + Td h + c2 h * Td (h - 1) - X * Td h
    + 2 * (P * (X * P) ^ (h + 1)) - X * (2 * (P * (X * P) ^ h))) := by
  have w : ((1 - (X * P) ^ 2) : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  rcases h with _ | k
  · simp only [Td, c2, if_true, zero_mul, add_zero, pow_zero, mul_one, pow_one, Nat.cast_zero,
      Nat.cast_one, mul_zero, zero_add, one_pow, sub_zero]
    apply mul_right_cancel₀ w
    unfold Bd
    linear_combination
      (-2 * P^2 * X^2 * (P - 1) * (2 * P * X^2 - X^2 + X - 1)) * hIr
      + (-2 * P * X^2 * (P - 1)) * Pq
  · simp only [Td, c2, if_neg (show k + 1 ≠ 0 by omega), one_mul, show k + 1 - 1 = k by omega]
    push_cast
    apply mul_right_cancel₀ w
    unfold Bd
    linear_combination
      (-2 * P^2 * X^3 * (X * P) ^ k * (P - 1) * (P^2 * X^2 * k + 3 * P^2 * X^2 - P * X^2 * k - 2 * P * X^2 + P * X * k + 2 * P * X - P * k - 2 * P + k + 1)) * hIr
      + (-2 * P^2 * X^3 * (X * P) ^ k * (P - 1) * (k + 2)) * Pq

lemma T_eq (h : ℕ) : 2 * T h = Tc h + Td h := by
  have := uniq (fun h => 2 * T h - Tc h - Td h) (fun h => by
    have e1 := T_rec h
    have e3 := Tc_rec h
    have e4 := Td_rec h
    rw [Φ_eq h, Φ_eq (h + 1), Φ_eq (h - 1)] at e1
    simp only [map_natCast, map_sub, map_one, map_mul, map_ofNat] at e1
    linear_combination 2 * e1 - e3 - e4)
  linear_combination this h

lemma T0_eq : 2 * T 0 = A2 + Bd := by
  have h := T_eq 0
  simp only [Tc, Td, Nat.cast_zero, mul_zero, add_zero, pow_zero, mul_one, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  exact h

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

lemma G_eq (F G : ℚ⟦X⟧) (hF : F = 1 + X * F + X ^ 2 * F * (F - 1))
    (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 2 * (F ^ 2 - 1)) :
    2 * G = 2 * T 0 := by
  rw [T_uniq F hF] at hG
  have key : (A2 + Bd) * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = 2 * (X ^ 2 * (P ^ 2 - 1)) := by
    have w : ((1 - (X * P) ^ 2) ^ 2 : ℚ⟦X⟧) ≠ 0 := by
      intro e
      have := congrArg constantCoeff e
      simp at this
    apply mul_right_cancel₀ w
    unfold A2 B2 G2 Bd
    linear_combination
      (-P^2 * X^2 * (X^2 - 3 * X + 1) * (X^2 + X + 1) * (Ir * P^7 * X^6 - 2 * Ir * P^6 * X^6 + Ir * P^6 * X^5 + Ir * P^5 * X^4 - Ir * P^3 * X^2 + 2 * Ir * P^2 * X^2 - Ir * P^2 * X - Ir * P - 2 * P^3 * X^2 + 2 * P^2 * X^2 - 2 * P^2 * X - 2 * P + 2)) * hIr
      + (-2 * X^2 * (P^4 * X^2 - P^3 * X^4 + 2 * P^3 * X^3 + 2 * P^3 * X^2 + P^3 * X - P^2 * X^2 + P^2 - P * X^2 + P * X - P - 1)) * Pq
  have w : ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2) : ℚ⟦X⟧) ≠ 0 := by
    intro e
    have := congrArg constantCoeff e
    simp at this
  rw [T0_eq]
  apply mul_right_cancel₀ w
  rw [key, mul_assoc, hG]

lemma a_eq_coeff (F G : ℚ⟦X⟧) (hF : F = 1 + X * F + X ^ 2 * F * (F - 1))
    (hG : G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 2 * (F ^ 2 - 1))
    (n : ℕ) : a n = coeff n G := by
  have h2 : G = T 0 := by
    have e := G_eq F G hF hG
    have h4 : (2 : ℚ⟦X⟧) * (G - T 0) = 0 := by linear_combination e
    rcases mul_eq_zero.1 h4 with h' | h'
    · exfalso
      have := congrArg constantCoeff h'
      rw [← map_ofNat C 2, constantCoeff_C, map_zero] at this
      norm_num at this
    · exact sub_eq_zero.1 h'
  rw [h2, T, coeff_mk, a_eq_SW]
  rfl

theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

-- The former edition's theorem (its proof, by @ivillar).
set_option maxHeartbeats 3000000 in
theorem pa_rec : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 2 * (T ^ 2 - 1) →
    ∀ n : ℕ, 10 ≤ n →
      (2 + (n : ℚ)) * coeff n G + (-5 - 5 * (n : ℚ)) * coeff (n - 1) G +
        (-4 + 7 * (n : ℚ)) * coeff (n - 2) G + (14 - 6 * (n : ℚ)) * coeff (n - 3) G +
        (-18 + 13 * (n : ℚ)) * coeff (n - 4) G + (33 - 11 * (n : ℚ)) * coeff (n - 5) G +
        (-60 + 13 * (n : ℚ)) * coeff (n - 6) G + (22 - 6 * (n : ℚ)) * coeff (n - 7) G +
        (-38 + 7 * (n : ℚ)) * coeff (n - 8) G + (35 - 5 * (n : ℚ)) * coeff (n - 9) G +
        (-8 + (n : ℚ)) * coeff (n - 10) G = 0 := by
  intro T G hT hG n hn
  have hP : (X^2*(X^2 - 3*X + 1)^2*(X^2 + X + 1)^2)*G^2 +
      ((X^2 - 3*X + 1)*(X^2 + X + 1)*(X^4 + 2*X^3 - X^2 + 2*X - 1))*G +
      (X^3*(2*X^2 - X + 2)) = 0 := by
    let L : ℚ⟦X⟧ := (1+X+X^2)*(1-3*X+X^2)
    have nz : L ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      simp [L] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    let R : ℚ⟦X⟧ := X^2*(T^2-1)
    linear_combination
      (-X^2*(X^2 - 3*X + 1)^2*(X^2 + X + 1)^2*(T^2*X^2 + T*X^2 - T*X + T + 1)) * hT +
      (((X^2 - 3*X + 1)*(X^2 + X + 1)*(X^4 + 2*X^3 - X^2 + 2*X - 1))*L + (X^2*(X^2 - 3*X +
        1)^2*(X^2 + X + 1)^2)*(G*L+R)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((2*X^2*(X^2 - 3*X + 1)^2*(X^2 + X + 1)^2)*G +
      ((X^2 - 3*X + 1)*(X^2 + X + 1)*(X^4 + 2*X^3 - X^2 + 2*X - 1)) : ℚ⟦X⟧) ≠ 0 := by
    have h0 : constantCoeff G = 0 := by simpa using congrArg constantCoeff hG
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(X^2 - 3*X + 1)^2*(X^2 - X + 1)*(X^2 + X + 1)^2 * derivative ℚ G =
      (-2*(X^2 - 3*X + 1)*(X^2 + X + 1)*(X^6 - 3*X^5 + 4*X^4 - 3*X^3 - 3*X + 1))*G +
      (2*X^3*(X^4 - 2*X^3 + 3*X^2 - 4*X + 5)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(X^2 - 3*X + 1)^2*(X^2 - X + 1)*(X^2 + X + 1)^2) * dp -
      (2*(X^2 - 3*X + 1)*(X^2 + X + 1)*(3*X^6 - 7*X^5 + 2*X^4 - 3*X^3 + 2*X^2 + X - 1)) * hP
  have ode : (X - 5 * X ^ 2 + 7 * X ^ 3 - 6 * X ^ 4 + 13 * X ^ 5 - 11 * X ^ 6 + 13 * X ^ 7 - 6 * X ^ 8 + 7 * X ^ 9 - 5 * X ^ 10 + X ^ 11) * derivative ℚ G + (2 - 10 * X + 10 * X ^ 2 - 4 * X ^ 3 + 34 * X ^ 4 - 22 * X ^ 5 + 18 * X ^ 6 - 20 * X ^ 7 + 18 * X ^ 8 - 10 * X ^ 9 + 2 * X ^ 10) * G =
      10 * X ^ 3 - 8 * X ^ 4 + 6 * X ^ 5 - 4 * X ^ 6 + 2 * X ^ 7 := by
    linear_combination
      r
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero, coeff_zero_eq_constantCoeff_apply] <;>
    linear_combination e

theorem core_result : ∀ T G : ℚ⟦X⟧, T = 1 + X * T + X ^ 2 * T * (T - 1) →
    G * ((1 + X + X ^ 2) * (1 - 3 * X + X ^ 2)) = X ^ 2 * (T ^ 2 - 1) →
    (∀ n : ℕ, a n = coeff n G) ∧
    (∀ n : ℕ, 10 ≤ n →
      (2 + (n : ℚ)) * a n + (-5 - 5 * (n : ℚ)) * a (n - 1) +
        (-4 + 7 * (n : ℚ)) * a (n - 2) + (14 - 6 * (n : ℚ)) * a (n - 3) +
        (-18 + 13 * (n : ℚ)) * a (n - 4) + (33 - 11 * (n : ℚ)) * a (n - 5) +
        (-60 + 13 * (n : ℚ)) * a (n - 6) + (22 - 6 * (n : ℚ)) * a (n - 7) +
        (-38 + 7 * (n : ℚ)) * a (n - 8) + (35 - 5 * (n : ℚ)) * a (n - 9) +
        (-8 + (n : ℚ)) * a (n - 10) = 0) := by
  intro T G hT hG
  refine ⟨a_eq_coeff T G hT hG, fun n hn => ?_⟩
  simp only [a_eq_coeff T G hT hG]
  exact pa_rec T G hT hG n hn

end OMA.P_oeis_a171847_c2

open OMA.S_oeis_a171847_c2 OMA.P_oeis_a171847_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171847_c2.main := core_result
