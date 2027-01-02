import OMAStatements.S_arxiv_2302_03539_c2
import Mathlib

/-!
Proof of arxiv-2302.03539-c2. The result is Theorem 1.2 of D. M. Kim and H. Oh, https://arxiv.org/abs/2302.03539, for
PSL(2, R); for real hyperbolic spaces it is due to D. Sullivan and P. Tukia. The argument below is a direct one.

Write `Q A ξ` for the squared factor by which `A` stretches the line `ξ`, `T A` for the squared Hilbert-Schmidt norm and
`dl` for the squared chordal distance of two lines.
1. (Hopf, Tsuji, Sullivan) If the Poincare series diverges at the dimension `s` of `ν`, the conical limit points have
   positive `ν`-measure: otherwise the sets of points whose ray passes near `g o` and never again near the orbit have
   bounded multiplicity and measure at least a constant times `T g ^ (-s)`, so the series converges (`hts`).
2. Let `h` be the density of the pull-back `μ` of the second conformal measure. Blowing up at a conical point which is a
   Lebesgue density point of `h` shows that, up to a constant, `dl a' (f η) ^ (-s') μ(dη) = dl a η ^ (-s) ν(dη)`, where
   `a`, `a'` are the limits of the contracting sequence and of its image (`approx`, `prop`), and `a' = f a` (`limpt`).
3. Both dimensions are positive (`pos_gen`); comparing this identity with its image under the group, `f` multiplies the
   logarithms of cross ratios on the orbit of `a` by `s / s'` (`star`, `cr_gen`).
4. The three cross ratios of four points satisfy `u + v = 1`, which forces `s = s'` (`t_one`), so `f` is the restriction
   of a projective map `M` (`mob`), and `ρ` is the conjugation by `M` (`conj_of`).
5. Conversely every automorphism of the topological group PSL(2, R) is the conjugation by some `M` (`classify`), the
   boundary map is then the restriction of `M` (`bd_unique`), and `M` carries conformal measures to conformal measure
   classes (`transport`).
-/

open MeasureTheory Filter Set Topology OMA.S_arxiv_2302_03539_c2
open scoped MatrixGroups ENNReal
namespace OMA.P_arxiv_2302_03539_c2

theorem act_inf (A : SL(2, ℝ)) :
    act A (OnePoint.infty : Bd) = if A 1 0 = 0 then OnePoint.infty else ((A 0 0 / A 1 0 : ℝ) : Bd) := by
  unfold act; rw [OnePoint.smul_infty_eq_ite]; rfl
theorem act_some (A : SL(2, ℝ)) (x : ℝ) :
    act A (x : Bd) = if A 1 0 * x + A 1 1 = 0 then OnePoint.infty
      else (((A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) : ℝ) : Bd) := by
  unfold act; rw [OnePoint.smul_some_eq_ite]; rfl
theorem act_mul (A B : SL(2, ℝ)) (ξ : Bd) : act (A * B) ξ = act A (act B ξ) := by
  unfold act; rw [map_mul, mul_smul]
theorem act_one (ξ : Bd) : act 1 ξ = ξ := by
  unfold act; rw [map_one, one_smul]
theorem act_inv_act (A : SL(2, ℝ)) (ξ : Bd) : act A⁻¹ (act A ξ) = ξ := by
  rw [← act_mul, inv_mul_cancel, act_one]
theorem act_act_inv (A : SL(2, ℝ)) (ξ : Bd) : act A (act A⁻¹ ξ) = ξ := by
  rw [← act_mul, mul_inv_cancel, act_one]

theorem mul_e (A B : SL(2, ℝ)) (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
theorem inv00 (A : SL(2, ℝ)) : A⁻¹ 0 0 = A 1 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
theorem inv01 (A : SL(2, ℝ)) : A⁻¹ 0 1 = -A 0 1 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
theorem inv10 (A : SL(2, ℝ)) : A⁻¹ 1 0 = -A 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
theorem inv11 (A : SL(2, ℝ)) : A⁻¹ 1 1 = A 0 0 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]; rfl
theorem det2 (A : SL(2, ℝ)) : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have := A.2; rw [Matrix.det_fin_two] at this; exact this
theorem ext4 {A B : SL(2, ℝ)} (a : A 0 0 = B 0 0) (b : A 0 1 = B 0 1) (c : A 1 0 = B 1 0)
    (d : A 1 1 = B 1 1) : A = B := by
  ext i j; fin_cases i <;> fin_cases j
  · exact a
  · exact b
  · exact c
  · exact d

/-- first coordinate of the spanning vector -/
def xx (ξ : Bd) : ℝ := vec ξ 0
/-- second coordinate of the spanning vector -/
def yy (ξ : Bd) : ℝ := vec ξ 1
theorem xi : xx (OnePoint.infty : Bd) = 1 := rfl
theorem yi : yy (OnePoint.infty : Bd) = 0 := rfl
theorem xr (x : ℝ) : xx (x : Bd) = x := rfl
theorem yr (x : ℝ) : yy (x : Bd) = 1 := rfl
/-- squared norm -/
def nn (ξ : Bd) : ℝ := xx ξ ^ 2 + yy ξ ^ 2
theorem nn_pos (ξ : Bd) : 0 < nn ξ := by
  unfold nn
  induction ξ using OnePoint.rec with
  | infty => rw [xi, yi]; norm_num
  | coe x => rw [xr, yr]; positivity

/-- stretch factor squared -/
noncomputable def Q (A : SL(2, ℝ)) (ξ : Bd) : ℝ :=
  ((A 0 0 * xx ξ + A 0 1 * yy ξ) ^ 2 + (A 1 0 * xx ξ + A 1 1 * yy ξ) ^ 2) / nn ξ
/-- squared chordal distance -/
noncomputable def dl (ξ η : Bd) : ℝ := (xx ξ * yy η - xx η * yy ξ) ^ 2 / (nn ξ * nn η)
/-- squared Hilbert-Schmidt norm -/
def T (A : SL(2, ℝ)) : ℝ := A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2

theorem iw (A : SL(2, ℝ)) (ξ : Bd) : iwasawa A ξ = Real.log (Q A ξ) := by
  unfold iwasawa Q nn normSq xx yy
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem act_vec (A : SL(2, ℝ)) (ξ : Bd) : ∃ k : ℝ, k ≠ 0 ∧
    A 0 0 * xx ξ + A 0 1 * yy ξ = k * xx (act A ξ) ∧ A 1 0 * xx ξ + A 1 1 * yy ξ = k * yy (act A ξ) := by
  have D := det2 A
  induction ξ using OnePoint.rec with
  | infty =>
    rw [act_inf, xi, yi]
    split_ifs with c
    · refine ⟨A 0 0, ?_, ?_, ?_⟩
      · intro h; rw [h, c] at D; norm_num at D
      · rw [xi]; ring
      · rw [yi, c]; ring
    · refine ⟨A 1 0, c, ?_, ?_⟩
      · rw [xr]; field_simp; ring
      · rw [yr]; ring
  | coe x =>
    rw [act_some, xr, yr]
    split_ifs with c
    · refine ⟨A 0 0 * x + A 0 1, ?_, ?_, ?_⟩
      · intro h
        have : A 0 0 * (A 1 0 * x + A 1 1) - A 1 0 * (A 0 0 * x + A 0 1) = 1 := by linear_combination D
        rw [h, c] at this; norm_num at this
      · rw [xi]; ring
      · rw [yi]; linarith
    · refine ⟨A 1 0 * x + A 1 1, c, ?_, ?_⟩
      · rw [xr, mul_one, mul_div_cancel₀ _ c]
      · rw [yr]; ring

theorem Q_pos (A : SL(2, ℝ)) (ξ : Bd) : 0 < Q A ξ := by
  obtain ⟨k, hk, h0, h1⟩ := act_vec A ξ
  unfold Q
  rw [h0, h1]
  have a := nn_pos ξ
  have b := nn_pos (act A ξ)
  have : (k * xx (act A ξ)) ^ 2 + (k * yy (act A ξ)) ^ 2 = k ^ 2 * nn (act A ξ) := by unfold nn; ring
  rw [this]; positivity

theorem Q_mul (M A : SL(2, ℝ)) (ξ : Bd) : Q (M * A) ξ = Q M (act A ξ) * Q A ξ := by
  obtain ⟨k, hk, h0, h1⟩ := act_vec A ξ
  have a := (nn_pos ξ).ne'
  have b := (nn_pos (act A ξ)).ne'
  have e : Q A ξ = k ^ 2 * nn (act A ξ) / nn ξ := by
    unfold Q; rw [h0, h1]; unfold nn; ring
  rw [e]
  unfold Q
  rw [mul_e, mul_e, mul_e, mul_e]
  have e0 : (M 0 0 * A 0 0 + M 0 1 * A 1 0) * xx ξ + (M 0 0 * A 0 1 + M 0 1 * A 1 1) * yy ξ
      = k * (M 0 0 * xx (act A ξ) + M 0 1 * yy (act A ξ)) := by linear_combination M 0 0 * h0 + M 0 1 * h1
  have e1 : (M 1 0 * A 0 0 + M 1 1 * A 1 0) * xx ξ + (M 1 0 * A 0 1 + M 1 1 * A 1 1) * yy ξ
      = k * (M 1 0 * xx (act A ξ) + M 1 1 * yy (act A ξ)) := by linear_combination M 1 0 * h0 + M 1 1 * h1
  rw [e0, e1]
  field_simp

theorem Q_one (ξ : Bd) : Q 1 ξ = 1 := by
  have a := (nn_pos ξ).ne'
  unfold Q; simp only [Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true,
    Matrix.one_apply_ne, one_ne_zero]
  rw [div_eq_one_iff_eq a]; unfold nn; ring

theorem Q_inv (A : SL(2, ℝ)) (ξ : Bd) : Q A⁻¹ (act A ξ) * Q A ξ = 1 := by
  rw [← Q_mul, inv_mul_cancel, Q_one]
theorem Q_inv' (A : SL(2, ℝ)) (ξ : Bd) : Q A (act A⁻¹ ξ) * Q A⁻¹ ξ = 1 := by
  rw [← Q_mul, mul_inv_cancel, Q_one]

theorem dl_act (A : SL(2, ℝ)) (ξ η : Bd) : dl (act A ξ) (act A η) * (Q A ξ * Q A η) = dl ξ η := by
  obtain ⟨k, hk, h0, h1⟩ := act_vec A ξ
  obtain ⟨l, hl, g0, g1⟩ := act_vec A η
  have D := det2 A
  have a := (nn_pos ξ).ne'
  have b := (nn_pos (act A ξ)).ne'
  have a' := (nn_pos η).ne'
  have b' := (nn_pos (act A η)).ne'
  have e : Q A ξ = k ^ 2 * nn (act A ξ) / nn ξ := by
    unfold Q; rw [h0, h1]; unfold nn; ring
  have e' : Q A η = l ^ 2 * nn (act A η) / nn η := by
    unfold Q; rw [g0, g1]; unfold nn; ring
  rw [e, e']; unfold dl
  have : xx ξ * yy η - xx η * yy ξ = k * l * (xx (act A ξ) * yy (act A η) - xx (act A η) * yy (act A ξ)) := by
    have : xx ξ * yy η - xx η * yy ξ = (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (xx ξ * yy η - xx η * yy ξ) := by
      rw [D, one_mul]
    rw [this]
    have : (A 0 0 * A 1 1 - A 0 1 * A 1 0) * (xx ξ * yy η - xx η * yy ξ) =
      (A 0 0 * xx ξ + A 0 1 * yy ξ) * (A 1 0 * xx η + A 1 1 * yy η) -
      (A 0 0 * xx η + A 0 1 * yy η) * (A 1 0 * xx ξ + A 1 1 * yy ξ) := by ring
    rw [this, h0, h1, g0, g1]; ring
  rw [this]
  field_simp

theorem dl_nonneg (ξ η : Bd) : 0 ≤ dl ξ η := by
  have a := nn_pos ξ
  have b := nn_pos η
  unfold dl; positivity
theorem dl_comm (ξ η : Bd) : dl ξ η = dl η ξ := by unfold dl; rw [mul_comm (nn ξ)]; congr 1; ring
theorem dl_eq_zero (ξ η : Bd) : dl ξ η = 0 ↔ ξ = η := by
  have a := (nn_pos ξ).ne'
  have b := (nn_pos η).ne'
  unfold dl
  rw [div_eq_zero_iff, or_iff_left (mul_ne_zero a b), sq_eq_zero_iff]
  induction ξ using OnePoint.rec with
  | infty => induction η using OnePoint.rec with
    | infty => simp
    | coe y => rw [xi, yi, xr, yr]; simp
  | coe x => induction η using OnePoint.rec with
    | infty => rw [xi, yi, xr, yr]; simp
    | coe y => rw [xr, yr, xr, yr]; simp [sub_eq_zero]
theorem dl_pos {ξ η : Bd} (h : ξ ≠ η) : 0 < dl ξ η :=
  lt_of_le_of_ne (dl_nonneg _ _) (fun e => h ((dl_eq_zero _ _).1 e.symm))
theorem dl_le_one (ξ η : Bd) : dl ξ η ≤ 1 := by
  have a := nn_pos ξ
  have b := nn_pos η
  unfold dl; rw [div_le_one (by positivity)]; unfold nn
  nlinarith [sq_nonneg (xx ξ * xx η + yy ξ * yy η)]

/-- cosine coordinate of the circle model -/
noncomputable def cc (ξ : Bd) : ℝ := (xx ξ ^ 2 - yy ξ ^ 2) / nn ξ
/-- sine coordinate of the circle model -/
noncomputable def dd (ξ : Bd) : ℝ := 2 * xx ξ * yy ξ / nn ξ
theorem cd (ξ : Bd) : cc ξ ^ 2 + dd ξ ^ 2 = 1 := by
  have a := (nn_pos ξ).ne'
  unfold cc dd; field_simp; unfold nn; ring
theorem dl_cd (ξ η : Bd) : dl ξ η = (1 - cc ξ * cc η - dd ξ * dd η) / 2 := by
  have a := (nn_pos ξ).ne'
  have b := (nn_pos η).ne'
  unfold dl cc dd; field_simp; unfold nn; ring
/-- first quadratic coefficient -/
def UU (A : SL(2, ℝ)) : ℝ := A 0 0 ^ 2 + A 1 0 ^ 2 - A 0 1 ^ 2 - A 1 1 ^ 2
/-- second quadratic coefficient -/
def VV (A : SL(2, ℝ)) : ℝ := 2 * (A 0 0 * A 0 1 + A 1 0 * A 1 1)
theorem Q_cd (A : SL(2, ℝ)) (ξ : Bd) : Q A ξ = (T A + UU A * cc ξ + VV A * dd ξ) / 2 := by
  have a := (nn_pos ξ).ne'
  unfold Q cc dd T UU VV; field_simp; unfold nn; ring
theorem TUV (A : SL(2, ℝ)) : UU A ^ 2 + VV A ^ 2 = T A ^ 2 - 4 := by
  have D := det2 A
  unfold UU VV T
  have : 4 = 4 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 := by rw [D]; norm_num
  rw [this]; ring
theorem T_inv (A : SL(2, ℝ)) : T A⁻¹ = T A := by
  unfold T; rw [inv00, inv01, inv10, inv11]; ring
theorem T_nonneg (A : SL(2, ℝ)) : 0 ≤ T A := by unfold T; positivity
theorem two_le_T (A : SL(2, ℝ)) : 2 ≤ T A := by
  have := TUV A
  nlinarith [sq_nonneg (UU A), sq_nonneg (VV A), T_nonneg A]
theorem T_pos (A : SL(2, ℝ)) : 0 < T A := by linarith [two_le_T A]
theorem Q_le_T (A : SL(2, ℝ)) (ξ : Bd) : Q A ξ ≤ T A := by
  rw [Q_cd]
  have h := TUV A
  have c := cd ξ
  have : UU A * cc ξ + VV A * dd ξ ≤ T A := by
    apply le_of_sq_le_sq _ (T_nonneg A) |>.trans' le_rfl
    nlinarith [sq_nonneg (UU A * dd ξ - VV A * cc ξ)]
  linarith
theorem one_le_QT (A : SL(2, ℝ)) (ξ : Bd) : 1 ≤ Q A ξ * T A := by
  have h := Q_inv A ξ
  have h1 := Q_le_T A⁻¹ (act A ξ)
  rw [T_inv] at h1
  have := Q_pos A ξ
  nlinarith
theorem unit (ξ : Bd) : ∃ p q l : ℝ, p ^ 2 + q ^ 2 = 1 ∧ xx ξ = l * p ∧ yy ξ = l * q ∧ nn ξ = l ^ 2 ∧ l ≠ 0 := by
  have h := nn_pos ξ
  have hs : Real.sqrt (nn ξ) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have e : Real.sqrt (nn ξ) ^ 2 = nn ξ := Real.sq_sqrt h.le
  refine ⟨xx ξ / Real.sqrt (nn ξ), yy ξ / Real.sqrt (nn ξ), Real.sqrt (nn ξ), ?_, ?_, ?_, e.symm, hs⟩
  · rw [div_pow, div_pow, e, ← add_div]; exact div_self h.ne'
  · field_simp
  · field_simp
theorem Q_unit (A : SL(2, ℝ)) {ξ : Bd} {p q l : ℝ} (h0 : xx ξ = l * p) (h1 : yy ξ = l * q) (h2 : nn ξ = l ^ 2)
    (hl : l ≠ 0) : Q A ξ = (A 0 0 * p + A 0 1 * q) ^ 2 + (A 1 0 * p + A 1 1 * q) ^ 2 := by
  unfold Q; rw [h0, h1, h2]; field_simp
theorem dl_unit {ξ η : Bd} {p q l r s m : ℝ} (h0 : xx ξ = l * p) (h1 : yy ξ = l * q) (h2 : nn ξ = l ^ 2)
    (hl : l ≠ 0) (g0 : xx η = m * r) (g1 : yy η = m * s) (g2 : nn η = m ^ 2)
    (hm : m ≠ 0) : dl ξ η = (p * s - r * q) ^ 2 := by
  unfold dl; rw [h0, h1, h2, g0, g1, g2]; field_simp
set_option maxHeartbeats 1000000 in
/-- near a contracted point the stretch is small -/
theorem Q_near (A : SL(2, ℝ)) (ξ η : Bd) : Q A η ≤ 2 * Q A ξ + 2 * dl ξ η * T A := by
  obtain ⟨p, q, l, u, h0, h1, h2, hl⟩ := unit ξ
  obtain ⟨r, s, m, v, g0, g1, g2, hm⟩ := unit η
  rw [Q_unit A h0 h1 h2 hl, Q_unit A g0 g1 g2 hm, dl_unit h0 h1 h2 hl g0 g1 g2 hm]
  unfold T
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  obtain ⟨α, hα⟩ : ∃ α, α = p * r + q * s := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = p * s - r * q := ⟨_, rfl⟩
  have er : r = α * p - β * q := by rw [hα, hβ]; linear_combination (-r) * u
  have es : s = α * q + β * p := by rw [hα, hβ]; linear_combination (-s) * u
  have ab : α ^ 2 + β ^ 2 = 1 := by
    rw [hα, hβ]; linear_combination (r ^ 2 + s ^ 2) * u + v
  rw [← hβ]
  have e1 : a * r + b * s = α * (a * p + b * q) + β * (b * p - a * q) := by rw [er, es]; ring
  have e2 : c * r + d * s = α * (c * p + d * q) + β * (d * p - c * q) := by rw [er, es]; ring
  rw [e1, e2]
  have t : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (a * p + b * q) ^ 2 + (b * p - a * q) ^ 2
      + ((c * p + d * q) ^ 2 + (d * p - c * q) ^ 2) := by
    linear_combination (-(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) * u
  rw [t]
  generalize a * p + b * q = m0, b * p - a * q = n0, c * p + d * q = m1, d * p - c * q = n1
  have α1 : α ^ 2 = 1 - β ^ 2 := by linarith
  nlinarith [sq_nonneg (α * m0 - β * n0), sq_nonneg (α * m1 - β * n1), sq_nonneg (β * m0), sq_nonneg (β * m1)]
set_option maxHeartbeats 1000000 in
theorem T_dl (A : SL(2, ℝ)) (ξ η : Bd) : T A * dl ξ η ≤ 2 * (Q A ξ + Q A η) := by
  obtain ⟨p, q, l, u, h0, h1, h2, hl⟩ := unit ξ
  obtain ⟨r, s, m, v, g0, g1, g2, hm⟩ := unit η
  rw [Q_unit A h0 h1 h2 hl, Q_unit A g0 g1 g2 hm, dl_unit h0 h1 h2 hl g0 g1 g2 hm]
  unfold T
  generalize A 0 0 = a, A 0 1 = b, A 1 0 = c, A 1 1 = d
  obtain ⟨α, hα⟩ : ∃ α, α = p * r + q * s := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = p * s - r * q := ⟨_, rfl⟩
  have er : r = α * p - β * q := by rw [hα, hβ]; linear_combination (-r) * u
  have es : s = α * q + β * p := by rw [hα, hβ]; linear_combination (-s) * u
  have ab : α ^ 2 + β ^ 2 = 1 := by
    rw [hα, hβ]; linear_combination (r ^ 2 + s ^ 2) * u + v
  rw [← hβ]
  have e1 : a * r + b * s = α * (a * p + b * q) + β * (b * p - a * q) := by rw [er, es]; ring
  have e2 : c * r + d * s = α * (c * p + d * q) + β * (d * p - c * q) := by rw [er, es]; ring
  rw [e1, e2]
  have t : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (a * p + b * q) ^ 2 + (b * p - a * q) ^ 2
      + ((c * p + d * q) ^ 2 + (d * p - c * q) ^ 2) := by
    linear_combination (-(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) * u
  rw [t]
  generalize a * p + b * q = m0, b * p - a * q = n0, c * p + d * q = m1, d * p - c * q = n1
  have α1 : α ^ 2 = 1 - β ^ 2 := by linarith
  have k : ∀ m n : ℝ, (m ^ 2 + n ^ 2) * β ^ 2 ≤ 2 * (m ^ 2 + (α * m + β * n) ^ 2) := by
    intro m n
    have : 2 * (m ^ 2 + (α * m + β * n) ^ 2) - (m ^ 2 + n ^ 2) * β ^ 2
      = (2 * α * m + β * n) ^ 2 + m ^ 2 * (2 - β ^ 2 - 2 * α ^ 2) := by ring
    have h3 : 0 ≤ m ^ 2 * (2 - β ^ 2 - 2 * α ^ 2) := by
      rw [α1]; nlinarith [sq_nonneg (m * β)]
    nlinarith [sq_nonneg (2 * α * m + β * n)]
  have := k m0 n0
  have := k m1 n1
  linarith
set_option maxHeartbeats 2000000 in
/-- two elements contracting the same point -/
theorem T_quot (A B : SL(2, ℝ)) (ξ : Bd) : T (B * A⁻¹) ≤ 2 * (T A * Q B ξ + Q A ξ * T B) := by
  obtain ⟨p, q, l, u, h0, h1, h2, hl⟩ := unit ξ
  rw [Q_unit A h0 h1 h2 hl, Q_unit B h0 h1 h2 hl]
  unfold T
  simp only [mul_e, inv00, inv01, inv10, inv11]
  have D := det2 A
  generalize A 0 0 = a at *
  generalize A 0 1 = b at *
  generalize A 1 0 = c at *
  generalize A 1 1 = d at *
  generalize B 0 0 = a', B 0 1 = b', B 1 0 = c', B 1 1 = d'
  have t : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (a * p + b * q) ^ 2 + (c * p + d * q) ^ 2
      + ((b * p - a * q) ^ 2 + (d * p - c * q) ^ 2) := by
    linear_combination (-(a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2)) * u
  have t' : a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2 = (a' * p + b' * q) ^ 2 + (c' * p + d' * q) ^ 2
      + ((b' * p - a' * q) ^ 2 + (d' * p - c' * q) ^ 2) := by
    linear_combination (-(a' ^ 2 + b' ^ 2 + c' ^ 2 + d' ^ 2)) * u
  rw [t, t']
  have e1 : a' * d + b' * -c = (d * p - c * q) * (a' * p + b' * q) - (c * p + d * q) * (b' * p - a' * q) := by
    linear_combination (-(a' * d - b' * c)) * u
  have e2 : a' * -b + b' * a = -(b * p - a * q) * (a' * p + b' * q) + (a * p + b * q) * (b' * p - a' * q) := by
    linear_combination (-(-a' * b + b' * a)) * u
  have e3 : c' * d + d' * -c = (d * p - c * q) * (c' * p + d' * q) - (c * p + d * q) * (d' * p - c' * q) := by
    linear_combination (-(c' * d - d' * c)) * u
  have e4 : c' * -b + d' * a = -(b * p - a * q) * (c' * p + d' * q) + (a * p + b * q) * (d' * p - c' * q) := by
    linear_combination (-(-c' * b + d' * a)) * u
  rw [e1, e2, e3, e4]
  generalize a * p + b * q = m0, b * p - a * q = n0, c * p + d * q = m1, d * p - c * q = n1
  generalize a' * p + b' * q = m0', b' * p - a' * q = n0', c' * p + d' * q = m1', d' * p - c' * q = n1'
  nlinarith [sq_nonneg (n1 * m0' + m1 * n0'), sq_nonneg (n0 * m0' + m0 * n0'), sq_nonneg (n1 * m1' + m1 * n1'),
    sq_nonneg (n0 * m1' + m0 * n1'), sq_nonneg (m0 * m0'), sq_nonneg (m0 * m1'), sq_nonneg (m1 * m0'), sq_nonneg (m1 * m1')]
theorem exists_cd (u v : ℝ) (h : u ^ 2 + v ^ 2 = 1) : ∃ ξ : Bd, cc ξ = u ∧ dd ξ = v := by
  by_cases c : u = 1
  · refine ⟨OnePoint.infty, ?_, ?_⟩
    · unfold cc nn; rw [xi, yi, c]; norm_num
    · unfold dd nn; rw [xi, yi]
      have : v ^ 2 = 0 := by rw [c] at h; linarith
      rw [pow_eq_zero_iff (by norm_num)] at this
      rw [this]; norm_num
  · have c' : 1 - u ≠ 0 := fun e => c (by linarith)
    have v2 : v ^ 2 = (1 - u) * (1 + u) := by linear_combination h
    have n0 : (v / (1 - u)) ^ 2 + 1 ^ 2 = 2 / (1 - u) := by
      field_simp; rw [v2]; ring
    refine ⟨((v / (1 - u) : ℝ) : Bd), ?_, ?_⟩
    · unfold cc nn; rw [xr, yr, n0]
      have : (v / (1 - u)) ^ 2 = 2 / (1 - u) - 1 := by linarith
      rw [this]; field_simp; ring
    · unfold dd nn; rw [xr, yr, n0]; field_simp

theorem cocpt : Tendsto (fun x : ℝ => x ^ 2 + 1) (cocompact ℝ) atTop := by
  have t0 : Tendsto (fun t : ℝ => ‖t‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
  refine tendsto_atTop_mono (fun x => ?_) t0
  rw [Real.norm_eq_abs]
  nlinarith [sq_abs x, sq_nonneg (|x| - 1), abs_nonneg x]
theorem cc_cont : Continuous cc := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [Filter.coclosedCompact_eq_cocompact]
    have e : (fun x : ℝ => cc (x : Bd)) = fun x : ℝ => 1 - 2 * (x ^ 2 + 1)⁻¹ := by
      funext x; unfold cc nn; rw [xr, yr]
      have : x ^ 2 + 1 ^ 2 ≠ 0 := by positivity
      have h2 : x ^ 2 + 1 ≠ 0 := by positivity
      field_simp; ring
    have e2 : cc (OnePoint.infty : Bd) = 1 - 2 * 0 := by unfold cc nn; rw [xi, yi]; norm_num
    rw [e2]
    show Tendsto (fun x : ℝ => cc (x : Bd)) _ _
    rw [e]
    exact tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp cocpt).const_mul 2)
  · have : (fun x : ℝ => cc (x : Bd)) = fun x : ℝ => (x ^ 2 - 1 ^ 2) / (x ^ 2 + 1 ^ 2) := rfl
    show Continuous (fun x : ℝ => cc (x : Bd))
    rw [this]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)
theorem dd_cont : Continuous dd := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [Filter.coclosedCompact_eq_cocompact]
    have e2 : dd (OnePoint.infty : Bd) = 0 := by unfold dd nn; rw [xi, yi]; norm_num
    rw [e2]
    have t0 : Tendsto (fun t : ℝ => ‖t‖) (cocompact ℝ) atTop := tendsto_norm_cocompact_atTop
    have t1 : Tendsto (fun t : ℝ => 2 * ‖t‖⁻¹) (cocompact ℝ) (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp t0).const_mul 2
      rw [mul_zero] at this; exact this
    refine squeeze_zero_norm (fun x => ?_) t1
    have : dd (x : Bd) = 2 * x * 1 / (x ^ 2 + 1 ^ 2) := rfl
    show ‖dd (x : Bd)‖ ≤ _
    rw [this]
    by_cases h : x = 0
    · rw [h]; norm_num
    · have h' : 0 < |x| := abs_pos.2 h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos (show (0 : ℝ) < x ^ 2 + 1 ^ 2 by positivity),
        ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h', mul_one, abs_mul]
      norm_num
      nlinarith [sq_abs x]
  · have : (fun x : ℝ => dd (x : Bd)) = fun x : ℝ => (2 * x * 1) / (x ^ 2 + 1 ^ 2) := rfl
    show Continuous (fun x : ℝ => dd (x : Bd))
    rw [this]
    exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

theorem Q_cont (A : SL(2, ℝ)) : Continuous (Q A) := by
  have : Q A = fun ξ => (T A + UU A * cc ξ + VV A * dd ξ) / 2 := by funext ξ; rw [Q_cd]
  rw [this]
  exact ((continuous_const.add (continuous_const.mul cc_cont)).add (continuous_const.mul dd_cont)).div_const 2
theorem dl_cont : Continuous (fun p : Bd × Bd => dl p.1 p.2) := by
  have : (fun p : Bd × Bd => dl p.1 p.2) = fun p => (1 - cc p.1 * cc p.2 - dd p.1 * dd p.2) / 2 := by
    funext p; rw [dl_cd]
  rw [this]
  have a := cc_cont.comp (continuous_fst (X := Bd) (Y := Bd))
  have b := cc_cont.comp (continuous_snd (X := Bd) (Y := Bd))
  have c := dd_cont.comp (continuous_fst (X := Bd) (Y := Bd))
  have d := dd_cont.comp (continuous_snd (X := Bd) (Y := Bd))
  exact ((continuous_const.sub (a.mul b)).sub (c.mul d)).div_const 2
theorem dl_cont1 (ξ : Bd) : Continuous (dl ξ) :=
  dl_cont.comp (Continuous.prodMk continuous_const continuous_id)

/-- circle model -/
noncomputable def iota (ξ : Bd) : ℂ := ⟨cc ξ, dd ξ⟩
theorem iota_cont : Continuous iota := by
  have : iota = fun ξ => (cc ξ : ℂ) + (dd ξ : ℂ) * Complex.I := by
    funext ξ; exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]
  exact (Complex.continuous_ofReal.comp cc_cont).add ((Complex.continuous_ofReal.comp dd_cont).mul continuous_const)
theorem iota_dist (ξ η : Bd) : dist (iota ξ) (iota η) ^ 2 = 4 * dl ξ η := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply, dl_cd]
  simp only [iota, Complex.sub_re, Complex.sub_im]
  linear_combination cd ξ + cd η
theorem iota_inj : Function.Injective iota := by
  intro ξ η h
  have := iota_dist ξ η
  rw [h, dist_self] at this
  exact (dl_eq_zero _ _).1 (by linarith)
theorem iota_emb : IsClosedEmbedding iota := iota_cont.isClosedEmbedding iota_inj
instance instSC : SecondCountableTopology Bd := iota_emb.isEmbedding.secondCountableTopology

theorem act_cont (A : SL(2, ℝ)) : Continuous (act A) := by
  have hc : Continuous (fun ξ => cc (act A ξ)) := by
    have : (fun ξ => cc (act A ξ)) = fun ξ => (((A 0 0 ^ 2 - A 1 0 ^ 2 + A 0 1 ^ 2 - A 1 1 ^ 2)
      + (A 0 0 ^ 2 - A 1 0 ^ 2 - A 0 1 ^ 2 + A 1 1 ^ 2) * cc ξ
      + 2 * (A 0 0 * A 0 1 - A 1 0 * A 1 1) * dd ξ) / 2) / Q A ξ := by
      funext ξ
      obtain ⟨k, hk, h0, h1⟩ := act_vec A ξ
      have a := (nn_pos ξ).ne'
      have b := (nn_pos (act A ξ)).ne'
      have q := (Q_pos A ξ).ne'
      have e : Q A ξ = k ^ 2 * nn (act A ξ) / nn ξ := by
        unfold Q; rw [h0, h1]; unfold nn; ring
      rw [eq_div_iff q, e]
      have : ((A 0 0 ^ 2 - A 1 0 ^ 2 + A 0 1 ^ 2 - A 1 1 ^ 2)
        + (A 0 0 ^ 2 - A 1 0 ^ 2 - A 0 1 ^ 2 + A 1 1 ^ 2) * cc ξ
        + 2 * (A 0 0 * A 0 1 - A 1 0 * A 1 1) * dd ξ) / 2 =
        ((A 0 0 * xx ξ + A 0 1 * yy ξ) ^ 2 - (A 1 0 * xx ξ + A 1 1 * yy ξ) ^ 2) / nn ξ := by
        unfold cc dd; field_simp; unfold nn; ring
      rw [this, h0, h1]; unfold cc; field_simp
    rw [this]
    refine Continuous.div ?_ (Q_cont A) (fun ξ => (Q_pos A ξ).ne')
    exact ((continuous_const.add (continuous_const.mul cc_cont)).add (continuous_const.mul dd_cont)).div_const 2
  have hd : Continuous (fun ξ => dd (act A ξ)) := by
    have : (fun ξ => dd (act A ξ)) = fun ξ => ((A 0 0 * A 1 0 + A 0 1 * A 1 1)
      + (A 0 0 * A 1 0 - A 0 1 * A 1 1) * cc ξ
      + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * dd ξ) / Q A ξ := by
      funext ξ
      obtain ⟨k, hk, h0, h1⟩ := act_vec A ξ
      have a := (nn_pos ξ).ne'
      have b := (nn_pos (act A ξ)).ne'
      have q := (Q_pos A ξ).ne'
      have e : Q A ξ = k ^ 2 * nn (act A ξ) / nn ξ := by
        unfold Q; rw [h0, h1]; unfold nn; ring
      rw [eq_div_iff q, e]
      have : (A 0 0 * A 1 0 + A 0 1 * A 1 1) + (A 0 0 * A 1 0 - A 0 1 * A 1 1) * cc ξ
        + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * dd ξ =
        2 * ((A 0 0 * xx ξ + A 0 1 * yy ξ) * (A 1 0 * xx ξ + A 1 1 * yy ξ)) / nn ξ := by
        unfold cc dd; field_simp; unfold nn; ring
      rw [this, h0, h1]; unfold dd; field_simp
    rw [this]
    refine Continuous.div ?_ (Q_cont A) (fun ξ => (Q_pos A ξ).ne')
    exact ((continuous_const.add (continuous_const.mul cc_cont)).add (continuous_const.mul dd_cont))
  rw [iota_emb.isEmbedding.continuous_iff]
  have : iota ∘ act A = fun ξ => (cc (act A ξ) : ℂ) + (dd (act A ξ) : ℂ) * Complex.I := by
    funext ξ; exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]
  exact (Complex.continuous_ofReal.comp hc).add ((Complex.continuous_ofReal.comp hd).mul continuous_const)
theorem act_meas (A : SL(2, ℝ)) : Measurable (act A) := (act_cont A).measurable

theorem ball_nhds (ξ : Bd) {r : ℝ} (hr : 0 < r) : {η | dl ξ η < r} ∈ 𝓝 ξ := by
  have : IsOpen {η | dl ξ η < r} := isOpen_lt (dl_cont1 ξ) continuous_const
  exact this.mem_nhds (by rw [mem_ofPred_eq, (dl_eq_zero ξ ξ).2 rfl]; exact hr)
theorem nhds_ball (ξ : Bd) {U : Set Bd} (hU : U ∈ 𝓝 ξ) : ∃ r > 0, {η | dl ξ η < r} ⊆ U := by
  rw [iota_emb.isEmbedding.nhds_eq_comap, mem_comap] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨e, he, hb⟩ := Metric.mem_nhds_iff.1 hV
  refine ⟨e ^ 2 / 4, by positivity, fun η hη => hVU (hb ?_)⟩
  rw [Metric.mem_ball, dist_comm]
  have h1 := iota_dist ξ η
  have h2 : dl ξ η < e ^ 2 / 4 := hη
  exact lt_of_pow_lt_pow_left₀ 2 he.le (by linarith)

theorem dens {ν : Measure Bd} [IsFiniteMeasure ν] {h : Bd → ℝ≥0∞} (hm : Measurable h)
    (hi : ∫⁻ x, h x ∂ν ≠ ⊤) : ∀ᵐ ξ ∂ν, h ξ < ⊤ ∧ ∀ ε : ℝ≥0∞, 0 < ε → ∃ r0 : ℝ, 0 < r0 ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ η in {η | dl ξ η ≤ r}, ‖(h η).toReal - (h ξ).toReal‖ₑ ∂ν ≤ ε * ν {η | dl ξ η ≤ r} := by
  have me : MeasurableEmbedding iota := iota_emb.measurableEmbedding
  let g : ℂ → ℝ := Function.extend iota (fun ξ => (h ξ).toReal) (fun _ => 0)
  have gm : Measurable g := me.measurable_extend hm.ennreal_toReal measurable_const
  have ge : ∀ ξ, g (iota ξ) = (h ξ).toReal := fun ξ => iota_inj.extend_apply _ _ _
  have fin : IsFiniteMeasure (ν.map iota) := Measure.isFiniteMeasure_map _ _
  have gi : Integrable g (ν.map iota) := by
    rw [me.integrable_map_iff]
    have : g ∘ iota = fun ξ => (h ξ).toReal := funext ge
    rw [this]
    exact integrable_toReal_of_lintegral_ne_top hm.aemeasurable hi
  have key := (Besicovitch.vitaliFamily (ν.map iota)).ae_tendsto_lintegral_enorm_sub_div_of_integrable gi
  have key' := me.ae_map_iff.1 key
  filter_upwards [key', ae_lt_top hm hi] with ξ h1 h2
  refine ⟨h2, fun ε he => ?_⟩
  have h3 := (h1.comp (Besicovitch.tendsto_filterAt (ν.map iota) (iota ξ))).eventually (gt_mem_nhds he)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h3
  obtain ⟨e, he0, h4⟩ := h3
  refine ⟨e ^ 2 / 16, by positivity, fun r hr hr0 => ?_⟩
  have sq : 0 < Real.sqrt (4 * r) := Real.sqrt_pos.2 (by linarith)
  have sq2 : Real.sqrt (4 * r) ^ 2 = 4 * r := Real.sq_sqrt (by linarith)
  have h5 := h4 (y := Real.sqrt (4 * r)) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos sq]
    exact lt_of_pow_lt_pow_left₀ 2 he0.le (by nlinarith [sq_nonneg e, pow_pos he0 2])) sq
  have pre : iota ⁻¹' (Metric.closedBall (iota ξ) (Real.sqrt (4 * r))) = {η | dl ξ η ≤ r} := by
    ext η
    rw [mem_preimage, Metric.mem_closedBall, mem_ofPred_eq, dist_comm]
    have h1 := iota_dist ξ η
    rw [← pow_le_pow_iff_left₀ dist_nonneg sq.le (two_ne_zero), h1, sq2]
    constructor <;> intro <;> linarith
  simp only [Function.comp] at h5
  rw [me.map_apply, pre, me.restrict_map, me.lintegral_map, pre] at h5
  simp only [ge] at h5
  by_cases z : ν {η | dl ξ η ≤ r} = 0
  · rw [Measure.restrict_eq_zero.2 z]; simp
  · exact ((ENNReal.div_lt_iff (Or.inl z) (Or.inl (measure_ne_top _ _))).1 h5).le

theorem avg {ι : Type*} {l : Filter ι} {ν : Measure Bd} [IsFiniteMeasure ν] {S : Set Bd} (hS : ν Sᶜ = 0) {η0 : Bd}
    {E : ι → Set Bd} (hE : ∀ U ∈ 𝓝 η0, ∀ᶠ r in l, E r ⊆ U) (hEm : ∀ r, MeasurableSet (E r))
    (hE0 : ∀ᶠ r in l, ν (E r) ≠ 0) {φ : Bd → ℝ} (h0 : 0 < φ η0) (hφ : ContinuousWithinAt φ S η0) :
    Tendsto (fun r => (∫⁻ η in E r, ENNReal.ofReal (φ η) ∂ν).toReal / (ν (E r)).toReal) l (𝓝 (φ η0)) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  have hd : 0 < min (ε / 2) (φ η0) := lt_min (by linarith) h0
  obtain ⟨d, hdd⟩ : ∃ d, d = min (ε / 2) (φ η0) := ⟨_, rfl⟩
  rw [← hdd] at hd
  have d1 : d ≤ ε / 2 := by rw [hdd]; exact min_le_left _ _
  have d2 : d ≤ φ η0 := by rw [hdd]; exact min_le_right _ _
  have h1 : ∀ᶠ η in 𝓝[S] η0, |φ η - φ η0| < d := by
    have := (Metric.tendsto_nhds.1 hφ) d hd
    simpa only [Real.dist_eq] using this
  rw [eventually_nhdsWithin_iff] at h1
  filter_upwards [hE _ h1, hE0] with r hr hr0
  have ae1 : ∀ᵐ η ∂(ν.restrict (E r)), η ∈ S := ae_restrict_of_ae (by
    rw [ae_iff]; exact hS)
  have ae2 : ∀ᵐ η ∂(ν.restrict (E r)), |φ η - φ η0| < d := by
    filter_upwards [ae1, ae_restrict_mem (hEm r)] with η a b using hr b a
  have up : ∫⁻ η in E r, ENNReal.ofReal (φ η) ∂ν ≤ ENNReal.ofReal (φ η0 + d) * ν (E r) := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae2] with η h
    exact ENNReal.ofReal_le_ofReal (by have := abs_lt.1 h; linarith)
  have lo : ENNReal.ofReal (φ η0 - d) * ν (E r) ≤ ∫⁻ η in E r, ENNReal.ofReal (φ η) ∂ν := by
    rw [← setLIntegral_const]
    apply lintegral_mono_ae
    filter_upwards [ae2] with η h
    exact ENNReal.ofReal_le_ofReal (by have := abs_lt.1 h; linarith)
  have pos : 0 < (ν (E r)).toReal := ENNReal.toReal_pos hr0 (measure_ne_top _ _)
  have up' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) up
  have lo' := ENNReal.toReal_mono (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) up) lo
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at up' lo'
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ pos]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ pos]
    nlinarith

/-- The data of the rigidity argument. -/
structure Core (L : Subgroup (SL(2, ℝ) × SL(2, ℝ))) (f : Bd → Bd) (S : Set Bd) (ν μ : Measure Bd) (s s' : ℝ)
    (h : Bd → ℝ≥0∞) : Prop where
  finν : IsFiniteMeasure ν
  finμ : IsFiniteMeasure μ
  closed : IsClosed S
  ne : S.Nonempty
  supp : ∀ ξ ∈ S, ∀ U ∈ 𝓝 ξ, 0 < ν U
  null : ν Sᶜ = 0
  hm : Measurable h
  μeq : μ = ν.withDensity h
  ac : ν ≪ μ
  fm : Measurable f
  fc : ContinuousOn f S
  fi : InjOn f S
  inv : ∀ g ∈ L, ∀ ξ ∈ S, act g.1 ξ ∈ S
  eqv : ∀ g ∈ L, ∀ ξ ∈ S, f (act g.1 ξ) = act g.2 (f ξ)
  cν : ∀ g ∈ L, ∀ E, MeasurableSet E → ν (act g.1 ⁻¹' E) = ∫⁻ η in E, ENNReal.ofReal (Q g.1⁻¹ η ^ (-s)) ∂ν
  cμ : ∀ g ∈ L, ∀ E, MeasurableSet E → μ (act g.1 ⁻¹' E) = ∫⁻ η in E, ENNReal.ofReal (Q g.2⁻¹ (f η) ^ (-s')) ∂μ
  fin1 : ∀ N : ℝ, {g | g ∈ L ∧ T g.1 ≤ N}.Finite
  fin2 : ∀ N : ℝ, {g | g ∈ L ∧ T g.2 ≤ N}.Finite
  orb : ∀ ξ, ∀ F : Set Bd, F.Finite → ∃ g ∈ L, act g.1 ξ ∉ F

theorem Core.ex {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) (F : Set Bd) (hF : F.Finite) : ∃ ξ ∈ S, ξ ∉ F := by
  obtain ⟨x, hx⟩ := C.ne
  obtain ⟨g, hg, h⟩ := C.orb x F hF
  exact ⟨_, C.inv g hg x hx, h⟩

theorem countable_L {L : Subgroup (SL(2, ℝ) × SL(2, ℝ))} (fin1 : ∀ N : ℝ, {g | g ∈ L ∧ T g.1 ≤ N}.Finite) :
    Countable L := by
  have : (L : Set (SL(2, ℝ) × SL(2, ℝ))) ⊆ ⋃ n : ℕ, {g | g ∈ L ∧ T g.1 ≤ n} := by
    intro g hg
    obtain ⟨n, hn⟩ := exists_nat_ge (T g.1)
    exact mem_iUnion.2 ⟨n, hg, hn⟩
  exact ((countable_iUnion fun n : ℕ => (fin1 n).countable).mono this).to_subtype

theorem hts {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) (hs : 0 ≤ s)
    (hdiv : ¬ Summable (fun g : L => T (g : SL(2, ℝ) × SL(2, ℝ)).1 ^ (-s))) :
    ∃ R : ℝ, 0 < R ∧ ν {ξ | ∀ N : ℝ, ∃ g ∈ L, N < T g.1 ∧ T g.1 * Q g.1 ξ ≤ R} ≠ 0 := by
  classical
  have := C.finν
  have cL := countable_L C.fin1
  obtain ⟨y1, h1, -⟩ := C.ex ∅ finite_empty
  obtain ⟨y2, h2, h2'⟩ := C.ex {y1} (finite_singleton _)
  have hne : y1 ≠ y2 := fun e => h2' (by rw [e]; rfl)
  have hd := dl_pos hne
  obtain ⟨d, hdd⟩ : ∃ d, d = dl y1 y2 := ⟨_, rfl⟩
  rw [← hdd] at hd
  have hU : {p : Bd × Bd | d / 2 < dl p.1 p.2} ∈ 𝓝 (y1, y2) :=
    (isOpen_lt continuous_const dl_cont).mem_nhds (by show d / 2 < dl y1 y2; rw [← hdd]; linarith)
  rw [mem_nhds_prod_iff] at hU
  obtain ⟨U1, hU1, U2, hU2, hU⟩ := hU
  obtain ⟨R', hR'⟩ : ∃ R', R' = 8 / d := ⟨_, rfl⟩
  have R'pos : 0 < R' := by rw [hR']; positivity
  refine ⟨4 * R' ^ 2, by positivity, fun hnull => hdiv ?_⟩
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * R' ^ 2 := ⟨_, rfl⟩
  rw [← hR] at hnull
  let CN : ℕ → Set Bd := fun N => ⋃ g : L, {ξ | (N : ℝ) < T (g : SL(2, ℝ) × SL(2, ℝ)).1 ∧
    T (g : SL(2, ℝ) × SL(2, ℝ)).1 * Q (g : SL(2, ℝ) × SL(2, ℝ)).1 ξ ≤ R}
  have mCN : ∀ N, MeasurableSet (CN N) := by
    intro N
    refine MeasurableSet.iUnion fun g => ?_
    refine MeasurableSet.inter (MeasurableSet.const _) ?_
    exact (isClosed_le (continuous_const.mul (Q_cont _)) continuous_const).measurableSet
  have anti : Antitone CN := by
    intro m n hmn ξ hξ
    obtain ⟨g, a, b⟩ := mem_iUnion.1 hξ
    exact mem_iUnion.2 ⟨g, lt_of_le_of_lt (by exact_mod_cast hmn) a, b⟩
  have inull : ν (⋂ N, CN N) = 0 := by
    refine measure_mono_null (t := {ξ | ∀ N : ℝ, ∃ g ∈ L, N < T g.1 ∧ T g.1 * Q g.1 ξ ≤ R}) ?_ hnull
    intro ξ hξ N
    obtain ⟨n, hn⟩ := exists_nat_ge N
    obtain ⟨g, a, b⟩ := mem_iUnion.1 (mem_iInter.1 hξ n)
    exact ⟨g, g.2, lt_of_le_of_lt hn a, b⟩
  have tend := tendsto_measure_iInter_atTop (μ := ν) (fun N => (mCN N).nullMeasurableSet) anti ⟨0, measure_ne_top _ _⟩
  rw [inull] at tend
  obtain ⟨e, he⟩ : ∃ e, e = min (ν U1) (ν U2) := ⟨_, rfl⟩
  have epos : 0 < e := by rw [he]; exact lt_min (C.supp _ h1 _ hU1) (C.supp _ h2 _ hU2)
  have etop : e ≠ ⊤ := by rw [he]; exact ne_top_of_le_ne_top (measure_ne_top ν U1) (min_le_left _ _)
  have e2 : 0 < e / 2 := ENNReal.half_pos epos.ne'
  obtain ⟨N, hN⟩ := (tend.eventually (gt_mem_nhds e2)).exists
  let X : L → Set Bd := fun g => {η | η ∉ CN N ∧ T (g : SL(2, ℝ) × SL(2, ℝ)).1 ≤ R' * Q (g : SL(2, ℝ) × SL(2, ℝ)).1⁻¹ η}
  have mX : ∀ g, MeasurableSet (X g) := fun g =>
    (mCN N).compl.inter (isClosed_le continuous_const (continuous_const.mul (Q_cont _))).measurableSet
  have bX : ∀ g, e / 2 ≤ ν (X g) := by
    intro g
    obtain ⟨A, hA⟩ : ∃ A, A = (g : SL(2, ℝ) × SL(2, ℝ)).1 := ⟨_, rfl⟩
    have key : (∀ η ∈ U1, T A ≤ R' * Q A⁻¹ η) ∨ (∀ η ∈ U2, T A ≤ R' * Q A⁻¹ η) := by
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hcon
      have k1 : d / 2 < dl a b := hU (show (a, b) ∈ U1 ×ˢ U2 from ⟨ha, hb⟩)
      have k2 := T_dl A⁻¹ a b
      rw [T_inv] at k2
      have tp := T_pos A
      have k3 : R' * (T A * dl a b) < 4 * T A := by nlinarith
      have k4 : R' * (T A * (d / 2)) < R' * (T A * dl a b) := by gcongr
      have k5 : R' * (T A * (d / 2)) = 4 * T A := by rw [hR']; field_simp; norm_num
      linarith
    have gen : ∀ U : Set Bd, (∀ η ∈ U, T A ≤ R' * Q A⁻¹ η) → e ≤ ν U → e / 2 ≤ ν (X g) := by
      intro U h1 h2
      have sub : U ⊆ X g ∪ CN N := by
        intro η hη
        by_cases c : η ∈ CN N
        · exact Or.inr c
        · refine Or.inl ⟨c, ?_⟩
          have := h1 η hη; rw [hA] at this; exact this
      have h3 : e / 2 + e / 2 ≤ ν (X g) + e / 2 := by
        rw [ENNReal.add_halves]
        exact h2.trans ((measure_mono sub).trans ((measure_union_le _ _).trans (by gcongr; exact hN.le)))
      exact (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top etop ENNReal.half_le_self)).1 h3
    rcases key with k | k
    · exact gen U1 k (by rw [he]; exact min_le_left _ _)
    · exact gen U2 k (by rw [he]; exact min_le_right _ _)
  let Y : L → Set Bd := fun g => act (g : SL(2, ℝ) × SL(2, ℝ)).1 ⁻¹' (X g)
  have mY : ∀ g, MeasurableSet (Y g) := fun g => act_meas _ (mX g)
  have bY : ∀ g : L, ENNReal.ofReal (T (g : SL(2, ℝ) × SL(2, ℝ)).1 ^ (-s)) * (e / 2) ≤ ν (Y g) := by
    intro g
    have := C.cν g g.2 (X g) (mX g)
    show _ ≤ ν (act (g : SL(2, ℝ) × SL(2, ℝ)).1 ⁻¹' (X g))
    rw [this]
    calc _ ≤ ENNReal.ofReal (T (g : SL(2, ℝ) × SL(2, ℝ)).1 ^ (-s)) * ν (X g) := by gcongr; exact bX g
      _ = ∫⁻ η in X g, ENNReal.ofReal (T (g : SL(2, ℝ) × SL(2, ℝ)).1 ^ (-s)) ∂ν := (setLIntegral_const _ _).symm
      _ ≤ _ := by
        apply lintegral_mono
        intro η
        apply ENNReal.ofReal_le_ofReal
        apply Real.rpow_le_rpow_of_nonpos (Q_pos _ _) _ (by linarith)
        have := Q_le_T (g : SL(2, ℝ) × SL(2, ℝ)).1⁻¹ η
        rwa [T_inv] at this
  let FN := (C.fin1 N).toFinset
  have mult : ∀ (F : Finset L) (ξ : Bd), (F.filter (fun g => ξ ∈ Y g)).card ≤ FN.card := by
    intro F ξ
    rcases (F.filter (fun g => ξ ∈ Y g)).eq_empty_or_nonempty with z | z
    · rw [z]; simp
    obtain ⟨g1, hg1, hmin⟩ := Finset.exists_min_image _ (fun g : L => T (g : SL(2, ℝ) × SL(2, ℝ)).1) z
    have hY1 : ξ ∈ Y g1 := (Finset.mem_filter.1 hg1).2
    refine Finset.card_le_card_of_injOn (fun g : L => ((g * g1⁻¹ : L) : SL(2, ℝ) × SL(2, ℝ))) ?_ ?_
    · intro g hg
      have hg' := Finset.mem_coe.1 hg
      have hY2 : ξ ∈ Y g := (Finset.mem_filter.1 hg').2
      have hle := hmin g hg'
      have cp : ((g * g1⁻¹ : L) : SL(2, ℝ) × SL(2, ℝ)).1
        = (g : SL(2, ℝ) × SL(2, ℝ)).1 * (g1 : SL(2, ℝ) × SL(2, ℝ)).1⁻¹ := rfl
      simp only [FN, Finite.coe_toFinset, mem_ofPred_eq]
      refine ⟨(g * g1⁻¹ : L).2, ?_⟩
      by_contra hcon
      push Not at hcon
      refine hY1.1 (mem_iUnion.2 ⟨g * g1⁻¹, hcon, ?_⟩)
      rw [cp]
      have q1 := hY1.2
      have q2 := hY2.2
      obtain ⟨A1, hA1⟩ : ∃ A, A = (g1 : SL(2, ℝ) × SL(2, ℝ)).1 := ⟨_, rfl⟩
      obtain ⟨A2, hA2⟩ : ∃ A, A = (g : SL(2, ℝ) × SL(2, ℝ)).1 := ⟨_, rfl⟩
      rw [← hA1] at q1 hle ⊢
      rw [← hA2] at q2 hle ⊢
      have i1 := Q_inv A1 ξ
      have i2 := Q_inv A2 ξ
      have p1 := Q_pos A1 ξ
      have p2 := Q_pos A2 ξ
      have t1 := T_pos A1
      have t2 := T_pos A2
      have r1 : T A1 * Q A1 ξ ≤ R' := by
        have : T A1 * Q A1 ξ ≤ R' * Q A1⁻¹ (act A1 ξ) * Q A1 ξ := by gcongr
        rwa [mul_assoc, i1, mul_one] at this
      have r2 : T A2 * Q A2 ξ ≤ R' := by
        have : T A2 * Q A2 ξ ≤ R' * Q A2⁻¹ (act A2 ξ) * Q A2 ξ := by gcongr
        rwa [mul_assoc, i2, mul_one] at this
      have tq := T_quot A1 A2 ξ
      have qq : Q (A2 * A1⁻¹) (act A1 ξ) * Q A1 ξ = Q A2 ξ := by
        rw [← Q_mul, inv_mul_cancel_right]
      have o1 := one_le_QT A1 ξ
      have b1 : T (A2 * A1⁻¹) * (T A1 * T A2) ≤ 4 * R' * T A2 ^ 2 := by
        have : T (A2 * A1⁻¹) * (T A1 * T A2) ≤ 2 * (T A1 * Q A2 ξ + Q A1 ξ * T A2) * (T A1 * T A2) := by gcongr
        have h3 : 2 * (T A1 * Q A2 ξ + Q A1 ξ * T A2) * (T A1 * T A2)
          = 2 * T A1 ^ 2 * (T A2 * Q A2 ξ) + 2 * T A2 ^ 2 * (T A1 * Q A1 ξ) := by ring
        have h4 : 2 * T A1 ^ 2 * (T A2 * Q A2 ξ) ≤ 2 * T A2 ^ 2 * R' := by gcongr
        have h5 : 2 * T A2 ^ 2 * (T A1 * Q A1 ξ) ≤ 2 * T A2 ^ 2 * R' := by gcongr
        linarith
      have b2 : T (A2 * A1⁻¹) * T A1 ≤ 4 * R' * T A2 := by
        have : (T (A2 * A1⁻¹) * T A1) * T A2 ≤ (4 * R' * T A2) * T A2 := by linarith
        exact le_of_mul_le_mul_right this t2
      have q0 := Q_pos (A2 * A1⁻¹) (act A1 ξ)
      have t0 := T_pos (A2 * A1⁻¹)
      have b3 : Q (A2 * A1⁻¹) (act A1 ξ) ≤ Q A2 ξ * T A1 := by
        rw [← qq, mul_assoc]; exact le_mul_of_one_le_right q0.le o1
      calc T (A2 * A1⁻¹) * Q (A2 * A1⁻¹) (act A1 ξ) ≤ T (A2 * A1⁻¹) * (Q A2 ξ * T A1) := by gcongr
        _ = (T (A2 * A1⁻¹) * T A1) * Q A2 ξ := by ring
        _ ≤ (4 * R' * T A2) * Q A2 ξ := by gcongr
        _ = 4 * R' * (T A2 * Q A2 ξ) := by ring
        _ ≤ 4 * R' * R' := by gcongr
        _ = R := by rw [hR]; ring
    · intro g _ g' _ hgg
      exact mul_right_cancel (Subtype.ext hgg)
  have sumY : ∀ F : Finset L, ∑ g ∈ F, ν (Y g) ≤ FN.card * ν univ := by
    intro F
    calc ∑ g ∈ F, ν (Y g) = ∑ g ∈ F, ∫⁻ ξ, (Y g).indicator 1 ξ ∂ν := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [lintegral_indicator_one (mY g)]
      _ = ∫⁻ ξ, ∑ g ∈ F, (Y g).indicator 1 ξ ∂ν :=
          (lintegral_finsetSum _ fun g _ => (measurable_one.indicator (mY g))).symm
      _ ≤ ∫⁻ _, (FN.card : ℝ≥0∞) ∂ν := by
          apply lintegral_mono
          intro ξ
          have : ∑ g ∈ F, (Y g).indicator (1 : Bd → ℝ≥0∞) ξ = ((F.filter (fun g => ξ ∈ Y g)).card : ℝ≥0∞) := by
            simp only [indicator_apply, Pi.one_apply]
            rw [Finset.sum_boole]
          show ∑ g ∈ F, (Y g).indicator (1 : Bd → ℝ≥0∞) ξ ≤ _
          rw [this]
          exact Nat.cast_le.2 (mult F ξ)
      _ = _ := by rw [lintegral_const]
  have cfin : (FN.card * ν univ) / (e / 2) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) e2.ne'
  refine summable_of_sum_le (c := ((FN.card * ν univ) / (e / 2)).toReal)
    (fun g => Real.rpow_nonneg (T_nonneg _) _) fun F => ?_
  have : ENNReal.ofReal (∑ g ∈ F, T (g : SL(2, ℝ) × SL(2, ℝ)).1 ^ (-s)) ≤ (FN.card * ν univ) / (e / 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun g _ => Real.rpow_nonneg (T_nonneg _) _)]
    rw [ENNReal.le_div_iff_mul_le (Or.inl e2.ne') (Or.inl (ne_top_of_le_ne_top etop ENNReal.half_le_self)), Finset.sum_mul]
    exact (Finset.sum_le_sum fun g _ => bY g).trans (sumY F)
  exact (ENNReal.ofReal_le_iff_le_toReal cfin).1 this

/-- the normalised stretch factors of the inverses converge uniformly to the chordal distance to `a` -/
def Lim (A : ℕ → SL(2, ℝ)) (a : Bd) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, ∀ η, |Q (A n)⁻¹ η / T (A n) - dl a η| < ε

theorem Lim.sub {A a} (h : Lim A a) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Lim (A ∘ φ) a :=
  fun ε he => hφ.tendsto_atTop.eventually (h ε he)

theorem cc_le (ξ : Bd) : |cc ξ| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; have := cd ξ; nlinarith [sq_nonneg (dd ξ)]
theorem dd_le (ξ : Bd) : |dd ξ| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one]; have := cd ξ; nlinarith [sq_nonneg (cc ξ)]

theorem lim_exists (A : ℕ → SL(2, ℝ)) (hT : Tendsto (fun n => T (A n)) atTop atTop) :
    ∃ a, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (A ∘ φ) a := by
  let x : ℕ → ℝ × ℝ := fun n => (UU (A n)⁻¹ / T (A n), VV (A n)⁻¹ / T (A n))
  have hx2 : ∀ n, (x n).1 ^ 2 + (x n).2 ^ 2 = 1 - 4 * ((T (A n))⁻¹ * (T (A n))⁻¹) := by
    intro n
    have h := TUV (A n)⁻¹
    rw [T_inv] at h
    have t := (T_pos (A n)).ne'
    show (UU (A n)⁻¹ / T (A n)) ^ 2 + (VV (A n)⁻¹ / T (A n)) ^ 2 = _
    rw [div_pow, div_pow, ← add_div, h]; field_simp
  have hx : ∀ n, x n ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro n
    have h := hx2 n
    have t := T_pos (A n)
    have : 0 ≤ (T (A n))⁻¹ * (T (A n))⁻¹ := by positivity
    have a1 : |(x n).1| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (x n).2]
    have a2 : |(x n).2| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (x n).1]
    exact ⟨abs_le.1 a1, abs_le.1 a2⟩
  obtain ⟨⟨u, v⟩, -, φ, hφ, hl⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hx
  have l1 : Tendsto (fun n => (x (φ n)).1) atTop (𝓝 u) := (continuous_fst.tendsto _).comp hl
  have l2 : Tendsto (fun n => (x (φ n)).2) atTop (𝓝 v) := (continuous_snd.tendsto _).comp hl
  have huv : u ^ 2 + v ^ 2 = 1 := by
    have h1 := (l1.pow 2).add (l2.pow 2)
    have h2 : Tendsto (fun n => (x (φ n)).1 ^ 2 + (x (φ n)).2 ^ 2) atTop (𝓝 1) := by
      simp only [hx2]
      have i := (tendsto_inv_atTop_zero.comp hT).comp hφ.tendsto_atTop
      have := (tendsto_const_nhds (x := (1 : ℝ))).sub ((i.mul i).const_mul 4)
      simpa using this
    exact tendsto_nhds_unique h1 h2
  obtain ⟨a, ha1, ha2⟩ := exists_cd (-u) (-v) (by linear_combination huv)
  refine ⟨a, φ, hφ, fun ε he => ?_⟩
  have e1 := (Metric.tendsto_nhds.1 l1) ε he
  have e2 := (Metric.tendsto_nhds.1 l2) ε he
  filter_upwards [e1, e2] with n h1 h2 η
  rw [Real.dist_eq] at h1 h2
  have t := (T_pos (A (φ n))).ne'
  have : Q ((A ∘ φ) n)⁻¹ η / T ((A ∘ φ) n) - dl a η
      = (((x (φ n)).1 - u) * cc η + ((x (φ n)).2 - v) * dd η) / 2 := by
    show Q (A (φ n))⁻¹ η / T (A (φ n)) - dl a η = ((UU (A (φ n))⁻¹ / T (A (φ n)) - u) * cc η
      + (VV (A (φ n))⁻¹ / T (A (φ n)) - v) * dd η) / 2
    rw [Q_cd, dl_cd, ha1, ha2, T_inv]; field_simp; ring
  rw [this, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_lt_iff₀ (by norm_num)]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul]
  have c := cc_le η
  have d := dd_le η
  have := mul_le_mul_of_nonneg_left c (abs_nonneg ((x (φ n)).1 - u))
  have := mul_le_mul_of_nonneg_left d (abs_nonneg ((x (φ n)).2 - v))
  linarith

/-- A sequence of group elements contracting to the conical point `x0`, with limits. -/
structure Sq (L : Subgroup (SL(2, ℝ) × SL(2, ℝ))) (x0 a a' : Bd) (R : ℝ) (g : ℕ → SL(2, ℝ) × SL(2, ℝ)) : Prop where
  mem : ∀ n, g n ∈ L
  Rpos : 0 < R
  t1 : Tendsto (fun n => T (g n).1) atTop atTop
  t2 : Tendsto (fun n => T (g n).2) atTop atTop
  con : ∀ n, T (g n).1 * Q (g n).1 x0 ≤ R
  l1 : Lim (fun n => (g n).1) a
  l2 : Lim (fun n => (g n).2) a'

theorem sq_exists {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) {R : ℝ} (hR : 0 < R) {x0 : Bd}
    (hx : ∀ N : ℝ, ∃ g ∈ L, N < T g.1 ∧ T g.1 * Q g.1 x0 ≤ R) : ∃ a a' g, Sq L x0 a a' R g := by
  choose g hg h1 h2 using fun n : ℕ => hx n
  have t1 : Tendsto (fun n => T (g n).1) atTop atTop :=
    tendsto_atTop_mono (fun n => (h1 n).le) tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun n => T (g n).2) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    have fin := C.fin2 N
    obtain ⟨M, hM⟩ := (fin.image (fun g => T g.1)).bddAbove
    filter_upwards [t1.eventually (eventually_gt_atTop M)] with n hn
    by_contra hc
    push Not at hc
    have := hM (mem_image_of_mem (fun g : SL(2, ℝ) × SL(2, ℝ) => T g.1) (show g n ∈ {g | g ∈ L ∧ T g.2 ≤ N} from ⟨hg n, hc.le⟩))
    linarith
  obtain ⟨a, φ, hφ, l1⟩ := lim_exists _ t1
  obtain ⟨a', ψ, hψ, l2⟩ := lim_exists (fun n => (g (φ n)).2) (t2.comp hφ.tendsto_atTop)
  refine ⟨a, a', fun n => g (φ (ψ n)), fun n => hg _, hR, t1.comp (hφ.comp hψ).tendsto_atTop,
    t2.comp (hφ.comp hψ).tendsto_atTop, fun n => h2 _, l1.sub hψ, l2⟩

theorem contr {L x0 a a' R g} (Z : Sq L x0 a a' R g) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ζ, ε ≤ dl a (act (g n).1 ζ) → dl x0 ζ ≤ 2 * R / ε / T (g n).1 ^ 2 := by
  filter_upwards [Z.l1 (ε / 2) (by linarith)] with n hn ζ hζ
  have h1 := (abs_lt.1 (hn (act (g n).1 ζ))).1
  have t := T_pos (g n).1
  have h2 : ε / 2 * T (g n).1 ≤ Q (g n).1⁻¹ (act (g n).1 ζ) := by
    rw [← le_div_iff₀ t]; linarith
  have h3 := Q_inv (g n).1 ζ
  have q := Q_pos (g n).1 ζ
  have h4 : Q (g n).1 ζ * (ε / 2 * T (g n).1) ≤ 1 := by
    rw [← h3, mul_comm]; gcongr
  have h5 := dl_act (g n).1 x0 ζ
  have h6 := dl_le_one (act (g n).1 x0) (act (g n).1 ζ)
  have q0 := Q_pos (g n).1 x0
  have c := Z.con n
  rw [← h5, le_div_iff₀ (by positivity), le_div_iff₀ he]
  calc _ ≤ 1 * (Q (g n).1 x0 * Q (g n).1 ζ) * T (g n).1 ^ 2 * ε := by gcongr
    _ = 2 * (T (g n).1 * Q (g n).1 x0) * (Q (g n).1 ζ * (ε / 2 * T (g n).1)) := by ring
    _ ≤ 2 * R * 1 := by
      have := Z.Rpos
      gcongr
    _ = 2 * R := by ring

theorem ball_le {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) (hs : 0 ≤ s) {x0 a a' R g} (Z : Sq L x0 a a' R g)
    {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    (ν {ζ | dl x0 ζ ≤ κ / T (g n).1 ^ 2}).toReal * T (g n).1 ^ s ≤ (2 * R + 2 * κ) ^ s * (ν univ).toReal := by
  have := C.finν
  obtain ⟨A, hA⟩ : ∃ A, A = (g n).1 := ⟨_, rfl⟩
  have c := Z.con n
  have Rp := Z.Rpos
  rw [← hA] at c ⊢
  have t := T_pos A
  obtain ⟨B, hB⟩ : ∃ B, B = {ζ | dl x0 ζ ≤ κ / T A ^ 2} := ⟨_, rfl⟩
  rw [← hB]
  have mB : MeasurableSet B := by rw [hB]; exact (isClosed_le (dl_cont1 x0) continuous_const).measurableSet
  have e1 : act A ⁻¹' (act A⁻¹ ⁻¹' B) = B := by
    ext ζ; rw [mem_preimage, mem_preimage, act_inv_act]
  have e2 := C.cν (g n) (Z.mem n) (act A⁻¹ ⁻¹' B) (act_meas _ mB)
  rw [← hA, e1] at e2
  have cpos : 0 < 2 * R + 2 * κ := by positivity
  have bd : ν B ≤ ENNReal.ofReal ((T A / (2 * R + 2 * κ)) ^ (-s)) * ν univ := by
    rw [e2]
    calc _ ≤ ∫⁻ η in act A⁻¹ ⁻¹' B, ENNReal.ofReal ((T A / (2 * R + 2 * κ)) ^ (-s)) ∂ν := by
          apply setLIntegral_mono measurable_const
          intro η hη
          apply ENNReal.ofReal_le_ofReal
          apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
          have hη' : dl x0 (act A⁻¹ η) ≤ κ / T A ^ 2 := by
            have : act A⁻¹ η ∈ B := hη
            rw [hB] at this; exact this
          have n1 := Q_near A x0 (act A⁻¹ η)
          have n2 := Q_inv' A η
          have q := Q_pos A⁻¹ η
          have n3 : Q A (act A⁻¹ η) * T A ≤ 2 * R + 2 * κ := by
            calc _ ≤ (2 * Q A x0 + 2 * dl x0 (act A⁻¹ η) * T A) * T A := by gcongr
              _ ≤ (2 * Q A x0 + 2 * (κ / T A ^ 2) * T A) * T A := by gcongr
              _ = 2 * (T A * Q A x0) + 2 * κ := by field_simp
              _ ≤ _ := by linarith
          rw [div_le_iff₀ cpos]
          calc T A = Q A⁻¹ η * (Q A (act A⁻¹ η) * T A) := by linear_combination (-T A) * n2
            _ ≤ _ := by gcongr
      _ = ENNReal.ofReal ((T A / (2 * R + 2 * κ)) ^ (-s)) * ν (act A⁻¹ ⁻¹' B) := setLIntegral_const _ _
      _ ≤ _ := by gcongr; exact subset_univ _
  have bd' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) bd
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at bd'
  calc _ ≤ (T A / (2 * R + 2 * κ)) ^ (-s) * (ν univ).toReal * T A ^ s := by gcongr
    _ = _ := by
      rw [Real.div_rpow t.le cpos.le, Real.rpow_neg t.le, Real.rpow_neg cpos.le]
      have : T A ^ s ≠ 0 := (Real.rpow_pos_of_pos t s).ne'
      have : (2 * R + 2 * κ) ^ s ≠ 0 := (Real.rpow_pos_of_pos cpos s).ne'
      field_simp

theorem dct {m : Measure Bd} [IsFiniteMeasure m] {ψ : Bd → Bd} (hψ : Measurable ψ) {A : ℕ → SL(2, ℝ)} {a : Bd}
    (hL : Lim A a) {E : Set Bd} (hE : MeasurableSet E) {ε : ℝ} (he : 0 < ε) (hεE : ∀ η ∈ E, ε ≤ dl a (ψ η)) (σ : ℝ) :
    Tendsto (fun n => (∫⁻ η in E, ENNReal.ofReal ((Q (A n)⁻¹ (ψ η) / T (A n)) ^ (-σ)) ∂m).toReal) atTop
      (𝓝 (∫⁻ η in E, ENNReal.ofReal (dl a (ψ η) ^ (-σ)) ∂m).toReal) := by
  have bd : ∀ x : ℝ, ε / 2 ≤ x → x ≤ 1 → x ^ (-σ) ≤ max 1 ((ε / 2) ^ (-σ)) := by
    intro x h1 h2
    rcases le_total 0 σ with c | c
    · exact (Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)).trans (le_max_right _ _)
    · exact (Real.rpow_le_one (by linarith) h2 (by linarith)).trans (le_max_left _ _)
  have lim : Tendsto (fun n => ∫⁻ η in E, ENNReal.ofReal ((Q (A n)⁻¹ (ψ η) / T (A n)) ^ (-σ)) ∂m) atTop
      (𝓝 (∫⁻ η in E, ENNReal.ofReal (dl a (ψ η) ^ (-σ)) ∂m)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => ENNReal.ofReal (max 1 ((ε / 2) ^ (-σ)))) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun n => ?_
      exact (((((Q_cont _).measurable.comp hψ).div_const _).pow_const _)).ennreal_ofReal
    · filter_upwards [hL (ε / 2) (by linarith)] with n hn
      filter_upwards [ae_restrict_mem hE] with η hη
      apply ENNReal.ofReal_le_ofReal
      have h1 := (abs_lt.1 (hn (ψ η))).1
      have h2 := hεE η hη
      refine bd _ (by linarith) ?_
      rw [div_le_one (T_pos _), ← T_inv]; exact Q_le_T _ _
    · rw [lintegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · filter_upwards [ae_restrict_mem hE] with η hη
      refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
      have h2 := hεE η hη
      have : Tendsto (fun n => Q (A n)⁻¹ (ψ η) / T (A n)) atTop (𝓝 (dl a (ψ η))) := by
        rw [Metric.tendsto_nhds]
        intro δ hδ
        filter_upwards [hL δ hδ] with n hn
        rw [Real.dist_eq]; exact hn _
      exact this.rpow_const (Or.inl (by linarith))
  refine (ENNReal.tendsto_toReal ?_).comp lim
  have : ∫⁻ η in E, ENNReal.ofReal (dl a (ψ η) ^ (-σ)) ∂m ≤ ∫⁻ η in E, ENNReal.ofReal (max 1 ((ε / 2) ^ (-σ))) ∂m := by
    apply setLIntegral_mono measurable_const
    intro η hη
    exact ENNReal.ofReal_le_ofReal (bd _ (by linarith [hεE η hη]) (dl_le_one _ _))
  refine ne_top_of_le_ne_top ?_ this
  rw [setLIntegral_const]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)

/-- rescaling the transformation formula -/
theorem resc {m : Measure Bd} {ψ : Bd → Bd} {A : SL(2, ℝ)} {E F : Set Bd} {σ : ℝ}
    (h : m F = ∫⁻ η in E, ENNReal.ofReal (Q A⁻¹ (ψ η) ^ (-σ)) ∂m) (hψ : Measurable ψ) :
    (∫⁻ η in E, ENNReal.ofReal ((Q A⁻¹ (ψ η) / T A) ^ (-σ)) ∂m).toReal = (m F).toReal * T A ^ σ := by
  have t := T_pos A
  have e : ∀ η, ENNReal.ofReal ((Q A⁻¹ (ψ η) / T A) ^ (-σ))
      = ENNReal.ofReal (T A ^ σ) * ENNReal.ofReal (Q A⁻¹ (ψ η) ^ (-σ)) := by
    intro η
    rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow (Q_pos _ _).le t.le, Real.rpow_neg t.le, div_inv_eq_mul,
      mul_comm]
  simp only [e]
  rw [lintegral_const_mul, ← h, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), mul_comm]
  exact (((Q_cont _).measurable.comp hψ).pow_const _).ennreal_ofReal

/-- strong density point condition -/
def Dens (ν : Measure Bd) (h : Bd → ℝ≥0∞) (ξ : Bd) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ r0 : ℝ, 0 < r0 ∧ ∀ r, 0 < r → r ≤ r0 →
      ∫⁻ η in {η | dl ξ η ≤ r}, ‖(h η).toReal - (h ξ).toReal‖ₑ ∂ν ≤ ε * ν {η | dl ξ η ≤ r}

/-- limit integral on the source -/
noncomputable def II (ν : Measure Bd) (ψ : Bd → Bd) (a : Bd) (s : ℝ) (E : Set Bd) : ℝ :=
  (∫⁻ η in E, ENNReal.ofReal (dl a (ψ η) ^ (-s)) ∂ν).toReal

theorem approx {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) (hs : 0 ≤ s) {x0 a a' R g} (Z : Sq L x0 a a' R g)
    (hd : Dens ν h x0) {E : Set Bd} (hE : MeasurableSet E) {ε : ℝ} (he : 0 < ε) (hεE : ∀ η ∈ E, ε ≤ dl a η) :
    Tendsto (fun n => (μ (act (g n).1 ⁻¹' E)).toReal * T (g n).1 ^ s) atTop (𝓝 ((h x0).toReal * II ν id a s E)) := by
  have := C.finν
  have := C.finμ
  have hy : Tendsto (fun n => (ν (act (g n).1 ⁻¹' E)).toReal * T (g n).1 ^ s) atTop (𝓝 (II ν id a s E)) := by
    have := dct (m := ν) measurable_id Z.l1 hE he hεE s
    refine this.congr fun n => ?_
    exact resc (C.cν (g n) (Z.mem n) E hE) measurable_id
  have hi : ∫⁻ x, h x ∂ν ≠ ⊤ := by
    have : μ univ = ∫⁻ x, h x ∂ν := by rw [C.μeq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← this]; exact measure_ne_top _ _
  have hint : Integrable (fun x => (h x).toReal) ν := integrable_toReal_of_lintegral_ne_top C.hm.aemeasurable hi
  have hfin := ae_lt_top C.hm hi
  have κp : 0 < 2 * R / ε := by have := Z.Rpos; positivity
  have hz : Tendsto (fun n => (μ (act (g n).1 ⁻¹' E)).toReal * T (g n).1 ^ s
      - (h x0).toReal * ((ν (act (g n).1 ⁻¹' E)).toReal * T (g n).1 ^ s)) atTop (𝓝 0) := by
    obtain ⟨K, hK⟩ : ∃ K, K = (2 * R + 2 * (2 * R / ε)) ^ s * (ν univ).toReal := ⟨_, rfl⟩
    have K0 : 0 ≤ K := by have := Z.Rpos; rw [hK]; positivity
    rw [Metric.tendsto_nhds]
    intro δ hδ
    obtain ⟨e1, he1⟩ : ∃ e1, e1 = δ / (2 * (K + 1)) := ⟨_, rfl⟩
    have e1p : 0 < e1 := by rw [he1]; positivity
    obtain ⟨r0, hr0, hr⟩ := hd (ENNReal.ofReal e1) (ENNReal.ofReal_pos.2 e1p)
    have small : Tendsto (fun n => 2 * R / ε / T (g n).1 ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (two_ne_zero)).comp Z.t1)
    filter_upwards [contr Z he, small.eventually (gt_mem_nhds hr0)] with n h1 h2
    have t := T_pos (g n).1
    have sub : act (g n).1 ⁻¹' E ⊆ {ζ | dl x0 ζ ≤ 2 * R / ε / T (g n).1 ^ 2} := fun ζ hζ => h1 ζ (hεE _ hζ)
    have mX : MeasurableSet (act (g n).1 ⁻¹' E) := act_meas _ hE
    have d1 := hr (2 * R / ε / T (g n).1 ^ 2) (by positivity) h2.le
    have b1 := ball_le C hs Z κp n
    rw [← hK] at b1
    obtain ⟨X, hX⟩ : ∃ X, X = act (g n).1 ⁻¹' E := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B, B = {ζ | dl x0 ζ ≤ 2 * R / ε / T (g n).1 ^ 2} := ⟨_, rfl⟩
    rw [← hX, ← hB] at sub
    rw [← hX] at mX ⊢
    rw [← hB] at d1 b1
    have r1 : (μ X).toReal = ∫ η in X, (h η).toReal ∂ν := by
      rw [integral_toReal C.hm.aemeasurable (ae_restrict_of_ae hfin), C.μeq, withDensity_apply _ mX]
    have r2 : (h x0).toReal * (ν X).toReal = ∫ η in X, (h x0).toReal ∂ν := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
    have r3 : ‖(μ X).toReal - (h x0).toReal * (ν X).toReal‖ₑ ≤ ENNReal.ofReal e1 * ν B := by
      rw [r1, r2, ← integral_sub hint.integrableOn (integrable_const _)]
      refine (enorm_integral_le_lintegral_enorm _).trans (le_trans ?_ d1)
      exact lintegral_mono_set sub
    have r4 : |(μ X).toReal - (h x0).toReal * (ν X).toReal| ≤ e1 * (ν B).toReal := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) r3
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal e1p.le, toReal_enorm, Real.norm_eq_abs] at this
    have tp : 0 < T (g n).1 ^ s := Real.rpow_pos_of_pos t s
    rw [Real.dist_eq, sub_zero]
    have : (μ X).toReal * T (g n).1 ^ s - (h x0).toReal * ((ν X).toReal * T (g n).1 ^ s)
      = ((μ X).toReal - (h x0).toReal * (ν X).toReal) * T (g n).1 ^ s := by ring
    rw [this, abs_mul, abs_of_pos tp]
    calc _ ≤ e1 * (ν B).toReal * T (g n).1 ^ s := by gcongr
      _ = e1 * ((ν B).toReal * T (g n).1 ^ s) := by ring
      _ ≤ e1 * K := by gcongr
      _ = δ * (K / (2 * (K + 1))) := by rw [he1]; field_simp
      _ < δ * 1 := by
        gcongr
        rw [div_lt_one (by positivity)]; linarith
      _ = δ := mul_one _
  have := hz.add (hy.const_mul (h x0).toReal)
  rw [zero_add] at this
  exact this.congr fun n => by ring

theorem prop {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) (hs : 0 ≤ s) {x0 a a' R g} (Z : Sq L x0 a a' R g)
    (hd : Dens ν h x0) (h0 : 0 < h x0) (h1 : h x0 < ⊤) {E1 E2 : Set Bd} (hE1 : MeasurableSet E1)
    (hE2 : MeasurableSet E2) {ε : ℝ} (he : 0 < ε)
    (H1 : ∀ η ∈ E1, ε ≤ dl a η ∧ ε ≤ dl a' (f η)) (H2 : ∀ η ∈ E2, ε ≤ dl a η ∧ ε ≤ dl a' (f η)) :
    II ν id a s E1 * II μ f a' s' E2 = II ν id a s E2 * II μ f a' s' E1 := by
  have := C.finμ
  have a1 := approx C hs Z hd hE1 he (fun η hη => (H1 η hη).1)
  have a2 := approx C hs Z hd hE2 he (fun η hη => (H2 η hη).1)
  have b1 := dct (m := μ) C.fm Z.l2 hE1 he (fun η hη => (H1 η hη).2) s'
  have b2 := dct (m := μ) C.fm Z.l2 hE2 he (fun η hη => (H2 η hη).2) s'
  have c1 := a1.mul b2
  have c2 := a2.mul b1
  have e : ∀ n, (μ (act (g n).1 ⁻¹' E1)).toReal * T (g n).1 ^ s *
      (∫⁻ η in E2, ENNReal.ofReal ((Q (g n).2⁻¹ (f η) / T (g n).2) ^ (-s')) ∂μ).toReal =
      (μ (act (g n).1 ⁻¹' E2)).toReal * T (g n).1 ^ s *
      (∫⁻ η in E1, ENNReal.ofReal ((Q (g n).2⁻¹ (f η) / T (g n).2) ^ (-s')) ∂μ).toReal := by
    intro n
    rw [resc (C.cμ (g n) (Z.mem n) E1 hE1) C.fm, resc (C.cμ (g n) (Z.mem n) E2 hE2) C.fm]; ring
  have := tendsto_nhds_unique (c1.congr e) c2
  have hp : 0 < (h x0).toReal := ENNReal.toReal_pos h0.ne' h1.ne
  have k : (h x0).toReal * (II ν id a s E1 * II μ f a' s' E2) = (h x0).toReal * (II ν id a s E2 * II μ f a' s' E1) := by
    unfold II at this ⊢; linarith
  exact mul_left_cancel₀ hp.ne' k

theorem pos_gen {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) {x0 a a' R g} (Z : Sq L x0 a a' R g)
    {m : Measure Bd} [IsFiniteMeasure m] (hm : ν ≪ m) {ψ : Bd → Bd} (hψ : Measurable ψ) (ψc : ContinuousOn ψ S)
    (ψi : InjOn ψ S) (pr : SL(2, ℝ) × SL(2, ℝ) →* SL(2, ℝ)) {σ : ℝ}
    (hf : ∀ g ∈ L, ∀ E, MeasurableSet E → m (act g.1 ⁻¹' E) = ∫⁻ η in E, ENNReal.ofReal (Q (pr g)⁻¹ (ψ η) ^ (-σ)) ∂m)
    {b : Bd} (hl : Lim (fun n => pr (g n)) b) (ht : Tendsto (fun n => T (pr (g n))) atTop atTop) : 0 < σ := by
  by_contra hσ
  push Not at hσ
  obtain ⟨y, hyS, hy⟩ := C.ex ({a} ∪ (S ∩ ψ ⁻¹' {b})) ((finite_singleton _).union
    (Set.Subsingleton.finite fun u hu v hv => ψi hu.1 hv.1 (hu.2.trans hv.2.symm)))
  have y1 : a ≠ y := fun e => hy (Or.inl e.symm)
  have y2 : b ≠ ψ y := fun e => hy (Or.inr ⟨hyS, e.symm⟩)
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (dl a y) (dl b (ψ y)) / 2 := ⟨_, rfl⟩
  have mp : 0 < min (dl a y) (dl b (ψ y)) := lt_min (dl_pos y1) (dl_pos y2)
  have he : 0 < ε := by rw [hε]; linarith
  have l1 : ε < dl a y := by have := min_le_left (dl a y) (dl b (ψ y)); rw [hε]; linarith
  have l2 : ε < dl b (ψ y) := by have := min_le_right (dl a y) (dl b (ψ y)); rw [hε]; linarith
  obtain ⟨E, hE⟩ : ∃ E, E = {η | ε ≤ dl a η} ∩ {η | ε ≤ dl b (ψ η)} := ⟨_, rfl⟩
  have mE : MeasurableSet E := by
    rw [hE]
    exact (measurableSet_le measurable_const (dl_cont1 a).measurable).inter
      (measurableSet_le measurable_const ((dl_cont1 b).measurable.comp hψ))
  have pE : m E ≠ 0 := by
    intro z
    have z' := hm z
    have n1 : ∀ᶠ η in 𝓝[S] y, η ∈ E := by
      have c1 : ContinuousWithinAt (fun η => dl a η) S y := (dl_cont1 a).continuousWithinAt
      have c2 : ContinuousWithinAt (fun η => dl b (ψ η)) S y := (dl_cont1 b).continuousAt.comp_continuousWithinAt (ψc y hyS)
      filter_upwards [c1.eventually (lt_mem_nhds l1), c2.eventually (lt_mem_nhds l2)] with η u v
      rw [hE]; exact ⟨u.le, v.le⟩
    rw [eventually_nhdsWithin_iff] at n1
    have := C.supp y hyS _ n1
    have le : ν {x | x ∈ S → x ∈ E} ≤ ν E + ν Sᶜ := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro x hx
      by_cases c : x ∈ S
      · exact Or.inl (hx c)
      · exact Or.inr c
    rw [z', C.null, add_zero] at le
    exact absurd le (not_le.2 this)
  have key : ∀ k ∈ L, m E ≤ m {act k.1⁻¹ x0} := by
    intro k hk
    let W : ℕ → Set Bd := fun j => {ζ | dl x0 (act k.1 ζ) ≤ 1 / ((j : ℝ) + 1)}
    have mW : ∀ j, MeasurableSet (W j) := fun j =>
      (isClosed_le ((dl_cont1 x0).comp (act_cont k.1)) continuous_const).measurableSet
    have aW : Antitone W := by
      intro i j hij ζ hζ
      have h1 : dl x0 (act k.1 ζ) ≤ 1 / ((j : ℝ) + 1) := hζ
      have h2 : (i : ℝ) ≤ j := by exact_mod_cast hij
      have h3 : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) := by gcongr
      exact h1.trans h3
    have iW : ⋂ j, W j = {act k.1⁻¹ x0} := by
      ext ζ
      rw [mem_iInter, mem_singleton_iff]
      constructor
      · intro H
        have : dl x0 (act k.1 ζ) ≤ 0 :=
          ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat (fun j => H j)
        have := (dl_eq_zero _ _).1 (le_antisymm this (dl_nonneg _ _))
        rw [this, act_inv_act]
      · intro H j
        show dl x0 (act k.1 ζ) ≤ 1 / ((j : ℝ) + 1)
        rw [H, act_act_inv, (dl_eq_zero _ _).2 rfl]; positivity
    have tend := tendsto_measure_iInter_atTop (μ := m) (fun j => (mW j).nullMeasurableSet) aW ⟨0, measure_ne_top _ _⟩
    rw [iW] at tend
    refine ge_of_tendsto' tend fun j => ?_
    have small : Tendsto (fun n => 2 * R / ε / T (g n).1 ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (two_ne_zero)).comp Z.t1)
    have jp : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    obtain ⟨n, h1, h2, h3, h4⟩ := ((contr Z he).and ((small.eventually (gt_mem_nhds jp)).and
      ((hl (ε / 2) (by linarith)).and (ht.eventually (eventually_ge_atTop (2 * T (pr k) / ε)))))).exists
    have mem := L.mul_mem (Z.mem n) hk
    have f1 := hf _ mem E mE
    have sub : act (g n * k).1 ⁻¹' E ⊆ W j := by
      intro ζ hζ
      have e : act (g n * k).1 ζ = act (g n).1 (act k.1 ζ) := act_mul _ _ _
      have hζ' : act (g n).1 (act k.1 ζ) ∈ E := by rw [← e]; exact hζ
      rw [hE] at hζ'
      exact (h1 _ hζ'.1).trans h2.le
    refine le_trans ?_ (measure_mono sub)
    show m E ≤ m (act (g n * k).1 ⁻¹' E)
    rw [f1]
    calc m E = ∫⁻ η in E, 1 ∂m := by rw [setLIntegral_one]
      _ ≤ _ := by
        apply setLIntegral_mono_ae'  mE
        refine Eventually.of_forall fun η hη => ?_
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        apply Real.one_le_rpow _ (by linarith)
        rw [map_mul, mul_inv_rev, Q_mul]
        rw [hE] at hη
        have u1 := (abs_lt.1 (h3 (ψ η))).1
        have u2 : ε ≤ dl b (ψ η) := hη.2
        have t := T_pos (pr (g n))
        have t' := T_pos (pr k)
        have u3 : ε / 2 * T (pr (g n)) ≤ Q (pr (g n))⁻¹ (ψ η) := by
          rw [← le_div_iff₀ t]; linarith
        have u4 := one_le_QT (pr k)⁻¹ (act (pr (g n))⁻¹ (ψ η))
        rw [T_inv] at u4
        have u5 : T (pr k) ≤ ε / 2 * T (pr (g n)) := by
          rw [div_le_iff₀ he] at h4; linarith
        have q := Q_pos (pr k)⁻¹ (act (pr (g n))⁻¹ (ψ η))
        calc 1 ≤ _ := u4
          _ ≤ _ := by gcongr; exact u5.trans u3
  have fin := Measure.finite_const_le_meas_of_disjoint_iUnion m (pos_iff_ne_zero.2 pE) (As := fun p : Bd => ({p} : Set Bd))
    (fun p => measurableSet_singleton p) (fun p q hpq => disjoint_singleton.2 hpq) (measure_ne_top _ _)
  obtain ⟨k, hk, hk'⟩ := C.orb x0 _ fin
  refine hk' ?_
  have := key k⁻¹ (L.inv_mem hk)
  have e : (k⁻¹).1⁻¹ = k.1 := inv_inv _
  rw [e] at this
  exact this

theorem small_id {ν : Measure Bd} {a : Bd} {s : ℝ} {E : Set Bd} :
    II ν id a s E = (∫⁻ η in E, ENNReal.ofReal (dl a η ^ (-s)) ∂ν).toReal := rfl

theorem star {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) (hs : 0 ≤ s) {x0 a a' R g} (Z : Sq L x0 a a' R g)
    (hd : Dens ν h x0) (h0 : 0 < h x0) (h1 : h x0 < ⊤) {k : SL(2, ℝ) × SL(2, ℝ)} (hk : k ∈ L) {y : Bd} (hy : y ∈ S)
    (n1 : a ≠ y) (n2 : a ≠ act k.1 y) (n3 : a' ≠ f y) (n4 : a' ≠ f (act k.1 y)) :
    dl a (act k.1 y) ^ (-s) * Q k.1 y ^ (-s) * dl a' (f y) ^ (-s') =
      dl a' (f (act k.1 y)) ^ (-s') * Q k.2 (f y) ^ (-s') * dl a y ^ (-s) := by
  have := C.finν
  have := C.finμ
  have μn : μ Sᶜ = 0 := by rw [C.μeq]; exact withDensity_absolutelyContinuous _ _ C.null
  obtain ⟨z, hz⟩ : ∃ z, z = act k.1 y := ⟨_, rfl⟩
  have hzS : z ∈ S := by rw [hz]; exact C.inv k hk y hy
  rw [← hz] at n2 n4 ⊢
  let E1 : ℝ → Set Bd := fun r => {η | dl y η < r} ∩ S
  let E2 : ℝ → Set Bd := fun r => act k.1⁻¹ ⁻¹' (E1 r)
  have m1 : ∀ r, MeasurableSet (E1 r) := fun r =>
    (isOpen_lt (dl_cont1 y) continuous_const).measurableSet.inter C.closed.measurableSet
  have m2 : ∀ r, MeasurableSet (E2 r) := fun r => act_meas _ (m1 r)
  have s1 : ∀ r, E1 r ⊆ S := fun r η hη => hη.2
  have s2 : ∀ r, E2 r ⊆ S := by
    intro r η hη
    have := C.inv k hk _ (s1 r hη)
    rwa [act_act_inv] at this
  have u1 : ∀ U ∈ 𝓝 y, ∀ᶠ r in 𝓝[>] (0 : ℝ), E1 r ⊆ U := by
    intro U hU
    obtain ⟨r0, hr0, hb⟩ := nhds_ball y hU
    filter_upwards [Ioo_mem_nhdsGT hr0] with r hr η hη
    exact hb (show dl y η < r0 from lt_trans hη.1 hr.2)
  have u2 : ∀ U ∈ 𝓝 z, ∀ᶠ r in 𝓝[>] (0 : ℝ), E2 r ⊆ U := by
    intro U hU
    have : act k.1 ⁻¹' U ∈ 𝓝 y := (act_cont k.1).continuousAt (by rw [← hz]; exact hU)
    filter_upwards [u1 _ this] with r hr η hη
    have := hr hη
    rwa [mem_preimage, act_act_inv] at this
  have pos : ∀ x ∈ S, ∀ V ∈ 𝓝 x, ν (V ∩ S) ≠ 0 := by
    intro x hx V hV h
    have h2 := C.supp x hx V hV
    have : ν V ≤ ν (V ∩ S) + ν Sᶜ := by
      refine (measure_mono ?_).trans (measure_union_le _ _)
      intro t ht
      by_cases c : t ∈ S
      · exact Or.inl ⟨ht, c⟩
      · exact Or.inr c
    rw [h, C.null, add_zero] at this
    exact absurd this (not_le.2 h2)
  have p1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (E1 r) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact pos y hy _ (ball_nhds y hr)
  have p2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ν (E2 r) ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin] with r hr h
    have V : act k.1⁻¹ ⁻¹' {η | dl y η < r} ∈ 𝓝 z := by
      refine (act_cont k.1⁻¹).continuousAt ?_
      rw [hz, act_inv_act]; exact ball_nhds y hr
    refine pos z hzS _ V (measure_mono_null ?_ h)
    intro η hη
    exact ⟨hη.1, C.inv k⁻¹ (L.inv_mem hk) η hη.2⟩
  have q1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (E1 r) ≠ 0 := p1.mono fun r hr h => hr (C.ac h)
  have q2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (E2 r) ≠ 0 := p2.mono fun r hr h => hr (C.ac h)
  have c1 : ∀ x, ContinuousWithinAt (fun η => dl a η) S x := fun x => (dl_cont1 a).continuousWithinAt
  have c2 : ∀ x ∈ S, ContinuousWithinAt (fun η => dl a' (f η)) S x := fun x hx =>
    (dl_cont1 a').continuousAt.comp_continuousWithinAt (C.fc x hx)
  have t1 := avg μn u1 m1 q1 (φ := fun η => dl a' (f η) ^ (-s')) (Real.rpow_pos_of_pos (dl_pos n3) _)
    ((c2 y hy).rpow_const (Or.inl (dl_pos n3).ne'))
  have t2 := avg C.null u2 m2 p2 (φ := fun η => dl a η ^ (-s)) (Real.rpow_pos_of_pos (dl_pos n2) _)
    ((c1 z).rpow_const (Or.inl (dl_pos n2).ne'))
  have t3 := avg μn u2 m2 q2 (φ := fun η => dl a' (f η) ^ (-s')) (Real.rpow_pos_of_pos (dl_pos n4) _)
    ((c2 z hzS).rpow_const (Or.inl (dl_pos n4).ne'))
  have t4 := avg C.null u1 m1 p1 (φ := fun η => dl a η ^ (-s)) (Real.rpow_pos_of_pos (dl_pos n1) _)
    ((c1 y).rpow_const (Or.inl (dl_pos n1).ne'))
  have t5 := avg μn u1 m1 q1 (φ := fun η => Q k.2 (f η) ^ (-s')) (Real.rpow_pos_of_pos (Q_pos _ _) _)
    (((Q_cont k.2).continuousAt.comp_continuousWithinAt (C.fc y hy)).rpow_const (Or.inl (Q_pos _ _).ne'))
  have t6 := avg C.null u1 m1 p1 (φ := fun η => Q k.1 η ^ (-s)) (Real.rpow_pos_of_pos (Q_pos _ _) _)
    ((Q_cont k.1).continuousWithinAt.rpow_const (Or.inl (Q_pos _ _).ne'))
  have e5 : ∀ r, (∫⁻ η in E1 r, ENNReal.ofReal (Q k.2 (f η) ^ (-s')) ∂μ) = μ (E2 r) := by
    intro r
    have := C.cμ k⁻¹ (L.inv_mem hk) (E1 r) (m1 r)
    have e : (k⁻¹).2⁻¹ = k.2 := inv_inv _
    rw [e] at this
    exact this.symm
  have e6 : ∀ r, (∫⁻ η in E1 r, ENNReal.ofReal (Q k.1 η ^ (-s)) ∂ν) = ν (E2 r) := by
    intro r
    have := C.cν k⁻¹ (L.inv_mem hk) (E1 r) (m1 r)
    have e : (k⁻¹).1⁻¹ = k.1 := inv_inv _
    rw [e] at this
    exact this.symm
  simp only [e5] at t5
  simp only [e6] at t6
  have P1 : ∃ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ η ∈ E1 r, ε ≤ dl a η ∧ ε ≤ dl a' (f η) := by
    have mp : 0 < min (dl a y) (dl a' (f y)) := lt_min (dl_pos n1) (dl_pos n3)
    refine ⟨min (dl a y) (dl a' (f y)) / 2, by linarith, ?_⟩
    have l1 : min (dl a y) (dl a' (f y)) / 2 < dl a y := by linarith [min_le_left (dl a y) (dl a' (f y))]
    have l2 : min (dl a y) (dl a' (f y)) / 2 < dl a' (f y) := by linarith [min_le_right (dl a y) (dl a' (f y))]
    have := ((c1 y).eventually (lt_mem_nhds l1)).and ((c2 y hy).eventually (lt_mem_nhds l2))
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [u1 _ this] with r hr η hη
    have := hr hη (s1 r hη)
    exact ⟨this.1.le, this.2.le⟩
  have P2 : ∃ ε > 0, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ η ∈ E2 r, ε ≤ dl a η ∧ ε ≤ dl a' (f η) := by
    have mp : 0 < min (dl a z) (dl a' (f z)) := lt_min (dl_pos n2) (dl_pos n4)
    refine ⟨min (dl a z) (dl a' (f z)) / 2, by linarith, ?_⟩
    have l1 : min (dl a z) (dl a' (f z)) / 2 < dl a z := by linarith [min_le_left (dl a z) (dl a' (f z))]
    have l2 : min (dl a z) (dl a' (f z)) / 2 < dl a' (f z) := by linarith [min_le_right (dl a z) (dl a' (f z))]
    have := ((c1 z).eventually (lt_mem_nhds l1)).and ((c2 z hzS).eventually (lt_mem_nhds l2))
    rw [eventually_nhdsWithin_iff] at this
    filter_upwards [u2 _ this] with r hr η hη
    have := hr hη (s2 r hη)
    exact ⟨this.1.le, this.2.le⟩
  obtain ⟨ε1, he1, P1⟩ := P1
  obtain ⟨ε2, he2, P2⟩ := P2
  have l := (t2.mul t6).mul t1
  have r := (t3.mul t5).mul t4
  refine tendsto_nhds_unique (l.congr' ?_) r
  filter_upwards [P1, P2, p1, p2, q1, q2] with r w1 w2 v1 v2 v3 v4
  have pp := prop C hs Z hd h0 h1 (m1 r) (m2 r) (lt_min he1 he2)
    (fun η hη => ⟨(min_le_left _ _).trans (w1 η hη).1, (min_le_left _ _).trans (w1 η hη).2⟩)
    (fun η hη => ⟨(min_le_right _ _).trans (w2 η hη).1, (min_le_right _ _).trans (w2 η hη).2⟩)
  rw [small_id, small_id] at pp
  unfold II at pp
  have v1' : (ν (E1 r)).toReal ≠ 0 := (ENNReal.toReal_pos v1 (measure_ne_top _ _)).ne'
  have v2' : (ν (E2 r)).toReal ≠ 0 := (ENNReal.toReal_pos v2 (measure_ne_top _ _)).ne'
  have v3' : (μ (E1 r)).toReal ≠ 0 := (ENNReal.toReal_pos v3 (measure_ne_top _ _)).ne'
  have v4' : (μ (E2 r)).toReal ≠ 0 := (ENNReal.toReal_pos v4 (measure_ne_top _ _)).ne'
  field_simp
  linarith

/-- a boundary map sends the limit of `A n` to the limit of `B n` -/
theorem limpt {L : Subgroup (SL(2, ℝ) × SL(2, ℝ))} {f : Bd → Bd} {S : Set Bd} (closed : IsClosed S)
    (fc : ContinuousOn f S) (fi : InjOn f S) (inv : ∀ g ∈ L, ∀ ξ ∈ S, act g.1 ξ ∈ S)
    (eqv : ∀ g ∈ L, ∀ ξ ∈ S, f (act g.1 ξ) = act g.2 (f ξ))
    (ex : ∀ F : Set Bd, F.Finite → ∃ ξ ∈ S, ξ ∉ F)
    {g : ℕ → SL(2, ℝ) × SL(2, ℝ)} (mem : ∀ n, g n ∈ L)
    (t1 : Tendsto (fun n => T (g n).1) atTop atTop) (t2 : Tendsto (fun n => T (g n).2) atTop atTop)
    {a a' : Bd} (l1 : Lim (fun n => (g n).1) a) (l2 : Lim (fun n => (g n).2) a') : a ∈ S ∧ f a = a' := by
  obtain ⟨y1, h1, -⟩ := ex ∅ finite_empty
  obtain ⟨y2, h2, h2'⟩ := ex {y1} (finite_singleton _)
  obtain ⟨y3, h3, h3'⟩ := ex ({y1} ∪ {y2}) ((finite_singleton _).union (finite_singleton _))
  have n12 : y1 ≠ y2 := fun e => h2' e.symm
  have n13 : y1 ≠ y3 := fun e => h3' (Or.inl e.symm)
  have n23 : y2 ≠ y3 := fun e => h3' (Or.inr e.symm)
  have d12 := dl_pos n12
  have d13 := dl_pos n13
  have d23 := dl_pos n23
  have d12' := dl_pos (fun e => n12 (fi h1 h2 e))
  have d13' := dl_pos (fun e => n13 (fi h1 h3 e))
  have d23' := dl_pos (fun e => n23 (fi h2 h3 e))
  obtain ⟨c, hc⟩ : ∃ c, c = min (min (dl y1 y2) (min (dl y1 y3) (dl y2 y3)))
    (min (dl (f y1) (f y2)) (min (dl (f y1) (f y3)) (dl (f y2) (f y3)))) := ⟨_, rfl⟩
  have cp : 0 < c := by rw [hc]; exact lt_min (lt_min d12 (lt_min d13 d23)) (lt_min d12' (lt_min d13' d23'))
  have b1 : c ≤ dl y1 y2 := by rw [hc]; exact (min_le_left _ _).trans (min_le_left _ _)
  have b2 : c ≤ dl y1 y3 := by rw [hc]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3 : c ≤ dl y2 y3 := by rw [hc]; exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have b1' : c ≤ dl (f y1) (f y2) := by rw [hc]; exact (min_le_right _ _).trans (min_le_left _ _)
  have b2' : c ≤ dl (f y1) (f y3) := by rw [hc]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have b3' : c ≤ dl (f y2) (f y3) := by rw [hc]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have two : ∀ (A : SL(2, ℝ)) (ξ η : Bd), c ≤ dl ξ η → c / 4 * T A ≤ Q A ξ ∨ c / 4 * T A ≤ Q A η := by
    intro A ξ η hh
    by_contra hcon
    push Not at hcon
    have := T_dl A ξ η
    have t := T_pos A
    have : T A * c ≤ T A * dl ξ η := by gcongr
    linarith [hcon.1, hcon.2]
  have near : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ z ∈ S, dl a z < δ ∧ dl a' (f z) < δ := by
    intro δ hδ
    have big : ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ 8 / (c * δ) ≤ x := (eventually_ge_atTop 2).and (eventually_ge_atTop _)
    filter_upwards [l1 (δ / 2) (by linarith), l2 (δ / 2) (by linarith), t1.eventually big, t2.eventually big] with n e1 e2 e3 e4
    have good : ∀ (A : SL(2, ℝ)) (ξ b : Bd), (2 ≤ T A ∧ 8 / (c * δ) ≤ T A) → c / 4 * T A ≤ Q A ξ →
        (∀ η, |Q A⁻¹ η / T A - dl b η| < δ / 2) → dl b (act A ξ) < δ := by
      intro A ξ b hA hQ hl
      have h1 := (abs_lt.1 (hl (act A ξ))).1
      have t := T_pos A
      have q := Q_inv A ξ
      have qp := Q_pos A ξ
      have qp' := Q_pos A⁻¹ (act A ξ)
      have : Q A⁻¹ (act A ξ) / T A ≤ δ / 2 := by
        rw [div_le_iff₀ t]
        have h3 : Q A⁻¹ (act A ξ) * (c / 4 * T A) ≤ 1 := by rw [← q]; gcongr
        have h4 : 8 ≤ T A * (c * δ) := by
          have := hA.2; rwa [div_le_iff₀ (by positivity)] at this
        have h5 : Q A⁻¹ (act A ξ) * (c / 4 * T A) * 1 ≤ 1 * (T A * (c * δ) / 8) := by
          apply mul_le_mul h3 (by linarith) (by norm_num) (by norm_num)
        have h6 : (c / 4 * T A) * Q A⁻¹ (act A ξ) ≤ (c / 4 * T A) * (δ / 2) := by linarith
        have h7 : Q A⁻¹ (act A ξ) ≤ δ / 2 := le_of_mul_le_mul_left h6 (by positivity)
        have h8 : δ / 2 * 1 ≤ δ / 2 * T A := by gcongr; linarith [hA.1]
        linarith
      linarith
    have fin : ∀ y ∈ S, c / 4 * T (g n).1 ≤ Q (g n).1 y → c / 4 * T (g n).2 ≤ Q (g n).2 (f y) →
        ∃ z ∈ S, dl a z < δ ∧ dl a' (f z) < δ := by
      intro y hy q1 q2
      refine ⟨act (g n).1 y, inv _ (mem n) y hy, good _ _ _ e3 q1 e1, ?_⟩
      rw [eqv _ (mem n) y hy]; exact good _ _ _ e4 q2 e2
    rcases two (g n).1 y1 y2 b1 with A1 | A2
    · rcases two (g n).2 (f y1) (f y2) b1' with B1 | B2
      · exact fin y1 h1 A1 B1
      rcases two (g n).1 y2 y3 b3 with A2 | A3
      · exact fin y2 h2 A2 B2
      rcases two (g n).2 (f y1) (f y3) b2' with B1 | B3
      · exact fin y1 h1 A1 B1
      · exact fin y3 h3 A3 B3
    · rcases two (g n).2 (f y1) (f y2) b1' with B1 | B2
      · rcases two (g n).1 y1 y3 b2 with A1 | A3
        · exact fin y1 h1 A1 B1
        rcases two (g n).2 (f y2) (f y3) b3' with B2 | B3
        · exact fin y2 h2 A2 B2
        · exact fin y3 h3 A3 B3
      · exact fin y2 h2 A2 B2
  have aS : a ∈ S := by
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨r, hr, hb⟩ := nhds_ball a hU
    obtain ⟨n, z, hz, h1, -⟩ := (near r hr).exists
    exact ⟨z, hb h1, hz⟩
  refine ⟨aS, ?_⟩
  by_contra hne
  have dp := dl_pos (Ne.symm hne)
  have c2 : ContinuousWithinAt (fun η => dl a' (f η)) S a := (dl_cont1 a').continuousAt.comp_continuousWithinAt (fc a aS)
  have := c2.eventually (lt_mem_nhds (half_lt_self dp))
  rw [eventually_nhdsWithin_iff] at this
  obtain ⟨r, hr, hb⟩ := nhds_ball a this
  obtain ⟨n, z, hz, h1, h2⟩ := (near (min r (dl a' (f a) / 2)) (lt_min hr (by linarith))).exists
  have h3 := hb (show dl a z < r from lt_of_lt_of_le h1 (min_le_left _ _)) hz
  have h4 := lt_of_lt_of_le h2 (min_le_right _ _)
  linarith

/-- log of the squared chordal distance -/
noncomputable def lg (x y : Bd) : ℝ := Real.log (dl x y)
theorem lg_comm (x y : Bd) : lg x y = lg y x := by unfold lg; rw [dl_comm]
theorem lg_act (A : SL(2, ℝ)) {x y : Bd} (h : x ≠ y) :
    lg (act A x) (act A y) = lg x y - Real.log (Q A x) - Real.log (Q A y) := by
  have h1 := dl_act A x y
  have h2 : act A x ≠ act A y := fun e => h (by rw [← act_inv_act A x, e, act_inv_act])
  unfold lg
  rw [← h1, Real.log_mul (dl_pos h2).ne' (mul_ne_zero (Q_pos _ _).ne' (Q_pos _ _).ne'),
    Real.log_mul (Q_pos _ _).ne' (Q_pos _ _).ne']
  ring
/-- log cross ratio -/
noncomputable def cr (x1 x2 y z : Bd) : ℝ := lg x1 y + lg x2 z - lg x2 y - lg x1 z

theorem act_ne (A : SL(2, ℝ)) {x y : Bd} (h : x ≠ y) : act A x ≠ act A y :=
  fun e => h (by rw [← act_inv_act A x, e, act_inv_act])

theorem cr_act (A : SL(2, ℝ)) {x1 x2 y z : Bd} (h1 : x1 ≠ y) (h2 : x2 ≠ z) (h3 : x2 ≠ y) (h4 : x1 ≠ z) :
    cr (act A x1) (act A x2) (act A y) (act A z) = cr x1 x2 y z := by
  unfold cr; rw [lg_act A h1, lg_act A h2, lg_act A h3, lg_act A h4]; ring

theorem cr_base {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) (hs : 0 ≤ s) {x0 a a' R g} (Z : Sq L x0 a a' R g)
    (hd : Dens ν h x0) (h0 : 0 < h x0) (h1 : h x0 < ⊤) (ha : a ∈ S) (hfa : f a = a')
    {k : SL(2, ℝ) × SL(2, ℝ)} (hk : k ∈ L) {y z : Bd} (hy : y ∈ S) (hz : z ∈ S)
    (n1 : a ≠ y) (n2 : act k.1 a ≠ z) (n3 : act k.1 a ≠ y) (n4 : a ≠ z) :
    s * cr a (act k.1 a) y z = s' * cr (f a) (f (act k.1 a)) (f y) (f z) := by
  obtain ⟨w, hw⟩ : ∃ w, w = act k.1 a := ⟨_, rfl⟩
  have hwS : w ∈ S := by rw [hw]; exact C.inv k hk a ha
  rw [← hw] at n2 n3 ⊢
  have hk' := L.inv_mem hk
  have aw : act (k⁻¹).1 w = a := by rw [hw]; exact act_inv_act _ _
  have key : ∀ η ∈ S, a ≠ η → w ≠ η → s * (lg w η - lg a η) - s' * (lg (f w) (f η) - lg (f a) (f η))
      = s * Real.log (Q (k⁻¹).1 w) - s' * Real.log (Q (k⁻¹).2 (f w)) := by
    intro η hη e1 e2
    have hηS := C.inv _ hk' η hη
    have e3 : a ≠ act (k⁻¹).1 η := by rw [← aw]; exact act_ne _ e2
    have f1 : f a ≠ f η := fun e => e1 (C.fi ha hη e)
    have f2 : f w ≠ f η := fun e => e2 (C.fi hwS hη e)
    have f3 : f a ≠ f (act (k⁻¹).1 η) := fun e => e3 (C.fi ha hηS e)
    have S1 := star C hs Z hd h0 h1 hk' hη e1 e3 (by rw [← hfa]; exact f1) (by rw [← hfa]; exact f3)
    rw [← hfa] at S1
    have p1 := dl_pos e3
    have p2 := Q_pos (k⁻¹).1 η
    have p3 := dl_pos f1
    have p4 := dl_pos f3
    have p5 := Q_pos (k⁻¹).2 (f η)
    have p6 := dl_pos e1
    have S2 := congrArg Real.log S1
    have r : ∀ (x t : ℝ), 0 < x → x ^ t ≠ 0 := fun x t hx => (Real.rpow_pos_of_pos hx t).ne'
    rw [Real.log_mul (mul_ne_zero (r _ _ p1) (r _ _ p2)) (r _ _ p3), Real.log_mul (r _ _ p1) (r _ _ p2),
      Real.log_mul (mul_ne_zero (r _ _ p4) (r _ _ p5)) (r _ _ p6), Real.log_mul (r _ _ p4) (r _ _ p5),
      Real.log_rpow p1, Real.log_rpow p2, Real.log_rpow p3, Real.log_rpow p4, Real.log_rpow p5, Real.log_rpow p6] at S2
    have l1 := lg_act (k⁻¹).1 e2
    rw [aw] at l1
    have l2 := lg_act (k⁻¹).2 f2
    rw [← C.eqv _ hk' w hwS, ← C.eqv _ hk' η hη, aw] at l2
    unfold lg at l1 l2 ⊢
    rw [l1, l2] at S2
    linarith
  have K1 := key y hy n1 n3
  have K2 := key z hz n4 n2
  unfold cr
  linarith

theorem cr_gen {L f S ν μ s s' h} (C : Core L f S ν μ s s' h) (hs : 0 ≤ s) {x0 a a' R g} (Z : Sq L x0 a a' R g)
    (hd : Dens ν h x0) (h0 : 0 < h x0) (h1 : h x0 < ⊤) (ha : a ∈ S) (hfa : f a = a')
    {k l : SL(2, ℝ) × SL(2, ℝ)} (hk : k ∈ L) (hl : l ∈ L) {y z : Bd} (hy : y ∈ S) (hz : z ∈ S)
    (n1 : act k.1 a ≠ y) (n2 : act l.1 a ≠ z) (n3 : act l.1 a ≠ y) (n4 : act k.1 a ≠ z) :
    s * cr (act k.1 a) (act l.1 a) y z = s' * cr (f (act k.1 a)) (f (act l.1 a)) (f y) (f z) := by
  have hk' := L.inv_mem hk
  have m := L.mul_mem hk' hl
  have e1 : act k.1⁻¹ (act k.1 a) = a := act_inv_act _ _
  have e2 : act k.1⁻¹ (act l.1 a) = act (k⁻¹ * l).1 a := (act_mul _ _ _).symm
  have hy' : act k.1⁻¹ y ∈ S := C.inv _ hk' y hy
  have hz' : act k.1⁻¹ z ∈ S := C.inv _ hk' z hz
  have ka := C.inv _ hk a ha
  have la := C.inv _ hl a ha
  have B := cr_base C hs Z hd h0 h1 ha hfa m hy' hz' (by have := act_ne k.1⁻¹ n1; rwa [e1] at this)
    (by have := act_ne k.1⁻¹ n2; rwa [e2] at this) (by have := act_ne k.1⁻¹ n3; rwa [e2] at this)
    (by have := act_ne k.1⁻¹ n4; rwa [e1] at this)
  have c1 := cr_act k.1⁻¹ n1 n2 n3 n4
  rw [e1, e2] at c1
  have c2 := cr_act k.2⁻¹ (fun e => n1 (C.fi ka hy e)) (fun e => n2 (C.fi la hz e))
    (fun e => n3 (C.fi la hy e)) (fun e => n4 (C.fi ka hz e))
  have q : ∀ ξ ∈ S, act k.2⁻¹ (f ξ) = f (act k.1⁻¹ ξ) := fun ξ hξ => (C.eqv _ hk' ξ hξ).symm
  rw [q _ ka, q _ la, q _ hy, q _ hz, e1, e2] at c2
  rw [← c1, ← c2]; exact B

theorem t_aux {p q r p' q' r' t : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (hp' : 0 < p') (hq' : 0 < q')
    (hr' : 0 < r') (ht : 0 < t) (h1 : Real.log q' - Real.log p' = t * (Real.log q - Real.log p))
    (h2 : Real.log r' - Real.log p' = t * (Real.log r - Real.log p)) (h : p = q + r)
    (h' : p' = q' + r' ∨ q' = p' + r' ∨ r' = p' + q') : t = 1 := by
  have lq : Real.log q < Real.log p := Real.log_lt_log hq (by linarith)
  have lr : Real.log r < Real.log p := Real.log_lt_log hr (by linarith)
  have lq' : Real.log q' < Real.log p' := by nlinarith
  have lr' : Real.log r' < Real.log p' := by nlinarith
  have mq := (Real.log_lt_log_iff hq' hp').1 lq'
  have mr := (Real.log_lt_log_iff hr' hp').1 lr'
  have h'' : p' = q' + r' := by
    rcases h' with h | h | h
    · exact h
    · linarith
    · linarith
  have u1 : q' / p' = (q / p) ^ t := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div hq.ne' hp.ne', mul_comm, ← h1,
      ← Real.log_div hq'.ne' hp'.ne', Real.exp_log (by positivity)]
  have u2 : r' / p' = (r / p) ^ t := by
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div hr.ne' hp.ne', mul_comm, ← h2,
      ← Real.log_div hr'.ne' hp'.ne', Real.exp_log (by positivity)]
  have s1 : q / p + r / p = 1 := by rw [← add_div, ← h]; exact div_self hp.ne'
  have s2 : (q / p) ^ t + (r / p) ^ t = 1 := by rw [← u1, ← u2, ← add_div, ← h'']; exact div_self hp'.ne'
  have a1 : 0 < q / p := by positivity
  have a2 : 0 < r / p := by positivity
  have b1 : q / p < 1 := by linarith
  have b2 : r / p < 1 := by linarith
  rcases lt_trichotomy t 1 with c | c | c
  · have v1 := Real.rpow_lt_rpow_of_exponent_gt a1 b1 c
    have v2 := Real.rpow_lt_rpow_of_exponent_gt a2 b2 c
    rw [Real.rpow_one] at v1 v2
    linarith
  · exact c
  · have v1 := Real.rpow_lt_rpow_of_exponent_gt a1 b1 c
    have v2 := Real.rpow_lt_rpow_of_exponent_gt a2 b2 c
    rw [Real.rpow_one] at v1 v2
    linarith

/-- determinant of two spanning vectors -/
def D (x y : Bd) : ℝ := xx x * yy y - xx y * yy x
theorem dl_D (x y : Bd) : dl x y = D x y ^ 2 / (nn x * nn y) := rfl
theorem D_ne {x y : Bd} (h : x ≠ y) : D x y ≠ 0 := by
  intro e; have := dl_pos h; rw [dl_D, e] at this; norm_num at this
theorem lg_D {x y : Bd} (h : x ≠ y) : lg x y = 2 * Real.log |D x y| - Real.log (nn x) - Real.log (nn y) := by
  unfold lg
  rw [dl_D, Real.log_div (pow_ne_zero 2 (D_ne h)) (mul_ne_zero (nn_pos _).ne' (nn_pos _).ne'), Real.log_pow,
    Real.log_mul (nn_pos _).ne' (nn_pos _).ne', Real.log_abs]
  push_cast; ring
theorem plu (x1 x2 x3 x4 : Bd) : D x1 x2 * D x3 x4 - D x1 x3 * D x2 x4 + D x1 x4 * D x2 x3 = 0 := by
  unfold D; ring
theorem tri {x y z : ℝ} (h : x - y + z = 0) : |x| = |y| + |z| ∨ |y| = |x| + |z| ∨ |z| = |x| + |y| := by
  rcases abs_cases x with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases y with ⟨b, _⟩ | ⟨b, _⟩ <;>
    rcases abs_cases z with ⟨c, _⟩ | ⟨c, _⟩ <;> rw [a, b, c] <;>
    first
      | (left; linarith)
      | (right; left; linarith)
      | (right; right; linarith)

theorem t_one {x1 x2 x3 x4 y1 y2 y3 y4 : Bd} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h14 : x1 ≠ x4) (h23 : x2 ≠ x3)
    (h24 : x2 ≠ x4) (h34 : x3 ≠ x4) (g12 : y1 ≠ y2) (g13 : y1 ≠ y3) (g14 : y1 ≠ y4) (g23 : y2 ≠ y3)
    (g24 : y2 ≠ y4) (g34 : y3 ≠ y4) {t : ℝ} (ht : 0 < t) (c1 : cr y1 y2 y3 y4 = t * cr x1 x2 x3 x4)
    (c2 : cr y1 y3 y2 y4 = t * cr x1 x3 x2 x4) : t = 1 := by
  have hh := tri (plu x1 x2 x3 x4)
  have hg := tri (plu y1 y2 y3 y4)
  rw [abs_mul, abs_mul, abs_mul] at hh hg
  have ap : ∀ {x y : Bd}, x ≠ y → 0 < |D x y| := fun h => abs_pos.2 (D_ne h)
  have X := mul_pos (ap h12) (ap h34)
  have Y := mul_pos (ap h13) (ap h24)
  have Z := mul_pos (ap h14) (ap h23)
  have X' := mul_pos (ap g12) (ap g34)
  have Y' := mul_pos (ap g13) (ap g24)
  have Z' := mul_pos (ap g14) (ap g23)
  unfold cr at c1 c2
  rw [lg_comm y3 y2, lg_comm x3 x2] at c2
  rw [lg_D h13, lg_D h24, lg_D h23, lg_D h14, lg_D g13, lg_D g24, lg_D g23, lg_D g14] at c1
  rw [lg_D h12, lg_D h34, lg_D h23, lg_D h14, lg_D g12, lg_D g34, lg_D g23, lg_D g14] at c2
  have lm : ∀ {x y z w : Bd}, x ≠ y → z ≠ w → Real.log (|D x y| * |D z w|) = Real.log |D x y| + Real.log |D z w| :=
    fun h g => Real.log_mul (ap h).ne' (ap g).ne'
  rcases hh with h | h | h
  · refine t_aux X Y Z X' Y' Z' ht ?_ ?_ h ?_
    · rw [lm h13 h24, lm h12 h34, lm g13 g24, lm g12 g34]; linarith
    · rw [lm h14 h23, lm h12 h34, lm g14 g23, lm g12 g34]; linarith
    · rcases hg with g | g | g <;> first | (left; linarith) | (right; left; linarith) | (right; right; linarith)
  · refine t_aux Y X Z Y' X' Z' ht ?_ ?_ h ?_
    · rw [lm h13 h24, lm h12 h34, lm g13 g24, lm g12 g34]; linarith
    · rw [lm h14 h23, lm h13 h24, lm g14 g23, lm g13 g24]; linarith
    · rcases hg with g | g | g <;> first | (left; linarith) | (right; left; linarith) | (right; right; linarith)
  · refine t_aux Z X Y Z' X' Y' ht ?_ ?_ h ?_
    · rw [lm h14 h23, lm h12 h34, lm g14 g23, lm g12 g34]; linarith
    · rw [lm h14 h23, lm h13 h24, lm g14 g23, lm g13 g24]; linarith
    · rcases hg with g | g | g <;> first | (left; linarith) | (right; left; linarith) | (right; right; linarith)

theorem gl_inf (M : GL (Fin 2) ℝ) :
    M • (OnePoint.infty : Bd) = if M 1 0 = 0 then OnePoint.infty else ((M 0 0 / M 1 0 : ℝ) : Bd) := by
  rw [OnePoint.smul_infty_eq_ite]
theorem gl_some (M : GL (Fin 2) ℝ) (x : ℝ) :
    M • (x : Bd) = if M 1 0 * x + M 1 1 = 0 then OnePoint.infty
      else (((M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1) : ℝ) : Bd) := by
  rw [OnePoint.smul_some_eq_ite]
theorem gl_det (M : GL (Fin 2) ℝ) : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0 := by
  have := (Matrix.isUnit_iff_isUnit_det _).1 M.isUnit
  rw [Matrix.det_fin_two] at this; exact this.ne_zero

theorem gl_vec (A : GL (Fin 2) ℝ) (ξ : Bd) : ∃ k : ℝ, k ≠ 0 ∧
    A 0 0 * xx ξ + A 0 1 * yy ξ = k * xx (A • ξ) ∧ A 1 0 * xx ξ + A 1 1 * yy ξ = k * yy (A • ξ) := by
  have D := gl_det A
  induction ξ using OnePoint.rec with
  | infty =>
    rw [gl_inf, xi, yi]
    split_ifs with c
    · refine ⟨A 0 0, ?_, ?_, ?_⟩
      · intro h; rw [h, c] at D; norm_num at D
      · rw [xi]; ring
      · rw [yi, c]; ring
    · refine ⟨A 1 0, c, ?_, ?_⟩
      · rw [xr]; field_simp; ring
      · rw [yr]; ring
  | coe x =>
    rw [gl_some, xr, yr]
    split_ifs with c
    · refine ⟨A 0 0 * x + A 0 1, ?_, ?_, ?_⟩
      · intro h
        have : A 0 0 * (A 1 0 * x + A 1 1) - A 1 0 * (A 0 0 * x + A 0 1) = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by ring
        rw [h, c] at this; rw [← this] at D; norm_num at D
      · rw [xi]; ring
      · rw [yi]; linarith
    · refine ⟨A 1 0 * x + A 1 1, c, ?_, ?_⟩
      · rw [xr, mul_one, mul_div_cancel₀ _ c]
      · rw [yr]; ring

theorem eq_of_D {x y : Bd} (h : D x y = 0) : x = y := by
  by_contra hne; exact D_ne hne h

theorem D_self (x : Bd) : D x x = 0 := by unfold D; ring

/-- the matrix sending `p, q, r` to `∞, 0, 1` -/
theorem normal (p q r : Bd) (h1 : p ≠ q) (h2 : r ≠ p) (h3 : r ≠ q) : ∃ M : GL (Fin 2) ℝ, ∀ x, ∃ k : ℝ, k ≠ 0 ∧
    D r p * D x q = k * xx (M • x) ∧ D r q * D x p = k * yy (M • x) := by
  let m : Matrix (Fin 2) (Fin 2) ℝ := !![D r p * yy q, -(D r p * xx q); D r q * yy p, -(D r q * xx p)]
  have hd : m.det ≠ 0 := by
    have : m.det = D r p * D r q * D q p := by
      rw [Matrix.det_fin_two_of]; unfold D; ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero (D_ne h2) (D_ne h3)) (D_ne h1.symm)
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero m hd, fun x => ?_⟩
  obtain ⟨k, hk, e0, e1⟩ := gl_vec (Matrix.GeneralLinearGroup.mkOfDetNeZero m hd) x
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← e0]
    show _ = D r p * yy q * xx x + -(D r p * xx q) * yy x
    have : D x q = xx x * yy q - xx q * yy x := rfl
    rw [this]; ring
  · rw [← e1]
    show _ = D r q * yy p * xx x + -(D r q * xx p) * yy x
    have : D x p = xx x * yy p - xx p * yy x := rfl
    rw [this]; ring

theorem mob {O : Set Bd} {f : Bd → Bd} (fi : InjOn f O) {p q r : Bd} (hp : p ∈ O) (hq : q ∈ O) (hr : r ∈ O)
    (h1 : p ≠ q) (h2 : r ≠ p) (h3 : r ≠ q)
    (hcr : ∀ x1 ∈ O, ∀ x2 ∈ O, ∀ y ∈ O, ∀ z ∈ O, x1 ≠ y → x2 ≠ z → x2 ≠ y → x1 ≠ z →
      cr x1 x2 y z = cr (f x1) (f x2) (f y) (f z)) : ∃ M : GL (Fin 2) ℝ, ∀ x ∈ O, f x = M • x := by
  have inj : ∀ {x y : Bd}, x ∈ O → y ∈ O → x ≠ y → f x ≠ f y := fun hx hy h e => h (fi hx hy e)
  obtain ⟨M1, H1⟩ := normal p q r h1 h2 h3
  obtain ⟨M2, H2⟩ := normal (f p) (f q) (f r) (inj hp hq h1) (inj hr hp h2) (inj hr hq h3)
  refine ⟨M2⁻¹ * M1, fun x hx => ?_⟩
  rw [mul_smul, eq_inv_smul_iff]
  symm
  apply eq_of_D
  obtain ⟨k, hk, a0, a1⟩ := H1 x
  obtain ⟨l, hl, b0, b1⟩ := H2 (f x)
  have main : D r p * D x q * (D (f r) (f q) * D (f x) (f p)) = D (f r) (f p) * D (f x) (f q) * (D r q * D x p) := by
    by_cases c1 : x = p
    · rw [c1, D_self, D_self]; ring
    by_cases c2 : x = q
    · rw [c2, D_self, D_self]; ring
    by_cases c3 : x = r
    · rw [c3]; ring
    have C1 := hcr r hr x hx p hp q hq h2 c2 c1 h3
    have C2 := hcr r hr p hp x hx q hq (Ne.symm c3) h1 (Ne.symm c1) h3
    unfold cr at C1 C2
    rw [lg_D h2, lg_D c2, lg_D c1, lg_D h3, lg_D (inj hr hp h2), lg_D (inj hx hq c2), lg_D (inj hx hp c1),
      lg_D (inj hr hq h3)] at C1
    rw [lg_comm p x, lg_comm (f p) (f x)] at C2
    rw [lg_D (Ne.symm c3), lg_D h1, lg_D c1, lg_D h3, lg_D (inj hr hx (Ne.symm c3)), lg_D (inj hp hq h1),
      lg_D (inj hx hp c1), lg_D (inj hr hq h3)] at C2
    have P1 := plu r x p q
    have P2 := plu (f r) (f x) (f p) (f q)
    have np := D_ne h2
    have nq := D_ne h3
    have xq := D_ne c2
    have xp := D_ne c1
    have rx := D_ne (Ne.symm c3)
    have pq := D_ne h1
    have np' := D_ne (inj hr hp h2)
    have nq' := D_ne (inj hr hq h3)
    have xq' := D_ne (inj hx hq c2)
    have xp' := D_ne (inj hx hp c1)
    have rx' := D_ne (inj hr hx (Ne.symm c3))
    have pq' := D_ne (inj hp hq h1)
    have ex : ∀ {a b c d : ℝ}, a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → Real.log |a * b * (c * d)|
        = Real.log |a| + Real.log |b| + (Real.log |c| + Real.log |d|) := by
      intro a b c d ha hb hc hd
      rw [abs_mul, abs_mul, abs_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity)]
    have E1 : |D r p * D x q * (D (f r) (f q) * D (f x) (f p))| = |D (f r) (f p) * D (f x) (f q) * (D r q * D x p)| := by
      apply Real.log_injOn_pos (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity)
      rw [ex np xq nq' xp', ex np' xq' nq xp]; linarith
    have E2 : |D r x * D p q * (D (f r) (f q) * D (f x) (f p))| = |D (f r) (f x) * D (f p) (f q) * (D r q * D x p)| := by
      apply Real.log_injOn_pos (by rw [mem_Ioi]; positivity) (by rw [mem_Ioi]; positivity)
      rw [ex rx pq nq' xp', ex rx' pq' nq xp]; linarith
    rw [abs_eq_abs] at E1 E2
    rcases E1 with E1 | E1
    · exact E1
    · exfalso
      have W : D r q * D x p * (D (f r) (f q) * D (f x) (f p)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero nq xp) (mul_ne_zero nq' xp')
      have V : D r p * D x q * (D (f r) (f q) * D (f x) (f p)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero np xq) (mul_ne_zero nq' xp')
      have F1 : D r x * D p q * (D (f r) (f q) * D (f x) (f p)) = D r p * D x q * (D (f r) (f q) * D (f x) (f p))
        - D r q * D x p * (D (f r) (f q) * D (f x) (f p)) := by linear_combination (D (f r) (f q) * D (f x) (f p)) * P1
      have F2 : D (f r) (f x) * D (f p) (f q) * (D r q * D x p) = D (f r) (f p) * D (f x) (f q) * (D r q * D x p)
        - D r q * D x p * (D (f r) (f q) * D (f x) (f p)) := by linear_combination (D r q * D x p) * P2
      rw [F1, F2] at E2
      rcases E2 with E2 | E2
      · apply V; linarith
      · apply W; linarith
  have : k * l * D (M1 • x) (M2 • f x) = 0 := by
    have : D (M1 • x) (M2 • f x) = xx (M1 • x) * yy (M2 • f x) - xx (M2 • f x) * yy (M1 • x) := rfl
    rw [this]
    have e : k * l * (xx (M1 • x) * yy (M2 • f x) - xx (M2 • f x) * yy (M1 • x))
      = (k * xx (M1 • x)) * (l * yy (M2 • f x)) - (l * xx (M2 • f x)) * (k * yy (M1 • x)) := by ring
    rw [e, ← a0, ← a1, ← b0, ← b1]; linarith
  exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero hk hl)

theorem fix3 (N : GL (Fin 2) ℝ) {p q r : Bd} (h1 : p ≠ q) (h2 : r ≠ p) (h3 : r ≠ q) (f1 : N • p = p) (f2 : N • q = q)
    (f3 : N • r = r) : N 0 1 = 0 ∧ N 1 0 = 0 ∧ N 0 0 = N 1 1 := by
  have key : ∀ x : Bd, N • x = x → (N 0 0 * xx x + N 0 1 * yy x) * yy x - (N 1 0 * xx x + N 1 1 * yy x) * xx x = 0 := by
    intro x hx
    obtain ⟨k, hk, a, b⟩ := gl_vec N x
    rw [a, b, hx]; ring
  have k1 := key p f1
  have k2 := key q f2
  have k3 := key r f3
  have inf : ∀ (x y : ℝ), x ≠ y → (N 0 0 * 1 + N 0 1 * 0) * 0 - (N 1 0 * 1 + N 1 1 * 0) * 1 = 0 →
      (N 0 0 * x + N 0 1 * 1) * 1 - (N 1 0 * x + N 1 1 * 1) * x = 0 →
      (N 0 0 * y + N 0 1 * 1) * 1 - (N 1 0 * y + N 1 1 * 1) * y = 0 → N 0 1 = 0 ∧ N 1 0 = 0 ∧ N 0 0 = N 1 1 := by
    intro x y hxy a b c
    have c0 : N 1 0 = 0 := by linarith
    rw [c0] at b c
    have e : (N 0 0 - N 1 1) * (x - y) = 0 := by linarith
    have e' := (mul_eq_zero.1 e).resolve_right (sub_ne_zero.2 hxy)
    have e2 : N 0 0 = N 1 1 := by linarith
    refine ⟨?_, c0, e2⟩
    rw [e2] at b; linarith
  induction p using OnePoint.rec with
  | infty =>
    induction q using OnePoint.rec with
    | infty => exact absurd rfl h1
    | coe y => induction r using OnePoint.rec with
      | infty => exact absurd rfl h2
      | coe z =>
        rw [xi, yi] at k1; rw [xr, yr] at k2 k3
        exact inf y z (fun e => h3 (by rw [e])) k1 k2 k3
  | coe x =>
    induction q using OnePoint.rec with
    | infty => induction r using OnePoint.rec with
      | infty => exact absurd rfl h3
      | coe z =>
        rw [xi, yi] at k2; rw [xr, yr] at k1 k3
        exact inf x z (fun e => h2 (by rw [e])) k2 k1 k3
    | coe y => induction r using OnePoint.rec with
      | infty =>
        rw [xi, yi] at k3; rw [xr, yr] at k1 k2
        exact inf x y (fun e => h1 (by rw [e])) k3 k1 k2
      | coe z =>
        rw [xr, yr] at k1 k2 k3
        have n1 : x - y ≠ 0 := sub_ne_zero.2 (fun e => h1 (by rw [e]))
        have n2 : z - x ≠ 0 := sub_ne_zero.2 (fun e => h2 (by rw [e]))
        have n3 : z - y ≠ 0 := sub_ne_zero.2 (fun e => h3 (by rw [e]))
        have e1 : (x - y) * (N 0 0 - N 1 1 - N 1 0 * (x + y)) = 0 := by linear_combination k1 - k2
        have e2 : (z - y) * (N 0 0 - N 1 1 - N 1 0 * (z + y)) = 0 := by linear_combination k3 - k2
        have e1' := (mul_eq_zero.1 e1).resolve_left n1
        have e2' := (mul_eq_zero.1 e2).resolve_left n3
        have e3 : (z - x) * N 1 0 = 0 := by linear_combination e1' - e2'
        have c0 := (mul_eq_zero.1 e3).resolve_left n2
        rw [c0] at e1' k1
        have e4 : N 0 0 = N 1 1 := by linarith
        refine ⟨?_, c0, e4⟩
        rw [e4] at k1; linarith

theorem conj_of {L : Subgroup (SL(2, ℝ) × SL(2, ℝ))} {O : Set Bd} {f : Bd → Bd} {M : GL (Fin 2) ℝ}
    (hM : ∀ x ∈ O, f x = M • x) {p q r : Bd} (hp : p ∈ O) (hq : q ∈ O) (hr : r ∈ O)
    (h1 : p ≠ q) (h2 : r ≠ p) (h3 : r ≠ q) (inv : ∀ g ∈ L, ∀ x ∈ O, act g.1 x ∈ O)
    (eqv : ∀ g ∈ L, ∀ x ∈ O, f (act g.1 x) = act g.2 (f x)) {g : SL(2, ℝ) × SL(2, ℝ)} (hg : g ∈ L) :
    (g.2 : GL (Fin 2) ℝ) = M * (g.1 : GL (Fin 2) ℝ) * M⁻¹ ∨ (g.2 : GL (Fin 2) ℝ) = -(M * (g.1 : GL (Fin 2) ℝ) * M⁻¹) := by
  obtain ⟨N, hN⟩ : ∃ N : GL (Fin 2) ℝ, N = (M * (g.1 : GL (Fin 2) ℝ))⁻¹ * ((g.2 : GL (Fin 2) ℝ) * M) := ⟨_, rfl⟩
  have fx : ∀ x ∈ O, N • x = x := by
    intro x hx
    rw [hN, mul_smul, inv_smul_eq_iff, mul_smul, mul_smul]
    have h := eqv g hg x hx
    rw [hM x hx, hM _ (inv g hg x hx)] at h
    exact h.symm
  obtain ⟨e1, e2, e3⟩ := fix3 N h1 h2 h3 (fx p hp) (fx q hq) (fx r hr)
  have dN : N.det = 1 := by
    rw [hN]; simp [mul_comm]
  have dN' : N 0 0 * N 1 1 - N 0 1 * N 1 0 = 1 := by
    have := congrArg Units.val dN
    rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two] at this
    exact this
  have back : (g.2 : GL (Fin 2) ℝ) = M * (g.1 : GL (Fin 2) ℝ) * N * M⁻¹ := by rw [hN]; group
  rw [e1, e2, ← e3] at dN'
  have : (N 0 0 - 1) * (N 0 0 + 1) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · left
    have : N = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    rw [back, this, mul_one]
  · right
    have : N = -1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
    rw [back, this]; simp

theorem one00 : (1 : SL(2, ℝ)) 0 0 = 1 := by simp
theorem one01 : (1 : SL(2, ℝ)) 0 1 = 0 := by simp
theorem one10 : (1 : SL(2, ℝ)) 1 0 = 0 := by simp
theorem one11 : (1 : SL(2, ℝ)) 1 1 = 1 := by simp
theorem neg_e (A : SL(2, ℝ)) (i j : Fin 2) : (-A) i j = -(A i j) := by simp

theorem toG_one_iff (A : SL(2, ℝ)) : toG A = 1 ↔ (A = 1 ∨ A = -1) := by
  unfold toG
  rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.mem_center_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    have h' : ∀ i j, A i j = (Matrix.scalar (Fin 2) r) i j := fun i j => by rw [h]
    have hr' : r * r = 1 := by simpa [pow_two] using hr
    rcases mul_self_eq_one_iff.1 hr' with c | c
    · left; ext i j; rw [h', c]; fin_cases i <;> fin_cases j <;> simp
    · right; ext i j; rw [h', c]; fin_cases i <;> fin_cases j <;> simp
  · rintro (c | c)
    · exact ⟨1, by simp, by rw [c]; simp⟩
    · refine ⟨-1, by simp, ?_⟩
      rw [c]; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem toG_eq_iff (A B : SL(2, ℝ)) : toG A = toG B ↔ (A = B ∨ A = -B) := by
  have : toG A = toG B ↔ toG (A * B⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
  rw [this, toG_one_iff, mul_inv_eq_one]
  constructor
  · rintro (h | h)
    · exact Or.inl h
    · right; have := congrArg (· * B) h; simpa using this
  · rintro (h | h)
    · exact Or.inl h
    · right; rw [h]; simp

theorem toG_surj : Function.Surjective toG := QuotientGroup.mk'_surjective _

theorem entry_cont (i j : Fin 2) : Continuous (fun A : SL(2, ℝ) => A i j) :=
  continuous_subtype_val.matrix_elem i j
theorem T_cont : Continuous T := by
  unfold T
  exact ((((entry_cont 0 0).pow 2).add ((entry_cont 0 1).pow 2)).add ((entry_cont 1 0).pow 2)).add ((entry_cont 1 1).pow 2)

theorem T_compact (N : ℝ) : IsCompact {A : SL(2, ℝ) | T A ≤ N} := by
  have ce : IsClosedEmbedding (fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ)) := by
    refine IsClosed.isClosedEmbedding_subtypeVal ?_
    exact isClosed_eq (Continuous.matrix_det continuous_id) continuous_const
  have box : IsCompact (Set.pi univ (fun _ : Fin 2 => Set.pi univ (fun _ : Fin 2 => Icc (-(N + 1)) (N + 1))) :
      Set (Fin 2 → Fin 2 → ℝ)) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have h2 : IsCompact ((fun A : SL(2, ℝ) => (A : Matrix (Fin 2) (Fin 2) ℝ)) ⁻¹' (Set.pi univ (fun _ : Fin 2 => Set.pi univ
      (fun _ : Fin 2 => Icc (-(N + 1)) (N + 1))))) := ce.isCompact_preimage box
  refine h2.of_isClosed_subset (isClosed_le T_cont continuous_const) ?_
  intro A hA i _ j _
  have h : T A ≤ N := hA
  have hh : (A i j) ^ 2 ≤ N := by
    refine le_trans ?_ h
    unfold T
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg (A 0 0), sq_nonneg (A 0 1), sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
  show A i j ∈ Icc (-(N + 1)) (N + 1)
  constructor <;> nlinarith [sq_nonneg (A i j - 1), sq_nonneg (A i j + 1)]

instance instCl : IsClosed ((Subgroup.center SL(2, ℝ) : Subgroup SL(2, ℝ)) : Set SL(2, ℝ)) := by
  have : ((Subgroup.center SL(2, ℝ) : Subgroup SL(2, ℝ)) : Set SL(2, ℝ)) = {1, -1} := by
    ext A
    have := toG_one_iff A
    unfold toG at this
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at this
    exact this
  rw [this]; exact (Set.toFinite _).isClosed
instance instT2G : T2Space G := by
  have : T3Space G := inferInstanceAs (T3Space (SL(2, ℝ) ⧸ Subgroup.center SL(2, ℝ)))
  infer_instance
theorem toG_cont : Continuous toG := continuous_quotient_mk'

theorem toG_pre {F : Set G} (hF : F.Finite) : (toG ⁻¹' F).Finite := by
  refine hF.preimage' fun b _ => ?_
  obtain ⟨A, rfl⟩ := toG_surj b
  refine (Set.toFinite ({A, -A} : Set SL(2, ℝ))).subset fun B hB => ?_
  exact (toG_eq_iff B A).1 hB

theorem disc_fin {Δ : Subgroup G} (h : DiscreteTopology Δ) (N : ℝ) : {A : SL(2, ℝ) | toG A ∈ Δ ∧ T A ≤ N}.Finite := by
  have hK : IsCompact (toG '' {A : SL(2, ℝ) | T A ≤ N}) := (T_compact N).image toG_cont
  have t := Δ.tendsto_coe_cofinite_of_discrete ⟨h⟩
  have f1 : {δ : Δ | (δ : G) ∈ toG '' {A : SL(2, ℝ) | T A ≤ N}}.Finite := by
    have := t hK.compl_mem_cocompact
    rw [mem_map, mem_cofinite] at this
    refine this.subset fun δ hδ => ?_
    intro hc; exact hc hδ
  refine (toG_pre (f1.image Subtype.val)).subset fun A hA => ?_
  exact ⟨⟨toG A, hA.1⟩, ⟨A, hA.2, rfl⟩, rfl⟩

/-- pairs of lifts of `γ` and `ρ γ` -/
def Lg (Γ : Subgroup G) (ρ : Γ →* G) : Subgroup (SL(2, ℝ) × SL(2, ℝ)) where
  carrier := {g | ∃ h : toG g.1 ∈ Γ, toG g.2 = ρ ⟨toG g.1, h⟩}
  one_mem' := by
    refine ⟨by simp [one_mem], ?_⟩
    have : (⟨toG (1 : SL(2, ℝ) × SL(2, ℝ)).1, by simp [one_mem]⟩ : Γ) = 1 := Subtype.ext (by simp)
    rw [this, map_one]; simp
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨by rw [Prod.fst_mul, map_mul]; exact mul_mem ha hb, ?_⟩
    have : (⟨toG (a * b).1, by rw [Prod.fst_mul, map_mul]; exact mul_mem ha hb⟩ : Γ) = ⟨toG a.1, ha⟩ * ⟨toG b.1, hb⟩ :=
      Subtype.ext (by simp)
    rw [this, map_mul, ← ha', ← hb']; simp
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨by rw [Prod.fst_inv, map_inv]; exact inv_mem ha, ?_⟩
    have : (⟨toG (a⁻¹).1, by rw [Prod.fst_inv, map_inv]; exact inv_mem ha⟩ : Γ) = ⟨toG a.1, ha⟩⁻¹ :=
      Subtype.ext (by simp)
    rw [this, map_inv, ← ha']; simp

theorem Lg_ex {Γ : Subgroup G} (ρ : Γ →* G) {A : SL(2, ℝ)} (h : toG A ∈ Γ) : ∃ B, (A, B) ∈ Lg Γ ρ := by
  obtain ⟨B, hB⟩ := toG_surj (ρ ⟨toG A, h⟩)
  exact ⟨B, h, hB⟩

theorem Lg_fin1 {Γ : Subgroup G} {ρ : Γ →* G} (hd : DiscreteTopology Γ) (N : ℝ) : {g | g ∈ Lg Γ ρ ∧ T g.1 ≤ N}.Finite := by
  classical
  have F1 := disc_fin hd N
  let ρ' : SL(2, ℝ) → G := fun A => if h : toG A ∈ Γ then ρ ⟨toG A, h⟩ else 1
  refine (F1.prod (toG_pre (F1.image ρ'))).subset ?_
  rintro g ⟨⟨h, h'⟩, hT⟩
  refine ⟨⟨h, hT⟩, g.1, ⟨h, hT⟩, ?_⟩
  show (if h : toG g.1 ∈ Γ then ρ ⟨toG g.1, h⟩ else 1) = toG g.2
  rw [dif_pos h, h']
theorem Lg_fin2 {Γ : Subgroup G} {ρ : Γ →* G} (hi : Function.Injective ρ) (hd : DiscreteTopology ρ.range) (N : ℝ) :
    {g | g ∈ Lg Γ ρ ∧ T g.2 ≤ N}.Finite := by
  have F2 := disc_fin hd N
  have F3 : (ρ ⁻¹' (toG '' {A : SL(2, ℝ) | toG A ∈ ρ.range ∧ T A ≤ N})).Finite := (F2.image toG).preimage hi.injOn
  refine ((toG_pre (F3.image Subtype.val)).prod F2).subset ?_
  rintro g ⟨⟨h, h'⟩, hT⟩
  have r : toG g.2 ∈ ρ.range := ⟨⟨toG g.1, h⟩, h'.symm⟩
  exact ⟨⟨⟨toG g.1, h⟩, ⟨g.2, ⟨r, hT⟩, h'⟩, rfl⟩, ⟨r, hT⟩⟩

theorem transit (ξ η : Bd) : ∃ A : SL(2, ℝ), act A ξ = η := by
  obtain ⟨p, q, l, u, h0, h1, h2, hl⟩ := unit ξ
  obtain ⟨r, s, m, v, g0, g1, g2, hm⟩ := unit η
  let A : SL(2, ℝ) := ⟨!![p * r + q * s, -(p * s - q * r); p * s - q * r, p * r + q * s], by
    rw [Matrix.det_fin_two_of]; linear_combination (r ^ 2 + s ^ 2) * u + v⟩
  refine ⟨A, eq_of_D ?_⟩
  obtain ⟨k, hk, a0, a1⟩ := act_vec A ξ
  have b0 : (p * r + q * s) * xx ξ + -(p * s - q * r) * yy ξ = k * xx (act A ξ) := a0
  have b1 : (p * s - q * r) * xx ξ + (p * r + q * s) * yy ξ = k * yy (act A ξ) := a1
  have : k * D (act A ξ) η = 0 := by
    have : k * D (act A ξ) η = (k * xx (act A ξ)) * yy η - xx η * (k * yy (act A ξ)) := by unfold D; ring
    rw [this, ← b0, ← b1, h0, h1, g0, g1]; ring
  exact (mul_eq_zero.1 this).resolve_left hk

theorem zar_orb {Γ : Subgroup G} (hz : IsZariskiDense Γ) (ξ : Bd) (F : Set Bd) (hF : F.Finite) :
    ∃ A : SL(2, ℝ), toG A ∈ Γ ∧ act A ξ ∉ F := by
  by_contra hcon
  push Not at hcon
  let X : Fin 2 → Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℝ := fun i j => MvPolynomial.X (i, j)
  let p : MvPolynomial (Fin 2 × Fin 2) ℝ := ∏ η ∈ hF.toFinset,
    ((X 0 0 * MvPolynomial.C (xx ξ) + X 0 1 * MvPolynomial.C (yy ξ)) * MvPolynomial.C (yy η)
      - MvPolynomial.C (xx η) * (X 1 0 * MvPolynomial.C (xx ξ) + X 1 1 * MvPolynomial.C (yy ξ)))
  have ev : ∀ A : SL(2, ℝ), MvPolynomial.eval (fun ij => A ij.1 ij.2) p = 0 ↔ act A ξ ∈ F := by
    intro A
    obtain ⟨k, hk, a0, a1⟩ := act_vec A ξ
    simp only [p, X, map_prod, map_sub, map_mul, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨η, hη, e⟩
      rw [a0, a1] at e
      have : k * D (act A ξ) η = 0 := by unfold D; linarith
      have := eq_of_D ((mul_eq_zero.1 this).resolve_left hk)
      rw [this]; exact hF.mem_toFinset.1 hη
    · intro h
      refine ⟨act A ξ, hF.mem_toFinset.2 h, ?_⟩
      rw [a0, a1]; ring
  have all := hz p fun A hA => (ev A).2 (hcon A hA)
  obtain ⟨η, hη⟩ := hF.exists_notMem
  obtain ⟨A, hA⟩ := transit ξ η
  have := (ev A).1 (all A)
  rw [hA] at this; exact hη this

theorem dens_Q (A : SL(2, ℝ)) (s : ℝ) (ξ : Bd) : Real.exp (s * busemann A ξ) = Q A⁻¹ ξ ^ (-s) := by
  unfold busemann
  rw [iw, iw, Q_one, Real.log_one, Real.rpow_def_of_pos (Q_pos _ _)]
  congr 1; ring

theorem conf_Q {Δ : Subgroup G} {s : ℝ} {ν : Measure Bd} (h : IsConformalOfDim Δ s ν) {A : SL(2, ℝ)} (hA : toG A ∈ Δ)
    {E : Set Bd} (hE : MeasurableSet E) :
    ν (act A ⁻¹' E) = ∫⁻ η in E, ENNReal.ofReal (Q A⁻¹ η ^ (-s)) ∂ν := by
  have := congrArg (fun m => m E) (h.2 A hA)
  simp only [dens_Q] at this
  rw [Measure.map_apply (act_meas A) hE, withDensity_apply _ hE] at this
  exact this

theorem map_wd {m : Measure Bd} {ψ : Bd → Bd} (hψ : Measurable ψ) {w : Bd → ℝ≥0∞} (hw : Measurable w) :
    (m.withDensity (fun a => w (ψ a))).map ψ = (m.map ψ).withDensity w := by
  ext s hs
  rw [Measure.map_apply hψ hs, withDensity_apply _ (hψ hs), withDensity_apply _ hs, setLIntegral_map hs hw hψ]

theorem lim_closed (Δ : Subgroup G) : IsClosed (limitSet Δ) := by
  refine isClosed_closure.preimage ?_
  refine OnePoint.continuous_map Complex.continuous_ofReal ?_
  rw [Filter.coclosedCompact_eq_cocompact, Filter.coclosedCompact_eq_cocompact]
  exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact

/-- the point orbit -/
theorem orb_im (A : SL(2, ℝ)) : ((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ) =
    ⟨(A 0 0 * A 1 0 + A 0 1 * A 1 1) / (A 1 0 ^ 2 + A 1 1 ^ 2), 1 / (A 1 0 ^ 2 + A 1 1 ^ 2)⟩ := by
  have D := det2 A
  have h : A 1 0 ^ 2 + A 1 1 ^ 2 ≠ 0 := by
    intro h
    have h1 : A 1 0 = 0 := by nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    have h2 : A 1 1 = 0 := by nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    rw [h1, h2] at D; norm_num at D
  have hn : (A 1 0 : ℂ) * Complex.I + (A 1 1 : ℂ) ≠ 0 := by
    intro e
    have e1 := congrArg Complex.re e
    have e2 := congrArg Complex.im e
    simp at e1 e2
    rw [e1, e2] at h; norm_num at h
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  change ((A 0 0 : ℂ) * Complex.I + (A 0 1 : ℂ)) / ((A 1 0 : ℂ) * Complex.I + (A 1 1 : ℂ)) = _
  rw [div_eq_iff hn]
  apply Complex.ext
  · simp; field_simp; linear_combination (-A 1 0) * D
  · simp; field_simp; linear_combination (A 1 1) * D

theorem T_dist (A : SL(2, ℝ)) : T A = 2 * Real.cosh (dist UpperHalfPlane.I (A • UpperHalfPlane.I)) := by
  have D := det2 A
  have h : A 1 0 ^ 2 + A 1 1 ^ 2 ≠ 0 := by
    intro h
    have h1 : A 1 0 = 0 := by nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    have h2 : A 1 1 = 0 := by nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    rw [h1, h2] at D; norm_num at D
  have e := orb_im A
  have e1 : (A • UpperHalfPlane.I : UpperHalfPlane).re = (A 0 0 * A 1 0 + A 0 1 * A 1 1) / (A 1 0 ^ 2 + A 1 1 ^ 2) := by
    have := congrArg Complex.re e; exact this
  have e2 : (A • UpperHalfPlane.I : UpperHalfPlane).im = 1 / (A 1 0 ^ 2 + A 1 1 ^ 2) := by
    have := congrArg Complex.im e; exact this
  rw [UpperHalfPlane.cosh_dist', e1, e2, UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  have D2 : (A 0 0 * A 1 0 + A 0 1 * A 1 1) ^ 2 + 1 = (A 0 0 ^ 2 + A 0 1 ^ 2) * (A 1 0 ^ 2 + A 1 1 ^ 2) := by
    linear_combination (-(A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1)) * D
  have : ((0 - (A 0 0 * A 1 0 + A 0 1 * A 1 1) / (A 1 0 ^ 2 + A 1 1 ^ 2)) ^ 2 + 1 ^ 2 + (1 / (A 1 0 ^ 2 + A 1 1 ^ 2)) ^ 2)
    = (((A 0 0 * A 1 0 + A 0 1 * A 1 1) ^ 2 + 1) + (A 1 0 ^ 2 + A 1 1 ^ 2) ^ 2) / (A 1 0 ^ 2 + A 1 1 ^ 2) ^ 2 := by
    field_simp; ring
  rw [this, D2]
  unfold T; field_simp; ring

theorem not_summ {Γ : Subgroup G} {ρ : Γ →* G} {s : ℝ} (hs : 0 ≤ s)
    (h : ¬ Summable (fun g : Γ => Real.exp (-s * orbitDist g))) :
    ¬ Summable (fun g : Lg Γ ρ => T (g : SL(2, ℝ) × SL(2, ℝ)).1 ^ (-s)) := by
  intro hc
  apply h
  have ot : ∀ g : G, toG (Quotient.out g) = g := fun g => QuotientGroup.out_eq' g
  choose B hB using fun γ : Γ => Lg_ex ρ (A := Quotient.out (γ : G)) (by rw [ot]; exact γ.2)
  let i : Γ → Lg Γ ρ := fun γ => ⟨(Quotient.out (γ : G), B γ), hB γ⟩
  have hi : Function.Injective i := by
    intro γ γ' e
    have := congrArg (fun g : Lg Γ ρ => toG (g : SL(2, ℝ) × SL(2, ℝ)).1) e
    have h1 : toG (Quotient.out (γ : G)) = toG (Quotient.out (γ' : G)) := this
    rw [ot, ot] at h1; exact Subtype.ext h1
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun γ => ?_) ((hc.comp_injective hi).mul_left (2 ^ s))
  show Real.exp (-s * orbitDist γ) ≤ 2 ^ s * T (Quotient.out (γ : G)) ^ (-s)
  have t := T_dist (Quotient.out (γ : G))
  have tp := T_pos (Quotient.out (γ : G))
  have le : T (Quotient.out (γ : G)) ≤ 2 * Real.exp (orbitDist γ) := by
    rw [t]; unfold orbitDist
    have d0 : 0 ≤ dist UpperHalfPlane.I ((Quotient.out (γ : G) : SL(2, ℝ)) • UpperHalfPlane.I) := dist_nonneg
    rw [Real.cosh_eq]
    have := Real.exp_le_exp.2 (show -dist UpperHalfPlane.I ((Quotient.out (γ : G) : SL(2, ℝ)) • UpperHalfPlane.I) ≤
      dist UpperHalfPlane.I ((Quotient.out (γ : G) : SL(2, ℝ)) • UpperHalfPlane.I) by linarith)
    linarith
  have := Real.rpow_le_rpow_of_nonpos tp le (show -s ≤ 0 by linarith)
  rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul] at this
  calc Real.exp (-s * orbitDist γ) = 2 ^ s * (2 ^ (-s) * Real.exp (orbitDist γ * -s)) := by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; simp; ring
    _ ≤ _ := by gcongr

/-- conjugation of `SL₂(ℝ)` by a matrix of `GL₂(ℝ)` -/
def cj (M : GL (Fin 2) ℝ) : SL(2, ℝ) ≃* SL(2, ℝ) where
  toFun A := ⟨(M : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) * ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [Matrix.det_mul, Matrix.det_mul, A.2, mul_one, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp⟩
  invFun A := ⟨((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ), by
    rw [Matrix.det_mul, Matrix.det_mul, A.2, mul_one, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel]; simp⟩
  left_inv A := by
    apply Subtype.ext
    show ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (M * (A : Matrix (Fin 2) (Fin 2) ℝ) * ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) * M = A
    have h : ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    simp only [Matrix.mul_assoc]; rw [h, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul]
  right_inv A := by
    apply Subtype.ext
    show M * (((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) * M) * ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = (A : Matrix (Fin 2) (Fin 2) ℝ)
    have h : (M : Matrix (Fin 2) (Fin 2) ℝ) * ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel]; rfl
    simp only [Matrix.mul_assoc]; rw [h, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul]
  map_mul' A B := by
    apply Subtype.ext
    show M * ((A * B : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) * ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (M * (A : Matrix (Fin 2) (Fin 2) ℝ) * ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) * (M * (B : Matrix (Fin 2) (Fin 2) ℝ) * ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
    have h : ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel]; rfl
    rw [Matrix.SpecialLinearGroup.coe_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc _ (M : Matrix (Fin 2) (Fin 2) ℝ) _, h, Matrix.one_mul]

theorem cj_coe (M : GL (Fin 2) ℝ) (A : SL(2, ℝ)) : (cj M A : GL (Fin 2) ℝ) = M * (A : GL (Fin 2) ℝ) * M⁻¹ := by
  apply Units.ext; rfl
theorem cj_cont (M : GL (Fin 2) ℝ) : Continuous (cj M) := by
  refine Continuous.subtype_mk ?_ _
  exact (continuous_const.matrix_mul continuous_subtype_val).matrix_mul continuous_const
theorem cj_symm (M : GL (Fin 2) ℝ) (A : SL(2, ℝ)) : (cj M).symm A = cj M⁻¹ A := by
  apply Subtype.ext
  show _ = ((M⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * (A : Matrix (Fin 2) (Fin 2) ℝ) * ((M⁻¹⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
  rw [inv_inv]; rfl

theorem exists_ext (M : GL (Fin 2) ℝ) : ∃ Φ : G ≃ₜ* G, ∀ A, Φ (toG A) = toG (cj M A) := by
  have hc : (Subgroup.center SL(2, ℝ)).map (cj M : SL(2, ℝ) →* SL(2, ℝ)) = Subgroup.center SL(2, ℝ) :=
    Subgroup.characteristic_iff_map_eq.1 inferInstance (cj M)
  let e : G ≃* G := QuotientGroup.congr (Subgroup.center SL(2, ℝ)) (Subgroup.center SL(2, ℝ)) (cj M) hc
  have he : ∀ A, e (toG A) = toG (cj M A) := fun A => rfl
  have hes : ∀ A, e.symm (toG A) = toG (cj M⁻¹ A) := by
    intro A
    rw [MulEquiv.symm_apply_eq, he]
    congr 1
    rw [← cj_symm]; exact ((cj M).apply_symm_apply A).symm
  have c1 : Continuous e := by
    refine (QuotientGroup.isQuotientMap_mk (N := Subgroup.center SL(2, ℝ))).continuous_iff.2 ?_
    exact toG_cont.comp (cj_cont M)
  have c2 : Continuous e.symm := by
    refine (QuotientGroup.isQuotientMap_mk (N := Subgroup.center SL(2, ℝ))).continuous_iff.2 ?_
    have : e.symm ∘ (QuotientGroup.mk : SL(2, ℝ) → G) = toG ∘ cj M⁻¹ := funext hes
    exact this ▸ toG_cont.comp (cj_cont M⁻¹)
  exact ⟨{ e with continuous_toFun := c1, continuous_invFun := c2 }, he⟩

theorem forward {Γ : Subgroup G} (hd : DiscreteTopology Γ) (hz : IsZariskiDense Γ) (ht : IsDivergenceType Γ)
    {ρ : Γ →* G} (hρi : Function.Injective ρ) (hρd : DiscreteTopology ρ.range)
    {f : Bd → Bd} (hf : IsBoundaryMap Γ ρ f)
    {ν : Measure Bd} (hν : IsConformalOfDim Γ (criticalExponent Γ) ν) (hνΛ : ν (limitSet Γ)ᶜ = 0)
    (hc : IsConformalClass ρ.range (ν.map f)) :
    ∃ M : GL (Fin 2) ℝ, ∀ g ∈ Lg Γ ρ, toG g.2 = toG (cj M g.1) := by
  classical
  obtain ⟨s, hs⟩ : ∃ s, s = criticalExponent Γ := ⟨_, rfl⟩
  have hdiv := ht
  unfold IsDivergenceType at hdiv
  rw [← hs] at hν hdiv
  have s0 : 0 ≤ s := by rw [hs]; exact Real.sInf_nonneg fun x hx => hx.1
  obtain ⟨ν', ⟨s', hν'⟩, ac1, ac2⟩ := hc
  have := hν.1
  have := hν'.1
  obtain ⟨S, hS⟩ : ∃ S, S = ν.support := ⟨_, rfl⟩
  have Scl : IsClosed S := by rw [hS]; exact Measure.isClosed_support
  have Snull : ν Sᶜ = 0 := by rw [hS]; exact Measure.measure_compl_support
  have SΛ : S ⊆ limitSet Γ := by rw [hS]; exact Measure.support_subset_of_isClosed (lim_closed Γ) (mem_ae_iff.2 hνΛ)
  have Ssupp : ∀ ξ ∈ S, ∀ U ∈ 𝓝 ξ, 0 < ν U := by
    intro ξ hξ; rw [hS] at hξ; exact (Measure.mem_support_iff_forall ξ).1 hξ
  have Sne : S.Nonempty := by
    rw [hS]; exact Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have cν : ∀ g ∈ Lg Γ ρ, ∀ E, MeasurableSet E → ν (act g.1 ⁻¹' E) = ∫⁻ η in E, ENNReal.ofReal (Q g.1⁻¹ η ^ (-s)) ∂ν :=
    fun g hg E hE => conf_Q hν hg.1 hE
  have inv : ∀ g ∈ Lg Γ ρ, ∀ ξ ∈ S, act g.1 ξ ∈ S := by
    intro g hg ξ hξ
    rw [hS, Measure.mem_support_iff_forall]
    intro U hU
    rw [pos_iff_ne_zero]
    intro hz
    have V : act g.1 ⁻¹' U ∈ 𝓝 ξ := (act_cont g.1).continuousAt hU
    have h1 := Ssupp ξ hξ _ V
    have h2 := cν g hg (toMeasurable ν U) (measurableSet_toMeasurable _ _)
    have h3 : ν (toMeasurable ν U) = 0 := by rw [measure_toMeasurable, hz]
    rw [Measure.restrict_eq_zero.2 h3, lintegral_zero_measure] at h2
    exact h1.ne' (measure_mono_null (preimage_mono (subset_toMeasurable ν U)) h2)
  obtain ⟨F, hF⟩ : ∃ F : Bd → Bd, F = S.piecewise f (fun _ => OnePoint.infty) := ⟨_, rfl⟩
  have Ff : ∀ ξ ∈ S, F ξ = f ξ := fun ξ hξ => by rw [hF]; exact piecewise_eq_of_mem _ _ _ hξ
  have Fm : Measurable F := by
    rw [hF]
    exact (hf.1.mono SΛ).measurable_piecewise continuousOn_const Scl.measurableSet
  have Fc : ContinuousOn F S := (hf.1.mono SΛ).congr Ff
  have Fi : InjOn F S := fun x hx y hy e => hf.2.1 (SΛ hx) (SΛ hy) (by rw [← Ff x hx, ← Ff y hy, e])
  have Fe : ∀ g ∈ Lg Γ ρ, ∀ ξ ∈ S, F (act g.1 ξ) = act g.2 (F ξ) := by
    rintro g ⟨h, h'⟩ ξ hξ
    rw [Ff _ (inv g ⟨h, h'⟩ ξ hξ), Ff ξ hξ]
    exact hf.2.2 g.1 g.2 h h' ξ (SΛ hξ)
  have aeS : ∀ᵐ ξ ∂ν, ξ ∈ S := Snull
  have mapeq : ν.map f = ν.map F := Measure.map_congr (aeS.mono fun ξ hξ => (Ff ξ hξ).symm)
  rw [mapeq] at ac1 ac2
  have : IsFiniteMeasure (ν.map F) := Measure.isFiniteMeasure_map _ _
  obtain ⟨k, hk⟩ : ∃ k, k = ν'.rnDeriv (ν.map F) := ⟨_, rfl⟩
  have km : Measurable k := by rw [hk]; exact Measure.measurable_rnDeriv _ _
  have kν : (ν.map F).withDensity k = ν' := by rw [hk]; exact Measure.withDensity_rnDeriv_eq _ _ ac2
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = ν.withDensity (fun ξ => k (F ξ)) := ⟨_, rfl⟩
  have μmap : μ.map F = ν' := by rw [hμ, map_wd Fm km, kν]
  have μfin : IsFiniteMeasure μ := by
    constructor
    have : μ univ = ν' univ := by rw [← μmap, Measure.map_apply Fm MeasurableSet.univ, preimage_univ]
    rw [this]; exact measure_lt_top _ _
  have hne : ∀ᵐ ξ ∂ν, k (F ξ) ≠ 0 := by
    have mz : MeasurableSet {y | k y = 0} := km (measurableSet_singleton 0)
    have h1 : ν' {y | k y = 0} = 0 := by
      rw [← kν, withDensity_apply _ mz]
      rw [setLIntegral_congr_fun mz (g := fun _ => 0) (fun y hy => hy)]; simp
    have h2 := ac1 h1
    rw [Measure.map_apply Fm mz] at h2
    rw [ae_iff]; simpa using h2
  have acμ : ν ≪ μ := by
    rw [hμ]; exact withDensity_absolutelyContinuous' (km.comp Fm).aemeasurable hne
  have μnull : μ Sᶜ = 0 := by rw [hμ]; exact withDensity_absolutelyContinuous _ _ Snull
  have aeSμ : ∀ᵐ ξ ∂μ, ξ ∈ S := μnull
  have cμ : ∀ g ∈ Lg Γ ρ, ∀ E, MeasurableSet E → μ (act g.1 ⁻¹' E) =
      ∫⁻ η in E, ENNReal.ofReal (Q g.2⁻¹ (F η) ^ (-s')) ∂μ := by
    intro g hg
    have hg2 : toG g.2 ∈ ρ.range := by obtain ⟨h, h'⟩ := hg; exact ⟨⟨toG g.1, h⟩, h'.symm⟩
    have wm : Measurable (fun η => ENNReal.ofReal (Q g.2⁻¹ η ^ (-s'))) :=
      ((Q_cont _).measurable.pow_const _).ennreal_ofReal
    have cl : ∀ E : Set Bd, IsClosed E → μ (act g.1 ⁻¹' E) = ∫⁻ η in E, ENNReal.ofReal (Q g.2⁻¹ (F η) ^ (-s')) ∂μ := by
      intro E hE
      have cD : IsCompact (F '' (E ∩ S)) := (hE.inter Scl).isCompact.image_of_continuousOn (Fc.mono inter_subset_right)
      obtain ⟨D, hD⟩ : ∃ D, D = F '' (E ∩ S) := ⟨_, rfl⟩
      rw [← hD] at cD
      have mD : MeasurableSet D := cD.isClosed.measurableSet
      have memD : ∀ ξ ∈ S, (F ξ ∈ D ↔ ξ ∈ E) := by
        intro ξ hξ
        rw [hD]
        constructor
        · rintro ⟨y, ⟨hy, hyS⟩, e⟩; rw [← Fi hyS hξ e]; exact hy
        · intro h; exact ⟨ξ, ⟨h, hξ⟩, rfl⟩
      have e1 : μ (act g.1 ⁻¹' E) = ν' (act g.2 ⁻¹' D) := by
        rw [← μmap, Measure.map_apply Fm (act_meas _ mD)]
        apply measure_congr
        filter_upwards [aeSμ] with ξ hξ
        apply propext
        show act g.1 ξ ∈ E ↔ act g.2 (F ξ) ∈ D
        rw [← Fe g hg ξ hξ, memD _ (inv g hg ξ hξ)]
      have e2 : ∫⁻ η in D, ENNReal.ofReal (Q g.2⁻¹ η ^ (-s')) ∂ν' = ∫⁻ η in E, ENNReal.ofReal (Q g.2⁻¹ (F η) ^ (-s')) ∂μ := by
        rw [← μmap, setLIntegral_map mD wm Fm]
        apply setLIntegral_congr
        filter_upwards [aeSμ] with ξ hξ
        exact propext (memD ξ hξ)
      rw [e1, conf_Q hν' hg2 mD, e2]
    have meq : μ.map (act g.1) = μ.withDensity (fun η => ENNReal.ofReal (Q g.2⁻¹ (F η) ^ (-s'))) := by
      have : IsFiniteMeasure (μ.map (act g.1)) := Measure.isFiniteMeasure_map _ _
      refine ext_of_generate_finite {E : Set Bd | IsClosed E} (by rw [← borel_eq_generateFrom_isClosed]; rfl)
        isPiSystem_isClosed ?_ ?_
      · intro E hE
        have hE' : IsClosed E := hE
        rw [Measure.map_apply (act_meas _) hE'.measurableSet, withDensity_apply _ hE'.measurableSet]
        exact cl E hE'
      · rw [Measure.map_apply (act_meas _) MeasurableSet.univ, withDensity_apply _ MeasurableSet.univ]
        exact cl univ isClosed_univ
    intro E hE
    rw [← Measure.map_apply (act_meas _) hE, meq, withDensity_apply _ hE]
  have C : Core (Lg Γ ρ) F S ν μ s s' (fun ξ => k (F ξ)) :=
    { finν := inferInstance, finμ := μfin, closed := Scl, ne := Sne, supp := Ssupp, null := Snull, hm := km.comp Fm,
      μeq := hμ, ac := acμ, fm := Fm, fc := Fc, fi := Fi, inv := inv, eqv := Fe, cν := cν, cμ := cμ,
      fin1 := Lg_fin1 hd, fin2 := Lg_fin2 hρi hρd,
      orb := by
        intro ξ E hE
        obtain ⟨A, hA, h⟩ := zar_orb hz ξ E hE
        obtain ⟨B, hB⟩ := Lg_ex ρ hA
        exact ⟨(A, B), hB, h⟩ }
  obtain ⟨R, hR, hpos⟩ := hts C s0 (not_summ s0 hdiv)
  have hi : ∫⁻ x, k (F x) ∂ν ≠ ⊤ := by
    have : μ univ = ∫⁻ x, k (F x) ∂ν := by rw [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← this]; exact measure_ne_top _ _
  have fr := (frequently_ae_iff.2 hpos).and_eventually ((dens (km.comp Fm) hi).and hne)
  obtain ⟨x0, hx0, ⟨hfin, hdens⟩, hnz⟩ := fr.exists
  obtain ⟨a, a', g, Z⟩ := sq_exists C hR hx0
  have spos : 0 < s := pos_gen C Z (m := ν) (fun _ h => h) measurable_id continuousOn_id (injOn_id S) (MonoidHom.fst _ _)
    cν Z.l1 Z.t1
  have spos' : 0 < s' := pos_gen C Z (m := μ) acμ Fm Fc Fi (MonoidHom.snd _ _) cμ Z.l2 Z.t2
  obtain ⟨aS, Fa⟩ := limpt Scl Fc Fi inv Fe C.ex Z.mem Z.t1 Z.t2 Z.l1 Z.l2
  have hnz' : 0 < k (F x0) := pos_iff_ne_zero.2 hnz
  let O : Set Bd := {x | ∃ g ∈ Lg Γ ρ, x = act g.1 a}
  have OS : O ⊆ S := by rintro x ⟨g, hg, rfl⟩; exact inv g hg a aS
  have Oinv : ∀ g ∈ Lg Γ ρ, ∀ x ∈ O, act g.1 x ∈ O := by
    rintro g hg x ⟨l, hl, rfl⟩
    exact ⟨g * l, mul_mem hg hl, (act_mul _ _ _).symm⟩
  have Oex : ∀ E : Set Bd, E.Finite → ∃ x ∈ O, x ∉ E := by
    intro E hE
    obtain ⟨g, hg, h⟩ := C.orb a E hE
    exact ⟨_, ⟨g, hg, rfl⟩, h⟩
  have CR : ∀ x1 ∈ O, ∀ x2 ∈ O, ∀ y ∈ S, ∀ z ∈ S, x1 ≠ y → x2 ≠ z → x2 ≠ y → x1 ≠ z →
      s * cr x1 x2 y z = s' * cr (F x1) (F x2) (F y) (F z) := by
    rintro x1 ⟨k1, hk1, rfl⟩ x2 ⟨k2, hk2, rfl⟩ y hy z hz n1 n2 n3 n4
    exact cr_gen C s0 Z hdens hnz' hfin aS Fa hk1 hk2 hy hz n1 n2 n3 n4
  obtain ⟨x1, o1, -⟩ := Oex ∅ finite_empty
  obtain ⟨x2, o2, n2⟩ := Oex {x1} (finite_singleton _)
  obtain ⟨x3, o3, n3⟩ := Oex {x1, x2} (Set.toFinite _)
  obtain ⟨x4, o4, n4⟩ := Oex {x1, x2, x3} (Set.toFinite _)
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at n2 n3 n4
  have Fne : ∀ {x y : Bd}, x ∈ O → y ∈ O → x ≠ y → F x ≠ F y := fun hx hy h e => h (Fi (OS hx) (OS hy) e)
  have t1 : s / s' = 1 := by
    refine t_one (Ne.symm n2) (Ne.symm n3.1) (Ne.symm n4.1) (Ne.symm n3.2) (Ne.symm n4.2.1) (Ne.symm n4.2.2)
      (Fne o1 o2 (Ne.symm n2)) (Fne o1 o3 (Ne.symm n3.1)) (Fne o1 o4 (Ne.symm n4.1)) (Fne o2 o3 (Ne.symm n3.2))
      (Fne o2 o4 (Ne.symm n4.2.1)) (Fne o3 o4 (Ne.symm n4.2.2)) (by positivity) ?_ ?_
    · have := CR x1 o1 x2 o2 x3 (OS o3) x4 (OS o4) (Ne.symm n3.1) (Ne.symm n4.2.1) (Ne.symm n3.2) (Ne.symm n4.1)
      field_simp; linarith
    · have := CR x1 o1 x3 o3 x2 (OS o2) x4 (OS o4) (Ne.symm n2) (Ne.symm n4.2.2) n3.2 (Ne.symm n4.1)
      field_simp; linarith
  have ss : s = s' := by rwa [div_eq_one_iff_eq spos'.ne'] at t1
  obtain ⟨M, hM⟩ := mob (Fi.mono OS) o1 o2 o3 (Ne.symm n2) n3.1 n3.2 (fun x1 h1 x2 h2 y hy z hz e1 e2 e3 e4 => by
    have := CR x1 h1 x2 h2 y (OS hy) z (OS hz) e1 e2 e3 e4
    rw [← ss] at this
    exact mul_left_cancel₀ spos.ne' this)
  refine ⟨M, fun g hg => ?_⟩
  have := conj_of hM o1 o2 o3 (Ne.symm n2) n3.1 n3.2 Oinv (fun g hg x hx => Fe g hg x (OS hx)) hg
  rw [← cj_coe] at this
  rw [toG_eq_iff]
  rcases this with h | h
  · left
    apply Subtype.ext
    exact congrArg Units.val h
  · right
    apply Subtype.ext
    have := congrArg Units.val h
    rw [Units.val_neg] at this
    rw [Matrix.SpecialLinearGroup.coe_neg]; exact this

theorem forward' {Γ : Subgroup G} (hd : DiscreteTopology Γ) (hz : IsZariskiDense Γ) (ht : IsDivergenceType Γ)
    {ρ : Γ →* G} (hρi : Function.Injective ρ) (hρd : DiscreteTopology ρ.range)
    {f : Bd → Bd} (hf : IsBoundaryMap Γ ρ f)
    {ν : Measure Bd} (hν : IsConformalOfDim Γ (criticalExponent Γ) ν) (hνΛ : ν (limitSet Γ)ᶜ = 0)
    (hc : IsConformalClass ρ.range (ν.map f)) : ∃ Φ : G ≃ₜ* G, ∀ γ : Γ, Φ (γ : G) = ρ γ := by
  obtain ⟨M, hM⟩ := forward hd hz ht hρi hρd hf hν hνΛ hc
  obtain ⟨Φ, hΦ⟩ := exists_ext M
  refine ⟨Φ, fun γ => ?_⟩
  obtain ⟨A, hA⟩ := toG_surj (γ : G)
  have h : toG A ∈ Γ := by rw [hA]; exact γ.2
  obtain ⟨B, hB⟩ := Lg_ex ρ h
  have := hM _ hB
  rw [← hA, hΦ, ← this]
  obtain ⟨h1, h2⟩ := hB
  rw [h2]; congr 1; exact Subtype.ext hA

theorem act_neg (A : SL(2, ℝ)) (ξ : Bd) : act (-A) ξ = act A ξ := by
  have e : ∀ i j, (-A) i j = -(A i j) := fun i j => by simp
  induction ξ using OnePoint.rec with
  | infty => rw [act_inf, act_inf]; simp only [e, neg_eq_zero, neg_div_neg_eq]
  | coe x =>
    rw [act_some, act_some]; simp only [e]
    have : -A 1 0 * x + -A 1 1 = -(A 1 0 * x + A 1 1) := by ring
    have h2 : -A 0 0 * x + -A 0 1 = -(A 0 0 * x + A 0 1) := by ring
    rw [this, h2]; simp only [neg_eq_zero, neg_div_neg_eq]

theorem act_congr {A B : SL(2, ℝ)} (h : toG A = toG B) (ξ : Bd) : act A ξ = act B ξ := by
  rcases (toG_eq_iff A B).1 h with h | h
  · rw [h]
  · rw [h, act_neg]

def uu (t : ℝ) : SL(2, ℝ) := ⟨!![1, t; 0, 1], by simp [Matrix.det_fin_two]⟩
def vv (t : ℝ) : SL(2, ℝ) := ⟨!![1, 0; t, 1], by simp [Matrix.det_fin_two]⟩
theorem u00 (t : ℝ) : uu t 0 0 = 1 := rfl
theorem u01 (t : ℝ) : uu t 0 1 = t := rfl
theorem u10 (t : ℝ) : uu t 1 0 = 0 := rfl
theorem u11 (t : ℝ) : uu t 1 1 = 1 := rfl
theorem v00 (t : ℝ) : vv t 0 0 = 1 := rfl
theorem v01 (t : ℝ) : vv t 0 1 = 0 := rfl
theorem v10 (t : ℝ) : vv t 1 0 = t := rfl
theorem v11 (t : ℝ) : vv t 1 1 = 1 := rfl
theorem uu_add (s t : ℝ) : uu (s + t) = uu s * uu t := by
  apply ext4 <;> simp only [mul_e, u00, u01, u10, u11] <;> ring
theorem vv_add (s t : ℝ) : vv (s + t) = vv s * vv t := by
  apply ext4 <;> simp only [mul_e, v00, v01, v10, v11] <;> ring
theorem uu_zero : uu 0 = 1 := by apply ext4 <;> simp [u00, u01, u10, u11]
theorem vv_zero : vv 0 = 1 := by apply ext4 <;> simp [v00, v01, v10, v11]
theorem decomp (A : SL(2, ℝ)) : ∃ a b c d : ℝ, A = uu a * vv b * uu c * vv d := by
  have D := det2 A
  have key : ∀ B : SL(2, ℝ), B 1 0 ≠ 0 → ∃ a b c : ℝ, B = uu a * vv b * uu c := by
    intro B hB
    have D := det2 B
    refine ⟨(B 0 0 - 1) / B 1 0, B 1 0, (B 1 1 - 1) / B 1 0, ?_⟩
    apply ext4 <;> simp only [mul_e, u00, u01, u10, u11, v00, v01, v10, v11] <;> field_simp <;> linarith
  by_cases h : A 1 0 = 0
  · have h1 : A 1 1 ≠ 0 := by intro z; rw [h, z] at D; norm_num at D
    obtain ⟨a, b, c, e⟩ := key (A * vv 1) (by
      simp [mul_e, v00, v01, v10, v11, h, h1])
    refine ⟨a, b, c, -1, ?_⟩
    rw [← e, mul_assoc, ← vv_add]; simp [vv_zero]
  · obtain ⟨a, b, c, e⟩ := key A h
    exact ⟨a, b, c, 0, by rw [vv_zero, mul_one]; exact e⟩

theorem comm_uu {A : SL(2, ℝ)} {c : ℝ} (hc : c ≠ 0) (h : toG A * toG (uu c) = toG (uu c) * toG A) :
    ∃ s, toG A = toG (uu s) := by
  rw [← map_mul, ← map_mul, toG_eq_iff] at h
  have D := det2 A
  have h' : A 1 0 = 0 ∧ A 0 0 = A 1 1 := by
    rcases h with h | h
    · have e1 := congrArg (fun B : SL(2, ℝ) => B 0 0) h
      have e2 := congrArg (fun B : SL(2, ℝ) => B 0 1) h
      simp [mul_e, u00, u01, u10, u11] at e1 e2
      refine ⟨by rcases e1 with e1 | e1; exact absurd e1 hc; exact e1, ?_⟩
      apply mul_right_cancel₀ hc; linarith
    · exfalso
      have e1 := congrArg (fun B : SL(2, ℝ) => B 0 0) h
      have e2 := congrArg (fun B : SL(2, ℝ) => B 1 1) h
      have e3 := congrArg (fun B : SL(2, ℝ) => B 1 0) h
      simp only [neg_e, mul_e, u00, u01, u10, u11] at e1 e2 e3
      have e3' : A 1 0 = 0 := by linarith
      rw [e3'] at e1 e2 D
      have a1 : A 0 0 = 0 := by linarith
      rw [a1] at D; norm_num at D
  obtain ⟨a, b⟩ := h'
  rw [a, ← b] at D
  have : A 0 0 * A 0 0 = 1 := by linarith
  rcases mul_self_eq_one_iff.1 this with t | t
  · refine ⟨A 0 1, (toG_eq_iff _ _).2 (Or.inl ?_)⟩
    apply ext4 <;> simp [u00, u01, u10, u11, a, ← b, t]
  · refine ⟨-A 0 1, (toG_eq_iff _ _).2 (Or.inr ?_)⟩
    apply ext4 <;> simp [u00, u01, u10, u11, a, ← b, t]

theorem cj_mul (M N : GL (Fin 2) ℝ) (A : SL(2, ℝ)) : cj (M * N) A = cj M (cj N A) := by
  apply Subtype.ext
  have h1 := congrArg Units.val (cj_coe (M * N) A)
  have h2 := congrArg Units.val (cj_coe M (cj N A))
  rw [cj_coe N A] at h2
  have : (M * N * (A : GL (Fin 2) ℝ) * (M * N)⁻¹) = M * (N * (A : GL (Fin 2) ℝ) * N⁻¹) * M⁻¹ := by group
  rw [this] at h1
  exact h1.trans h2.symm
theorem cj_one (A : SL(2, ℝ)) : cj 1 A = A := by
  apply Subtype.ext
  have h1 := congrArg Units.val (cj_coe 1 A)
  have : (1 * (A : GL (Fin 2) ℝ) * (1 : GL (Fin 2) ℝ)⁻¹) = (A : GL (Fin 2) ℝ) := by group
  rw [this] at h1; exact h1
theorem cj_sl (X A : SL(2, ℝ)) : cj (X : GL (Fin 2) ℝ) A = X * A * X⁻¹ := by
  apply Subtype.ext
  have h1 := congrArg Units.val (cj_coe (X : GL (Fin 2) ℝ) A)
  have : ((X : GL (Fin 2) ℝ) * (A : GL (Fin 2) ℝ) * (X : GL (Fin 2) ℝ)⁻¹) = ((X * A * X⁻¹ : SL(2, ℝ)) : GL (Fin 2) ℝ) := by
    simp only [map_mul, map_inv]
  rw [this] at h1; exact h1

theorem descend (q : SL(2, ℝ) → ℝ) (hq : Continuous q) (hs : ∀ A, q (-A) = q A) :
    ∃ q' : G → ℝ, Continuous q' ∧ ∀ A, q' (toG A) = q A := by
  have e : ∀ A, q (Function.surjInv toG_surj (toG A)) = q A := by
    intro A
    have := Function.surjInv_eq toG_surj (toG A)
    rcases (toG_eq_iff _ _).1 this with h | h
    · rw [h]
    · rw [h, hs]
  refine ⟨fun g => q (Function.surjInv toG_surj g), ?_, e⟩
  refine (QuotientGroup.isQuotientMap_mk (N := Subgroup.center SL(2, ℝ))).continuous_iff.2 ?_
  have : (fun g => q (Function.surjInv toG_surj g)) ∘ (QuotientGroup.mk : SL(2, ℝ) → G) = q := funext e
  rw [this]; exact hq

theorem tr_unip (Φ : G ≃ₜ* G) (w : ℝ → SL(2, ℝ)) (hw : Continuous w) (w0 : w 0 = 1)
    (hc : ∀ t > 0, ∃ X, w t = X * w 1 * X⁻¹) {B : SL(2, ℝ)} (hB : Φ (toG (w 1)) = toG B) :
    (B 0 0 + B 1 1) ^ 2 = 4 := by
  obtain ⟨q, qc, hq⟩ := descend (fun A => (A 0 0 + A 1 1) ^ 2) (((entry_cont 0 0).add (entry_cont 1 1)).pow 2)
    (fun A => by simp only [neg_e]; ring)
  have c : Continuous (fun t => q (Φ (toG (w t)))) := qc.comp (Φ.continuous_toFun.comp (toG_cont.comp hw))
  have h1 : Tendsto (fun t => q (Φ (toG (w t)))) (𝓝[>] 0) (𝓝 4) := by
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : q (Φ (toG (w 0))) = 4 := by
      rw [w0, map_one, map_one, ← map_one toG, hq, one00, one11]; norm_num
    simp only [e] at this; exact this
  have h2 : Tendsto (fun t => q (Φ (toG (w t)))) (𝓝[>] 0) (𝓝 ((B 0 0 + B 1 1) ^ 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨X, hX⟩ := hc t ht
    obtain ⟨Y, hY⟩ := toG_surj (Φ (toG X))
    have : Φ (toG (w t)) = toG (Y * B * Y⁻¹) := by
      rw [hX]; simp only [map_mul, map_inv]; rw [hB, hY]
    rw [this, hq]
    have D := det2 Y
    have : (Y * B * Y⁻¹) 0 0 + (Y * B * Y⁻¹) 1 1 = B 0 0 + B 1 1 := by
      simp only [mul_e, inv00, inv01, inv10, inv11]
      linear_combination (B 0 0 + B 1 1) * D
    show (B 0 0 + B 1 1) ^ 2 = ((Y * B * Y⁻¹) 0 0 + (Y * B * Y⁻¹) 1 1) ^ 2
    rw [this]
  exact tendsto_nhds_unique h2 h1

/-- diagonal matrix -/
noncomputable def dg (r : ℝ) (h : r ≠ 0) : SL(2, ℝ) := ⟨!![r, 0; 0, r⁻¹], by rw [Matrix.det_fin_two_of]; field_simp; ring⟩
theorem uu_cont : Continuous uu := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem vv_cont : Continuous vv := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop
theorem uu_cj (t : ℝ) (ht : 0 < t) : ∃ X, uu t = X * uu 1 * X⁻¹ := by
  have h := (Real.sqrt_pos.2 ht).ne'
  have e := Real.mul_self_sqrt ht.le
  refine ⟨dg (Real.sqrt t) h, ?_⟩
  have d0 : dg (Real.sqrt t) h 0 0 = Real.sqrt t := rfl
  have d1 : dg (Real.sqrt t) h 0 1 = 0 := rfl
  have d2 : dg (Real.sqrt t) h 1 0 = 0 := rfl
  have d3 : dg (Real.sqrt t) h 1 1 = (Real.sqrt t)⁻¹ := rfl
  apply ext4 <;> simp only [mul_e, inv00, inv01, inv10, inv11, u00, u01, u10, u11, d0, d1, d2, d3]
  · field_simp; ring
  · linarith
  · ring
  · field_simp; ring
theorem vv_cj (t : ℝ) (ht : 0 < t) : ∃ X, vv t = X * vv 1 * X⁻¹ := by
  have h := (Real.sqrt_pos.2 ht).ne'
  have e := Real.mul_self_sqrt ht.le
  refine ⟨(dg (Real.sqrt t) h)⁻¹, ?_⟩
  have d0 : dg (Real.sqrt t) h 0 0 = Real.sqrt t := rfl
  have d1 : dg (Real.sqrt t) h 0 1 = 0 := rfl
  have d2 : dg (Real.sqrt t) h 1 0 = 0 := rfl
  have d3 : dg (Real.sqrt t) h 1 1 = (Real.sqrt t)⁻¹ := rfl
  apply ext4 <;> simp only [inv_inv, mul_e, inv00, inv01, inv10, inv11, v00, v01, v10, v11, d0, d1, d2, d3]
  · field_simp; ring
  · ring
  · linarith
  · field_simp; ring

theorem pick_sign {B : SL(2, ℝ)} (h : (B 0 0 + B 1 1) ^ 2 = 4) : ∃ B' : SL(2, ℝ), toG B' = toG B ∧ B' 0 0 + B' 1 1 = 2 := by
  have : (B 0 0 + B 1 1 - 2) * (B 0 0 + B 1 1 + 2) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · exact ⟨B, rfl, by linarith⟩
  · refine ⟨-B, (toG_eq_iff _ _).2 (Or.inr rfl), ?_⟩
    rw [neg_e, neg_e]; linarith

theorem sl_ext_gl {A : SL(2, ℝ)} {M : GL (Fin 2) ℝ} {B : SL(2, ℝ)}
    (h : (B : Matrix (Fin 2) (Fin 2) ℝ) * (M : Matrix (Fin 2) (Fin 2) ℝ) = M * (A : Matrix (Fin 2) (Fin 2) ℝ)) : cj M A = B := by
  apply Subtype.ext
  have h1 := congrArg Units.val (cj_coe M A)
  have : M * (A : GL (Fin 2) ℝ) * M⁻¹ = (B : GL (Fin 2) ℝ) := by
    rw [mul_inv_eq_iff_eq_mul]; apply Units.ext; exact h.symm
  rw [this] at h1; exact h1

theorem unip_conj {B : SL(2, ℝ)} (h : B 0 0 + B 1 1 = 2) (h1 : toG B ≠ 1) : ∃ M : GL (Fin 2) ℝ, cj M (uu 1) = B := by
  have D := det2 B
  by_cases c : B 1 0 = 0
  · have n0 : (B 0 0 - 1) ^ 2 = 0 := by
      have d : B 1 1 = 2 - B 0 0 := by linarith
      rw [c, d] at D; linear_combination -D
    have n1 : B 0 0 = 1 := by have := pow_eq_zero_iff (two_ne_zero) |>.1 n0; linarith
    have n2 : B 1 1 = 1 := by linarith
    have b : B 0 1 ≠ 0 := by
      intro b; apply h1
      rw [toG_one_iff]; left; apply ext4 <;> simp [n1, n2, b, c]
    refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![B 0 1, 0; 0, 1] (by rw [Matrix.det_fin_two_of]; simpa using b), sl_ext_gl ?_⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j
    · show B 0 0 * B 0 1 + B 0 1 * 0 = B 0 1 * 1 + 0 * 0; rw [n1]; ring
    · show B 0 0 * 0 + B 0 1 * 1 = B 0 1 * 1 + 0 * 1; ring
    · show B 1 0 * B 0 1 + B 1 1 * 0 = 0 * 1 + 1 * 0; rw [c]; ring
    · show B 1 0 * 0 + B 1 1 * 1 = 0 * 1 + 1 * 1; rw [n2]; ring
  · refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![B 0 0 - 1, 1; B 1 0, 0] (by rw [Matrix.det_fin_two_of]; simpa using c), sl_ext_gl ?_⟩
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have d : B 1 1 = 2 - B 0 0 := by linarith
    rw [d] at D
    fin_cases i <;> fin_cases j
    · show B 0 0 * (B 0 0 - 1) + B 0 1 * B 1 0 = (B 0 0 - 1) * 1 + 1 * 0; linarith
    · show B 0 0 * 1 + B 0 1 * 0 = (B 0 0 - 1) * 1 + 1 * 1; ring
    · show B 1 0 * (B 0 0 - 1) + B 1 1 * B 1 0 = B 1 0 * 1 + 0 * 0; rw [d]; ring
    · show B 1 0 * 1 + B 1 1 * 0 = B 1 0 * 1 + 0 * 1; ring

theorem uu_inj {s t : ℝ} (h : toG (uu s) = toG (uu t)) : s = t := by
  rcases (toG_eq_iff _ _).1 h with e | e
  · have := congrArg (fun B : SL(2, ℝ) => B 0 1) e; simpa [u01] using this
  · have := congrArg (fun B : SL(2, ℝ) => B 0 0) e; simp only [neg_e, u00] at this; norm_num at this

theorem uu_all (Ψ : G ≃ₜ* G) (h : Ψ (toG (uu 1)) = toG (uu 1)) (t : ℝ) : Ψ (toG (uu t)) = toG (uu t) := by
  have ex : ∀ t, ∃ s, Ψ (toG (uu t)) = toG (uu s) := by
    intro t
    obtain ⟨A, hA⟩ := toG_surj (Ψ (toG (uu t)))
    have cm : uu t * uu 1 = uu 1 * uu t := by rw [← uu_add, ← uu_add, add_comm]
    obtain ⟨s, hs⟩ := comm_uu (A := A) (c := 1) one_ne_zero (by
      rw [hA, ← h, ← map_mul, ← map_mul, ← map_mul, ← map_mul, cm])
    exact ⟨s, by rw [← hA, hs]⟩
  choose φ hφ using ex
  have add : ∀ s t, φ (s + t) = φ s + φ t := by
    intro s t
    apply uu_inj
    rw [← hφ, uu_add, uu_add, map_mul, map_mul, hφ, hφ, map_mul]
  obtain ⟨q, qc, hq⟩ := descend (fun A => A 0 1 * A 1 1) ((entry_cont 0 1).mul (entry_cont 1 1))
    (fun A => by simp only [neg_e]; ring)
  have φe : ∀ t, φ t = q (Ψ (toG (uu t))) := by
    intro t; rw [hφ, hq, u01, u11, mul_one]
  have φc : Continuous φ := by
    have : φ = fun t => q (Ψ (toG (uu t))) := funext φe
    rw [this]; exact qc.comp (Ψ.continuous_toFun.comp (toG_cont.comp uu_cont))
  have φ1 : φ 1 = 1 := uu_inj (by rw [← hφ, h])
  let φ' : ℝ →+ ℝ := AddMonoidHom.mk' φ add
  have := map_real_smul φ' φc t 1
  have e : φ t = t := by
    have h2 : φ (t • 1) = t • φ 1 := this
    rwa [φ1, smul_eq_mul, mul_one] at h2
  rw [hφ, e]

theorem normal_case (Ψ : G ≃ₜ* G) (h : Ψ (toG (uu 1)) = toG (uu 1)) :
    ∃ x : ℝ, ∀ A, Ψ (toG A) = toG (cj (uu x : SL(2, ℝ)) A) := by
  have hu := uu_all Ψ h
  obtain ⟨B0, hB0⟩ := toG_surj (Ψ (toG (vv 1)))
  obtain ⟨B, hB, tr⟩ := pick_sign (tr_unip Ψ vv vv_cont vv_zero vv_cj hB0.symm)
  rw [hB0] at hB
  have D := det2 B
  have c : B 1 0 ≠ 0 := by
    intro c
    have n0 : (B 0 0 - 1) ^ 2 = 0 := by
      have d : B 1 1 = 2 - B 0 0 := by linarith
      rw [c, d] at D; linear_combination -D
    have n1 : B 0 0 = 1 := by have := pow_eq_zero_iff (two_ne_zero) |>.1 n0; linarith
    have n2 : B 1 1 = 1 := by linarith
    have : B = uu (B 0 1) := by apply ext4 <;> simp [u00, u01, u10, u11, n1, n2, c]
    rw [this, ← hu] at hB
    have := Ψ.injective hB
    rcases (toG_eq_iff _ _).1 this with e | e
    · have := congrArg (fun B : SL(2, ℝ) => B 1 0) e; simp [u10, v10] at this
    · have := congrArg (fun B : SL(2, ℝ) => B 1 0) e; simp [u10, v10] at this
  obtain ⟨x, hx⟩ : ∃ x, x = (B 0 0 - 1) / B 1 0 := ⟨_, rfl⟩
  have hx' : x * B 1 0 = B 0 0 - 1 := by rw [hx]; field_simp
  obtain ⟨Θ, hΘ⟩ := exists_ext (uu (-x) : SL(2, ℝ))
  have ui : (uu (-x))⁻¹ = uu x := by
    rw [inv_eq_iff_mul_eq_one, ← uu_add]; simp [uu_zero]
  have conjB : uu (-x) * B * uu x = vv (B 1 0) := by
    have d : B 1 1 = 2 - B 0 0 := by linarith
    rw [d] at D
    apply ext4 <;> simp only [mul_e, u00, u01, u10, u11, v00, v01, v10, v11]
    · linarith
    · apply mul_right_cancel₀ c; rw [d]
      linear_combination (B 0 0 - 1 - x * B 1 0) * hx' - D
    · ring
    · rw [d]; linarith
  have P1 : ∀ t, Θ (Ψ (toG (uu t))) = toG (uu t) := by
    intro t; rw [hu, hΘ, cj_sl, ui, ← uu_add, ← uu_add]; congr 2; ring
  have P2 : Θ (Ψ (toG (vv 1))) = toG (vv (B 1 0)) := by
    rw [← hB, hΘ, cj_sl, ui, conjB]
  obtain ⟨k, hk⟩ : ∃ k, k = B 1 0 := ⟨_, rfl⟩
  rw [← hk] at P2 c
  have R : toG (uu 1 * (vv 1)⁻¹ * uu 1 * (uu 1 * (vv 1)⁻¹ * uu 1)) = 1 := by
    rw [toG_one_iff]; right
    apply ext4 <;> simp [mul_e, u00, u01, u10, u11, v00, v01, v10, v11, inv00, inv01, inv10, inv11]
  have R' := congrArg (fun g => Θ (Ψ g)) R
  simp only [map_mul, map_inv, map_one, P1, P2] at R'
  simp only [← map_mul, ← map_inv] at R'
  rw [toG_one_iff] at R'
  have k1 : k = 1 := by
    have : k * (1 - k) = 0 := by
      rcases R' with R' | R'
      · have := congrArg (fun B : SL(2, ℝ) => B 1 0) R'
        simp only [mul_e, u00, u01, u10, u11, v00, v01, v10, v11, inv00, inv01, inv10, inv11, one10] at this
        linarith
      · have := congrArg (fun B : SL(2, ℝ) => B 1 0) R'
        simp only [neg_e, mul_e, u00, u01, u10, u11, v00, v01, v10, v11, inv00, inv01, inv10, inv11, one10] at this
        linarith
    have := (mul_eq_zero.1 this).resolve_left c
    linarith
  rw [k1] at P2
  have P3 : ∀ t, Θ (Ψ (toG (vv t))) = toG (vv t) := by
    intro t
    have : vv t = (uu 1 * (vv 1)⁻¹ * uu 1) * uu (-t) * (uu 1 * (vv 1)⁻¹ * uu 1)⁻¹ := by
      apply ext4 <;> simp only [mul_e, u00, u01, u10, u11, v00, v01, v10, v11, inv00, inv01, inv10, inv11] <;> ring
    rw [this]; simp only [map_mul, map_inv, P1, P2]
  refine ⟨x, fun A => ?_⟩
  apply Θ.injective
  rw [hΘ, ← cj_mul]
  have e : ((uu (-x) : SL(2, ℝ)) : GL (Fin 2) ℝ) * ((uu x : SL(2, ℝ)) : GL (Fin 2) ℝ) = 1 := by
    rw [← map_mul, ← uu_add]; simp [uu_zero]
  rw [e, cj_one]
  obtain ⟨a, b, c, d, rfl⟩ := decomp A
  simp only [map_mul, P1, P3]

theorem classify (Φ : G ≃ₜ* G) : ∃ M : GL (Fin 2) ℝ, ∀ A, Φ (toG A) = toG (cj M A) := by
  obtain ⟨B0, hB0⟩ := toG_surj (Φ (toG (uu 1)))
  obtain ⟨B, hB, tr⟩ := pick_sign (tr_unip Φ uu uu_cont uu_zero uu_cj hB0.symm)
  rw [hB0] at hB
  obtain ⟨M, hM⟩ := unip_conj tr (by
    rw [hB]; intro e
    have := Φ.injective (e.trans (map_one Φ).symm)
    rw [← map_one toG, ← uu_zero] at this
    exact one_ne_zero (uu_inj this))
  obtain ⟨Θ, hΘ⟩ := exists_ext M⁻¹
  obtain ⟨x, hx⟩ := normal_case (Φ.trans Θ) (by
    show Θ (Φ (toG (uu 1))) = _
    rw [← hB, hΘ, ← hM, ← cj_mul, inv_mul_cancel, cj_one])
  refine ⟨M * (uu x : SL(2, ℝ)), fun A => ?_⟩
  apply Θ.injective
  have : Θ (Φ (toG A)) = toG (cj (uu x : SL(2, ℝ)) A) := hx A
  rw [this, hΘ, ← cj_mul, inv_mul_cancel_left]

/-- stretch factor squared, general matrix -/
noncomputable def QG (A : GL (Fin 2) ℝ) (ξ : Bd) : ℝ :=
  ((A 0 0 * xx ξ + A 0 1 * yy ξ) ^ 2 + (A 1 0 * xx ξ + A 1 1 * yy ξ) ^ 2) / nn ξ
theorem QG_coe (A : SL(2, ℝ)) (ξ : Bd) : QG (A : GL (Fin 2) ℝ) ξ = Q A ξ := rfl
theorem QG_eq {A : GL (Fin 2) ℝ} {ξ : Bd} {k : ℝ} (h0 : A 0 0 * xx ξ + A 0 1 * yy ξ = k * xx (A • ξ))
    (h1 : A 1 0 * xx ξ + A 1 1 * yy ξ = k * yy (A • ξ)) : QG A ξ = k ^ 2 * nn (A • ξ) / nn ξ := by
  unfold QG; rw [h0, h1]; unfold nn; ring
theorem QG_pos (A : GL (Fin 2) ℝ) (ξ : Bd) : 0 < QG A ξ := by
  obtain ⟨k, hk, h0, h1⟩ := gl_vec A ξ
  rw [QG_eq h0 h1]
  have a := nn_pos ξ
  have b := nn_pos (A • ξ)
  positivity
theorem gl_mul_e (A B : GL (Fin 2) ℝ) (i j : Fin 2) : (A * B) i j = A i 0 * B 0 j + A i 1 * B 1 j := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
theorem QG_mul (M A : GL (Fin 2) ℝ) (ξ : Bd) : QG (M * A) ξ = QG M (A • ξ) * QG A ξ := by
  obtain ⟨k, hk, h0, h1⟩ := gl_vec A ξ
  have a := (nn_pos ξ).ne'
  have b := (nn_pos (A • ξ)).ne'
  rw [QG_eq h0 h1]
  unfold QG
  rw [gl_mul_e, gl_mul_e, gl_mul_e, gl_mul_e]
  have e0 : (M 0 0 * A 0 0 + M 0 1 * A 1 0) * xx ξ + (M 0 0 * A 0 1 + M 0 1 * A 1 1) * yy ξ
      = k * (M 0 0 * xx (A • ξ) + M 0 1 * yy (A • ξ)) := by linear_combination M 0 0 * h0 + M 0 1 * h1
  have e1 : (M 1 0 * A 0 0 + M 1 1 * A 1 0) * xx ξ + (M 1 0 * A 0 1 + M 1 1 * A 1 1) * yy ξ
      = k * (M 1 0 * xx (A • ξ) + M 1 1 * yy (A • ξ)) := by linear_combination M 1 0 * h0 + M 1 1 * h1
  rw [e0, e1]
  field_simp
theorem Q_neg (A : SL(2, ℝ)) (ξ : Bd) : Q (-A) ξ = Q A ξ := by
  unfold Q; simp only [neg_e]; congr 1; ring
theorem QG_cd (A : GL (Fin 2) ℝ) (ξ : Bd) : QG A ξ = ((A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2)
    + (A 0 0 ^ 2 + A 1 0 ^ 2 - A 0 1 ^ 2 - A 1 1 ^ 2) * cc ξ + (2 * (A 0 0 * A 0 1 + A 1 0 * A 1 1)) * dd ξ) / 2 := by
  have a := (nn_pos ξ).ne'
  unfold QG cc dd; field_simp; unfold nn; ring
theorem QG_cont (A : GL (Fin 2) ℝ) : Continuous (QG A) := by
  rw [funext (QG_cd A)]
  exact ((continuous_const.add (continuous_const.mul cc_cont)).add (continuous_const.mul dd_cont)).div_const 2

theorem gl_cont (A : GL (Fin 2) ℝ) : Continuous (fun ξ : Bd => A • ξ) := by
  have hc : Continuous (fun ξ : Bd => cc (A • ξ)) := by
    have : (fun ξ : Bd => cc (A • ξ)) = fun ξ => (((A 0 0 ^ 2 - A 1 0 ^ 2 + A 0 1 ^ 2 - A 1 1 ^ 2)
      + (A 0 0 ^ 2 - A 1 0 ^ 2 - A 0 1 ^ 2 + A 1 1 ^ 2) * cc ξ
      + 2 * (A 0 0 * A 0 1 - A 1 0 * A 1 1) * dd ξ) / 2) / QG A ξ := by
      funext ξ
      obtain ⟨k, hk, h0, h1⟩ := gl_vec A ξ
      have a := (nn_pos ξ).ne'
      have b := (nn_pos (A • ξ)).ne'
      have q := (QG_pos A ξ).ne'
      rw [eq_div_iff q, QG_eq h0 h1]
      have : ((A 0 0 ^ 2 - A 1 0 ^ 2 + A 0 1 ^ 2 - A 1 1 ^ 2)
        + (A 0 0 ^ 2 - A 1 0 ^ 2 - A 0 1 ^ 2 + A 1 1 ^ 2) * cc ξ
        + 2 * (A 0 0 * A 0 1 - A 1 0 * A 1 1) * dd ξ) / 2 =
        ((A 0 0 * xx ξ + A 0 1 * yy ξ) ^ 2 - (A 1 0 * xx ξ + A 1 1 * yy ξ) ^ 2) / nn ξ := by
        unfold cc dd; field_simp; unfold nn; ring
      rw [this, h0, h1]; unfold cc; field_simp
    rw [this]
    refine Continuous.div ?_ (QG_cont A) (fun ξ => (QG_pos A ξ).ne')
    exact ((continuous_const.add (continuous_const.mul cc_cont)).add (continuous_const.mul dd_cont)).div_const 2
  have hd : Continuous (fun ξ : Bd => dd (A • ξ)) := by
    have : (fun ξ : Bd => dd (A • ξ)) = fun ξ => ((A 0 0 * A 1 0 + A 0 1 * A 1 1)
      + (A 0 0 * A 1 0 - A 0 1 * A 1 1) * cc ξ
      + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * dd ξ) / QG A ξ := by
      funext ξ
      obtain ⟨k, hk, h0, h1⟩ := gl_vec A ξ
      have a := (nn_pos ξ).ne'
      have b := (nn_pos (A • ξ)).ne'
      have q := (QG_pos A ξ).ne'
      rw [eq_div_iff q, QG_eq h0 h1]
      have : (A 0 0 * A 1 0 + A 0 1 * A 1 1) + (A 0 0 * A 1 0 - A 0 1 * A 1 1) * cc ξ
        + (A 0 0 * A 1 1 + A 0 1 * A 1 0) * dd ξ =
        2 * ((A 0 0 * xx ξ + A 0 1 * yy ξ) * (A 1 0 * xx ξ + A 1 1 * yy ξ)) / nn ξ := by
        unfold cc dd; field_simp; unfold nn; ring
      rw [this, h0, h1]; unfold dd; field_simp
    rw [this]
    refine Continuous.div ?_ (QG_cont A) (fun ξ => (QG_pos A ξ).ne')
    exact ((continuous_const.add (continuous_const.mul cc_cont)).add (continuous_const.mul dd_cont))
  rw [iota_emb.isEmbedding.continuous_iff]
  have : iota ∘ (fun ξ : Bd => A • ξ) = fun ξ => (cc (A • ξ) : ℂ) + (dd (A • ξ) : ℂ) * Complex.I := by
    funext ξ; exact (Complex.mk_eq_add_mul_I _ _)
  rw [this]
  exact (Complex.continuous_ofReal.comp hc).add ((Complex.continuous_ofReal.comp hd).mul continuous_const)

/-- stereographic coordinates -/
noncomputable def s1 (w : OnePoint ℂ) : ℝ := w.elim 1 (fun z => 1 - 2 * (‖z‖ ^ 2 + 1)⁻¹)
/-- stereographic coordinates -/
noncomputable def s2 (w : OnePoint ℂ) : ℝ := w.elim 0 (fun z => 2 * z.re * (‖z‖ ^ 2 + 1)⁻¹)
theorem cocptC : Tendsto (fun z : ℂ => ‖z‖ ^ 2 + 1) (cocompact ℂ) atTop := by
  have t0 : Tendsto (fun t : ℂ => ‖t‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
  refine tendsto_atTop_mono (fun x => ?_) t0
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]
theorem s1_cont : Continuous s1 := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [Filter.coclosedCompact_eq_cocompact]
    have e2 : s1 OnePoint.infty = 1 - 2 * 0 := by show (1 : ℝ) = _; norm_num
    rw [e2]
    exact tendsto_const_nhds.sub ((tendsto_inv_atTop_zero.comp cocptC).const_mul 2)
  · show Continuous (fun z : ℂ => 1 - 2 * (‖z‖ ^ 2 + 1)⁻¹)
    refine continuous_const.sub (continuous_const.mul (Continuous.inv₀ (by fun_prop) (fun z => by positivity)))
theorem s2_cont : Continuous s2 := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [Filter.coclosedCompact_eq_cocompact]
    have e2 : s2 OnePoint.infty = 0 := rfl
    rw [e2]
    have t0 : Tendsto (fun t : ℂ => ‖t‖) (cocompact ℂ) atTop := tendsto_norm_cocompact_atTop
    have t1 : Tendsto (fun t : ℂ => 2 * ‖t‖⁻¹) (cocompact ℂ) (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp t0).const_mul 2
      rw [mul_zero] at this; exact this
    refine squeeze_zero_norm (fun z => ?_) t1
    show ‖2 * z.re * (‖z‖ ^ 2 + 1)⁻¹‖ ≤ _
    by_cases h : z = 0
    · rw [h]; norm_num
    · have h' : 0 < ‖z‖ := norm_pos_iff.2 h
      have hr := Complex.abs_re_le_norm z
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < (‖z‖ ^ 2 + 1)⁻¹ by positivity), abs_two,
        ← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) h']
      nlinarith [norm_nonneg z, abs_nonneg z.re]
  · show Continuous (fun z : ℂ => 2 * z.re * (‖z‖ ^ 2 + 1)⁻¹)
    exact ((continuous_const.mul Complex.continuous_re).mul (Continuous.inv₀ (by fun_prop) (fun z => by positivity)))

theorem s_real (y : Bd) : s1 (OnePoint.map (fun x : ℝ => (x : ℂ)) y) = cc y ∧
    s2 (OnePoint.map (fun x : ℝ => (x : ℂ)) y) = dd y := by
  induction y using OnePoint.rec with
  | infty =>
    constructor
    · show (1 : ℝ) = _; unfold cc nn; rw [xi, yi]; norm_num
    · show (0 : ℝ) = _; unfold dd nn; rw [xi, yi]; norm_num
  | coe x =>
    have h : x ^ 2 + 1 ≠ 0 := by positivity
    have h' : x ^ 2 + 1 ^ 2 ≠ 0 := by positivity
    have n : ‖(x : ℂ)‖ ^ 2 = x ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    constructor
    · show 1 - 2 * (‖(x : ℂ)‖ ^ 2 + 1)⁻¹ = _
      rw [n]; unfold cc nn; rw [xr, yr]; field_simp; ring
    · show 2 * (x : ℂ).re * (‖(x : ℂ)‖ ^ 2 + 1)⁻¹ = _
      rw [n, Complex.ofReal_re]; unfold dd nn; rw [xr, yr]; field_simp

theorem s_orb (A : SL(2, ℝ)) : s1 (((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) = -UU A⁻¹ / T A ∧
    s2 (((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ)) = -VV A⁻¹ / T A := by
  have D := det2 A
  have h : A 1 0 ^ 2 + A 1 1 ^ 2 ≠ 0 := by
    intro h
    have h1 : A 1 0 = 0 := by nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    have h2 : A 1 1 = 0 := by nlinarith [sq_nonneg (A 1 0), sq_nonneg (A 1 1)]
    rw [h1, h2] at D; norm_num at D
  have tp := (T_pos A).ne'
  rw [orb_im]
  have n : ‖(⟨(A 0 0 * A 1 0 + A 0 1 * A 1 1) / (A 1 0 ^ 2 + A 1 1 ^ 2), 1 / (A 1 0 ^ 2 + A 1 1 ^ 2)⟩ : ℂ)‖ ^ 2 + 1
      = T A / (A 1 0 ^ 2 + A 1 1 ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_mk]
    have D2 : (A 0 0 * A 1 0 + A 0 1 * A 1 1) ^ 2 + 1 = (A 0 0 ^ 2 + A 0 1 ^ 2) * (A 1 0 ^ 2 + A 1 1 ^ 2) := by
      linear_combination (-(A 0 0 * A 1 1 - A 0 1 * A 1 0 + 1)) * D
    field_simp
    unfold T
    linear_combination D2
  constructor
  · show 1 - 2 * (_ + 1)⁻¹ = _
    rw [n]; unfold UU; rw [inv00, inv01, inv10, inv11]; field_simp; unfold T; ring
  · show 2 * _ * (_ + 1)⁻¹ = _
    rw [n]; unfold VV; rw [inv00, inv01, inv10, inv11]; field_simp; ring

theorem lim_seq {Γ : Subgroup G} (hd : DiscreteTopology Γ) {y : Bd} (hy : y ∈ limitSet Γ) :
    ∃ A : ℕ → SL(2, ℝ), (∀ n, toG (A n) ∈ Γ) ∧ Tendsto (fun n => T (A n)) atTop atTop ∧ Lim A y := by
  obtain ⟨y', hy'⟩ : ∃ y' : OnePoint ℂ, y' = OnePoint.map (fun x : ℝ => (x : ℂ)) y := ⟨_, rfl⟩
  have hc : y' ∈ closure {z : OnePoint ℂ | ∃ A : SL(2, ℝ), toG A ∈ Γ ∧ z = (((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ))} := by
    rw [hy']; exact hy
  have sr := s_real y
  rw [← hy'] at sr
  have ne : ∀ A : SL(2, ℝ), y' ≠ (((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ) : OnePoint ℂ) := by
    intro A e
    rw [hy'] at e
    induction y using OnePoint.rec with
    | infty => exact OnePoint.infty_ne_coe _ e
    | coe x =>
      have e' : (x : ℂ) = ((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ) := OnePoint.coe_injective e
      have := congrArg Complex.im e'
      have h2 : 0 < ((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ).im := (A • UpperHalfPlane.I : UpperHalfPlane).im_pos
      rw [← this, Complex.ofReal_im] at h2
      exact lt_irrefl _ h2
  have ex : ∀ n : ℕ, ∃ A : SL(2, ℝ), toG A ∈ Γ ∧ (n : ℝ) < T A ∧ |-UU A⁻¹ / T A - cc y| < 1 / ((n : ℝ) + 1) ∧
      |-VV A⁻¹ / T A - dd y| < 1 / ((n : ℝ) + 1) := by
    intro n
    have pn : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have fin := (disc_fin hd n).image (fun A : SL(2, ℝ) => (((A • UpperHalfPlane.I : UpperHalfPlane) : ℂ) : OnePoint ℂ))
    have U1 := fin.isClosed.isOpen_compl.mem_nhds (show y' ∈ _ᶜ from by
      rintro ⟨A, -, e⟩; exact ne A e.symm)
    have U2 : {w | |s1 w - cc y| < 1 / ((n : ℝ) + 1)} ∈ 𝓝 y' :=
      (isOpen_lt ((s1_cont.sub continuous_const).abs) continuous_const).mem_nhds (by
        show |s1 y' - cc y| < _; rw [sr.1, sub_self, abs_zero]; exact pn)
    have U3 : {w | |s2 w - dd y| < 1 / ((n : ℝ) + 1)} ∈ 𝓝 y' :=
      (isOpen_lt ((s2_cont.sub continuous_const).abs) continuous_const).mem_nhds (by
        show |s2 y' - dd y| < _; rw [sr.2, sub_self, abs_zero]; exact pn)
    obtain ⟨w, ⟨⟨w1, w2⟩, w3⟩, A, hA, hw⟩ := mem_closure_iff_nhds.1 hc _ (inter_mem (inter_mem U1 U2) U3)
    refine ⟨A, hA, ?_, ?_, ?_⟩
    · by_contra hcon
      push Not at hcon
      exact w1 ⟨A, ⟨hA, hcon⟩, hw.symm⟩
    · have : |s1 w - cc y| < 1 / ((n : ℝ) + 1) := w2
      rw [hw, (s_orb A).1] at this; exact this
    · have : |s2 w - dd y| < 1 / ((n : ℝ) + 1) := w3
      rw [hw, (s_orb A).2] at this; exact this
  choose A h1 h2 h3 h4 using ex
  refine ⟨A, h1, tendsto_atTop_mono (fun n => (h2 n).le) tendsto_natCast_atTop_atTop, fun ε he => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn η
  have t := (T_pos (A n)).ne'
  have : Q (A n)⁻¹ η / T (A n) - dl y η
      = (-(-UU (A n)⁻¹ / T (A n) - cc y) * cc η + -(-VV (A n)⁻¹ / T (A n) - dd y) * dd η) / 2 := by
    rw [Q_cd, dl_cd, T_inv]; field_simp; ring
  rw [this, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_lt_iff₀ (by norm_num)]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, abs_neg, abs_neg]
  have c := cc_le η
  have d := dd_le η
  have := mul_le_mul_of_nonneg_left c (abs_nonneg (-UU (A n)⁻¹ / T (A n) - cc y))
  have := mul_le_mul_of_nonneg_left d (abs_nonneg (-VV (A n)⁻¹ / T (A n) - dd y))
  have := h3 n
  have := h4 n
  linarith

theorem bd_unique {Γ : Subgroup G} {ρ : Γ →* G} (hd : DiscreteTopology Γ) (hi : Function.Injective ρ)
    (hρ : DiscreteTopology ρ.range) {S : Set Bd} (Scl : IsClosed S) (SΛ : S ⊆ limitSet Γ)
    (inv : ∀ g ∈ Lg Γ ρ, ∀ ξ ∈ S, act g.1 ξ ∈ S) (ex : ∀ F : Set Bd, F.Finite → ∃ ξ ∈ S, ξ ∉ F)
    {f f' : Bd → Bd} (c : ContinuousOn f S) (c' : ContinuousOn f' S) (i : InjOn f S) (i' : InjOn f' S)
    (e : ∀ g ∈ Lg Γ ρ, ∀ ξ ∈ S, f (act g.1 ξ) = act g.2 (f ξ))
    (e' : ∀ g ∈ Lg Γ ρ, ∀ ξ ∈ S, f' (act g.1 ξ) = act g.2 (f' ξ)) : ∀ y ∈ S, f y = f' y := by
  intro y hy
  obtain ⟨A, hA, tA, lA⟩ := lim_seq hd (SΛ hy)
  choose B hB using fun n => Lg_ex ρ (hA n)
  have t2 : Tendsto (fun n => T (B n)) atTop atTop := by
    rw [tendsto_atTop]
    intro N
    have fin := Lg_fin2 hi hρ N
    obtain ⟨M, hM⟩ := (fin.image (fun g => T g.1)).bddAbove
    filter_upwards [tA.eventually (eventually_gt_atTop M)] with n hn
    by_contra hc
    push Not at hc
    have : T (A n) ≤ M := hM (mem_image_of_mem (fun g : SL(2, ℝ) × SL(2, ℝ) => T g.1)
      (show (A n, B n) ∈ {g | g ∈ Lg Γ ρ ∧ T g.2 ≤ N} from ⟨hB n, hc.le⟩))
    linarith
  obtain ⟨b, φ, hφ, l⟩ := lim_exists B t2
  have r1 := limpt (g := fun n => (A (φ n), B (φ n))) Scl c i inv e ex (fun n => hB _) (tA.comp hφ.tendsto_atTop)
    (t2.comp hφ.tendsto_atTop) (lA.sub hφ) l
  have r2 := limpt (g := fun n => (A (φ n), B (φ n))) Scl c' i' inv e' ex (fun n => hB _) (tA.comp hφ.tendsto_atTop)
    (t2.comp hφ.tendsto_atTop) (lA.sub hφ) l
  rw [r1.2, r2.2]

theorem transport {Γ : Subgroup G} {ρ : Γ →* G} {M : GL (Fin 2) ℝ} (hM : ∀ g ∈ Lg Γ ρ, toG g.2 = toG (cj M g.1))
    {s : ℝ} {ν : Measure Bd} (hν : IsConformalOfDim Γ s ν) : IsConformalClass ρ.range (ν.map (fun ξ : Bd => M • ξ)) := by
  have := hν.1
  have Mm : Measurable (fun ξ : Bd => M • ξ) := (gl_cont M).measurable
  obtain ⟨w, hw⟩ : ∃ w : Bd → ℝ≥0∞, w = fun ξ => ENNReal.ofReal (QG M ξ ^ (-s)) := ⟨_, rfl⟩
  have wc : Continuous (fun ξ => QG M ξ ^ (-s)) := (QG_cont M).rpow_const (fun ξ => Or.inl (QG_pos M ξ).ne')
  have wm : Measurable w := by rw [hw]; exact wc.measurable.ennreal_ofReal
  have wne : ∀ ξ, w ξ ≠ 0 := by
    intro ξ; rw [hw]; exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (QG_pos M ξ) _)).ne'
  obtain ⟨m, hm⟩ : ∃ m, m = (ν.withDensity w).map (fun ξ : Bd => M • ξ) := ⟨_, rfl⟩
  have fin : m univ ≠ ⊤ := by
    obtain ⟨K, hK⟩ := (isCompact_range wc).bddAbove
    rw [hm, Measure.map_apply Mm MeasurableSet.univ, preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine ne_top_of_le_ne_top (b := ∫⁻ _, ENNReal.ofReal K ∂ν) ?_ (lintegral_mono fun ξ => ?_)
    · rw [lintegral_const]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
    · rw [hw]; exact ENNReal.ofReal_le_ofReal (hK ⟨ξ, rfl⟩)
  have a1 : ν ≪ ν.withDensity w := withDensity_absolutelyContinuous' wm.aemeasurable (Eventually.of_forall wne)
  have a2 : ν.withDensity w ≪ ν := withDensity_absolutelyContinuous _ _
  have b1 : ν.map (fun ξ : Bd => M • ξ) ≪ m := by rw [hm]; exact a1.map Mm
  have b2 : m ≪ ν.map (fun ξ : Bd => M • ξ) := by rw [hm]; exact a2.map Mm
  have nz : m univ ≠ 0 := by
    intro h
    have := b1 h
    rw [Measure.map_apply Mm MeasurableSet.univ, preimage_univ, measure_univ] at this
    exact one_ne_zero this
  have inz : (m univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 fin
  refine ⟨(m univ)⁻¹ • m, ⟨s, ⟨⟨?_⟩, ?_⟩⟩, ?_, ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel nz fin]
  · intro B hB
    obtain ⟨γ, hγ⟩ := hB
    obtain ⟨A, hA⟩ := toG_surj (γ : G)
    have hAΓ : toG A ∈ Γ := by rw [hA]; exact γ.2
    have hg : (A, B) ∈ Lg Γ ρ := ⟨hAΓ, by rw [← hγ]; congr 1; exact Subtype.ext hA.symm⟩
    have hBM := hM _ hg
    have act_eq : ∀ ξ : Bd, act B (M • ξ) = M • act A ξ := by
      intro ξ
      rw [act_congr hBM]
      show ((cj M A : SL(2, ℝ)) : GL (Fin 2) ℝ) • (M • ξ) = M • ((A : GL (Fin 2) ℝ) • ξ)
      rw [cj_coe, smul_smul, smul_smul]; congr 1; group
    have Q_eq : ∀ η : Bd, QG M (act A⁻¹ η) * Q A⁻¹ η = Q B⁻¹ (M • η) * QG M η := by
      intro η
      have e1 : QG (M * (A⁻¹ : SL(2, ℝ))) η = QG M (act A⁻¹ η) * Q A⁻¹ η := QG_mul _ _ _
      have e2 : Q B⁻¹ (M • η) = Q (cj M A)⁻¹ (M • η) := by
        rcases (toG_eq_iff _ _).1 hBM with h | h
        · have h' : B = cj M A := h
          rw [h']
        · have h' : B = -cj M A := h
          have : (-cj M A)⁻¹ = -(cj M A)⁻¹ := inv_neg
          rw [h', this, Q_neg]
      have e3 : QG (((cj M A)⁻¹ : SL(2, ℝ)) * M) η = Q (cj M A)⁻¹ (M • η) * QG M η := QG_mul _ _ _
      rw [← e1, e2, ← e3]; congr 1
      rw [map_inv, map_inv, cj_coe]; group
    rw [Measure.map_smul, withDensity_smul_measure]
    congr 1
    ext E hE
    simp only [dens_Q]
    have pm : ∀ X : SL(2, ℝ), Measurable (fun ξ => ENNReal.ofReal (Q X ξ ^ (-s))) := fun X =>
      ((Q_cont _).measurable.pow_const _).ennreal_ofReal
    have mE : MeasurableSet ((fun ξ : Bd => M • ξ) ⁻¹' E) := Mm hE
    have νA : ν.map (act A) = ν.withDensity (fun ξ => ENNReal.ofReal (Q A⁻¹ ξ ^ (-s))) := by
      have := hν.2 A hAΓ
      simp only [dens_Q] at this; exact this
    have wm' : Measurable (fun η => w (act A⁻¹ η)) := wm.comp (act_meas _)
    have pm' : Measurable (fun η : Bd => ENNReal.ofReal (Q B⁻¹ (M • η) ^ (-s))) := (pm _).comp Mm
    have L1 : m (act B ⁻¹' E) = ∫⁻ ξ in act A ⁻¹' ((fun ξ : Bd => M • ξ) ⁻¹' E), w ξ ∂ν := by
      rw [hm, Measure.map_apply Mm (act_meas _ hE)]
      have : (fun ξ : Bd => M • ξ) ⁻¹' (act B ⁻¹' E) = act A ⁻¹' ((fun ξ : Bd => M • ξ) ⁻¹' E) := by
        ext ξ; show act B (M • ξ) ∈ E ↔ M • act A ξ ∈ E; rw [act_eq]
      rw [this, withDensity_apply _ (act_meas _ mE)]
    have L2 : ∫⁻ ξ in act A ⁻¹' ((fun ξ : Bd => M • ξ) ⁻¹' E), w ξ ∂ν
        = ∫⁻ η in (fun ξ : Bd => M • ξ) ⁻¹' E, w (act A⁻¹ η) ∂(ν.map (act A)) := by
      rw [setLIntegral_map mE wm' (act_meas _)]
      simp only [act_inv_act]
    rw [Measure.map_apply (act_meas _) hE, L1, L2, νA,
      setLIntegral_withDensity_eq_setLIntegral_mul _ (pm _) wm' mE,
      withDensity_apply _ hE, hm, setLIntegral_map hE (pm _) Mm,
      setLIntegral_withDensity_eq_setLIntegral_mul _ wm pm' mE]
    refine lintegral_congr fun η => ?_
    show ENNReal.ofReal (Q A⁻¹ η ^ (-s)) * w (act A⁻¹ η) = w η * ENNReal.ofReal (Q B⁻¹ (M • η) ^ (-s))
    rw [hw]
    show ENNReal.ofReal (Q A⁻¹ η ^ (-s)) * ENNReal.ofReal (QG M (act A⁻¹ η) ^ (-s))
      = ENNReal.ofReal (QG M η ^ (-s)) * ENNReal.ofReal (Q B⁻¹ (M • η) ^ (-s))
    have p1 := Q_pos A⁻¹ η
    have p2 := QG_pos M (act A⁻¹ η)
    have p3 := QG_pos M η
    have p4 := Q_pos B⁻¹ (M • η)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.mul_rpow p1.le p2.le,
      ← Real.mul_rpow p3.le p4.le, mul_comm (Q A⁻¹ η), Q_eq, mul_comm]
  · exact b1.trans (Measure.absolutelyContinuous_smul inz)
  · exact Measure.AbsolutelyContinuous.smul_left b2 _

theorem backward {Γ : Subgroup G} (hd : DiscreteTopology Γ) (hz : IsZariskiDense Γ)
    {ρ : Γ →* G} (hρi : Function.Injective ρ) (hρd : DiscreteTopology ρ.range)
    {f : Bd → Bd} (hf : IsBoundaryMap Γ ρ f) {s : ℝ}
    {ν : Measure Bd} (hν : IsConformalOfDim Γ s ν) (hνΛ : ν (limitSet Γ)ᶜ = 0)
    (hΦ : ∃ Φ : G ≃ₜ* G, ∀ γ : Γ, Φ (γ : G) = ρ γ) : IsConformalClass ρ.range (ν.map f) := by
  obtain ⟨Φ, hΦ⟩ := hΦ
  obtain ⟨M, hM⟩ := classify Φ
  have hM' : ∀ g ∈ Lg Γ ρ, toG g.2 = toG (cj M g.1) := by
    rintro g ⟨h, h'⟩
    rw [h', ← hΦ, hM]
  have := hν.1
  obtain ⟨S, hS⟩ : ∃ S, S = ν.support := ⟨_, rfl⟩
  have Scl : IsClosed S := by rw [hS]; exact Measure.isClosed_support
  have Snull : ν Sᶜ = 0 := by rw [hS]; exact Measure.measure_compl_support
  have SΛ : S ⊆ limitSet Γ := by rw [hS]; exact Measure.support_subset_of_isClosed (lim_closed Γ) (mem_ae_iff.2 hνΛ)
  have Ssupp : ∀ ξ ∈ S, ∀ U ∈ 𝓝 ξ, 0 < ν U := by
    intro ξ hξ; rw [hS] at hξ; exact (Measure.mem_support_iff_forall ξ).1 hξ
  have Sne : S.Nonempty := by
    rw [hS]; exact Measure.nonempty_support (IsProbabilityMeasure.ne_zero ν)
  have inv : ∀ g ∈ Lg Γ ρ, ∀ ξ ∈ S, act g.1 ξ ∈ S := by
    intro g hg ξ hξ
    rw [hS, Measure.mem_support_iff_forall]
    intro U hU
    rw [pos_iff_ne_zero]
    intro hz
    have V : act g.1 ⁻¹' U ∈ 𝓝 ξ := (act_cont g.1).continuousAt hU
    have h1 := Ssupp ξ hξ _ V
    have h2 := conf_Q hν hg.1 (measurableSet_toMeasurable ν U)
    have h3 : ν (toMeasurable ν U) = 0 := by rw [measure_toMeasurable, hz]
    rw [Measure.restrict_eq_zero.2 h3, lintegral_zero_measure] at h2
    exact h1.ne' (measure_mono_null (preimage_mono (subset_toMeasurable ν U)) h2)
  have ex : ∀ F : Set Bd, F.Finite → ∃ ξ ∈ S, ξ ∉ F := by
    intro F hF
    obtain ⟨x, hx⟩ := Sne
    obtain ⟨A, hA, h⟩ := zar_orb hz x F hF
    obtain ⟨B, hB⟩ := Lg_ex ρ hA
    exact ⟨_, inv _ hB x hx, h⟩
  have eq := bd_unique hd hρi hρd Scl SΛ inv ex (f := f) (f' := fun ξ : Bd => M • ξ) (hf.1.mono SΛ)
    (gl_cont M).continuousOn (hf.2.1.mono SΛ) (MulAction.injective M).injOn
    (fun g hg ξ hξ => hf.2.2 g.1 g.2 hg.1 hg.2 ξ (SΛ hξ))
    (fun g hg ξ _ => by
      show M • act g.1 ξ = act g.2 (M • ξ)
      rw [act_congr (hM' g hg)]
      show M • ((g.1 : GL (Fin 2) ℝ) • ξ) = ((cj M g.1 : SL(2, ℝ)) : GL (Fin 2) ℝ) • (M • ξ)
      rw [cj_coe, smul_smul, smul_smul]; congr 1; group)
  have aeS : ∀ᵐ ξ ∂ν, ξ ∈ S := Snull
  have : ν.map f = ν.map (fun ξ : Bd => M • ξ) := Measure.map_congr (aeS.mono fun ξ hξ => eq ξ hξ)
  rw [this]
  exact transport hM' hν

end OMA.P_arxiv_2302_03539_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_03539_c2.main := by
  intro Γ hd hz ht ρ hρi hρd _ f hf ν hν hνΛ
  exact ⟨fun hc => OMA.P_arxiv_2302_03539_c2.forward' hd hz ht hρi hρd hf hν hνΛ hc,
    fun hΦ => OMA.P_arxiv_2302_03539_c2.backward hd hz hρi hρd hf hν hνΛ hΦ⟩
