import OMAStatements.S_oeis_a174502

namespace OMA.S_oeis_a174502

/-- `q = 4 - sqrt 15`. -/
noncomputable def q : ℝ := 4 - Real.sqrt 15

lemma sqrt15_lt : Real.sqrt 15 < 4 := by
  rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma lt_sqrt15 : (19 : ℝ) / 5 < Real.sqrt 15 := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma q_pos : 0 < q := by unfold q; linarith [sqrt15_lt]

lemma q_lt : q < 1 / 5 := by unfold q; linarith [lt_sqrt15]

lemma q_sq : q ^ 2 = 8 * q - 1 := by
  unfold q; nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)]

lemma qpow_pos (k : ℕ) : 0 < q ^ k := pow_pos q_pos k
lemma qpow_nonneg (k : ℕ) : 0 ≤ q ^ k := (qpow_pos k).le

lemma A_formula (n : ℕ) : (A086903 n : ℝ) = q ^ n + (q ^ n)⁻¹ := by
  have h : q*q⁻¹ = 1 := mul_inv_cancel₀ q_pos.ne'
  have e : q+q⁻¹ = 8 := by linear_combination q⁻¹*q_sq - (q-8)*h
  rw [← inv_pow]
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A086903]
  | one => simpa [A086903] using e.symm
  | more n l r =>
    rw [A086903]; push_cast
    simp only [pow_add,pow_one,pow_two] at r ⊢
    grind

noncomputable def c (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => c a j * q ^ (2 * j) * (1 - a * q ^ (2 * j + 1)) / (1 - q ^ (2 * j + 2))

noncomputable def H (a z : ℝ) : ℝ := ∑' j : ℕ, c a j * z ^ j

lemma qpow_lt_one (k : ℕ) (hk : k ≠ 0) : q ^ k < 1 :=
  pow_lt_one₀ q_pos.le (by linarith [q_lt]) hk

lemma den_pos (j : ℕ) : 0 < 1 - q ^ (2 * j + 2) := by
  linarith [qpow_lt_one (2 * j + 2) (by omega)]

lemma c_nonneg {a : ℝ} (_ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) : 0 ≤ c a j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    rw [c]
    exact div_nonneg (mul_nonneg (mul_nonneg ih (qpow_nonneg _))
      (sub_nonneg.mpr (mul_le_one₀ ha1 (qpow_nonneg _) (qpow_lt_one _ (by omega)).le))) (den_pos _).le

-- A single geometric bound controls both convergence and the limit in a.
lemma c_le {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (j : ℕ) : c a j ≤ 4 * (1 / 2) ^ j := by
  have q0 := q_pos
  have h (m : ℕ) (p : 2 ≤ m) : q^m ≤ 1/4 :=
    (pow_le_pow_of_le_one q0.le (by linarith [q_lt]) p).trans (by nlinarith [q_lt])
  induction j with
  | zero => norm_num [c]
  | succ j ih =>
    rw [c,div_le_iff₀ (den_pos j),pow_succ (1/2:ℝ)]
    have := c_nonneg ha0 ha1 j
    refine (mul_le_of_le_one_right (mul_nonneg this (qpow_nonneg (2*j))) (sub_le_self _ (mul_nonneg ha0 (qpow_nonneg (2*j+1))))).trans ?_
    by_cases p : j=0
    · subst j; norm_num [c]; nlinarith [q_lt]
    exact (mul_le_mul ih (h (2*j) (by omega)) (qpow_nonneg _) (by positivity)).trans
      (by nlinarith [h (2*j+2) (by omega),show (0:ℝ) ≤ (1/2)^j by positivity])

lemma term_nonneg {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z) (j : ℕ) :
    0 ≤ c a j * z ^ j := mul_nonneg (c_nonneg ha0 ha1 j) (pow_nonneg hz0 j)

lemma term_le {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (j : ℕ) :
    c a j * z ^ j ≤ 4 * (1 / 2) ^ j := by
  calc c a j * z ^ j ≤ 4 * (1 / 2) ^ j * 1 :=
        mul_le_mul (c_le ha0 ha1 j) (pow_le_one₀ hz0 hz1) (by positivity) (by positivity)
    _ = _ := by ring

lemma summable_bound : Summable (fun j : ℕ => (4 : ℝ) * (1 / 2) ^ j) :=
  (summable_geometric_two).mul_left 4

lemma summable_term {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Summable (fun j => c a j * z ^ j) :=
  Summable.of_nonneg_of_le (term_nonneg ha0 ha1 hz0) (term_le ha0 ha1 hz0 hz1) summable_bound

lemma one_le_H {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    1 ≤ H a z := by
  have := (summable_term ha0 ha1 hz0 hz1).le_tsum 0 (fun j _ => term_nonneg ha0 ha1 hz0 j)
  simpa [H, c] using this

lemma H_mono {a z w : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z) (hzw : z ≤ w) (hw1 : w ≤ 1) :
    H a z ≤ H a w :=
  (summable_term ha0 ha1 hz0 (hzw.trans hw1)).tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzw j) (c_nonneg ha0 ha1 j))
    (summable_term ha0 ha1 (hz0.trans hzw) hw1)

lemma cX (a : ℝ) (j : ℕ) : c a j * (1 - a * q ^ (2 * j + 1)) = (1 - a * q) * c (a * q ^ 2) j := by
  induction j with
  | zero => simp [c]
  | succ j ih =>
    simp only [c]
    have hd := (den_pos j).ne'
    rw [show c a j * q ^ (2 * j) * (1 - a * q ^ (2 * j + 1)) =
      (c a j * (1 - a * q ^ (2 * j + 1))) * q ^ (2 * j) by ring, ih]
    field_simp
    ring

lemma cR1 (a : ℝ) (j : ℕ) :
    c a (j + 1) = c (a * q ^ 2) (j + 1) - a * q * q ^ (2 * j) * c (a * q ^ 2) j := by
  have h := cX a j
  have hd := (den_pos j).ne'
  simp only [c]
  rw [mul_assoc (c a j), mul_comm (q ^ (2 * j)), ← mul_assoc, h]
  field_simp
  ring

lemma unit_aq2 {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : 0 ≤ a * q ^ 2 ∧ a * q ^ 2 ≤ 1 :=
  ⟨mul_nonneg ha0 (qpow_nonneg 2),
   by nlinarith [qpow_lt_one 2 (by norm_num), qpow_nonneg 2]⟩

lemma unit_zq2 {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) : 0 ≤ z * q ^ 2 ∧ z * q ^ 2 ≤ 1 :=
  unit_aq2 hz0 hz1

/-- `H a z = H (a q^2) z - a q z H (a q^2) (z q^2)`. -/
lemma HR1 {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    H a z = H (a * q ^ 2) z - a * q * z * H (a * q ^ 2) (z * q ^ 2) := by
  obtain ⟨hb0, hb1⟩ := unit_aq2 ha0 ha1
  obtain ⟨hw0, hw1⟩ := unit_zq2 hz0 hz1
  have S1 := summable_term ha0 ha1 hz0 hz1
  have S2 := summable_term hb0 hb1 hz0 hz1
  have S3 := summable_term hb0 hb1 hw0 hw1
  unfold H
  rw [S1.tsum_eq_zero_add, S2.tsum_eq_zero_add]
  have S2' := (summable_nat_add_iff 1).mpr S2
  have e : ∀ j : ℕ, c a (j + 1) * z ^ (j + 1) =
      c (a * q ^ 2) (j + 1) * z ^ (j + 1) - a * q * z * (c (a * q ^ 2) j * (z * q ^ 2) ^ j) := by
    intro j; rw [cR1]; rw [mul_pow, ← pow_mul, mul_comm 2 j]; ring
  simp_rw [e]
  rw [S2'.tsum_sub (S3.mul_left _), tsum_mul_left]
  simp [c]; ring

/-- `H a z - a q H a (z q^2) = (1 - a q) H (a q^2) z`. -/
lemma HR2 {a z : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    H a z - a * q * H a (z * q ^ 2) = (1 - a * q) * H (a * q ^ 2) z := by
  obtain ⟨hb0, hb1⟩ := unit_aq2 ha0 ha1
  obtain ⟨hw0, hw1⟩ := unit_zq2 hz0 hz1
  have S1 := summable_term ha0 ha1 hz0 hz1
  have S2 := summable_term hb0 hb1 hz0 hz1
  have S3 := summable_term ha0 ha1 hw0 hw1
  unfold H
  rw [← tsum_mul_left, ← tsum_mul_left, ← S1.tsum_sub (S3.mul_left _)]
  congr 1; ext j
  rw [show (1 - a * q) * (c (a * q ^ 2) j * z ^ j) = ((1 - a * q) * c (a * q ^ 2) j) * z ^ j by ring,
    ← cX, mul_pow, ← pow_mul]; ring

/-- The `a = 1` three-term relation `H z = (1+z) H (z q^2) - q z H (z q^4)`. -/
lemma HR3 {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    H 1 z = (1 + z) * H 1 (z * q ^ 2) - q * z * H 1 (z * q ^ 2 * q ^ 2) := by
  obtain ⟨hw0, hw1⟩ := unit_zq2 hz0 hz1
  have h1 := HR1 zero_le_one le_rfl hz0 hz1
  have h2 := HR2 zero_le_one le_rfl hz0 hz1
  have h3 := HR2 zero_le_one le_rfl hw0 hw1
  have hq := q_pos
  have : q * (H 1 z - ((1 + z) * H 1 (z * q ^ 2) - q * z * H 1 (z * q ^ 2 * q ^ 2))) = 0 := by
    linear_combination (-(1 - q)) * h1 + h2 - q * z * h3
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hq.ne'
  · linarith

lemma qz_unit (k : ℕ) : 0 ≤ q ^ k ∧ q ^ k ≤ 1 := ⟨qpow_nonneg k, pow_le_one₀ q_pos.le (by linarith [q_lt])⟩

lemma K_step {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    H a (q ^ 2) = (1 - a * q ^ 3) * H (a * q ^ 4) (q ^ 2) := by
  obtain ⟨hb0, hb1⟩ := unit_aq2 ha0 ha1
  obtain ⟨z0, z1⟩ := qz_unit 2
  rw [HR1 ha0 ha1 z0 z1]
  have := HR2 hb0 hb1 z0 z1
  rw [show a * q ^ 2 * q ^ 2 = a * q ^ 4 by ring] at this
  linear_combination this

open Filter Topology Finset

/-- The double series. -/
noncomputable def F (p : ℕ × ℕ) : ℝ :=
  (-1) ^ p.2 * ((q ^ (2 * p.2 + 1)) ^ (p.1 + 1) / ((p.1 : ℝ) + 1))

lemma summable_F : Summable F := by
  have hg : Summable (fun n : ℕ => q ^ n) :=
    summable_geometric_of_lt_one (qpow_nonneg 1 |>.trans_eq (pow_one q)) (by linarith [q_lt])
  have hprod := hg.mul_of_nonneg hg (fun n => qpow_nonneg n) (fun n => qpow_nonneg n)
  refine Summable.of_norm_bounded hprod (fun p => ?_)
  obtain ⟨n, k⟩ := p
  rw [Real.norm_eq_abs, F, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_div,
    abs_of_nonneg (pow_nonneg (qpow_nonneg _) _), abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have h1 : (q ^ (2 * k + 1)) ^ (n + 1) ≤ q ^ n * q ^ k := by
    rw [← pow_mul, ← pow_add]
    exact pow_le_pow_of_le_one q_pos.le (by linarith [q_lt]) (by nlinarith)
  have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  calc (q ^ (2 * k + 1)) ^ (n + 1) / ((n : ℝ) + 1) ≤ (q ^ (2 * k + 1)) ^ (n + 1) :=
        div_le_self (pow_nonneg (qpow_nonneg _) _) h2
    _ ≤ _ := h1

lemma fiber_n (n : ℕ) :
    HasSum (fun k => F (n, k)) (1 / (((n : ℝ) + 1) * (A086903 (n + 1) : ℝ))) := by
  have hr1 : |-(q ^ (2 * (n + 1)))| < 1 := by
    rw [abs_neg, abs_of_nonneg (qpow_nonneg _)]; exact qpow_lt_one _ (by omega)
  have h := (hasSum_geometric_of_abs_lt_one hr1).mul_left (q ^ (n + 1) / ((n : ℝ) + 1))
  have e : ∀ k : ℕ, F (n, k) = q ^ (n + 1) / ((n : ℝ) + 1) * (-(q ^ (2 * (n + 1)))) ^ k := by
    intro k
    unfold F
    dsimp only
    rw [neg_pow (q ^ (2 * (n + 1))) k, ← pow_mul, ← pow_mul,
      show (2 * k + 1) * (n + 1) = (n + 1) + 2 * (n + 1) * k by ring, pow_add]
    ring
  have hv : 1 / (((n : ℝ) + 1) * (A086903 (n + 1) : ℝ)) =
      q ^ (n + 1) / ((n : ℝ) + 1) * (1 - -(q ^ (2 * (n + 1))))⁻¹ := by
    rw [A_formula]
    have hq1 : 0 < q ^ (n + 1) := qpow_pos _
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [show q ^ (2 * (n + 1)) = q ^ (n + 1) * q ^ (n + 1) by rw [← pow_add]; ring_nf]
    have hd : (1 - -(q ^ (n + 1) * q ^ (n + 1))) ≠ 0 := by nlinarith
    rw [eq_mul_inv_iff_mul_eq₀ hd]
    field_simp
    ring
  rw [show (fun k => F (n, k)) = fun k => q ^ (n + 1) / ((n : ℝ) + 1) * (-(q ^ (2 * (n + 1)))) ^ k
    from funext e, hv]
  exact h

/-- `g k = (-1)^k * (-log (1 - q^(2k+1)))`. -/
noncomputable def g (k : ℕ) : ℝ := (-1) ^ k * (-Real.log (1 - q ^ (2 * k + 1)))

lemma fiber_k (k : ℕ) : HasSum (fun n => F (n, k)) (g k) := by
  have h1 : |q ^ (2 * k + 1)| < 1 := by
    rw [abs_of_nonneg (qpow_nonneg _)]; exact qpow_lt_one _ (by omega)
  exact (Real.hasSum_pow_div_log_of_abs_lt_one h1).mul_left _

/-- The exponent `L` of the OEIS constant. -/
noncomputable def L : ℝ := ∑' n : ℕ, 1 / (((n : ℝ) + 1) * (A086903 (n + 1) : ℝ))

lemma hasSum_g : HasSum g L := by
  have hF := summable_F.hasSum
  have hn := hF.prod_fiberwise fiber_n
  have hk := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hF).prod_fiberwise (fun k => fiber_k k)
  unfold L
  rw [hn.tsum_eq]
  exact hk

lemma x_eq : x = H 1 (q ^ 2) / ((1 - q) * H (q ^ 2) (q ^ 2)) := by
  obtain ⟨z0, z1⟩ := qz_unit 2
  let f n := H (q ^ (2 * n)) (q ^ 2)
  let T (n : ℕ) := (-1 : ℝ) ^ n * (Real.log (f n) - Real.log (f (n + 1)))
  have h0 (n) : 0 < f n := one_pos.trans_le (one_le_H (qz_unit _).1 (qz_unit _).2 z0 z1)
  have mono : Monotone f := monotone_nat_of_le_succ fun n => by
    obtain ⟨a0, a1⟩ := qz_unit (2 * n)
    obtain ⟨w0, w1⟩ := unit_zq2 z0 z1
    have := HR1 a0 a1 z0 z1
    rw [← pow_add] at this
    exact this.trans_le (sub_le_self _ (mul_nonneg (mul_nonneg (mul_nonneg a0 q_pos.le) z0)
      (zero_le_one.trans (one_le_H (qz_unit _).1 (qz_unit _).2 w0 w1))))
  have bdd : BddAbove (Set.range f) := ⟨_, Set.forall_mem_range.2 fun n => by
    obtain ⟨a0, a1⟩ := qz_unit (2 * n)
    exact (summable_term a0 a1 z0 z1).tsum_le_tsum (term_le a0 a1 z0 z1) summable_bound⟩
  have hl := (tendsto_atTop_ciSup mono bdd).log ((h0 0).trans_le (le_ciSup bdd 0)).ne'
  have hT : Tendsto T atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.2
    (by simpa [T] using (hl.sub (hl.comp (tendsto_add_atTop_nat 1))).norm)
  have e (n) : g (n + 1) = T n - T (n + 1) := by
    have hs : f n = (1 - q ^ (2 * n + 3)) * f (n + 1 + 1) := by
      have := K_step (qz_unit (2 * n)).1 (qz_unit (2 * n)).2
      rwa [← pow_add, ← pow_add] at this
    have : 0 < 1 - q ^ (2 * n + 3) := by linarith [qpow_lt_one (2 * n + 3) (by omega)]
    simp only [g, T]
    rw [hs, Real.log_mul this.ne' (h0 _).ne', pow_succ (-1 : ℝ), show 2 * (n + 1) + 1 = 2 * n + 3 by ring]
    ring
  have := tendsto_nhds_unique (hasSum_g.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    (((hT.const_sub (T 0)).add_const (g 0)).congr fun n => by
      simp only [Function.comp, sum_range_succ', e, sum_range_sub'])
  have p : 0 < 1 - q := by linarith [q_lt]
  have p0 : 0 < H 1 (q ^ 2) := by simpa [f] using h0 0
  have p1 : 0 < H (q ^ 2) (q ^ 2) := h0 1
  show Real.exp L = _
  rw [this]
  simp [T, g, f, Real.exp_add, Real.exp_sub, Real.exp_neg, Real.exp_log p0, Real.exp_log p1, Real.exp_log p]
  field_simp

-- Include the integer part at position zero, so each step just shifts the index.
noncomputable def digit (v : ℝ) : ℕ → Option ℝ
  | 0 => some (GenContFract.of v).h
  | n+1 => (GenContFract.of v).partDens.get? n

lemma shift {v w : ℝ} {b : ℤ} (hw : 1 < w) (hv : v = b + 1 / w) :
    digit v 0 = some (b : ℝ) ∧ ∀ n, digit v (n+1) = digit w n := by
  have pw : 0 < w := by linarith
  have hp : 0 < 1/w := by positivity
  have hf : ⌊v⌋ = b := by
    rw [Int.floor_eq_iff,hv]; constructor <;> linarith [(div_lt_one pw).mpr hw]
  have he : Int.fract v = 1/w := by rw [Int.fract,hf,hv]; ring
  refine ⟨by rw [digit,GenContFract.of_h_eq_floor,hf],?_⟩
  rintro (_|n)
  · have hs := GenContFract.of_s_head (v := v) (by rw [he];exact hp.ne')
    change (GenContFract.of v).s.get? 0 = _ at hs
    rw [digit,digit,GenContFract.partDens,Stream'.Seq.map_get?,hs,he,one_div,inv_inv,GenContFract.of_h_eq_floor]
    rfl
  rw [digit,digit]
  unfold GenContFract.partDens
  rw [Stream'.Seq.map_get?,Stream'.Seq.map_get?,GenContFract.of_s_succ,he,one_div,inv_inv]

/-- Tails of the negative continued fraction `A(1) - 1/(A(2) - 1/(A(3) - ...))`. -/
noncomputable def u (n : ℕ) : ℝ := H 1 (q ^ (2 * n + 2)) / (q ^ (n + 1) * H 1 (q ^ (2 * n + 4)))

lemma u_gt (n : ℕ) : 2 < u n := by
  have hH4 := one_le_H zero_le_one le_rfl (qz_unit (2 * n + 4)).1 (qz_unit (2 * n + 4)).2
  have hmono : H 1 (q ^ (2 * n + 4)) ≤ H 1 (q ^ (2 * n + 2)) :=
    H_mono zero_le_one le_rfl (qz_unit _).1
      (pow_le_pow_of_le_one q_pos.le (by linarith [q_lt]) (by omega)) (qz_unit _).2
  have hq : q ^ (n + 1) ≤ q := by
    calc q ^ (n + 1) ≤ q ^ 1 := pow_le_pow_of_le_one q_pos.le (by linarith [q_lt]) (by omega)
      _ = q := pow_one q
  have hqp := qpow_pos (n + 1)
  unfold u
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [q_lt]

lemma u_rec (n : ℕ) : u n = (A086903 (n + 1) : ℝ) - 1 / u (n + 1) := by
  have h := HR3 (qz_unit (2 * n + 2)).1 (qz_unit (2 * n + 2)).2
  have e4 : q ^ (2 * n + 2) * q ^ 2 = q ^ (2 * n + 4) := by ring
  have e6 : q ^ (2 * n + 4) * q ^ 2 = q ^ (2 * (n + 1) + 4) := by ring
  rw [e4, e6] at h
  have hH4 := one_le_H zero_le_one le_rfl (qz_unit (2 * n + 4)).1 (qz_unit (2 * n + 4)).2
  have hH6 := one_le_H zero_le_one le_rfl (qz_unit (2 * (n + 1) + 4)).1 (qz_unit (2 * (n + 1) + 4)).2
  have hqp := qpow_pos (n + 1)
  have hq := q_pos
  unfold u
  rw [A_formula, show 2 * (n + 1) + 2 = 2 * n + 4 by ring, h,
    show q ^ (2 * n + 2) = q ^ (n + 1) * q ^ (n + 1) by rw [← pow_add]; ring_nf,
    show q ^ (n + 1 + 1) = q ^ (n + 1) * q by ring]
  field_simp
  ring

lemma x_dec : x = ((1 : ℤ) : ℝ) + 1 / (u 0 - 1) := by
  have h2 := HR2 zero_le_one le_rfl (qz_unit 2).1 (qz_unit 2).2
  rw [one_mul, one_mul, ← pow_add] at h2
  have h4 := one_pos.trans_le (one_le_H zero_le_one le_rfl (qz_unit 4).1 (qz_unit 4).2)
  have hq := q_pos
  have hu : 2 < H 1 (q ^ 2) / (q * H 1 (q ^ 4)) := by simpa [u] using u_gt 0
  rw [lt_div_iff₀ (by positivity)] at hu
  have hM : H 1 (q ^ 2) - q * H 1 (q ^ 4) ≠ 0 := by nlinarith
  rw [x_eq, ← h2]
  norm_num [u]
  field_simp
  ring

noncomputable def v (n : ℕ) := 1 + 1/(u n-1)

lemma pair (k n : ℕ) : digit (v n) (2*k) = some 1 ∧
    digit (v n) (2*k+1) = some ((A086903 (n+k+1):ℝ)-2) := by
  have steps (n : ℕ) : digit (v n) 0 = some 1 ∧ digit (v n) 1 = some ((A086903 (n+1):ℝ)-2) ∧
      ∀ j, digit (v n) (j+1+1) = digit (v (n+1)) j := by
    have s := shift (show 1 < u n-1 by linarith [u_gt n]) (v := v n) (b := 1) (by simp [v])
    have h : 1 < u (n+1)-1 := by linarith [u_gt (n+1)]
    have h0 := u_gt (n+1)
    have t := shift (show 1 < v (n+1) by unfold v; exact lt_add_of_pos_right _ (by positivity))
      (v := u n-1) (b := A086903 (n+1)-2) (by
        rw [u_rec n]; unfold v; push_cast
        have p : u (n+1)-1 ≠ 0 := by linarith
        have q : u (n+1) ≠ 0 := by linarith
        have r : 1+1/(u (n+1)-1) ≠ 0 := by positivity
        field_simp; ring)
    refine ⟨by simpa using s.1,by rw [s.2,t.1]; push_cast; rfl,?_⟩
    intro j; rw [s.2,t.2]
  induction k generalizing n with
  | zero => simpa using And.intro (steps n).1 (steps n).2.1
  | succ k ih =>
    rw [show 2*(k+1)=2*k+1+1 by omega,(steps n).2.2,(steps n).2.2,
      show n+(k+1)+1=n+1+k+1 by omega]
    exact ih (n+1)

theorem main_proved : type_of% @OMA.S_oeis_a174502.main := by
  rintro (_|n) h
  · omega
  rw [show x=v 0 by simpa [v] using x_dec]
  have d (j) : oeisTerm (v 0) j = digit (v 0) j := by cases j <;> rfl
  rw [show 2*(n+1)-2=2*n by omega,show 2*(n+1)-1=2*n+1 by omega,d,d]
  simpa using pair n 0

end OMA.S_oeis_a174502

theorem OMA.solution : type_of% @OMA.S_oeis_a174502.main := OMA.S_oeis_a174502.main_proved
