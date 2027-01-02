import OMAReductions.R_oeis_a346958_R1

-- Original proof, released under Apache-2.0.
-- Upstream target and arithmetic lemmas: reductions/oeis-a346958.R1.lean on main.
-- Upstream reduction credit: @7fff-zip; Apache-2.0.

noncomputable def rt (t : ℕ) : ℝ := √(max (2 * (t : ℝ) - 1) 1)
noncomputable def cub (u : ℝ) : ℝ := (u ^ 3 - 3 * u ^ 2 + 5 * u - 3) / 12
noncomputable def lam (u : ℝ) : ℝ := (u ^ 2 + 1) / (4 * (u + 1))

lemma rt_sq (t : ℕ) : rt t ^ 2 = max (2 * (t : ℝ) - 1) 1 :=
  Real.sq_sqrt (le_max_of_le_right zero_le_one)

lemma rt_sq_pos {t : ℕ} (ht : 0 < t) : rt t ^ 2 = 2 * (t : ℝ) - 1 := by
  have : (1 : ℝ) ≤ t := Nat.one_le_cast.2 ht
  rw [rt_sq, max_eq_left (by linarith)]

lemma one_le_rt (t : ℕ) : 1 ≤ rt t := Real.one_le_sqrt.2 (le_max_right _ _)

lemma rt_mono {a b : ℕ} (h : a ≤ b) : rt a ≤ rt b := by
  unfold rt
  gcongr

lemma lam_pos {u : ℝ} (hu : 1 ≤ u) : 0 < lam u := div_pos (by positivity) (by linarith)

lemma cub_mono {u v : ℝ} (h : u ≤ v) : cub u ≤ cub v := by
  unfold cub
  nlinarith [mul_nonneg (sub_nonneg.2 h) (sq_nonneg (u + v - 2)),
    mul_nonneg (sub_nonneg.2 h) (sq_nonneg (u - v))]

lemma step (M a s : ℕ) (q : ℝ) (ha : a ≤ M) (hs : s ≤ M) (hqa : (a : ℝ) ≤ s + q) (hq0 : 0 ≤ q)
    (hq : 0 < s → 2 + 2 * rt s ≤ q) :
    lam (rt M) * a - cub (rt a) - (lam (rt M) * s - cub (rt s)) ≤ lam (rt M) * q - s := by
  have hl := (lam_pos (one_le_rt M)).le
  rcases s.eq_zero_or_pos with rfl | hsp
  · have h0 : cub (rt 0) = 0 := by norm_num [rt, cub]
    have h1 : cub 1 = 0 := by norm_num [cub]
    simp only [h0, Nat.cast_zero, zero_add] at hqa ⊢
    linarith [mul_le_mul_of_nonneg_left hqa hl, cub_mono (one_le_rt a)]
  have hs1 : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hsp
  have hu2 := rt_sq_pos hsp
  have hw2 : rt a ^ 2 ≤ 2 * s + 2 * q - 1 := rt_sq a ▸ max_le (by linarith) (by linarith)
  have haw : 2 * (a : ℝ) - 1 ≤ rt a ^ 2 := rt_sq a ▸ le_max_left _ _
  have hb := sub_nonneg.2 (rt_mono ha)
  have hd := sub_nonneg.2 (rt_mono hs)
  have hp := sub_nonneg.2 (one_le_rt a)
  have hr := sub_nonneg.2 (one_le_rt s)
  have h1 := sub_nonneg.2 (one_le_rt M)
  have hk : 0 ≤ rt M + 1 := by linarith
  have hq' := hq hsp
  generalize rt M = U, rt s = u, rt a = w at *
  have h3 := mul_le_mul_of_nonneg_left (show q + s - (w ^ 2 + 1) / 2 ≤ q + s - a by linarith) hl
  rcases le_total (u + 2) w with h | h
  · have := cub_mono h
    have := mul_nonneg hl (show 0 ≤ q + s - (w ^ 2 + 1) / 2 by linarith)
    unfold cub at *
    linarith
  have hG : 2 * (U + 1) * (w ^ 2 + u * w + u ^ 2 - w + u + 3) ≤ 3 * (U ^ 2 + 1) * (u + w + 2) := by
    linarith [mul_nonneg hb h1, mul_nonneg hd h1, mul_nonneg hk (mul_nonneg hb hp),
      mul_nonneg hk (mul_nonneg hd hr), mul_nonneg hk (mul_nonneg hb hr),
      mul_nonneg hk (mul_nonneg hd hp)]
  have h4 : cub (u + 2) - cub w ≤ lam U * ((u + 2) ^ 2 / 2 - w ^ 2 / 2) := by
    rw [lam, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    unfold cub
    linarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hG)]
  have := mul_le_mul_of_nonneg_left
    (show (u + 2) ^ 2 / 2 - w ^ 2 / 2 ≤ q + s - (w ^ 2 + 1) / 2 by linarith) hl
  unfold cub at *
  linarith

lemma calib (U W : ℝ) (hU : 1 ≤ U) (hUW : U ≤ W) :
    lam U * ((W + 1) ^ 2 - (U + 1) ^ 2) + (U ^ 3 + 5 * U) / 6 ≤ (W ^ 3 + 5 * W) / 6 := by
  have h := sub_nonneg.2 hUW
  have h1 : 0 ≤ U + 1 := by linarith
  rw [lam, div_mul_eq_mul_div, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg h1 h,
    mul_nonneg (show 0 ≤ U ^ 2 + 2 * U - 1 by nlinarith) (sq_nonneg (W - U)),
    mul_nonneg h1 (pow_nonneg h 3)]

lemma tele (a j b : ℤ) (haj : a ≤ j) (hjb : j ≤ b) (p f : ℤ → ℝ)
    (hl : ∀ z, p (z + 1) - p z ≤ f z) (hr : ∀ z, p (z - 1) - p z ≤ f z) :
    2 * p j - p a - p b + f j ≤ ∑ z ∈ Finset.Icc a b, f z := by
  induction b, hjb using Int.leInduction with
  | base =>
    induction a, haj using Int.leInductionDown with
    | base => simp [two_mul]
    | pred n hn ih =>
      rw [← Finset.insert_Icc_left_eq_Icc_sub_one (by omega), Finset.sum_insert (by simp)]
      have := hl (n - 1)
      rw [sub_add_cancel] at this
      linarith
  | succ n hn ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp)]
    have := hr (n + 1)
    rw [add_sub_cancel_right] at this
    linarith

theorem OMA.solution : OMA.R_oeis_a346958_R1.H2 := by
  intro m L s n hsupport hleft hright hlayer hsum
  rw [OMA.R_oeis_a346958_R1.V_succ, ← hsum]
  obtain ⟨j, hj, hmax⟩ := (Finset.Icc (-(L : ℤ)) L).exists_max_image s ⟨0, by simp⟩
  rw [Finset.mem_Icc] at hj
  have h0 : ∀ z : ℤ, z.natAbs = L → s z = 0 := fun z hz => by_contra fun h => by
    have := hsupport z h
    omega
  have hmaxall : ∀ z, s z ≤ s j := fun z => by
    by_cases h : s z = 0
    · omega
    · have := hsupport z h
      exact hmax z (Finset.mem_Icc.2 (by omega))
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (hsum.trans_ne (Nat.div_pos (by nlinarith) three_pos).ne')
  have hM : 0 < s j := (Nat.pos_of_ne_zero hz).trans_le (hmaxall z)
  have ha := h0 (-L) (by simp)
  have hb := h0 L rfl
  obtain ⟨c, hc4, hci, hcn⟩ := hlayer j hM
  by_cases hpeak : 2 * m ^ 2 + 2 * m + 1 ≤ s j
  · have h := tele (-L) j L hj.1 hj.2 (fun z => s z) (fun z => n z - s z)
      (fun z => sub_le_sub_right (Nat.cast_le.2 (hright z)) _)
      (fun z => sub_le_sub_right (Nat.cast_le.2 (hleft z)) _)
    simp only [ha, hb, Nat.cast_zero, sub_zero, Finset.sum_sub_distrib] at h
    have : 4 * m + 4 ≤ c := by
      by_contra! h'
      nlinarith
    rify at *
    linarith
  · have hq : ∀ z, 0 < s z → 2 + 2 * rt (s z) ≤ (n z : ℝ) - s z := fun z hz => by
      obtain ⟨b, hb, hi, hn⟩ := hlayer z hz
      rify at hb hi hn
      have : rt (s z) ≤ ((b : ℝ) - 2) / 2 :=
        Real.sqrt_le_iff.2 ⟨by linarith, max_le (by nlinarith) (by nlinarith)⟩
      linarith
    have hn : ∀ z, 0 ≤ (n z : ℝ) - s z := fun z => by
      rcases (s z).eq_zero_or_pos with h | h
      · simp [h]
      · linarith [hq z h, one_le_rt (s z)]
    have h := tele (-L) j L hj.1 hj.2 (fun z => lam (rt (s j)) * s z - cub (rt (s z)))
      (fun z => lam (rt (s j)) * (n z - s z) - s z)
      (fun z => step _ _ _ _ (hmaxall _) (hmaxall z) (by simpa using hright z) (hn z) (hq z))
      (fun z => step _ _ _ _ (hmaxall _) (hmaxall z) (by simpa using hleft z) (hn z) (hq z))
    have h1 : cub (rt 0) = 0 := by norm_num [rt, cub]
    simp only [ha, hb, h1, Nat.cast_zero, mul_zero, sub_zero, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at h
    have hW : rt (s j) ≤ 2 * m + 1 := by
      have : s j ≤ 2 * m ^ 2 + 2 * m := by omega
      rify at this
      exact Real.sqrt_le_iff.2 ⟨by positivity, max_le (by nlinarith) (by nlinarith)⟩
    have hvol : ∑ z ∈ Finset.Icc (-(L : ℤ)) L, (s z : ℝ) =
        ((2 * m + 1) ^ 3 + 5 * (2 * m + 1)) / 6 := by
      rw [← Nat.cast_sum, hsum, Nat.cast_div (OMA.R_oeis_a346958_R1.V_dvd m) (by norm_num)]
      push_cast
      ring
    by_contra! hg
    rify at hg
    have hl := lam_pos (one_le_rt (s j))
    have hu2 := rt_sq_pos hM
    have hc := calib _ _ (one_le_rt _) hW
    have hcen := mul_le_mul_of_nonneg_left (hq j hM) hl.le
    generalize rt (s j) = U at *
    unfold cub at h
    linarith [mul_lt_mul_of_pos_left hg hl,
      (by rw [hu2] : lam U * U ^ 2 = lam U * (2 * s j - 1))]
