import OMAReductions.R_mo_218590_R1

-- Step mo-218590.R1.H2: hypothesis H2 of reduction mo-218590.R1
-- Credit: @CainMinami

open Finset

private lemma pow_self_le_three_pow_mul_factorial (m : ℕ) :
    m ^ m ≤ 3 ^ m * m.factorial := by
  have h1 : ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hle : ((m : ℝ) ^ m) / (m.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), (m : ℝ) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => (m : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) hmem
    exact hle.trans hsum
  have hexp : Real.exp (m : ℝ) ≤ (3 : ℝ) ^ m := by
    have h3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
    calc Real.exp (m : ℝ) = Real.exp ((m : ℕ) * (1 : ℝ)) := by simp
      _ = (Real.exp 1) ^ m := Real.exp_nat_mul 1 m
      _ ≤ (3 : ℝ) ^ m := pow_le_pow_left₀ (Real.exp_pos 1).le h3 m
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hreal : (m : ℝ) ^ m ≤ (3 : ℝ) ^ m * (m.factorial : ℝ) :=
    (div_le_iff₀ hfac).mp (h1.trans hexp)
  exact_mod_cast hreal

private lemma choose_mul_factorial_le_pow (n k : ℕ) :
    n.choose k * k.factorial ≤ n ^ k := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.descFactorial_le_pow n k

private lemma term_bound {n N p t : ℕ} (hn : 0 < n) (hN : N ≤ 2 * n * p)
    (ht2 : 2 ≤ t) (htK : t * (72 * n ^ 2) ≤ N) :
    2 ^ t * (N.choose t * p.choose (t - 1) * (t - 1) ^ (3 * t)) ≤ p ^ (3 * t) := by
  have htp : t ≤ p := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2 * n)
    nlinarith
  have h18 : 18 * N * t ≤ p ^ 2 := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 72 * n ^ 2)
    calc 18 * N * t * (72 * n ^ 2)
        = 18 * N * (t * (72 * n ^ 2)) := by ring
      _ ≤ 18 * N * N := Nat.mul_le_mul_left _ htK
      _ = 18 * (N * N) := by ring
      _ ≤ 18 * ((2 * n * p) * (2 * n * p)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hN hN)
      _ = p ^ 2 * (72 * n ^ 2) := by ring
  have hmain_pow : 18 ^ t * N ^ t * t ^ (t + 1) ≤ p ^ (2 * t + 1) := by
    calc 18 ^ t * N ^ t * t ^ (t + 1)
        = t * (18 * N * t) ^ t := by rw [pow_succ, mul_pow, mul_pow]; ring
      _ ≤ p * (p ^ 2) ^ t := Nat.mul_le_mul htp (Nat.pow_le_pow_left h18 t)
      _ = p ^ (2 * t + 1) := by rw [← pow_mul, pow_succ, mul_comm]
  have hsplit : (t - 1) ^ (3 * t) ≤ (t - 1) ^ (t - 1) * t ^ t * t ^ (t + 1) := by
    have hexp : 3 * t = (t - 1) + t + (t + 1) := by omega
    rw [hexp, pow_add, pow_add]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.sub_le t 1) t))
      (Nat.pow_le_pow_left (Nat.sub_le t 1) (t + 1))
  have hf1 : t ^ t ≤ 3 ^ t * t.factorial := pow_self_le_three_pow_mul_factorial t
  have hf2 : (t - 1) ^ (t - 1) ≤ 3 ^ t * (t - 1).factorial :=
    (pow_self_le_three_pow_mul_factorial (t - 1)).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le t 1)))
  have hc1 : N.choose t * t.factorial ≤ N ^ t := choose_mul_factorial_le_pow N t
  have hc2 : p.choose (t - 1) * (t - 1).factorial ≤ p ^ (t - 1) :=
    choose_mul_factorial_le_pow p (t - 1)
  have h18_eq : 2 ^ t * 3 ^ (2 * t) = 18 ^ t := by
    rw [pow_mul, ← mul_pow]
    norm_num
  have hp_eq : p ^ (2 * t + 1) * p ^ (t - 1) = p ^ (3 * t) := by
    rw [← pow_add]
    congr 1
    omega
  have h3_eq : 3 ^ t * 3 ^ t = 3 ^ (2 * t) := by
    rw [← pow_add, two_mul]
  apply Nat.le_of_mul_le_mul_right _
    (by positivity : 0 < 3 ^ (2 * t) * t.factorial * (t - 1).factorial)
  calc 2 ^ t * (N.choose t * p.choose (t - 1) * (t - 1) ^ (3 * t)) *
        (3 ^ (2 * t) * t.factorial * (t - 1).factorial)
      = (2 ^ t * 3 ^ (2 * t)) * (N.choose t * t.factorial) *
        (p.choose (t - 1) * (t - 1).factorial) * (t - 1) ^ (3 * t) := by ring
    _ = 18 ^ t * (N.choose t * t.factorial) *
        (p.choose (t - 1) * (t - 1).factorial) * (t - 1) ^ (3 * t) := by rw [h18_eq]
    _ ≤ 18 ^ t * N ^ t * p ^ (t - 1) *
        ((t - 1) ^ (t - 1) * t ^ t * t ^ (t + 1)) := by
        gcongr
    _ = (18 ^ t * N ^ t * t ^ (t + 1)) * p ^ (t - 1) * t ^ t * (t - 1) ^ (t - 1) := by ring
    _ ≤ p ^ (2 * t + 1) * p ^ (t - 1) * (3 ^ t * t.factorial) * (3 ^ t * (t - 1).factorial) := by
        gcongr
    _ = (p ^ (2 * t + 1) * p ^ (t - 1)) *
        ((3 ^ t * 3 ^ t) * t.factorial * (t - 1).factorial) := by ring
    _ = p ^ (3 * t) * (3 ^ (2 * t) * t.factorial * (t - 1).factorial) := by rw [hp_eq, h3_eq]

private lemma sum_inv_two_pow_Icc_lt_one (M : ℕ) :
    ∑ t ∈ Finset.Icc 2 M, ((1 : ℚ) / 2) ^ t < 1 := by
  have h : ∀ m : ℕ,
      ∑ t ∈ Finset.Icc 2 (m + 1), ((1 : ℚ) / 2) ^ t = 1 / 2 - (1 / 2) ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 2 (m + 1 + 1) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : m + 2 ∉ Finset.Icc 2 (m + 1) := by simp
      rw [hIcc, Finset.sum_insert hnot, ih]
      rw [show m + 2 = m + 1 + 1 from rfl, pow_succ]
      ring
  cases M with
  | zero => simp
  | succ m =>
    rw [h m]
    have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ (m + 1) := by positivity
    linarith

private lemma exists_expanding_map {n N : ℕ} (hn : 0 < n) (hNK : 72 * n ^ 2 ≤ N) :
    ∃ (p : ℕ) (e : Fin N → Fin 3 → Fin p), n * p < N ∧
      ∀ T : Finset (Fin N), T.card * (72 * n ^ 2) ≤ N →
        T.card ≤ (T.biUnion (fun i => Finset.univ.image (e i))).card := by
  classical
  set K := 72 * n ^ 2 with hK_def
  set p := (N - 1) / n with hp_def
  have hK_pos : 0 < K := by positivity
  have hN_pos : 0 < N := lt_of_lt_of_le hK_pos hNK
  have hnp : n * p < N := by
    have h1 : n * p ≤ N - 1 := Nat.mul_div_le (N - 1) n
    omega
  have hp_pos : 0 < p := by
    apply Nat.div_pos _ hn
    have h2n : 2 * n ≤ N := by nlinarith
    omega
  have hN_le : N ≤ 2 * n * p := by
    have hdm : n * p + (N - 1) % n = N - 1 := Nat.div_add_mod (N - 1) n
    have hmod : (N - 1) % n < n := Nat.mod_lt (N - 1) hn
    have hle1 : N ≤ n * p + n := by omega
    have hle2 : n ≤ n * p := Nat.le_mul_of_pos_right n hp_pos
    calc N ≤ n * p + n := hle1
      _ ≤ n * p + n * p := Nat.add_le_add_left hle2 _
      _ = 2 * n * p := by ring
  let bad : Finset (Fin N → Fin 3 → Fin p) :=
    Finset.univ.filter (fun e =>
      ∃ T : Finset (Fin N), T.card * K ≤ N ∧
        (T.biUnion (fun i => Finset.univ.image (e i))).card < T.card)
  let box (T : Finset (Fin N)) (U : Finset (Fin p)) : Finset (Fin N → Fin 3 → Fin p) :=
    Fintype.piFinset (fun i : Fin N =>
      if i ∈ T then Fintype.piFinset (fun _ : Fin 3 => U) else Finset.univ)
  have hbox_card : ∀ (T : Finset (Fin N)) (U : Finset (Fin p)),
      (box T U).card = U.card ^ (3 * T.card) * p ^ (3 * (N - T.card)) := by
    intro T U
    simp only [box, Fintype.card_piFinset]
    have hite : ∀ i : Fin N,
        (if i ∈ T then Fintype.piFinset (fun _ : Fin 3 => U) else Finset.univ).card =
          if i ∈ T then U.card ^ 3 else p ^ 3 := by
      intro i
      split_ifs with hi
      · simp [Fintype.card_piFinset]
      · simp
    simp_rw [hite, Finset.prod_ite]
    have hf1 : (Finset.univ.filter (fun i : Fin N => i ∈ T)).card = T.card := by
      congr 1
      ext i
      simp
    have hf2 : (Finset.univ.filter (fun i : Fin N => i ∉ T)).card = N - T.card := by
      have heq : Finset.univ.filter (fun i : Fin N => i ∉ T) = Tᶜ := by
        ext i
        simp
      rw [heq, Finset.card_compl, Fintype.card_fin]
    rw [Finset.prod_const, Finset.prod_const, hf1, hf2, ← pow_mul, ← pow_mul]
  have hbad_sub :
      bad ⊆ (Finset.Icc 2 (N / K)).biUnion (fun t =>
        ((Finset.univ : Finset (Fin N)).powersetCard t).biUnion (fun T =>
          ((Finset.univ : Finset (Fin p)).powersetCard (t - 1)).biUnion (fun U =>
            box T U))) := by
    intro e he
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at he
    rcases he with ⟨T, hTK, hlt⟩
    set t := T.card
    set W := T.biUnion (fun i => Finset.univ.image (e i))
    have ht2 : 2 ≤ t := by
      by_contra hlt2
      have ht_le : t ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht_le with ht0 | ht1
      · omega
      · have hne : T.Nonempty := Finset.card_pos.mp (by omega)
        rcases hne with ⟨i, hi⟩
        have hmem : e i 0 ∈ W := by
          simp only [W, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨i, hi, 0, rfl⟩
        have h1 : 1 ≤ W.card := Finset.card_pos.mpr ⟨e i 0, hmem⟩
        omega
    have ht_div : t ≤ N / K := (Nat.le_div_iff_mul_le hK_pos).mpr hTK
    have ht_le_p : t ≤ p := by
      apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 2 * n)
      nlinarith
    have hW_le : W.card ≤ t - 1 := by omega
    have htp1 : t - 1 ≤ Fintype.card (Fin p) := by
      rw [Fintype.card_fin]
      omega
    rcases Finset.exists_superset_card_eq hW_le htp1 with ⟨U, hWU, hUcard⟩
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    refine ⟨t, ⟨ht2, ht_div⟩, T, rfl, U, hUcard, ?_⟩
    simp only [box, Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · simp only [Fintype.mem_piFinset]
      intro j
      apply hWU
      simp only [W, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, hi, j, rfl⟩
    · exact Finset.mem_univ _
  have hbad_le : bad.card ≤ ∑ t ∈ Finset.Icc 2 (N / K),
      N.choose t * p.choose (t - 1) * ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))) := by
    calc bad.card
        ≤ ((Finset.Icc 2 (N / K)).biUnion (fun t =>
            ((Finset.univ : Finset (Fin N)).powersetCard t).biUnion (fun T =>
              ((Finset.univ : Finset (Fin p)).powersetCard (t - 1)).biUnion (fun U =>
                box T U)))).card := Finset.card_le_card hbad_sub
      _ ≤ ∑ t ∈ Finset.Icc 2 (N / K),
            (((Finset.univ : Finset (Fin N)).powersetCard t).biUnion (fun T =>
              ((Finset.univ : Finset (Fin p)).powersetCard (t - 1)).biUnion (fun U =>
                box T U))).card := Finset.card_biUnion_le
      _ ≤ ∑ t ∈ Finset.Icc 2 (N / K),
            ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
              (((Finset.univ : Finset (Fin p)).powersetCard (t - 1)).biUnion (fun U =>
                box T U)).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ t ∈ Finset.Icc 2 (N / K),
            ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
              ∑ U ∈ (Finset.univ : Finset (Fin p)).powersetCard (t - 1),
                (box T U).card :=
            Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
      _ = ∑ t ∈ Finset.Icc 2 (N / K),
            N.choose t * p.choose (t - 1) * ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))) := by
            apply Finset.sum_congr rfl
            intro t _
            have hinner : ∀ T ∈ (Finset.univ : Finset (Fin N)).powersetCard t,
                ∑ U ∈ (Finset.univ : Finset (Fin p)).powersetCard (t - 1), (box T U).card =
                  p.choose (t - 1) * ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))) := by
              intro T hT
              rw [Finset.mem_powersetCard] at hT
              have hU : ∀ U ∈ (Finset.univ : Finset (Fin p)).powersetCard (t - 1),
                  (box T U).card = (t - 1) ^ (3 * t) * p ^ (3 * (N - t)) := by
                intro U hU
                rw [Finset.mem_powersetCard] at hU
                rw [hbox_card, hT.2, hU.2]
              rw [Finset.sum_congr rfl hU, Finset.sum_const, Finset.card_powersetCard,
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]
  have hsum_lt : (∑ t ∈ Finset.Icc 2 (N / K),
      N.choose t * p.choose (t - 1) * ((t - 1) ^ (3 * t) * p ^ (3 * (N - t)))) < p ^ (3 * N) := by
    have hq_term : ∀ t ∈ Finset.Icc 2 (N / K),
        ((N.choose t * p.choose (t - 1) * ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))) : ℕ) : ℚ) ≤
          (p ^ (3 * N) : ℚ) * ((1 : ℚ) / 2) ^ t := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      have hTK : t * K ≤ N := (Nat.le_div_iff_mul_le hK_pos).mp ht.2
      have htN : t ≤ N := by nlinarith
      have htb := term_bound hn hN_le ht.1 hTK
      have hmul : 2 ^ t * (N.choose t * p.choose (t - 1) *
            ((t - 1) ^ (3 * t) * p ^ (3 * (N - t)))) ≤ p ^ (3 * N) := by
        calc 2 ^ t * (N.choose t * p.choose (t - 1) *
              ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))))
            = 2 ^ t * (N.choose t * p.choose (t - 1) * (t - 1) ^ (3 * t)) *
              p ^ (3 * (N - t)) := by ring
          _ ≤ p ^ (3 * t) * p ^ (3 * (N - t)) := Nat.mul_le_mul_right _ htb
          _ = p ^ (3 * N) := by
              rw [← pow_add]
              congr 1
              omega
      have hq : (2 : ℚ) ^ t *
          ((N.choose t * p.choose (t - 1) *
            ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))) : ℕ) : ℚ) ≤ (p ^ (3 * N) : ℚ) := by
        exact_mod_cast hmul
      have h2pos : (0 : ℚ) < (2 : ℚ) ^ t := by positivity
      calc ((N.choose t * p.choose (t - 1) *
              ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))) : ℕ) : ℚ)
          ≤ (p ^ (3 * N) : ℚ) / (2 : ℚ) ^ t := by
            rw [le_div_iff₀ h2pos]
            linarith
        _ = (p ^ (3 * N) : ℚ) * ((1 : ℚ) / 2) ^ t := by
            rw [one_div, inv_pow, div_eq_mul_inv]
    have hq_sum : (∑ t ∈ Finset.Icc 2 (N / K),
        ((N.choose t * p.choose (t - 1) *
          ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))) : ℕ) : ℚ)) < (p ^ (3 * N) : ℚ) := by
      have hp3N_pos : (0 : ℚ) < (p ^ (3 * N) : ℚ) := by positivity
      calc ∑ t ∈ Finset.Icc 2 (N / K),
            ((N.choose t * p.choose (t - 1) *
              ((t - 1) ^ (3 * t) * p ^ (3 * (N - t))) : ℕ) : ℚ)
          ≤ ∑ t ∈ Finset.Icc 2 (N / K), (p ^ (3 * N) : ℚ) * ((1 : ℚ) / 2) ^ t :=
            Finset.sum_le_sum hq_term
        _ = (p ^ (3 * N) : ℚ) * ∑ t ∈ Finset.Icc 2 (N / K), ((1 : ℚ) / 2) ^ t := by
            rw [← Finset.mul_sum]
        _ < (p ^ (3 * N) : ℚ) * 1 :=
            mul_lt_mul_of_pos_left (sum_inv_two_pow_Icc_lt_one (N / K)) hp3N_pos
        _ = (p ^ (3 * N) : ℚ) := mul_one _
    exact_mod_cast hq_sum
  have hcard_univ : (Finset.univ : Finset (Fin N → Fin 3 → Fin p)).card = p ^ (3 * N) := by
    simp [← pow_mul]
  have hlt_univ : bad.card < (Finset.univ : Finset (Fin N → Fin 3 → Fin p)).card := by
    rw [hcard_univ]
    exact lt_of_le_of_lt hbad_le hsum_lt
  obtain ⟨e, _, he_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
  refine ⟨p, e, hnp, ?_⟩
  intro T hTK
  by_contra hlt
  have hlt' : (T.biUnion (fun i => Finset.univ.image (e i))).card < T.card :=
    Nat.lt_of_not_ge hlt
  apply he_not_bad
  simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨T, hTK, hlt'⟩

theorem OMA.solution : OMA.R_mo_218590_R1.H2 := by
  intro n hn
  refine ⟨72 * n ^ 2, by positivity, ?_⟩
  intro I _ hI
  classical
  set N := Fintype.card I
  obtain ⟨p, e₀, hnp, hexp⟩ := exists_expanding_map hn hI
  let equiv : I ≃ Fin N := Fintype.equivFin I
  refine ⟨p, fun i j => e₀ (equiv i) j, hnp, ?_⟩
  intro S hSK
  let t : {i : I // i ∈ S} → Finset (Fin p) :=
    fun x => Finset.univ.image (fun j => e₀ (equiv x.1) j)
  have hhall : ∀ T' : Finset {i : I // i ∈ S}, T'.card ≤ (T'.biUnion t).card := by
    intro T'
    let emb : {i : I // i ∈ S} ↪ Fin N :=
      ⟨fun x => equiv x.1, fun x y hxy => Subtype.ext (equiv.injective hxy)⟩
    let T : Finset (Fin N) := T'.map emb
    have hTcard : T.card = T'.card := Finset.card_map emb
    have hT_le_S : T'.card ≤ S.card := by
      calc T'.card ≤ Fintype.card {i : I // i ∈ S} := Finset.card_le_univ T'
        _ = S.card := Fintype.card_coe S
    have hTK : T.card * (72 * n ^ 2) ≤ N := by
      rw [hTcard]
      exact (Nat.mul_le_mul_right _ hT_le_S).trans hSK
    have hbiU : T.biUnion (fun i => Finset.univ.image (e₀ i)) = T'.biUnion t := by
      ext y
      simp only [T, t, emb, Finset.mem_biUnion, Finset.mem_map,
        Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, ⟨x, hx, rfl⟩, j, rfl⟩
        exact ⟨x, hx, j, rfl⟩
      · rintro ⟨x, hx, j, rfl⟩
        exact ⟨equiv x.1, ⟨x, hx, rfl⟩, j, rfl⟩
    rw [← hTcard, ← hbiU]
    exact hexp T hTK
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hhall
  have hex : ∀ x : {i : I // i ∈ S}, ∃ j : Fin 3, e₀ (equiv x.1) j = f x := by
    intro x
    have hx := hf_mem x
    simp only [t, Finset.mem_image, Finset.mem_univ, true_and] at hx
    exact hx
  refine ⟨fun i => if h : i ∈ S then (hex ⟨i, h⟩).choose else 0, ?_⟩
  intro i₁ hi₁ i₂ hi₂ heq
  have hi₁' : i₁ ∈ S := hi₁
  have hi₂' : i₂ ∈ S := hi₂
  simp only [dif_pos hi₁', dif_pos hi₂'] at heq
  rw [(hex ⟨i₁, hi₁'⟩).choose_spec, (hex ⟨i₂, hi₂'⟩).choose_spec] at heq
  exact congrArg Subtype.val (hf_inj heq)
