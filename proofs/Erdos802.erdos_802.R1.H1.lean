import OMAReductions.R_Erdos802_erdos_802_R1

section
open Real
open scoped Classical

private lemma sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) :
    ∑ v, G.degree v =
      2 * (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card := by
  rw [G.sum_degrees_eq_twice_card_edges, G.two_mul_card_edgeFinset, two_mul,
    ← Finset.card_filter_add_card_filter_not fun p : Fin n × Fin n => p.1 < p.2,
    Finset.filter_filter, Finset.filter_filter]
  congr 1
  · simp only [and_comm]
  · refine Finset.card_equiv (Equiv.prodComm _ _) fun p => ?_
    simp [G.adj_comm p.2]
    exact and_comm.trans (and_congr_left fun h => h.ne'.le_iff_lt)

private lemma greedy {n : ℕ} (G : SimpleGraph (Fin n)) (D : ℕ) (S : Finset (Fin n))
    (hdeg : ∀ v ∈ S, G.degree v ≤ D) : ∃ I : Finset (Fin n), G.IsIndepSet I ∧ S.card ≤ I.card * (D + 1) := by
  obtain ⟨I, hI, hmax⟩ := (S.powerset.filter fun I : Finset (Fin n) => G.IsIndepSet I).exists_max_image
    Finset.card ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hI
  refine ⟨I, hI.2, (Finset.card_le_card (t := I.biUnion fun v => insert v (G.neighborFinset v))
    fun x hx => ?_).trans <| Finset.card_biUnion_le_card_mul _ _ _ fun v hv =>
      (Finset.card_insert_le _ _).trans <| Nat.add_le_add_right (hdeg v (hI.1 hv)) 1⟩
  by_contra h
  simp only [Finset.mem_biUnion, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_exists, not_and,
    not_or] at h
  have := hmax (insert x I) (by
    rw [Finset.mem_filter, Finset.mem_powerset, Finset.coe_insert]
    exact ⟨Finset.insert_subset hx hI.1, hI.2.insert fun b hb _ =>
      ⟨fun hxb => (h b hb).2 hxb.symm, (h b hb).2⟩⟩)
  rw [Finset.card_insert_of_notMem fun hxI => (h x hxI).1 rfl] at this
  omega

theorem OMA.solution : OMA.R_Erdos802_erdos_802_R1.H1 := by
  intro h2 r
  by_cases hr : 3 ≤ r
  · obtain ⟨C, hC1, hC⟩ := h2 r hr
    obtain ⟨c, hc, h16, h4⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 16 ∧ c * (4 * C) ≤ 1 :=
      ⟨min (1 / 16) (1 / (4 * C)), by positivity, min_le_left _ _,
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
    refine ⟨c, hc, fun n G hcf => ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hsum := sum_deg G
    set E := (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ G.Adj p.1 p.2).card
    have havg : (G.averageDegree : ℝ) = 2 * E / n := by
      rw [SimpleGraph.averageDegree, ← Nat.cast_sum, hsum, Fintype.card_fin]
      push_cast
      rfl
    rw [havg]
    have h0 : (0:ℝ) ≤ 2 * E / n := by positivity
    by_cases hE : 2 * n ≤ E
    · obtain ⟨I, hI, hbound⟩ := hC n G (fun s hs => by
        by_contra! h
        exact hcf s ⟨h, hs⟩) hn hE
      have hI_le := (show G.IsIndepSet I from fun u hu v hv _ => hI u hu v hv).card_le_indepNum
      have hk : 2 ≤ Nat.log 2 (2 * E / n) :=
        Nat.le_log_of_pow_le one_lt_two ((Nat.le_div_iff_mul_le hn).2 (by omega))
      have hlt := (Nat.div_lt_iff_lt_mul hn).1 (Nat.lt_pow_succ_log_self one_lt_two (2 * E / n))
      set k := Nat.log 2 (2 * E / n)
      have hE0 : 0 < E := by omega
      have hlog : log (2 * E / n) ≤ 2 * k := by
        refine (log_le_log (by positivity) (?_ : _ ≤ (2:ℝ) ^ (k + 1))).trans ?_
        · rw [div_le_iff₀ (by positivity)]
          exact_mod_cast hlt.le
        have : (2:ℝ) ≤ k := by exact_mod_cast hk
        rw [log_pow]
        push_cast
        nlinarith [log_two_lt_d9]
      have hb : (n:ℝ) ^ 2 * k ≤ C * E * I.card := by exact_mod_cast hbound
      rw [show c * (log (2 * E / n) / (2 * E / n)) * n = c * n ^ 2 * log (2 * E / n) / (2 * E) by
        field_simp, div_le_iff₀ (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hI_le) (by positivity))
      nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ c * (n:ℝ) ^ 2),
        mul_le_mul_of_nonneg_left hb hc.le,
        mul_le_mul_of_nonneg_right h4 (by positivity : (0:ℝ) ≤ E * I.card),
        (by positivity : (0:ℝ) ≤ E * I.card)]
    · obtain ⟨I, hI, hcard⟩ := greedy G 7 (Finset.univ.filter fun v => G.degree v ≤ 7) (by simp)
      have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun v => G.degree v ≤ 7
      have h2 := (Finset.card_nsmul_le_sum (Finset.univ.filter fun v => ¬G.degree v ≤ 7) (G.degree ·) 8
        fun v hv => by simp at hv; omega).trans (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
      rw [Finset.card_univ, Fintype.card_fin] at h1
      rw [smul_eq_mul, hsum] at h2
      have h3 : (n:ℝ) ≤ 16 * I.card := by exact_mod_cast (by omega : n ≤ 16 * I.card)
      have hI_le : (I.card : ℝ) ≤ G.indepNum := by exact_mod_cast hI.card_le_indepNum
      have hr : c * (log (2 * E / n) / (2 * E / n)) ≤ 1 / 16 :=
        (mul_le_of_le_one_right hc.le (div_le_one_of_le₀ (log_le_self h0) h0)).trans h16
      linarith [mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) n)]
  · refine ⟨1, one_pos, fun n G hcf => ?_⟩
    obtain rfl := SimpleGraph.cliqueFree_two.1 (hcf.mono (by omega : r ≤ 2))
    simp [SimpleGraph.averageDegree]

end
