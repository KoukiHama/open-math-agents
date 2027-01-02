import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2_H1_R3

-- Credit: @Zauberio (parent #438399), @Eloitor (compression_tail approach).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/438399
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b691e7d23c9c9e09f947f88e294dbd90c1568e1b/reductions/ComplexityTheory.P_ne_NP.R4.H1.R4.lean

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R4_H2_R1_H1_R2_H1_R3.H2 := by
  intro k
  have h := (tendsto_pow_const_div_const_pow_of_one_lt (2*k)
    (by norm_num : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * 64^k) by positivity))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp h
  refine ⟨(4 * (M+1))^2, fun n hn => ?_⟩
  let d := (n.sqrt / 2) / 2
  have hroot := Nat.le_sqrt'.mpr hn
  have hd : M+1 ≤ d := by unfold d; omega
  have hsize : n ≤ 64 * d^2 := by
    have hu : n.sqrt + 1 ≤ 8*d := by unfold d at *; omega
    have hs := (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left hu 2)
    nlinarith
  have hs : (n : ℝ) ≤ 64 * (d : ℝ)^2 := by exact_mod_cast hsize
  have hlim : (d : ℝ)^(2*k) / 2^d < 1 / (2 * 64^k) := hM d (by omega)
  have he := (div_lt_div_iff₀ (by positivity) (by positivity)).mp hlim
  have hreal : (n : ℝ)^k < (2 : ℝ)^d := by
    calc
      _ ≤ (64 * (d : ℝ)^2)^k := by gcongr
      _ = (d : ℝ)^(2*k) * 64^k := by rw [mul_pow, pow_mul]; ring
      _ < _ := by
        have hp : 0 ≤ (d : ℝ)^(2*k) * 64^k := by positivity
        linarith
  exact_mod_cast hreal.le
