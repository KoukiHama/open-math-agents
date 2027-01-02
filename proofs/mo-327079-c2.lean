import OMAStatements.S_mo_327079_c2
import Mathlib.Tactic

open OMA.S_mo_327079_c2

theorem OMA.solution : type_of% @OMA.S_mo_327079_c2.main := by
  intro K _ _ a ha
  obtain ⟨N, hN⟩ := ha
  constructor
  · refine ⟨N - 1, ?_⟩
    intro n hn
    simp [derivative, hN (n + 1) (by omega)]
  · intro z
    constructor
    · intro hres
      let b : ℤ → K := fun n => if n = 0 then z else a (n - 1) / (n : K)
      refine ⟨b, ⟨?_, by simp [b], ?_⟩, ?_⟩
      · refine ⟨min 0 (N + 1), ?_⟩
        intro n hn
        have hneg := lt_of_lt_of_le hn (min_le_left 0 (N + 1))
        have hbound := lt_of_lt_of_le hn (min_le_right 0 (N + 1))
        simp [b, ne_of_lt hneg, hN (n - 1) (by omega)]
      · funext n
        by_cases hn : n + 1 = 0
        · have he : n = -1 := by omega
          subst n
          simpa [derivative, hn] using hres.symm
        · have hc : ((n + 1 : ℤ) : K) ≠ 0 := by exact_mod_cast hn
          have he : n + 1 - 1 = n := by omega
          simp only [derivative, b, if_neg hn, he]
          field_simp
      · intro c hc
        funext n
        by_cases hn : n = 0
        · subst n
          simpa [b] using hc.2.1
        · have hcast : (n : K) ≠ 0 := by exact_mod_cast hn
          have he : n - 1 + 1 = n := by omega
          have hd : (n : K) * c n = a (n - 1) := by
            simpa only [derivative, he] using congrFun hc.2.2 (n - 1)
          change c n = (if n = 0 then z else a (n - 1) / (n : K))
          rw [if_neg hn, eq_div_iff hcast, mul_comm]
          exact hd
    · rintro ⟨b, hb, _⟩
      have hd := congrFun hb.2.2 (-1)
      have he : (-1 : ℤ) + 1 = 0 := by omega
      simpa [derivative, he] using hd.symm
