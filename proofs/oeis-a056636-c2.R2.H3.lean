import OMAReductions.R_oeis_a056636_c2_R2
import Mathlib

open Finset ArithmeticFunction

namespace WeightB

lemma err (m : ℕ) (hm : 2 ≤ m) (s : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f s) (hb : ∀ p ∈ s, 1 ≤ f p ∧ f p ≤ m) :
    (∑ p ∈ s, if (f p).Prime then 0 else vonMangoldt (f p)) ≤
      2 * Real.sqrt m * Real.log m := by
  let q := s.filter (fun p => ¬ (f p).Prime)
  have im : q.image f ⊆ (Ioc 0 ⌊(m:ℝ)⌋₊).filter (fun p => ¬ p.Prime) := by
    rw [Nat.floor_natCast]
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨hs,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr (hb i hs),hn⟩
  apply le_trans _ (Chebyshev.psi_sub_theta_le (show (1:ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)))
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg im (fun _ _ _ => vonMangoldt_nonneg))
  rw [sum_image (hf.mono (show (q : Set ℕ) ⊆ s from fun _ hx => (mem_filter.mp hx).1))]
  simp [q,sum_filter]

end WeightB

theorem OMA.solution : OMA.R_oeis_a056636_c2_R2.H3 := WeightB.err
