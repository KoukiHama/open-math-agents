import OMAStatements.S_mo_427521_c2
import Mathlib

namespace W4_427521

open MeasureTheory Set

lemma integ (f : ℝ → ℝ) (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (c : ℝ) (i : ℕ) :
    IntegrableOn (fun x => f x * (x + c) ^ i) (Icc (0 : ℝ) 1) := by
  apply hf.mul_continuousOn _ isCompact_Icc
  exact ((continuous_id.add continuous_const).pow i).continuousOn

lemma integ' (f : ℝ → ℝ) (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (i : ℕ) :
    IntegrableOn (fun x => f x * x ^ i) (Icc (0 : ℝ) 1) := by
  apply hf.mul_continuousOn _ isCompact_Icc
  exact (continuous_id.pow i).continuousOn

lemma row (f : ℝ → ℝ) (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (k n : ℕ) :
    OMA.S_mo_427521_c2.A f (k + 1) n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * OMA.S_mo_427521_c2.A f k i := by
  unfold OMA.S_mo_427521_c2.A
  have h : ∀ x : ℝ, f x * (x + ((k + 1 : ℕ) : ℝ)) ^ n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (f x * (x + (k : ℝ)) ^ i) := by
    intro x
    rw [show x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 by push_cast; ring, add_pow,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow]; ring
  simp_rw [h]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  · intro i _
    exact (integ f hf _ i).const_mul _

lemma expand (f : ℝ → ℝ) (hf : IntegrableOn f (Icc (0 : ℝ) 1)) (k n : ℕ) :
    OMA.S_mo_427521_c2.A f k n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (k : ℝ) ^ (n - i) *
        OMA.S_mo_427521_c2.μ f i := by
  unfold OMA.S_mo_427521_c2.A OMA.S_mo_427521_c2.μ
  have h : ∀ x : ℝ, f x * (x + (k : ℝ)) ^ n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (k : ℝ) ^ (n - i) * (f x * x ^ i) := by
    intro x
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [h]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul]
  · intro i _
    exact (integ' f hf i).const_mul _

end W4_427521

theorem OMA.solution : type_of% @OMA.S_mo_427521_c2.main := by
  intro f hf
  exact ⟨W4_427521.row f hf, W4_427521.expand f hf⟩
