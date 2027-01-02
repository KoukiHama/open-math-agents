import OMAStatements.S_mo_501750_c2
-- Problem: mo-501750-c2
-- Upstream: open-math-agents statements/mo-501750-c2.lean (declaration OMA.S_mo_501750_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Let `G n m = Σ_f a_f(n) conj(a_f(m))`. Writing `‖z‖² = Re(z z̄)` and expanding, `Σ_f ‖Σ_n α_n a_f(n)‖² = Re Σ_{n,m} α_n conj(α_m) G n m`. Bound the real part by the norm and use the triangle inequality and `‖α_n‖‖α_m‖ ≤ (‖α_n‖² + ‖α_m‖²)/2`. Since `G m n = conj(G n m)`, `‖G m n‖ = ‖G n m‖`, so the two halves both equal `Σ_n ‖α_n‖² Σ_m ‖G n m‖ / 2`, and the hypothesis `Σ_m ‖G n m‖ ≤ Λ` gives the bound `Λ Σ_n ‖α_n‖²` (Schur test).
-/

namespace OMA.P5017
open Finset Complex

theorem sol_aux : ∀ (ι X : Type) (_ : Fintype ι) (_ : Fintype X) (a : ι → X → ℂ) (Λ : ℝ),
    (∀ n : X, ∑ m, ‖∑ f, a f n * (starRingEnd ℂ) (a f m)‖ ≤ Λ) →
    ∀ α : X → ℂ, ∑ f, ‖∑ n, α n * a f n‖ ^ 2 ≤ Λ * ∑ n, ‖α n‖ ^ 2 := by
  intro ι X _ _ a Λ hΛ α
  set G : X → X → ℂ := fun n m => ∑ f, a f n * (starRingEnd ℂ) (a f m) with hG
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = (z * (starRingEnd ℂ) z).re := by
    intro z; rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hexp : ∑ f, ‖∑ n, α n * a f n‖ ^ 2 =
      (∑ n, ∑ m, α n * (starRingEnd ℂ) (α m) * G n m).re := by
    simp_rw [hsq, ← Complex.re_sum, map_sum, Finset.sum_mul_sum, hG, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine congrArg Complex.re (Finset.sum_congr rfl fun n _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun f _ => ?_
    rw [map_mul]; ring
  have hGs : ∀ n m, ‖G m n‖ = ‖G n m‖ := by
    intro n m
    have : G m n = (starRingEnd ℂ) (G n m) := by
      simp only [hG, map_sum, map_mul, Complex.conj_conj]
      exact Finset.sum_congr rfl fun f _ => mul_comm _ _
    rw [this, Complex.norm_conj]
  have hb : (∑ n, ∑ m, α n * (starRingEnd ℂ) (α m) * G n m).re ≤
      ∑ n, ∑ m, ((‖α n‖ ^ 2 + ‖α m‖ ^ 2) / 2) * ‖G n m‖ := by
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)))
    rw [norm_mul, norm_mul, Complex.norm_conj]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    nlinarith [sq_nonneg (‖α n‖ - ‖α m‖)]
  have hsplit : ∑ n, ∑ m, ((‖α n‖ ^ 2 + ‖α m‖ ^ 2) / 2) * ‖G n m‖ =
      (∑ n, ‖α n‖ ^ 2 * ∑ m, ‖G n m‖) / 2 + (∑ m, ‖α m‖ ^ 2 * ∑ n, ‖G m n‖) / 2 := by
    have e : ∀ n m, ((‖α n‖ ^ 2 + ‖α m‖ ^ 2) / 2) * ‖G n m‖ =
        ‖α n‖ ^ 2 * ‖G n m‖ / 2 + ‖α m‖ ^ 2 * ‖G m n‖ / 2 := by
      intro n m; rw [hGs]; ring
    simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun n m => ‖α m‖ ^ 2 * ‖G m n‖)]
  have hbound : ∀ n, ‖α n‖ ^ 2 * ∑ m, ‖G n m‖ ≤ ‖α n‖ ^ 2 * Λ := fun n =>
    mul_le_mul_of_nonneg_left (hΛ n) (sq_nonneg _)
  have h1 := Finset.sum_le_sum fun n (_ : n ∈ (Finset.univ : Finset X)) => hbound n
  rw [hexp]
  refine hb.trans (le_of_eq_of_le hsplit ?_)
  rw [← Finset.sum_mul] at h1
  linarith

end OMA.P5017

theorem OMA.solution : type_of% @OMA.S_mo_501750_c2.main := OMA.P5017.sol_aux
