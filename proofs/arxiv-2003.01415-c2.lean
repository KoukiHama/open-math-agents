import OMAStatements.S_arxiv_2003_01415_c2
import Mathlib

open OMA.S_arxiv_2003_01415_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2003_01415_c2.main := by
  intro n x y hx hy
  have key : ∀ σ : Equiv.Perm (Fin n), cost x y (σ.permMatrix ℝ) = ∑ i, (x i - y (σ i)) ^ 2 :=
    fun σ => by simp [cost, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  refine ⟨⟨_, mem_doublyStochastic_iff_sum.1 (permMatrix_mem_doublyStochastic (σ := 1)),
    (key 1).symm⟩, ?_⟩
  rintro _ ⟨P, hP, rfl⟩
  refine convexHull_min ?_ (convex_halfSpace_ge (f := fun M : Matrix _ _ ℝ => cost x y M)
    ⟨fun _ _ => by simp [cost, add_mul, Finset.sum_add_distrib],
      fun _ _ => by simp [cost, mul_assoc, Finset.mul_sum]⟩ _)
    (doublyStochastic_eq_convexHull_permMatrix.subset (mem_doublyStochastic_iff_sum.2 hP))
  rintro _ ⟨σ, rfl⟩
  refine le_of_le_of_eq ?_ (key σ).symm
  have := (hx.monovary hy).sum_mul_comp_perm_le_sum_mul (σ := σ)
  simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Equiv.sum_comp σ fun i => y i ^ 2]
  linarith
