import OMAStatements.S_mo_450112_c2
import Mathlib

namespace W14_mo_450112

open Polynomial

theorem sextic_root_exists (p q : ℂ) : ∃ x : ℂ, x ^ 6 + (x + p) * (x + q) = 0 := by
  set P : ℂ[X] := X ^ 6 + (X + C p) * (X + C q) with hP
  have hdeg : P.natDegree = 6 := by
    rw [hP]
    have h2 : ((X + C p) * (X + C q) : ℂ[X]).natDegree ≤ 2 := by
      calc ((X + C p) * (X + C q) : ℂ[X]).natDegree
          ≤ (X + C p : ℂ[X]).natDegree + (X + C q : ℂ[X]).natDegree := natDegree_mul_le
        _ ≤ 1 + 1 := by
          gcongr <;> exact (natDegree_X_add_C _).le
        _ = 2 := rfl
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp only [natDegree_X_pow] <;> omega
  have hd : 0 < P.degree := by
    rw [degree_eq_natDegree (by intro h; rw [h] at hdeg; simp at hdeg), hdeg]; decide
  obtain ⟨x, hx⟩ := Complex.exists_root hd
  refine ⟨x, ?_⟩
  simpa [hP] using hx

noncomputable def L : (ℂ × ℂ) ≃ₗ[ℚ] ℂ :=
  LinearEquiv.ofRankEq (ℂ × ℂ) ℂ (by
    rw [rank_prod', Complex.rank_rat_complex]
    exact Cardinal.add_eq_self (Cardinal.aleph0_le_continuum))

end W14_mo_450112

open W14_mo_450112 in
theorem OMA.solution : type_of% @OMA.S_mo_450112_c2.main := by
  refine ⟨?_, ?_⟩
  · choose r hr using sextic_root_exists
    exact ⟨r, fun p q => hr p q⟩
  · refine ⟨fun a => L (a, 0), fun b => L (0, b), ?_, ?_, ?_⟩
    · intro a b
      rw [← map_add]; simp
    · intro a b
      rw [← map_add]; simp
    · intro r
      refine ⟨fun z => r (L.symm z).1 (L.symm z).2, ?_⟩
      intro p q
      have : L (p, 0) + L (0, q) = L (p, q) := by rw [← map_add]; simp
      simp only [this, LinearEquiv.symm_apply_apply]
