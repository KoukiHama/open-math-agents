import OMAReductions.R_Kakeya_kakeya_3d_R3

-- Credit: @indexasuna (parent #438850), Formal Conjectures authors, Gemini Neon (translation proof).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/438850
-- Source: https://en.wikipedia.org/wiki/Kakeya_set

namespace OMA

/-- Translation of a Kakeya set in `ℝⁿ` by any vector remains a Kakeya set. -/
private lemma isKakeya_translate {n : ℕ} {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : Kakeya.IsKakeya S) (a : EuclideanSpace ℝ (Fin n)) :
    Kakeya.IsKakeya ((fun x => x - a) '' S) := by
  intro v hv
  obtain ⟨b, hb⟩ := hS v hv
  refine ⟨b - a, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨AffineMap.lineMap b (b + v) t, hb ⟨t, ht, rfl⟩, ?_⟩
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
  abel

/-- Every Kakeya set in `ℝ³` is nonempty. -/
private lemma nonempty_of_isKakeya {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hS : Kakeya.IsKakeya S) : S.Nonempty := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv : ‖v‖ = 1 := by simp [v, EuclideanSpace.single, PiLp.norm_single]
  obtain ⟨a, ha⟩ := hS v hv
  exact ⟨a, ha ⟨0, ⟨le_rfl, zero_le_one⟩, AffineMap.lineMap_apply_zero a (a + v)⟩⟩

end OMA

open OMA

theorem OMA.solution : OMA.R_Kakeya_kakeya_3d_R3.H1 := by
  intro h0 S hS
  obtain ⟨a, ha⟩ := nonempty_of_isKakeya hS
  let f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => x - a
  have hf : Isometry f := Isometry.of_dist_eq fun x y => by
    simp [f, dist_eq_norm]
  have hS' : Kakeya.IsKakeya (f '' S) := isKakeya_translate hS a
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ f '' S := ⟨a, ha, sub_self a⟩
  rw [← hf.dimH_image S]
  exact h0 (f '' S) hS' h0_mem

