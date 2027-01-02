import OMAReductions.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1
import Mathlib

-- Step H4 of TarskiExponentialFunctionProblem.isDecidable_completeTheory_real_orderedField.R1.
-- Credit: @LordMike

section

open FirstOrder Language Polynomial

/-- A monic Horner polynomial of odd degree over the reals has a root (intermediate value theorem). -/
lemma oma_root (l : List ℝ) (h : Odd l.length) : ∃ x : ℝ, l.foldr (fun c t => c + x * t) 1 = 0 := by
  have ⟨P, hm, hd, he⟩ : ∃ P : ℝ[X], P.Monic ∧ P.natDegree = l.length ∧
      ∀ x, P.eval x = l.foldr (fun c t => c + x * t) 1 := by
    clear h
    induction l with
    | nil => exact ⟨1, by simp⟩
    | cons c l ih =>
      have ⟨P, hm, hd, he⟩ := ih
      exact ⟨C c + X * P, (monic_X.mul hm).add_of_right (degree_lt_degree (by simp [monic_X.natDegree_mul hm])),
        by simp [monic_X.natDegree_mul hm, hd, add_comm], by simp [he]⟩
  rw [← hd] at h
  have ⟨b, hb⟩ := ((P.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.1 h.pos)
    (by simp [hm])).eventually_gt_atTop 0).exists
  have ⟨c, hc⟩ := (((P.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.1 (by simpa [natDegree_comp] using h.pos))
    (by simp [hm, h.neg_one_pow])).eventually_lt_atBot 0).exists
  simp at hc
  exact (intermediate_value_univ (-c) b P.continuous ⟨hc.le, hb.le⟩).imp fun x hx => (he x).symm.trans hx

theorem OMA.solution : OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_real_orderedField_R1.H4 := by
  have : (Language.ring.sum Language.order).OrderedStructure ℝ := ⟨fun _ => Iff.rfl⟩
  refine ⟨?_⟩
  rintro φ (((hF | hL) | rfl | rfl | rfl) | ⟨k, rfl⟩)
  · exact ((LHom.onTheory_model LHom.sumInl _).2 inferInstance).realize_of_mem _ hF
  · exact Theory.realize_sentence_of_mem _ hL
  all_goals simp [Sentence.Realize, Formula.Realize]
  · exact fun _ _ => mul_nonneg
  · exact fun a h => ⟨_, Real.mul_self_sqrt h⟩
  · refine BoundedFormula.realize_alls.2 fun xs => ?_
    have ⟨x, hx⟩ := oma_root ((List.finRange (2 * k + 1)).map xs) (by simp)
    simp
    refine ⟨x, .trans ?_ hx⟩
    induction List.finRange (2 * k + 1) <;> simp [*]

end
