import OMAStatements.S_mo_336462_c2
import Mathlib.Tactic

open OMA.S_mo_336462_c2

theorem OMA.solution : type_of% @OMA.S_mo_336462_c2.main := by
  intro B inst S μ w hw hW hM
  let W := ∑ x ∈ S, w x
  let M := ∑ x ∈ S, μ x
  let c := M / W
  have hcale : 0 < c := div_pos hM hW
  have hg : GibbsLaw S μ w → ∀ x ∈ S, μ x = c * w x := by
    intro h x hx
    have he : μ x / M = w x / W := by
      simpa using h {x} (Finset.singleton_subset_iff.mpr hx)
    have hc := (div_eq_div_iff hM.ne' hW.ne').mp he
    change μ x * W = w x * M at hc
    dsimp [c]
    rw [div_mul_eq_mul_div, eq_div_iff hW.ne', mul_comm M]
    exact hc
  have hconf : ConformalLaw S μ w → ∀ x ∈ S, μ x = c * w x := by
    intro h x hx
    have hp (y : B) (hy : y ∈ S) : μ y = (w y / w x) * μ x := by
      simpa using h {x} (fun _ => y) (Finset.singleton_subset_iff.mpr hx)
        (by
          intro a ha b hb _
          have ha' : a = x := by simpa using ha
          have hb' : b = x := by simpa using hb
          exact ha'.trans hb'.symm)
        (fun _ _ => hy)
    have hs : M = W * (μ x / w x) := by
      change (∑ y ∈ S, μ y) = (∑ y ∈ S, w y) * (μ x / w x)
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro y hy
      rw [hp y hy]
      ring
    have hc : c = μ x / w x := by
      dsimp [c]
      apply (div_eq_iff hW.ne').mpr
      rw [mul_comm]
      exact hs
    exact (div_eq_iff (hw x hx).ne').mp hc.symm
  constructor
  · constructor
    · intro h T τ hT hinj hτ
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro x hx
        rw [hg h (τ x) (hτ x hx), hg h x (hT hx)]
        field_simp [(hw x (hT hx)).ne'] <;> ring
      · exact hinj
    · intro h T hT
      change (∑ x ∈ T, μ x) / M = (∑ x ∈ T, w x) / W
      have hs : (∑ x ∈ T, μ x) = c * (∑ x ∈ T, w x) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x hx => hconf h x (hT hx)
      rw [hs]
      dsimp [c]
      have hMn : M ≠ 0 := hM.ne'
      have hWn : W ≠ 0 := hW.ne'
      field_simp [hMn, hWn] <;> ring
  · intro h x hx
    rw [hconf h x hx]
    exact mul_pos hcale (hw x hx)
