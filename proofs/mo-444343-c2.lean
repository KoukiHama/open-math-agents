import OMAStatements.S_mo_444343_c2
import Mathlib

namespace Genus444343
open Complex OMA.S_mo_444343_c2

private lemma f_factor (m x y z : ℂ) :
    f m x y z = (x + I*y)^2 + I*((x + I*y)*(x - I*y) + z^2 - m + I*z)^3 := by
  have hI : I^2 = -1 := I_sq
  have h3 : I^3 = -I := by rw [pow_succ, hI]; ring
  have h4 : I^4 = 1 := by rw [show I^4 = (I^2)^2 by ring, hI]; ring
  have h0 : (x + I*y)*(x - I*y) = x^2 + y^2 := by linear_combination (-y^2)*hI
  rw [h0]
  unfold f
  linear_combination (-y^2 - 3*(x^2+y^2+z^2-m)^2*z - 3*(x^2+y^2+z^2-m)*z^2*I
    - z^3*(I^2-1)) * hI

private lemma par_u (m s z : ℂ) : (par m s z).1 + I*(par m s z).2 = I*s^3 := by
  have : I ≠ 0 := I_ne_zero
  simp only [par]
  generalize (I*s^2 - z^2 + m - I*z) / (I*s^3) = w
  field_simp
  ring

private lemma par_w (m s z : ℂ) : (par m s z).1 - I*(par m s z).2 =
    (I*s^2 - z^2 + m - I*z) / (I*s^3) := by
  have : I ≠ 0 := I_ne_zero
  simp only [par]
  generalize (I*s^2 - z^2 + m - I*z) / (I*s^3) = w
  field_simp
  ring

private lemma par_mem (m s z : ℂ) (hs : s ≠ 0) :
    f m (par m s z).1 (par m s z).2 z = 0 := by
  rw [f_factor, par_u, par_w]
  have h : I*s^3 ≠ 0 := mul_ne_zero I_ne_zero (pow_ne_zero _ hs)
  rw [mul_div_cancel₀ _ h]
  have hI : I^2 = -1 := I_sq
  linear_combination (s^6 + s^6*(I^2-1)) * hI

private lemma uw (x y : ℂ) : (x + I*y)*(x - I*y) = x^2 + y^2 := by
  linear_combination (-y^2)*I_sq

private lemma ext_uw {x y x' y' : ℂ} (h1 : x + I*y = x' + I*y') (h2 : x - I*y = x' - I*y') :
    x = x' ∧ y = y' := by
  refine ⟨by linear_combination (h1+h2)/2, ?_⟩
  apply mul_left_cancel₀ I_ne_zero
  linear_combination (h1-h2)/2

/-- a point of the surface with `u ≠ 0` comes from `s = u / v` -/
private lemma par_surj (m x y z : ℂ) (hf : f m x y z = 0) (hu : x + I*y ≠ 0) :
    ∃ s, s ≠ 0 ∧ (par m s z).1 = x ∧ (par m s z).2 = y := by
  rw [f_factor] at hf
  obtain ⟨u, hu'⟩ : ∃ u, u = x + I*y := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w, w = x - I*y := ⟨_, rfl⟩
  rw [← hu'] at hu
  rw [← hu', ← hw'] at hf
  obtain ⟨v, hv'⟩ : ∃ v, v = u*w + z^2 - m + I*z := ⟨_, rfl⟩
  rw [← hv'] at hf
  have hv : v ≠ 0 := by
    rintro h0
    rw [h0] at hf
    exact hu (by simpa using hf)
  have hI := I_sq
  have hu2 : u^2 = -I*v^3 := by linear_combination hf
  have e1 : I*(u/v)^2 = v := by
    rw [div_pow, hu2]
    field_simp
    linear_combination (-1:ℂ)*hI
  have e2 : I*(u/v)^3 = u := by
    calc I*(u/v)^3 = (I*(u/v)^2)*(u/v) := by ring
      _ = u := by rw [e1]; field_simp
  refine ⟨u/v, div_ne_zero hu hv, ?_⟩
  apply ext_uw
  · rw [par_u, e2, hu']
  · rw [par_w, e1, e2, ← hw', div_eq_iff hu]
    linear_combination hv'

private lemma par_inj (m : ℂ) {s t z : ℂ} (hs : s ≠ 0) (ht : t ≠ 0)
    (h : par m s z = par m t z) : s = t := by
  have h1 := par_u m s z
  have h2 := par_w m s z
  rw [h, par_u] at h1
  rw [h, par_w] at h2
  have h3 : t^3 = s^3 := mul_left_cancel₀ I_ne_zero h1
  rw [h3] at h2
  have h4 : I*s^3 ≠ 0 := mul_ne_zero I_ne_zero (pow_ne_zero _ hs)
  have h5 := (div_left_inj' h4).1 h2
  have h6 : t^2 = s^2 := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination h5
  have h7 : t^2 * t = t^2 * s := by
    calc t^2*t = t^3 := by ring
      _ = s^2 * s := by rw [h3]; ring
      _ = t^2 * s := by rw [h6]
  exact (mul_left_cancel₀ (pow_ne_zero _ ht) h7).symm

private lemma slice_u {m : ℂ} (hm : m ≠ 0) {x y : ℂ} (hf : f m x y 0 = 0) : x + I*y ≠ 0 := by
  intro h
  rw [f_factor, h] at hf
  have : I*(-m)^3 = 0 := by linear_combination hf
  simp [hm] at this

private lemma inv_par {m : ℂ} (hm : m ≠ 0) {s : ℂ} (hs : s ≠ 0) : inv m (par m s 0) = s := by
  have h1 := par_u m s 0
  have h2 := par_w m s 0
  have h : I*s^3 ≠ 0 := mul_ne_zero I_ne_zero (pow_ne_zero _ hs)
  have h3 : (par m s 0).1^2 + (par m s 0).2^2 = I*s^2 + m := by
    rw [← uw, h1, h2, mul_div_cancel₀ _ h]; ring
  have hI := I_sq
  unfold inv
  rw [h1, h2, h3]
  have hI0 := I_ne_zero
  field_simp
  have h4 : I^4 = 1 := by rw [show I^4 = (I^2)^2 by ring, hI]; ring
  have h3' : I^3 = -I := by rw [pow_succ, hI]; ring
  have h5 : I^5 = I := by rw [pow_succ, h4]; ring
  have h6 : I^6 = -1 := by rw [pow_succ, h5]; linear_combination hI
  ring_nf
  simp only [hI, h3', h5]
  ring

private lemma coef_sum (m x y : ℂ) : f m x y 0 =
    ∑ i ∈ Finset.range 7, ∑ j ∈ Finset.range 7, coef m i j * x^i * y^j := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coef, f]
  ring

private lemma coef_deg {m : ℂ} {i j : ℕ} (h : coef m i j ≠ 0) : i + j ≤ 6 := by
  unfold coef at h
  split at h <;> first | omega | exact absurd rfl h

private lemma polygon_eq {m : ℂ} (hm : m ≠ 0) :
    newtonPolygon m = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 6} := by
  apply Set.Subset.antisymm
  · apply convexHull_min
    · rintro p ⟨i, j, h, rfl⟩
      exact ⟨by positivity, by positivity, by show (i:ℝ) + j ≤ 6; exact_mod_cast coef_deg h⟩
    · intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.snd_add,
        Prod.smul_snd] at *
      refine ⟨by nlinarith [mul_nonneg ha hp.1, mul_nonneg hb hq.1],
        by nlinarith [mul_nonneg ha hp.2.1, mul_nonneg hb hq.2.1], ?_⟩
      nlinarith [mul_le_mul_of_nonneg_left hp.2.2 ha, mul_le_mul_of_nonneg_left hq.2.2 hb]
  · rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    simp only at hx hy hxy
    have hc := convex_convexHull ℝ {p : ℝ × ℝ | ∃ i j : ℕ, coef m i j ≠ 0 ∧ p = ((i : ℝ), (j : ℝ))}
    have a0 : ((0:ℝ), (0:ℝ)) ∈ newtonPolygon m := subset_convexHull ℝ _
      ⟨0, 0, by simp [coef, hm], by simp⟩
    have a1 : ((6:ℝ), (0:ℝ)) ∈ newtonPolygon m := subset_convexHull ℝ _
      ⟨6, 0, by simp [coef], by simp⟩
    have a2 : ((0:ℝ), (6:ℝ)) ∈ newtonPolygon m := subset_convexHull ℝ _
      ⟨0, 6, by simp [coef], by simp⟩
    have := hc.sum_mem (t := Finset.univ) (w := ![1 - x/6 - y/6, x/6, y/6])
      (z := ![((0:ℝ), (0:ℝ)), (6, 0), (0, 6)])
      (by intro i _; fin_cases i <;> simp <;> linarith)
      (by simp [Fin.sum_univ_three]; ring)
      (by intro i _; fin_cases i <;> [exact a0; exact a1; exact a2])
    have e : ∑ i : Fin 3, (![1 - x/6 - y/6, x/6, y/6] : Fin 3 → ℝ) i •
        (![((0:ℝ), (0:ℝ)), (6, 0), (0, 6)] : Fin 3 → ℝ × ℝ) i = (x, y) := by
      simp [Fin.sum_univ_three]
    rw [e] at this
    exact this

private lemma interior_eq {m : ℂ} (hm : m ≠ 0) :
    interior (newtonPolygon m) = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 6} := by
  rw [polygon_eq hm]
  have hadd : IsOpenMap (fun p : ℝ × ℝ => p.1 + p.2) := by
    have := (ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ).isOpenMap
      (fun b => ⟨(b, 0), by simp⟩)
    exact this
  have h : {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 6} =
      (Prod.fst ⁻¹' Set.Ici 0) ∩ ((Prod.snd ⁻¹' Set.Ici 0) ∩
        ((fun p : ℝ × ℝ => p.1 + p.2) ⁻¹' Set.Iic 6)) := rfl
  rw [h, interior_inter, interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← hadd.preimage_interior_eq_interior_preimage (continuous_fst.add continuous_snd),
    interior_Ici, interior_Iic]
  rfl

private lemma count {m : ℂ} (hm : m ≠ 0) :
    {p : ℤ × ℤ | ((p.1 : ℝ), (p.2 : ℝ)) ∈ interior (newtonPolygon m)}.ncard = 10 := by
  have : {p : ℤ × ℤ | ((p.1 : ℝ), (p.2 : ℝ)) ∈ interior (newtonPolygon m)} =
      (((Finset.Icc (1:ℤ) 5) ×ˢ (Finset.Icc (1:ℤ) 5)).filter (fun p => p.1 + p.2 < 6) :
        Finset (ℤ × ℤ)) := by
    rw [interior_eq hm]
    ext ⟨a, b⟩
    have e : ((a:ℝ) + b < 6) ↔ a + b < 6 := by exact_mod_cast Iff.rfl
    simp only [Set.mem_ofPred_eq, Int.cast_pos, e, Finset.coe_filter, Finset.mem_product,
      Finset.mem_Icc]
    omega
  rw [this, Set.ncard_coe_finset]
  decide

end Genus444343

open Genus444343 in
theorem OMA.solution : type_of% @OMA.S_mo_444343_c2.main := by
  refine ⟨fun m hm => ⟨coef_sum m, count hm, ⟨fun s hs => par_mem m s 0 hs,
    fun s hs t ht h => par_inj m hs ht h, ?_⟩, fun s hs => inv_par hm hs, ?_⟩, fun m => ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨s, hs, h1, h2⟩ := par_surj m x y 0 hp (slice_u hm hp)
    exact ⟨s, hs, Prod.ext h1 h2⟩
  · rintro ⟨x, y⟩ hp
    obtain ⟨s, hs, h1, h2⟩ := par_surj m x y 0 hp (slice_u hm hp)
    have h : OMA.S_mo_444343_c2.par m s 0 = (x, y) := Prod.ext h1 h2
    rw [← h]
    simp only [inv_par hm hs]
  · rintro ⟨s, z⟩ hs
    refine ⟨par_mem m s z hs, ?_⟩
    simp only [par_u]
    exact mul_ne_zero Complex.I_ne_zero (pow_ne_zero _ hs)
  · rintro ⟨s, z⟩ hs ⟨t, z'⟩ ht h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, rfl⟩ := h
    exact Prod.ext (par_inj m hs ht (Prod.ext h1 h2)) rfl
  · rintro ⟨x, y, z⟩ ⟨hp, hu⟩
    obtain ⟨s, hs, h1, h2⟩ := par_surj m x y z hp hu
    exact ⟨(s, z), hs, by simp [h1, h2]⟩
