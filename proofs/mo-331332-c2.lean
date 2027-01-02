import OMAStatements.S_mo_331332_c2
import Mathlib.Tactic.NoncommRing

theorem OMA.solution : type_of% @OMA.S_mo_331332_c2.main := by
  intro M F I _ _ _ _ q r hq hr hf hi
  rcases hq with ⟨_, p, hp, pc, pk⟩
  rcases hr with ⟨rs, t, ht, tc, tk⟩
  have qp : q p = 1 := by
    rw [← map_one q]
    exact (pk p 1).2 (by rw [hp, mul_one])
  have tpImage : r t = 1 := by
    rw [← map_one r]
    exact (tk t 1).2 (by rw [ht, mul_one])
  have rp : r p ≠ 1 := by
    intro rp
    have tp : t * p = t := by
      simpa only [mul_one] using (tk p 1).1 (rp.trans (map_one r).symm)
    obtain ⟨a, b, hab, hba⟩ := hi
    obtain ⟨x, hx⟩ := rs a
    obtain ⟨y, hy⟩ := rs b
    have txy : t * (x * y) = t := by
      have he : r (x * y) = r 1 := by rw [map_mul, hx, hy, hab, map_one]
      simpa only [mul_one] using (tk (x * y) 1).1 he
    have right_t (z : M) : (t * z) * t = t * z := by
      rw [mul_assoc, ← tc z, ← mul_assoc, ht]
    have left_t (z : M) : t * (t * z) = t * z := by
      rw [← mul_assoc, ht]
    let u := t * x + (1 - t)
    let v := t * y + (1 - t)
    have huv : u * v = 1 := by
      dsimp [u, v]
      calc
        (t * x + (1 - t)) * (t * y + (1 - t)) =
            ((t * x) * t) * y + ((t * x) - (t * x) * t) +
            (t * y - t * (t * y)) + (1 - t - t + t * t) := by
              noncomm_ring
        _ = 1 := by
          rw [right_t, left_t, ht, mul_assoc, txy]
          simp
    have hqvu : q (v * u) = q 1 := by
      have hquv : q u * q v = 1 := by rw [← map_mul, huv, map_one]
      rw [map_mul, map_one]
      exact hf (q u) (q v) hquv
    have hpvu : p * (v * u) = p := by
      simpa only [mul_one] using (pk (v * u) 1).1 hqvu
    have htvu : t * (v * u) = t := by
      calc
        t * (v * u) = t * (p * (v * u)) := by rw [← mul_assoc t p, tp]
        _ = t := by rw [hpvu, tp]
    have hrvu : r (v * u) = r 1 :=
      (tk (v * u) 1).2 (by simpa only [mul_one] using htvu)
    apply hba
    simpa [u, v, tpImage, hx, hy] using hrvu
  refine ⟨p, hp, pc, ?_, ?_, qp, rp⟩
  · intro h
    exact (zero_ne_one : (0 : F) ≠ 1) (by simpa [h] using qp)
  · intro h
    exact rp (by simp [h])
