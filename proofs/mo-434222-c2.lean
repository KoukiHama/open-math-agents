import OMAStatements.S_mo_434222_c2
import Mathlib

namespace W12Nodal434222
open OMA.S_mo_434222_c2

lemma harm (a b : ℝ) : Harmonic (linearData a b) := by
  refine ⟨?_, ?_⟩
  · unfold linearData
    apply ContDiff.contDiffOn
    fun_prop
  · intro p _
    have h1 : (fun x : ℝ => linearData a b (x, p.2)) = fun x => a * x + b * p.2 := rfl
    have h2 : (fun y : ℝ => linearData a b (p.1, y)) = fun y => a * p.1 + b * y := rfl
    have d1 : deriv (fun x : ℝ => a * x + b * p.2) = fun _ => a := by
      funext x
      have := ((hasDerivAt_id x).const_mul a).add_const (b * p.2)
      simpa using this.deriv
    have d2 : deriv (fun y : ℝ => a * p.1 + b * y) = fun _ => b := by
      funext y
      have := ((hasDerivAt_id y).const_mul b).const_add (a * p.1)
      simpa using this.deriv
    rw [h1, h2, d1, d2]
    simp

lemma sameNodes_iff (a b c d : ℝ) (hab : (a, b) ≠ (0, 0)) (hcd : (c, d) ≠ (0, 0)) :
    Nodes (linearData a b) = Nodes (linearData c d) ↔
      ∃ l : ℝ, l ≠ 0 ∧ c = l * a ∧ d = l * b := by
  constructor
  · intro h
    set s := a ^ 2 + b ^ 2 with hs
    have hs0 : 0 < s := by
      rcases eq_or_ne a 0 with ha | ha
      · have hb : b ≠ 0 := by
          intro hb; exact hab (by simp [ha, hb])
        have := pow_pos (abs_pos.mpr hb) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg a]
      · have := pow_pos (abs_pos.mpr ha) 2
        rw [sq_abs] at this
        nlinarith [sq_nonneg b]
    set t := 1 / (s + 1) with ht
    have htpos : 0 < t := by positivity
    have hq : (t * -b, t * a) ∈ Nodes (linearData a b) := by
      refine ⟨?_, ?_⟩
      · show (t * -b) ^ 2 + (t * a) ^ 2 < 1
        have e : (t * -b) ^ 2 + (t * a) ^ 2 = s / (s + 1) ^ 2 := by
          rw [ht, hs]; field_simp; ring
        rw [e, div_lt_one (by positivity)]
        nlinarith
      · show a * (t * -b) + b * (t * a) = 0
        ring
    rw [h] at hq
    have hq2 : c * (t * -b) + d * (t * a) = 0 := hq.2
    have key : a * d = b * c := by
      have : t * (a * d - b * c) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 htpos.ne'
      · linarith
    refine ⟨(a * c + b * d) / s, ?_, ?_, ?_⟩
    · intro h0
      rw [div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · apply hcd
        have hc : c * s = 0 := by
          have : c * s = a * (a * c + b * d) := by rw [hs]; linear_combination (-b) * key
          rw [this, h0]; ring
        have hd : d * s = 0 := by
          have : d * s = b * (a * c + b * d) := by rw [hs]; linear_combination a * key
          rw [this, h0]; ring
        have hc' : c = 0 := by
          rcases mul_eq_zero.mp hc with h | h
          · exact h
          · exact absurd h hs0.ne'
        have hd' : d = 0 := by
          rcases mul_eq_zero.mp hd with h | h
          · exact h
          · exact absurd h hs0.ne'
        simp [hc', hd']
      · exact hs0.ne' h0
    · field_simp
      rw [hs]; linear_combination (-b) * key
    · field_simp
      rw [hs]; linear_combination a * key
  · rintro ⟨l, hl, rfl, rfl⟩
    ext p
    simp only [Nodes, linearData, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      linear_combination l * h
    · rintro ⟨hp, h⟩
      refine ⟨hp, ?_⟩
      have : l * (a * p.1 + b * p.2) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hl
      · exact h0

end W12Nodal434222

theorem OMA.solution : type_of% @OMA.S_mo_434222_c2.main := by
  intro a b c d hab hcd
  exact ⟨W12Nodal434222.harm a b, W12Nodal434222.sameNodes_iff a b c d hab hcd⟩
