import OMAStatements.S_mo_488551_c2
import Mathlib

namespace W4_488551

lemma prod3 {K : Type} [Field K] (a c b : K) :
    !![1, a; 0, 1] * !![1, 0; c, 1] * !![1, b; 0, 1] =
      !![1 + a * c, (1 + a * c) * b + a; c, c * b + 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma det3 {K : Type} [Field K] (a c b : K) :
    (!![1, a; 0, 1] * !![1, 0; c, 1] * !![1, b; 0, 1]).det = 1 := by
  rw [prod3, Matrix.det_fin_two_of]; ring

lemma detL {K : Type} [Field K] (d : K) : (!![1, 0; d, 1] : Matrix (Fin 2) (Fin 2) K).det = 1 := by
  rw [Matrix.det_fin_two_of]; ring

lemma solve3 {K : Type} [Field K] (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det = 1)
    (hr : g 1 0 ≠ 0) :
    !![1, (g 0 0 - 1) / g 1 0; 0, 1] * !![1, 0; g 1 0, 1] * !![1, (g 1 1 - 1) / g 1 0; 0, 1] = g := by
  rw [Matrix.det_fin_two] at hg
  rw [prod3]
  ext i j; fin_cases i <;> fin_cases j
  · simp; field_simp; ring
  · simp; field_simp; linear_combination hg
  · simp
  · simp; field_simp; ring

lemma range3 {K : Type} [Field K] :
    Set.range (fun t : K × K × K =>
        !![1, t.1; 0, 1] * !![1, 0; t.2.1, 1] * !![1, t.2.2; 0, 1]) =
      {g : Matrix (Fin 2) (Fin 2) K | g.det = 1 ∧ (g 1 0 ≠ 0 ∨ g 0 0 = 1)} := by
  ext g
  constructor
  · rintro ⟨⟨a, c, b⟩, rfl⟩
    simp only [Set.mem_ofPred_eq, prod3]
    refine ⟨by rw [Matrix.det_fin_two_of]; ring, ?_⟩
    by_cases hc : c = 0
    · right; simp [hc]
    · left; simpa using hc
  · rintro ⟨hg, hr | hp⟩
    · exact ⟨⟨(g 0 0 - 1) / g 1 0, g 1 0, (g 1 1 - 1) / g 1 0⟩, solve3 g hg hr⟩
    · by_cases hr : g 1 0 = 0
      · refine ⟨⟨g 0 1, 0, 0⟩, ?_⟩
        have hd := hg
        rw [Matrix.det_fin_two, hp, hr] at hd
        have hs : g 1 1 = 1 := by linear_combination hd
        dsimp only
        rw [prod3]
        ext i j; fin_cases i <;> fin_cases j <;> simp [hp, hr, hs]
      · exact ⟨⟨(g 0 0 - 1) / g 1 0, g 1 0, (g 1 1 - 1) / g 1 0⟩, solve3 g hg hr⟩

lemma range4 {K : Type} [Field K] :
    Set.range (fun t : K × K × K × K =>
        !![1, t.1; 0, 1] * !![1, 0; t.2.1, 1] * !![1, t.2.2.1; 0, 1] * !![1, 0; t.2.2.2, 1]) =
      {g : Matrix (Fin 2) (Fin 2) K | g.det = 1} := by
  ext g
  constructor
  · rintro ⟨⟨a, c, b, d⟩, rfl⟩
    simp only [Set.mem_ofPred_eq]
    rw [Matrix.det_mul, det3, detL, mul_one]
  · intro hg
    have hg : g.det = 1 := hg
    by_cases hr : g 1 0 ≠ 0
    · refine ⟨⟨(g 0 0 - 1) / g 1 0, g 1 0, (g 1 1 - 1) / g 1 0, 0⟩, ?_⟩
      dsimp only
      rw [solve3 g hg hr, ← Matrix.one_fin_two, mul_one]
    · push Not at hr
      set h := g * !![1, 0; -1, 1] with hh
      have hdet : h.det = 1 := by rw [hh, Matrix.det_mul, detL, hg, one_mul]
      have hd := hg
      rw [Matrix.det_fin_two, hr] at hd
      have hs : g 1 1 ≠ 0 := by
        intro h0; rw [h0] at hd; simp at hd
      have hr' : h 1 0 ≠ 0 := by
        rw [hh]; simp [Matrix.mul_apply, Fin.sum_univ_two, hr, hs]
      refine ⟨⟨(h 0 0 - 1) / h 1 0, h 1 0, (h 1 1 - 1) / h 1 0, 1⟩, ?_⟩
      dsimp only
      rw [solve3 h hdet hr', hh, mul_assoc]
      have : (!![1, 0; -1, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, mul_one]

end W4_488551

theorem OMA.solution : type_of% @OMA.S_mo_488551_c2.main := by
  intro K _
  exact ⟨W4_488551.range4, W4_488551.range3⟩
