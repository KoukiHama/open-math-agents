import OMAStatements.S_mo_429424_c2
import Mathlib

namespace X5_429424
open OMA.S_mo_429424_c2

lemma c1 : ∃ e : U₁ ≃ T, (∀ p : U₁, (e p : ℂ × ℂ) = (p.1.1, p.1.1 * p.1.2 + 1)) ∧
    ∀ q : T, (e.symm q : ℂ × ℂ) = (q.1.1, (q.1.2 - 1) / q.1.1) := by
  refine ⟨{ toFun := fun p => ⟨(p.1.1, p.1.1 * p.1.2 + 1), p.2.1, p.2.2⟩
            invFun := fun q => ⟨(q.1.1, (q.1.2 - 1) / q.1.1), q.2.1, ?_⟩
            left_inv := fun p => ?_
            right_inv := fun q => ?_ }, fun _ => rfl, fun _ => rfl⟩
  · have h := q.2; simp only [T, Set.mem_ofPred_eq] at h
    show q.1.1 * ((q.1.2 - 1) / q.1.1) + 1 ≠ 0
    rw [mul_div_cancel₀ _ h.1]; simpa using h.2
  · have h := p.2; simp only [U₁, Set.mem_ofPred_eq] at h
    apply Subtype.ext; ext
    · rfl
    · show (p.1.1 * p.1.2 + 1 - 1) / p.1.1 = p.1.2
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ h.1]
  · have h := q.2; simp only [T, Set.mem_ofPred_eq] at h
    apply Subtype.ext; ext
    · rfl
    · show q.1.1 * ((q.1.2 - 1) / q.1.1) + 1 = q.1.2
      rw [mul_div_cancel₀ _ h.1]; ring

lemma c2 : ∃ e : U₂ ≃ T, (∀ p : U₂, (e p : ℂ × ℂ) = (p.1.2, p.1.1 * p.1.2 + 1)) ∧
    ∀ q : T, (e.symm q : ℂ × ℂ) = ((q.1.2 - 1) / q.1.1, q.1.1) := by
  refine ⟨{ toFun := fun p => ⟨(p.1.2, p.1.1 * p.1.2 + 1), p.2.1, p.2.2⟩
            invFun := fun q => ⟨((q.1.2 - 1) / q.1.1, q.1.1), q.2.1, ?_⟩
            left_inv := fun p => ?_
            right_inv := fun q => ?_ }, fun _ => rfl, fun _ => rfl⟩
  · have h := q.2; simp only [T, Set.mem_ofPred_eq] at h
    show (q.1.2 - 1) / q.1.1 * q.1.1 + 1 ≠ 0
    rw [div_mul_cancel₀ _ h.1]; simpa using h.2
  · have h := p.2; simp only [U₂, Set.mem_ofPred_eq] at h
    apply Subtype.ext; ext
    · show (p.1.1 * p.1.2 + 1 - 1) / p.1.2 = p.1.1
      rw [add_sub_cancel_right, mul_div_cancel_right₀ _ h.1]
    · rfl
  · have h := q.2; simp only [T, Set.mem_ofPred_eq] at h
    apply Subtype.ext; ext
    · rfl
    · show (q.1.2 - 1) / q.1.1 * q.1.1 + 1 = q.1.2
      rw [div_mul_cancel₀ _ h.1]; ring

lemma miss : V \ (U₁ ∪ U₂) = {(0, 0)} := by
  ext ⟨x, y⟩
  simp only [V, U₁, U₂, Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · rintro ⟨h, h'⟩
    push Not at h'
    exact ⟨by_contra fun hx => h (h'.1 hx), by_contra fun hy => h (h'.2 hy)⟩
  · rintro ⟨rfl, rfl⟩
    simp

lemma inter : ∃ e : ↥(U₁ ∩ U₂) ≃ T', ∀ p : ↥(U₁ ∩ U₂), (e p : ℂ × ℂ) = (p.1.1, p.1.1 * p.1.2 + 1) := by
  refine ⟨{ toFun := fun p => ⟨(p.1.1, p.1.1 * p.1.2 + 1), p.2.1.1, p.2.1.2, ?_⟩
            invFun := fun q => ⟨(q.1.1, (q.1.2 - 1) / q.1.1), ⟨q.2.1, ?_⟩, ?_, ?_⟩
            left_inv := fun p => ?_
            right_inv := fun q => ?_ }, fun _ => rfl⟩
  · have h := p.2; simp only [U₁, U₂, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
    show p.1.1 * p.1.2 + 1 ≠ 1
    intro e
    have : p.1.1 * p.1.2 = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h.1.1 h1
    · exact h.2.1 h1
  · have h := q.2; simp only [T', Set.mem_ofPred_eq] at h
    show q.1.1 * ((q.1.2 - 1) / q.1.1) + 1 ≠ 0
    rw [mul_div_cancel₀ _ h.1]; simpa using h.2.1
  · have h := q.2; simp only [T', Set.mem_ofPred_eq] at h
    show (q.1.2 - 1) / q.1.1 ≠ 0
    exact div_ne_zero (sub_ne_zero.2 h.2.2) h.1
  · have h := q.2; simp only [T', Set.mem_ofPred_eq] at h
    show q.1.1 * ((q.1.2 - 1) / q.1.1) + 1 ≠ 0
    rw [mul_div_cancel₀ _ h.1]; simpa using h.2.1
  · have h := p.2; simp only [U₁, U₂, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
    apply Subtype.ext; ext
    · rfl
    · show (p.1.1 * p.1.2 + 1 - 1) / p.1.1 = p.1.2
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ h.1.1]
  · have h := q.2; simp only [T', Set.mem_ofPred_eq] at h
    apply Subtype.ext; ext
    · rfl
    · show q.1.1 * ((q.1.2 - 1) / q.1.1) + 1 = q.1.2
      rw [mul_div_cancel₀ _ h.1]; ring

end X5_429424

theorem OMA.solution : type_of% @OMA.S_mo_429424_c2.main :=
  ⟨X5_429424.c1, X5_429424.c2, X5_429424.miss, X5_429424.inter⟩
