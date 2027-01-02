import OMAStatements.S_mo_441973_c2
import Mathlib

namespace Pf441973
open OMA.S_mo_441973_c2 Set

variable {K : Type} [Field K]

private lemma bij (i : K) (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) :
    BijOn (param i) {u | u ≠ 0 ∧ u ≠ 1} (legendre (0 : K) \ {(0, 0)}) := by
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hx : ∀ u : K, u ≠ 0 → u ≠ 1 → (param i u).1 ≠ 0 := by
    intro u h0 h1
    have : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    simp [param, h4, h0, this]
  have hm : ∀ u : K, u ≠ 1 → (param i u).2 * (1 - u) = (param i u).1 * (i * (1 + u)) := by
    intro u h1
    have : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    simp only [param]
    field_simp
  refine ⟨?_, ?_, ?_⟩
  · rintro u ⟨h0, h1⟩
    have h1' : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm h1)
    refine ⟨?_, fun h => hx u h0 h1 (by rw [mem_singleton_iff.1 h])⟩
    simp only [legendre, param, mem_ofPred_eq]
    field_simp
    linear_combination (4 * u * (1 + u) ^ 2) * hi
  · rintro u ⟨h0, h1⟩ v ⟨h0', h1'⟩ h
    have e1 := hm u h1
    have e2 := hm v h1'
    rw [← h] at e2
    have hx0 := hx u h0 h1
    have : (param i u).1 * (i * (2 * (u - v))) = 0 := by
      linear_combination (-(1 - v)) * e1 + (1 - u) * e2
    have := (mul_eq_zero.1 this).resolve_left hx0
    have := (mul_eq_zero.1 this).resolve_left hi0
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h2)
  · rintro ⟨x, y⟩ ⟨h, hne⟩
    simp only [legendre, mem_ofPred_eq] at h
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : y = 0 := by simpa using h
      exact hne (by simp [this])
    have hf : (y + i * x) * (y - i * x) = x ^ 3 := by linear_combination h - x ^ 2 * hi
    have hp : y + i * x ≠ 0 := fun h' => by
      rw [h', zero_mul] at hf; exact pow_ne_zero 3 hx0 hf.symm
    have hq : y - i * x ≠ 0 := fun h' => by
      rw [h', mul_zero] at hf; exact pow_ne_zero 3 hx0 hf.symm
    have hs : 1 - (y - i * x) / (y + i * x) = 2 * i * x / (y + i * x) := by field_simp; ring
    have ha : 1 + (y - i * x) / (y + i * x) = 2 * y / (y + i * x) := by field_simp; ring
    refine ⟨(y - i * x) / (y + i * x), ⟨div_ne_zero hq hp, ?_⟩, ?_⟩
    · intro h'
      have : 2 * i * x / (y + i * x) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero h2 hi0) hx0) hp
      exact this (by rw [← hs, h', sub_self])
    · simp only [param, hs, ha]
      have hi3 : i ^ 3 = -i := by linear_combination i * hi
      ext
      · simp only
        field_simp
        linear_combination (-4 : K) * hf - 4 * x ^ 3 * hi
      · simp only
        field_simp
        linear_combination (-4 * y) * hf - 4 * y * x ^ 3 * hi

private lemma det (p q r : K × K) : OnLine p q r ↔
    (q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2) = 0 := by
  constructor
  · rintro ⟨α, β, γ, h, h1, h2, h3⟩
    have e1 : α * (q.1 - p.1) + β * (q.2 - p.2) = 0 := by linear_combination h2 - h1
    have e2 : α * (r.1 - p.1) + β * (r.2 - p.2) = 0 := by linear_combination h3 - h1
    rcases h with h | h
    · refine (mul_eq_zero.1 ?_).resolve_left h
      linear_combination (r.2 - p.2) * e1 - (q.2 - p.2) * e2
    · refine (mul_eq_zero.1 ?_).resolve_left h
      linear_combination (q.1 - p.1) * e2 - (r.1 - p.1) * e1
  · intro h
    by_cases hq : q.1 = p.1 ∧ q.2 = p.2
    · by_cases hr : r.1 = p.1 ∧ r.2 = p.2
      · exact ⟨1, 0, p.1, Or.inl one_ne_zero, by ring, by rw [hq.1]; ring, by rw [hr.1]; ring⟩
      · refine ⟨r.2 - p.2, -(r.1 - p.1), (r.2 - p.2) * p.1 - (r.1 - p.1) * p.2, ?_, by ring, ?_, by ring⟩
        · by_contra hc
          push Not at hc
          exact hr ⟨sub_eq_zero.1 (neg_eq_zero.1 hc.2), sub_eq_zero.1 hc.1⟩
        · rw [hq.1, hq.2]; ring
    · refine ⟨q.2 - p.2, -(q.1 - p.1), (q.2 - p.2) * p.1 - (q.1 - p.1) * p.2, ?_, by ring, by ring, ?_⟩
      · by_contra hc
        push Not at hc
        exact hq ⟨sub_eq_zero.1 (neg_eq_zero.1 hc.2), sub_eq_zero.1 hc.1⟩
      · linear_combination -h

private lemma line (i : K) (h2 : (2 : K) ≠ 0) (hi : i ^ 2 = -1) (u v w : K)
    (hu : u ≠ 1) (hv : v ≠ 1) (hw : w ≠ 1)
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) :
    OnLine (param i u) (param i v) (param i w) ↔ u * v * w = 1 := by
  have hi0 : i ≠ 0 := by rintro rfl; norm_num at hi
  have a : 1 - u ≠ 0 := sub_ne_zero.2 (Ne.symm hu)
  have b : 1 - v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  have c : 1 - w ≠ 0 := sub_ne_zero.2 (Ne.symm hw)
  rw [det]
  have key : ((param i v).1 - (param i u).1) * ((param i w).2 - (param i u).2) -
      ((param i w).1 - (param i u).1) * ((param i v).2 - (param i u).2) =
      (2 ^ 5 * i * (u - v) * (v - w) * (u - w)) * (u * v * w - 1) /
        ((1 - u) ^ 3 * (1 - v) ^ 3 * (1 - w) ^ 3) := by
    simp only [param]
    field_simp
    ring
  rw [key, div_eq_zero_iff]
  have hc : 2 ^ 5 * i * (u - v) * (v - w) * (u - w) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 5 h2) hi0)
      (sub_ne_zero.2 huv)) (sub_ne_zero.2 hvw)) (sub_ne_zero.2 huw)
  have hd : (1 - u) ^ 3 * (1 - v) ^ 3 * (1 - w) ^ 3 ≠ 0 := by positivity
  simp only [hd, or_false, mul_eq_zero, hc, false_or, sub_eq_zero]

private lemma twist (i : K) (σ : K ≃+* K) (hσ : σ i = -i) (u : K) (h0 : u ≠ 0) (h1 : u ≠ 1) :
    (σ (param i u).1, σ (param i u).2) = param i (σ u)⁻¹ := by
  have h0' : σ u ≠ 0 := by simpa using h0
  have h1' : σ u ≠ 1 := fun h => h1 (σ.injective (by rw [h, map_one]))
  have a : 1 - σ u ≠ 0 := sub_ne_zero.2 (Ne.symm h1')
  have a' : σ u - 1 ≠ 0 := sub_ne_zero.2 h1'
  have e : 1 - (σ u)⁻¹ = -(1 - σ u) / σ u := by field_simp; ring
  simp only [param, map_div₀, map_mul, map_neg, map_pow, map_sub, map_add, map_one, hσ,
    map_ofNat, e]
  ext
  · simp only
    field_simp
  · simp only
    field_simp
    ring

end Pf441973

theorem OMA.solution : type_of% @OMA.S_mo_441973_c2.main := by
  intro K _ i h2 hi
  refine ⟨Pf441973.bij i h2 hi, fun u v w _ _ _ hu hv hw huv hvw huw =>
    Pf441973.line i h2 hi u v w hu hv hw huv hvw huw,
    fun σ hσ u h0 h1 => Pf441973.twist i σ hσ u h0 h1, fun s hs x y => ?_⟩
  simp only [OMA.S_mo_441973_c2.legendre, Set.mem_ofPred_eq]
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  have e : s * s⁻¹ = 1 := mul_inv_cancel₀ hs
  constructor
  · intro h
    linear_combination s ^ 3 * h - s ^ 2 * x * (x - 1) * e
  · intro h
    apply mul_left_cancel₀ hs3
    linear_combination h + s ^ 2 * x * (x - 1) * e
