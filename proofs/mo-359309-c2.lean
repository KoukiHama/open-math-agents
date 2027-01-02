import OMAStatements.S_mo_359309_c2
import Mathlib.Tactic

open OMA.S_mo_359309_c2

private theorem shiftSum {K : Type} [Field K] (c : K → K) (a : K)
    (L : List K) (r : ℕ) :
    powerSum (fun x => c x * (x - a)) L r =
      powerSum c L (r+1) - a * powerSum c L r := by
  induction L with
  | nil => simp [powerSum]
  | cons x xs ih =>
    simp only [powerSum, ih, pow_succ]
    ring

private theorem isolate {K : Type} [Field K] (q : K)
    (hq : q ≠ 0) (hq1 : q ≠ 1) (L : List K) (hL : q ∉ L)
    (c : K → K) (A B : K)
    (h : ∀ r : ℕ, powerSum c L (r+1) + A * q^(r+1) + B = 0) :
    A = 0 := by
  induction L generalizing c A B with
  | nil =>
    have h0 := h 0
    have h1 := h 1
    simp [powerSum, pow_one] at h0
    simp [powerSum, pow_succ] at h1
    have hz : A * (q * (q - 1)) = 0 := by
      linear_combination h1 - h0
    exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hq (sub_ne_zero.mpr hq1))
  | cons a xs ih =>
    have ha : q ≠ a := fun he => hL (by simp [he])
    have hx : q ∉ xs := fun hm => hL (List.mem_cons_of_mem a hm)
    have hs : A * (q - a) = 0 := by
      apply ih hx (fun x => c x * (x - a)) (A * (q - a)) (B * (1 - a))
      intro r
      rw [shiftSum]
      have h0 := h r
      have h1 := h (r+1)
      simp only [powerSum, pow_succ _ (r+1)] at h1
      simp only [powerSum] at h0
      linear_combination h1 - a * h0
    exact (mul_eq_zero.mp hs).resolve_right (sub_ne_zero.mpr ha)

private theorem collectQ {K : Type} [Field K] (q : K) (m : K → ℤ)
    (L : List K) :
    ∃ (M : List K) (n : ℤ), q ∉ M ∧ ∀ r : ℕ,
      powerSum (fun x => 2 * (m x : K)) L r =
        powerSum (fun x => 2 * (m x : K)) M r + 2 * (n : K) * q^r := by
  induction L with
  | nil => exact ⟨[], 0, by simp, by simp [powerSum]⟩
  | cons a xs ih =>
    obtain ⟨M, n, hM, hn⟩ := ih
    by_cases ha : a = q
    · subst a
      refine ⟨M, m q + n, hM, ?_⟩
      intro r
      simp only [powerSum, hn, Int.cast_add]
      ring
    · refine ⟨a :: M, n, ?_, ?_⟩
      · simp [Ne.symm ha, hM]
      · intro r
        simp only [powerSum, hn]
        ring

theorem OMA.solution : type_of% @OMA.S_mo_359309_c2.main := by
  intro K _ _ q hq hq1 d
  constructor
  · rintro ⟨L, m, h⟩
    obtain ⟨M, n, hM, hn⟩ := collectQ q m L
    have hz : 2 * (n : K) - (d : K) = 0 := by
      apply isolate q hq hq1 M hM (fun x => 2 * (m x : K))
        (2 * (n : K) - (d : K)) (-(d : K) * 3)
      intro r
      have hr := h r
      rw [hn] at hr
      linear_combination hr
    refine ⟨n, ?_⟩
    have he := (sub_eq_zero.mp hz).symm
    exact_mod_cast he
  · rintro ⟨e, rfl⟩
    classical
    refine ⟨[q, 1], (fun x => if x = q then e else 3 * e), ?_⟩
    intro r
    simp [powerSum, Ne.symm hq1]
    ring
