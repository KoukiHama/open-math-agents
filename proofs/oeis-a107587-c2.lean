import OMAStatements.S_oeis_a107587_c2
import Mathlib

namespace OMA.P_oeis_a107587_c2

open OMA.S_oeis_a107587_c2

/-- All step lists of length `n`. -/
def ws : ℕ → List (List Step)
  | 0 => [[]]
  | (n + 1) => (ws n).map (List.cons Step.U) ++ (ws n).map (List.cons Step.H) ++
      (ws n).map (List.cons Step.D)

lemma mem_ws : ∀ (n : ℕ) (p : List Step), p ∈ ws n ↔ p.length = n
  | 0, p => by cases p <;> simp [ws]
  | (n + 1), [] => by simp [ws]
  | (n + 1), (x :: q) => by
    have ih := mem_ws n q
    cases x <;> simp [ws, ih]

theorem nodup_ws : ∀ n, (ws n).Nodup
  | 0 => by simp [ws]
  | (n + 1) => by
    have h0 := nodup_ws n
    simp only [ws]
    refine List.Nodup.append (List.Nodup.append (h0.map List.cons_injective)
      (h0.map List.cons_injective) ?_) (h0.map List.cons_injective) ?_
    · simp [List.disjoint_left]
    · simp only [List.disjoint_left, List.mem_append, List.mem_map]
      rintro a (⟨b, -, rfl⟩ | ⟨b, -, rfl⟩) ⟨c, -, hc⟩ <;> simp at hc

/-- The sum of `f` over all step lists of length `n`. -/
def SW (f : List Step → ℕ) (n : ℕ) : ℕ := ((ws n).map f).sum

lemma SW_succ (f : List Step → ℕ) (n : ℕ) : SW f (n + 1) =
    SW (fun p => f (Step.U :: p)) n + SW (fun p => f (Step.H :: p)) n +
      SW (fun p => f (Step.D :: p)) n := by
  simp [SW, ws, List.map_map, Function.comp_def]
  omega

lemma SW_zero_fun (n : ℕ) : SW (fun _ => 0) n = 0 := by simp [SW]

lemma SW_add (f g : List Step → ℕ) (n : ℕ) : SW (fun p => f p + g p) n = SW f n + SW g n := by
  simp [SW, List.sum_map_add]

lemma SW_congr (f g : List Step → ℕ) (h : ∀ p, f p = g p) (n : ℕ) : SW f n = SW g n := by
  rw [show f = g from funext h]




open Classical in
/-- The number of paths of length n from height h with k up steps. -/
noncomputable def cnt (n k h : ℕ) : ℕ :=
  SW (fun p => if IsMotzkin h p ∧ p.count Step.U = k then 1 else 0) n

lemma cnt_zero (k h : ℕ) : cnt 0 k h = if h = 0 ∧ k = 0 then 1 else 0 := by
  classical
  by_cases hh : h = 0 <;> by_cases hk : k = 0 <;> simp [cnt, SW, ws, IsMotzkin, hh, hk, eq_comm]

lemma cnt_succ (n k h : ℕ) : cnt (n + 1) k h = (if k = 0 then 0 else cnt n (k - 1) (h + 1)) +
    cnt n k h + (if h = 0 then 0 else cnt n k (h - 1)) := by
  classical
  rw [cnt, SW_succ]
  congr 1
  congr 1
  · rcases k with _ | k
    · rw [if_pos rfl]
      rw [SW_congr _ (fun _ => 0) (fun p => by simp [IsMotzkin, List.count_cons]), SW_zero_fun]
    · rw [if_neg (by omega), cnt, show k + 1 - 1 = k by omega]
      apply SW_congr
      intro p
      simp [IsMotzkin, List.count_cons]
  · rcases h with _ | h
    · rw [if_pos rfl]
      rw [SW_congr _ (fun _ => 0) (fun p => by simp [IsMotzkin]), SW_zero_fun]
    · rw [if_neg (by omega), cnt, show h + 1 - 1 = h by omega]
      apply SW_congr
      intro p
      simp [IsMotzkin, List.count_cons]

/-- The ballot numbers: paths of U and D steps from height h to 0 with k up steps. -/
noncomputable def bal (k h : ℕ) : ℚ :=
  ((h : ℚ) + 1) * ((2 * k + h).factorial : ℚ) / ((k.factorial : ℚ) * ((k + h + 1).factorial : ℚ))

lemma bal_zero (h : ℕ) : bal 0 h = 1 := by
  rw [bal]
  simp only [mul_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
  rw [Nat.factorial_succ]
  have : (h.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp

lemma bal_h0 (k : ℕ) : bal (k + 1) 0 = bal k 1 := by
  rw [bal, bal]
  rw [show 2 * (k + 1) + 0 = (2 * k + 1) + 1 by ring, show k + 1 + 0 + 1 = k + 2 by ring,
    show 2 * k + 1 = 2 * k + 1 by rfl, show k + 1 + 1 = k + 2 by ring,
    Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((k + 2).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma bal_rec (k h : ℕ) : bal (k + 1) (h + 1) = bal k (h + 2) + bal (k + 1) h := by
  rw [bal, bal, bal]
  rw [show 2 * (k + 1) + (h + 1) = (2 * k + h + 2) + 1 by ring,
    show k + 1 + (h + 1) + 1 = (k + h + 2) + 1 by ring,
    show 2 * k + (h + 2) = 2 * k + h + 2 by ring, show k + (h + 2) + 1 = (k + h + 2) + 1 by ring,
    show 2 * (k + 1) + h = 2 * k + h + 2 by ring, show k + 1 + h + 1 = k + h + 2 by ring,
    Nat.factorial_succ (2 * k + h + 2), Nat.factorial_succ (k + h + 2), Nat.factorial_succ k]
  have h1 : (k.factorial : ℚ) ≠ 0 := by positivity
  have h2 : ((k + h + 2).factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma cnt_eq : ∀ n k h : ℕ, (cnt n k h : ℚ) = (n.choose (2 * k + h) : ℚ) * bal k h
  | 0, k, h => by
    rw [cnt_zero]
    rcases k with _ | k <;> rcases h with _ | h
    · simp [bal_zero]
    all_goals simp
    all_goals left
    all_goals apply Nat.choose_eq_zero_of_lt
    all_goals omega
  | n + 1, k, h => by
    rw [cnt_succ]
    rcases k with _ | k <;> rcases h with _ | h
    · have e := cnt_eq n 0 0
      simp only [if_pos rfl, zero_add, add_zero, Nat.cast_add, Nat.cast_zero] at e ⊢
      rw [e]
      simp
    · have e1 := cnt_eq n 0 (h + 1)
      have e2 := cnt_eq n 0 h
      simp only [if_pos rfl, if_neg (show h + 1 ≠ 0 by omega), show h + 1 - 1 = h by omega,
        zero_add, Nat.cast_add] at e1 e2 ⊢
      rw [e1, e2, show 2 * 0 + (h + 1) = h + 1 by ring, show 2 * 0 + h = h by ring,
        Nat.choose_succ_succ, bal_zero, bal_zero]
      push_cast
      ring
    · have e1 := cnt_eq n k 1
      have e2 := cnt_eq n (k + 1) 0
      simp only [if_neg (show k + 1 ≠ 0 by omega), if_pos rfl, show k + 1 - 1 = k by omega,
        add_zero, Nat.cast_add] at e1 e2 ⊢
      rw [e1, e2, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, Nat.choose_succ_succ, bal_h0]
      push_cast
      ring
    · have e1 := cnt_eq n k (h + 2)
      have e2 := cnt_eq n (k + 1) (h + 1)
      have e3 := cnt_eq n (k + 1) h
      simp only [if_neg (show k + 1 ≠ 0 by omega), if_neg (show h + 1 ≠ 0 by omega),
        show k + 1 - 1 = k by omega, show h + 1 - 1 = h by omega, Nat.cast_add] at e1 e2 e3 ⊢
      rw [e1, e2, e3, show 2 * (k + 1) + (h + 1) = (2 * k + h + 2) + 1 by ring,
        show 2 * k + (h + 2) = 2 * k + h + 2 by ring, show 2 * (k + 1) + h = 2 * k + h + 2 by ring,
        Nat.choose_succ_succ, bal_rec]
      push_cast
      ring

lemma bal_cat (k : ℕ) : bal k 0 = (catalan k : ℚ) := by
  have h1 := succ_mul_catalan_eq_centralBinom k
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
  rw [show 2 * k - k = k by omega] at h2
  have e : ((2 * k).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * catalan k * k.factorial * k.factorial := by
    rw [← h2, ← h1]
    push_cast
    ring
  rw [bal, add_zero, e, show k + 0 + 1 = k + 1 by ring, Nat.factorial_succ]
  have h3 : (k.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma SW_fin (f : List Step → ℕ) (n : ℕ) : SW f n = ∑ p ∈ (ws n).toFinset, f p := by
  rw [SW, List.sum_toFinset _ (nodup_ws n)]

open Classical in
lemma a_eq_sum (n : ℕ) : a n = ∑ k ∈ Finset.range (n + 1), if Even k then cnt n k 0 else 0 := by
  have hs : ∀ p : List Step, (p.length = n ∧ IsMotzkin 0 p ∧ Even (p.count Step.U)) ↔
      p ∈ (ws n).toFinset.filter (fun p => IsMotzkin 0 p ∧ Even (p.count Step.U)) := by
    intro p
    simp [mem_ws]
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight hs), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_filter]
  simp only [cnt, SW_fin]
  have hk : ∀ k : ℕ, (if Even k then ∑ p ∈ (ws n).toFinset,
      (if IsMotzkin 0 p ∧ p.count Step.U = k then 1 else 0) else 0) =
      ∑ p ∈ (ws n).toFinset, (if Even k ∧ (IsMotzkin 0 p ∧ p.count Step.U = k) then 1 else 0) := by
    intro k
    by_cases h : Even k <;> simp [h]
  rw [Finset.sum_congr rfl (fun k _ => hk k), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [List.mem_toFinset, mem_ws] at hp
  have hc : p.count Step.U ≤ n := hp ▸ List.count_le_length
  rw [Finset.sum_eq_single (p.count Step.U)]
  · by_cases h1 : IsMotzkin 0 p <;> by_cases h2 : Even (p.count Step.U) <;> simp [h1, h2]
  · intro k _ hk
    simp [Ne.symm hk]
  · intro h
    simp only [Finset.mem_range] at h
    omega

lemma a_formula (n : ℕ) : a n =
    ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * catalan k * ((k + 1) % 2) := by
  have e : (a n : ℚ) = ∑ k ∈ Finset.range (n + 1),
      ((Nat.choose n (2 * k) * catalan k * ((k + 1) % 2) : ℕ) : ℚ) := by
    rw [a_eq_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : Even k
    · have : (k + 1) % 2 = 1 := by
        rw [Nat.even_iff] at hk
        omega
      rw [if_pos hk, cnt_eq, add_zero, bal_cat, this]
      push_cast
      ring
    · have : (k + 1) % 2 = 0 := by
        rw [Nat.not_even_iff] at hk
        omega
      rw [if_neg hk, this]
      simp
  have e2 : ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * catalan k * ((k + 1) % 2) =
      ∑ k ∈ Finset.range (n + 1), Nat.choose n (2 * k) * catalan k * ((k + 1) % 2) := by
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [e2]
  exact_mod_cast e

/-- The former edition's a(n): the entry's sum. -/
def pa (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * catalan k * ((k + 1) % 2)

open Finset

-- The proof of the former edition by @CubeJerry, for its sum `pa`.
def pterm (n k : ℕ) : ℤ :=
  (n.choose (2*k) : ℤ) * catalan k * (((k+1)%2 : ℕ) : ℤ)

theorem pdown (n k : ℕ) :
    ((n : ℤ)+1)*pterm n k = (n+1-2*k : ℤ)*pterm (n+1) k := by
  by_cases h : 2*k ≤ n+1
  · have e := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq n (2*k))
    push_cast [Nat.cast_sub h] at e
    unfold pterm
    linear_combination catalan k * (((k+1)%2 : ℕ) : ℤ) * e
  · simp [pterm, Nat.choose_eq_zero_of_lt (by omega : n < 2*k),
      Nat.choose_eq_zero_of_lt (by omega : n+1 < 2*k)]

theorem pcat (k : ℕ) :
    ((k : ℤ)+2)*catalan (k+1) = 2*(2*k+1 : ℤ)*catalan k := by
  have h := Nat.succ_mul_centralBinom_succ k
  rw [← succ_mul_catalan_eq_centralBinom, ← succ_mul_catalan_eq_centralBinom] at h
  have e := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at e
  apply mul_left_cancel₀ (by positivity : (k : ℤ)+1 ≠ 0)
  linear_combination e

theorem pjump (m k : ℕ) :
    ((k : ℤ)+2)^2*(k+1)*(k+3)*pterm (m+4) (k+2) =
      ((m : ℤ)+4)*(m+3)*(m+2)*(m+1)*pterm m k := by
  have h := Nat.choose_mul (n := m+4) (show 4 ≤ 2*k+4 by omega)
  have e := congrArg (fun x : ℕ => Nat.factorial 4*x) h
  rw [mul_left_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← mul_assoc,
    ← Nat.descFactorial_eq_factorial_mul_choose] at e
  replace e := congrArg (Nat.cast : ℕ → ℤ) e
  have c := pcat (k+1)
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero,Nat.reduceSubDiff] at e
  push_cast at e c
  unfold pterm
  rw [show 2*(k+2) = 2*k+4 by omega, show (k+2+1)%2 = (k+1)%2 by omega]
  linear_combination (((k+1)%2 : ℕ) : ℤ) *
    ((((m+4).choose (2*k+4) : ℤ)*(k+2)*(k+1))*(((k : ℤ)+2)*c + 2*(2*k+3 : ℤ)*pcat k)
      + catalan k * e)

theorem pfour (m : ℕ) :
    ((m : ℤ)+4)*(m+2)*(m+6)*pa (m+4)
      - (2*(m : ℤ)+7)*(2*(m+4)^2-2*(m+4)-3)*pa (m+3)
      + 3*((m : ℤ)+3)*(2*(m+4)^2-4*(m+4)+1)*pa (m+2)
      - 2*((m : ℤ)+3)*(m+2)*(2*m+5)*pa (m+1)
      - 15*((m : ℤ)+3)*(m+2)*(m+1)*pa m = 0 := by
  have extend (j : ℕ) (hj : j ≤ m+4) :
      (pa j : ℤ) = ∑ k ∈ range (m+5), pterm j k := by
    simp only [pa, Nat.cast_sum, Nat.cast_mul, pterm]
    apply sum_subset (range_mono (by omega))
    intro k _ h
    simp only [mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (by omega : j < 2*k)]
  let f (k : ℕ) := -16*(k : ℤ)^2*(k-1)*(k+1)*pterm (m+4) k
  let t (k : ℕ) := f k + f (k+1)
  apply mul_left_cancel₀ (by positivity : (m : ℤ)+4 ≠ 0)
  simp (disch := omega) only [extend, mul_zero, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  trans ∑ k ∈ range (m+5), (t (k+1) - t k)
  · apply sum_congr rfl
    intro k _
    have h₁ := pdown (m+1) k
    have h₂ := pdown (m+2) k
    have h₃ := pdown (m+3) k
    let z := (m:ℤ)+4
    unfold t f
    push_cast at h₁ h₂ h₃ ⊢
    linear_combination -(z+2*k)*(z^2+4*k^2-4)*h₃
      + z*(3*z^2-3*z-3+4*k*z-2*k+4*k^2)*h₂
      + z*(z-1)*(-3*z+3-2*k)*h₁ + z*(z-1)*(z-2)*pdown m k + 16*pjump m k
  · rw [sum_range_sub]
    simp [t, f, pterm, Nat.choose_eq_zero_of_lt (by omega : m+4 < 2*(m+5)),
      Nat.choose_eq_zero_of_lt (by omega : m+4 < 2*(m+5+1))]

theorem core_result :
    (∀ n : ℕ, a n =
      ∑ k ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * k) * catalan k * ((k + 1) % 2)) ∧
    (∀ n : ℕ, 5 ≤ n →
      (n : ℤ) * ((n : ℤ) + 2) * (a n : ℤ) + (-5 * (n : ℤ) ^ 2 - n + 3) * (a (n - 1) : ℤ) +
        (10 * (n : ℤ) ^ 2 - 16 * n + 3) * (a (n - 2) : ℤ) +
        (-10 * (n : ℤ) ^ 2 + 34 * n - 27) * (a (n - 3) : ℤ) -
        (11 * (n : ℤ) - 5) * ((n : ℤ) - 3) * (a (n - 4) : ℤ) +
        15 * ((n : ℤ) - 3) * ((n : ℤ) - 4) * (a (n - 5) : ℤ) = 0) ∧
    (∀ n : ℕ, 4 ≤ n →
      (n : ℤ) * ((n : ℤ) - 2) * ((n : ℤ) + 2) * (a n : ℤ) -
        (2 * (n : ℤ) - 1) * (2 * (n : ℤ) ^ 2 - 2 * n - 3) * (a (n - 1) : ℤ) +
        3 * ((n : ℤ) - 1) * (2 * (n : ℤ) ^ 2 - 4 * n + 1) * (a (n - 2) : ℤ) -
        2 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * (2 * (n : ℤ) - 3) * (a (n - 3) : ℤ) -
        15 * ((n : ℤ) - 1) * ((n : ℤ) - 2) * ((n : ℤ) - 3) * (a (n - 4) : ℤ) = 0) := by
  have hfa : a = pa := funext a_formula
  refine ⟨a_formula, ?_⟩
  rw [hfa]
  constructor
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h := pfour (m+1)
    simp at h ⊢
    apply mul_left_cancel₀ (by positivity : (m : ℤ)+3 ≠ 0)
    linear_combination h - pfour m
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp
    linear_combination pfour m

end OMA.P_oeis_a107587_c2

open OMA.S_oeis_a107587_c2 OMA.P_oeis_a107587_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a107587_c2.main := core_result
