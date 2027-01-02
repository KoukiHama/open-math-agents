import OMAStatements.S_oeis_a303273_c2

open OMA.S_oeis_a303273_c2

private def b (k : ℕ) : ℕ := if k = 0 then 1 else (5*k+2)/3

private def F (m : ℕ) := (Finset.range (m+1)).sigma (fun k => Finset.range (b k))

private def G (m : ℕ) := (F m).filter (fun p => (4:ℕ)^p.2 ≤ 10^p.1)

private def imagePair (m : ℕ) (p : Σ _ : ℕ, ℕ) : ℕ × ℕ := (p.2, m-p.1)

private theorem bound (k i : ℕ) (h : (4:ℕ)^i ≤ 10^k) : i < b k := by
  by_cases hk : k = 0
  · subst k
    simp [b] at *
    by_contra! hi
    have hh : (4:ℕ)^1 ≤ 4^i := by gcongr <;> omega
    norm_num at hh
    omega
  · simp [b, hk]
    by_contra! hi
    have he : 5*k ≤ 3*i := by omega
    have h₁ : (1000:ℕ)^k < 1024^k := by
      exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hk
    have h₂ : (1024:ℕ)^k ≤ ((4:ℕ)^i)^3 := calc
      (1024:ℕ)^k = 4^(5*k) := by rw [pow_mul]; norm_num
      _ ≤ 4^(3*i) := by gcongr <;> omega
      _ = ((4:ℕ)^i)^3 := by rw [← pow_mul, mul_comm i]
    have h₃ : ((4:ℕ)^i)^3 ≤ (1000:ℕ)^k := calc
      ((4:ℕ)^i)^3 ≤ ((10:ℕ)^k)^3 := by gcongr
      _ = (1000:ℕ)^k := by rw [← pow_mul, mul_comm k, pow_mul]; norm_num
    omega

private theorem cardG (m : ℕ) : A025742 m = (G m).card := by
  classical
  have hm : {p : ℕ × ℕ | 4 ^ p.1 * 10 ^ p.2 ≤ 10 ^ m} =
      ↑((G m).image (imagePair m)) := by
    ext ⟨i,j⟩
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Finset.mem_image, G, F,
      Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]
    constructor
    · intro h
      have hp : (10:ℕ)^j ≤ 10^m := calc
        (10:ℕ)^j = 1 * 10^j := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by positivity) : 1 ≤ (4:ℕ)^i)
        _ ≤ _ := h
      have hj : j ≤ m := by
        by_contra! hh
        exact (not_lt_of_ge hp) (by gcongr <;> norm_num)
      have hsplit : (10:ℕ)^m = 10^(m-j) * 10^j := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      rw [hsplit] at h
      have h' : (4:ℕ)^i ≤ 10^(m-j) :=
        (mul_le_mul_iff_left₀ (by positivity : 0 < (10:ℕ)^j)).mp h
      exact ⟨⟨m-j,i⟩, ⟨⟨by change m-j < m+1; omega, bound _ _ h'⟩, h'⟩,
        by simp [imagePair]; omega⟩
    · rintro ⟨⟨k,l⟩, ⟨⟨hk,_⟩,hl⟩, he⟩
      change k < m+1 at hk
      rcases Prod.mk.inj he with ⟨rfl,rfl⟩
      calc
        (4:ℕ)^l * 10^(m-k) ≤ 10^k * 10^(m-k) := Nat.mul_le_mul_right _ hl
        _ = 10^m := by rw [← pow_add]; congr 1; omega
  unfold A025742
  rw [hm, Set.ncard_coe_finset, Finset.card_image_of_injOn]
  intro ⟨k,i⟩ hk ⟨l,j⟩ hl he
  simp only [Finset.mem_coe, G, F, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hk hl
  have hk' : k < m+1 := hk.1.1
  have hl' : l < m+1 := hl.1.1
  rcases Prod.mk.inj he with ⟨hij,hkl⟩
  have : k = l := by change m-k = m-l at hkl; omega
  subst l
  change i = j at hij
  subst j
  rfl

private theorem cardF (n : ℕ) (hn : 1 ≤ n) : (F (3*n-1)).card = T (3*n) n := by
  simp only [F, Finset.card_sigma, Finset.card_range]
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      decide
    have h₁ : 3*n-1+1 = 3*n := by omega
    have h₂ : 3*(n+1)-1+1 = 3*n+1+1+1 := by omega
    change (∑ k ∈ Finset.range (3*(n+1)-1+1), b k) = T (3*(n+1)) (n+1)
    rw [h₂, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    specialize ih (by omega)
    rw [h₁] at ih
    rw [ih]
    have hb₀ : b (3*n) = 5*n := by simp [b, h]; omega
    have hb₁ : b (3*n+1) = 5*n+2 := by simp [b]; omega
    have hb₂ : b (3*n+1+1) = 5*n+4 := by simp [b]; omega
    rw [hb₀, hb₁, hb₂]
    have hc : (3*n+1+1+1).choose 2 = (3*n).choose 2 + 9*n+3 := by
      rw [Nat.choose_succ_succ, Nat.choose_succ_succ (3*n+1) 1,
        Nat.choose_succ_succ (3*n) 1]
      simp only [Nat.choose_one_right, show Nat.succ 1 = 2 by decide]
      omega
    rw [show 3*(n+1) = 3*n+1+1+1 by omega]
    simp only [T, hc]
    nlinarith

private theorem small (k : ℕ) (hk : k ≤ 56) : (4:ℕ)^(b k-1) ≤ 10^k := by
  interval_cases k <;> norm_num [b]

theorem OMA.solution : type_of% @OMA.S_oeis_a303273_c2.main := by
  constructor
  · intro n hn hn'
    rw [cardG, ← cardF n (by omega)]
    congr 1
    symm
    apply Finset.filter_eq_self.mpr
    intro ⟨k,i⟩ hk
    simp only [F, Finset.mem_sigma, Finset.mem_range] at hk
    have hk' : k < 3*n-1+1 := hk.1
    have hi : i < b k := hk.2
    calc
      (4:ℕ)^i ≤ 4^(b k-1) := by gcongr <;> omega
      _ ≤ 10^k := small k (by omega)
  · intro n hn
    rw [cardG, ← cardF n (by omega)]
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro he
    have hp : (⟨59,98⟩ : Σ _ : ℕ, ℕ) ∈ F (3*n-1) := by
      simp only [F, Finset.mem_sigma, Finset.mem_range]
      exact ⟨by omega, by decide⟩
    rw [← he] at hp
    have hh := (Finset.mem_filter.mp hp).2
    norm_num at hh
