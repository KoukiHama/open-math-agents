import OMAStatements.S_mo_490781_c2
import Mathlib

namespace W2_490781

open OMA.S_mo_490781_c2

/-- Two-valued test vector: `α` on `P`, `-β` off `P`. -/
noncomputable def xP {n : ℕ} (P : Finset (Fin n)) (α β : ℝ) : Fin n → ℝ :=
  fun i => if i ∈ P then α else -β

lemma sum_xP {n : ℕ} (P S : Finset (Fin n)) (α β : ℝ) :
    ∑ i ∈ S, xP P α β i =
      α * (S.filter (· ∈ P)).card - β * (S.filter (fun i => i ∉ P)).card := by
  unfold xP
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul]
  ring

lemma card_split {n : ℕ} (P S : Finset (Fin n)) :
    (S.filter (· ∈ P)).card + (S.filter (fun i => i ∉ P)).card = S.card :=
  Finset.card_filter_add_card_filter_not _

lemma A_le {n k : ℕ} (x : Fin n → ℝ) (hx : 0 ≤ ∑ i, x i) : A n k ≤ cnt n k x :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- Number of `k`-subsets of `Fin n` containing a fixed point. -/
lemma card_contain {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (a : Fin n) :
    ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ a ∈ S)).card =
      (n - 1).choose (k - 1) := by
  have h1 : (Finset.univ : Finset (Finset (Fin n))).filter (fun S => S.card = k ∧ a ∈ S) =
      (Finset.powersetCard k Finset.univ).filter (fun S => a ∈ S) := by
    ext S; simp [Finset.mem_powersetCard]
  have h2 : (Finset.powersetCard k Finset.univ).filter (fun S => ¬ a ∈ S) =
      Finset.powersetCard k (Finset.univ.erase a) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hc, ha⟩
      exact ⟨fun i hi => Finset.mem_erase.mpr ⟨fun h => ha (h ▸ hi), Finset.mem_univ _⟩, hc⟩
    · rintro ⟨hs, hc⟩
      exact ⟨hc, fun ha => (Finset.mem_erase.mp (hs ha)).1 rfl⟩
  have h3 := Finset.card_filter_add_card_filter_not
    (s := Finset.powersetCard k (Finset.univ : Finset (Fin n))) (fun S => a ∈ S)
  rw [h2, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_erase_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h3
  rw [h1]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ'] at h3
  simp only [Nat.add_sub_cancel] at h3 ⊢
  omega

lemma first_bound {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) : A n k ≤ (n - 1).choose (k - 1) := by
  have hn : 1 ≤ n := le_trans hk hkn
  set a : Fin n := ⟨0, by omega⟩
  set x := xP ({a} : Finset (Fin n)) ((n : ℝ) - 1) 1
  have hsum : 0 ≤ ∑ i, x i := by
    have h := sum_xP ({a} : Finset (Fin n)) Finset.univ ((n : ℝ) - 1) 1
    have hc := card_split ({a} : Finset (Fin n)) Finset.univ
    have h1 : (Finset.univ.filter (· ∈ ({a} : Finset (Fin n)))).card = 1 := by
      rw [Finset.card_eq_one]; exact ⟨a, by ext i; simp⟩
    rw [h1, Finset.card_univ, Fintype.card_fin] at hc
    have h2 : (Finset.univ.filter (fun i => i ∉ ({a} : Finset (Fin n)))).card = n - 1 := by
      omega
    simp only [x]
    rw [h, h1, h2, Nat.cast_sub hn]
    simp
  have hcnt : cnt n k x = (n - 1).choose (k - 1) := by
    rw [← card_contain hk hn a]
    unfold cnt
    congr 1
    apply Finset.filter_congr
    intro S _
    constructor
    · rintro ⟨hcard, hnn⟩
      refine ⟨hcard, ?_⟩
      by_contra ha
      have h := sum_xP ({a} : Finset (Fin n)) S ((n : ℝ) - 1) 1
      have he : S.filter (· ∈ ({a} : Finset (Fin n))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro i hi hia
        rw [Finset.mem_singleton] at hia; exact ha (hia ▸ hi)
      have hc := card_split ({a} : Finset (Fin n)) S
      rw [he, Finset.card_empty, hcard] at hc
      simp only [x] at hnn
      rw [h, he, Finset.card_empty] at hnn
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk' : ((S.filter (fun i => i ∉ ({a} : Finset (Fin n)))).card : ℝ) = k := by
        exact_mod_cast (by omega : (S.filter (fun i => i ∉ ({a} : Finset (Fin n)))).card = k)
      rw [hk'] at hnn
      simp at hnn
      linarith
    · rintro ⟨hcard, ha⟩
      refine ⟨hcard, ?_⟩
      have h := sum_xP ({a} : Finset (Fin n)) S ((n : ℝ) - 1) 1
      have h1 : (S.filter (· ∈ ({a} : Finset (Fin n)))).card = 1 := by
        rw [Finset.card_eq_one]; exact ⟨a, by ext i; simp; intro hi; exact hi ▸ ha⟩
      have hc := card_split ({a} : Finset (Fin n)) S
      rw [h1, hcard] at hc
      have h2 : (S.filter (fun i => i ∉ ({a} : Finset (Fin n)))).card = k - 1 := by omega
      simp only [x]
      rw [h, h1, h2, Nat.cast_sub hk]
      have : (k : ℝ) ≤ n := by exact_mod_cast hkn
      simp
      linarith
  exact (A_le x hsum).trans hcnt.le

lemma second_bound {n k : ℕ} (_hk : 1 ≤ k) (_hkn : k ≤ n) (hdiv : ¬ k ∣ n) :
    A n k ≤ (n - n / k).choose k := by
  set q := n / k with hq
  set m := n - q with hm
  have hqk : q * k < n := by
    have h1 : q * k ≤ n := Nat.div_mul_le_self n k
    have h2 : q * k ≠ n := by
      intro h; exact hdiv ⟨q, by rw [mul_comm]; exact h.symm⟩
    omega
  have hqn : q ≤ n := Nat.div_le_self n k
  obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := m) (by simp [hm])
  set x := xP P (q : ℝ) (m : ℝ)
  have hsplit : ∀ S : Finset (Fin n), ∑ i ∈ S, x i =
      (q : ℝ) * (S.filter (· ∈ P)).card - (m : ℝ) * (S.filter (fun i => i ∉ P)).card :=
    fun S => sum_xP P S _ _
  have hsum : 0 ≤ ∑ i, x i := by
    have hc := card_split P Finset.univ
    have h1 : (Finset.univ.filter (· ∈ P)).card = m := by
      rw [Finset.filter_mem_eq_inter, Finset.univ_inter, hP]
    rw [h1, Finset.card_univ, Fintype.card_fin] at hc
    have h2 : (Finset.univ.filter (fun i => i ∉ P)).card = q := by omega
    rw [hsplit, h1, h2]
    simp [mul_comm]
  have hcnt : cnt n k x = m.choose k := by
    rw [← hP, ← Finset.card_powersetCard]
    unfold cnt
    congr 1
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard]
    have hc := card_split P S
    constructor
    · rintro ⟨hcard, hnn⟩
      refine ⟨?_, hcard⟩
      by_contra hsub
      have hb : 1 ≤ (S.filter (fun i => i ∉ P)).card := by
        rw [Nat.one_le_iff_ne_zero]
        intro h0
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
        exact hsub fun i hi => by simpa using h0 hi
      rw [hsplit] at hnn
      set a := (S.filter (· ∈ P)).card
      set b := (S.filter (fun i => i ∉ P)).card
      have hab : a + 1 ≤ k := by omega
      have hmq : m + q = n := by omega
      have hab' : (a : ℝ) + 1 ≤ k := by exact_mod_cast hab
      have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
      have hmq' : (m : ℝ) + q = n := by exact_mod_cast hmq
      have hqk' : (q : ℝ) * k < n := by exact_mod_cast hqk
      have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left hab' hq0, mul_le_mul_of_nonneg_left hb' hm0]
    · rintro ⟨hsub, hcard⟩
      refine ⟨hcard, ?_⟩
      have h0 : (S.filter (fun i => i ∉ P)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i hi hiP; exact hiP (hsub hi)
      rw [hsplit, h0]
      simp
      positivity
  exact (A_le x hsum).trans hcnt.le

end W2_490781

open W2_490781 in
theorem OMA.solution : type_of% @OMA.S_mo_490781_c2.main := by
  intro n k hk hkn
  exact ⟨first_bound hk hkn, second_bound hk hkn⟩
