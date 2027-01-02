import OMAStatements.S_oeis_a067348_c2
import Mathlib

namespace PfA067348
open OMA.S_oeis_a067348_c2

lemma fac (m : ℕ) (hm : 0 < m) :
    (2*m).choose m * m.factorial ^ 2 = 2 * m * (2*m-1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2*m by omega)
  rw [show 2*m-m = m by omega] at h
  rw [Nat.mul_factorial_pred (by omega), ← h]; ring

lemma half (m : ℕ) : IsTerm (2*m) ↔ 0 < m ∧ 2*m ∣ (2*m).choose m := by
  unfold IsTerm
  rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  constructor
  · rintro ⟨h, _, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨by omega, even_two_mul m, h2⟩

lemma one (m : ℕ) : IsTerm (2*m) ↔ IsA058008 m := by
  rw [half]; unfold IsA058008
  refine and_congr_right fun hm => ?_
  have hf := fac m hm
  have hp : 0 < m.factorial ^ 2 := by positivity
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc] at hf
    have : 2*m*(m.factorial^2*c) = 2*m*(2*m-1).factorial := by rw [← hf]; ring
    exact (Nat.eq_of_mul_eq_mul_left (by omega) this).symm
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rw [hc] at hf
    exact Nat.eq_of_mul_eq_mul_right hp (by rw [hf]; ring)

lemma two (k : ℕ) : IsTerm (2*(k+1)) ↔ (k+1)^2 ∣ (2*k).choose k := by
  rw [half]
  have h := Nat.succ_mul_centralBinom_succ k
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
  have hco : Nat.Coprime ((k+1)^2) (2*k+1) := by
    apply Nat.Coprime.pow_left
    have : Nat.Coprime (k+1) ((k+1)+k) := by
      rw [Nat.coprime_self_add_right]; simp
    rwa [show (k+1)+k = 2*k+1 by ring] at this
  constructor
  · rintro ⟨_, c, hc⟩
    refine hco.dvd_of_dvd_mul_left ⟨c, ?_⟩
    rw [hc] at h
    have : 2*((2*k+1)*(2*k).choose k) = 2*((k+1)^2*c) := by linarith
    omega
  · intro hd
    refine ⟨by omega, ?_⟩
    obtain ⟨c, hc⟩ := hd
    refine ⟨(2*k+1)*c, ?_⟩
    rw [hc] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) (by rw [Nat.succ_eq_add_one, h]; ring)

lemma p1 (n : ℕ) : IsTerm n ↔ ∃ k : ℕ, IsA058008 k ∧ n = 2 * k := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.2.1
    have hm : n = 2*m := by omega
    subst hm
    exact ⟨m, (one m).1 h, rfl⟩
  · rintro ⟨k, hk, rfl⟩; exact (one k).2 hk

lemma p2 (n : ℕ) : IsTerm n ↔ n = 2 ∨ ∃ k : ℕ, IsA002503 k ∧ n = 2 * k + 2 := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := h.2.1
    have h0 := h.1
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m-1, by omega⟩
    have hm : n = 2*(k+1) := by omega
    subst hm
    rcases Nat.eq_zero_or_pos k with h1 | h1
    · left; omega
    · right; exact ⟨k, ⟨h1, (two k).1 h⟩, by ring⟩
  · rintro (rfl | ⟨k, hk, rfl⟩)
    · exact (two 0).2 (by simp)
    · exact (two k).2 hk.2

lemma p3 (x : ℕ) (hx : 1 ≤ x) :
      {n | IsTerm n ∧ n ≤ 2 * x}.ncard = {k | IsA058008 k ∧ k ≤ x}.ncard ∧
      {n | IsTerm n ∧ n ≤ 2 * x}.ncard = 1 + {k | IsA002503 k ∧ k ≤ x - 1}.ncard := by
  constructor
  · have : {n | IsTerm n ∧ n ≤ 2 * x} = (fun k => 2*k) '' {k | IsA058008 k ∧ k ≤ x} := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_image]
      constructor
      · rintro ⟨h, h2⟩
        obtain ⟨k, hk, rfl⟩ := (p1 n).1 h
        exact ⟨k, ⟨hk, by omega⟩, rfl⟩
      · rintro ⟨k, ⟨hk, h2⟩, rfl⟩
        exact ⟨(one k).2 hk, by omega⟩
    rw [this, Set.ncard_image_of_injective _ (fun a b h => by simpa using h)]
  · have : {n | IsTerm n ∧ n ≤ 2 * x}
        = insert 2 ((fun k => 2*k+2) '' {k | IsA002503 k ∧ k ≤ x - 1}) := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro ⟨h, h2⟩
        rcases (p2 n).1 h with h | ⟨k, hk, rfl⟩
        · left; exact h
        · right; exact ⟨k, ⟨hk, by omega⟩, rfl⟩
      · rintro (rfl | ⟨k, ⟨hk, h2⟩, rfl⟩)
        · exact ⟨(p2 2).2 (Or.inl rfl), by omega⟩
        · exact ⟨(p2 _).2 (Or.inr ⟨k, hk, rfl⟩), by omega⟩
    have hfin : {k | IsA002503 k ∧ k ≤ x - 1}.Finite :=
      (Set.finite_Iic (x-1)).subset fun k hk => hk.2
    rw [this, Set.ncard_insert_of_notMem _ (hfin.image _),
      Set.ncard_image_of_injective _ (fun a b h => by simpa using h), add_comm]
    rintro ⟨k, ⟨hk, _⟩, h⟩
    have := hk.1
    simp only at h; omega

instance (k : ℕ) : Decidable (IsA058008 k) :=
  inferInstanceAs (Decidable (0 < k ∧ k.factorial ^ 2 ∣ (2 * k - 1).factorial))

lemma p4 : ∀ k : ℕ, k < 36 → 1 ≤ k →
    (¬ IsA058008 (hex k) ↔ k = 8 ∨ k = 18 ∨ k = 20 ∨ k = 23 ∨ k = 35) := by
  decide +kernel

end PfA067348

theorem OMA.solution : type_of% @OMA.S_oeis_a067348_c2.main :=
  ⟨PfA067348.p1, PfA067348.p2, PfA067348.p3, fun k h1 h2 => by
    rw [PfA067348.one]; exact PfA067348.p4 k (by omega) h1⟩
