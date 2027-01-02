import OMAStatements.S_oeis_a350053

namespace OMA.P_oeis_a350053

open OMA.S_oeis_a350053

def P (m c : ℕ) : Prop := ∃ k, collatz^[k] m = 1 ∧ (∀ i < k, collatz^[i] m ≠ 1) ∧
  ((Finset.range (k + 1)).filter (fun i => collatz^[i] m % 2 = 1)).card = c

lemma step (m c : ℕ) (h : m ≠ 1) : P m (c + if m % 2 = 1 then 1 else 0) ↔ P (collatz m) c := by
  simp only [P, ← Nat.count_eq_card_filter_range]
  rw [← Nat.or_exists_add_one]
  simp [-Order.lt_add_one_iff, h, Nat.forall_lt_succ_left, Nat.count_succ' _ (_ + 1)]
  exact exists_congr fun k => and_congr_right' (and_congr_right' (add_left_inj _))

lemma P_odd (m c : ℕ) (hm : m % 2 = 1) (h : m ≠ 1) : P m (c + 1) ↔ P (3 * m + 1) c := by
  simpa [collatz, hm] using step m c h

lemma P_pow (e w c : ℕ) : P (2 ^ e * w) c ↔ P w c := by
  induction e with
  | zero => simp
  | succ e ih => simpa [collatz, pow_succ', mul_assoc, ih] using step (2 * (2 ^ e * w)) c (by omega)

lemma P_one (c : ℕ) : P 1 c ↔ c = 1 := by
  refine ⟨fun ⟨k, _, h2, h3⟩ => ?_, fun h => ⟨0, rfl, by simp, h.symm⟩⟩
  obtain rfl : k = 0 := by_contra fun hk => h2 0 (Nat.pos_of_ne_zero hk) rfl
  exact h3.symm

lemma R_red (y x e : ℕ) (hy : y % 2 = 1) (hx : x % 2 = 1) (h : 3 * x + 1 = 2 ^ e * y) :
    ∃ g, 0 < g ∧ g < 3 ∧ 3 * A385109 x + 1 = 2 ^ g * y := by
  induction x using A385109.induct generalizing e with
  | case1 x h8 ih =>
    rw [A385109, if_pos h8]
    rcases e with _ | _ | e <;> simp [pow_succ', mul_assoc] at h <;> try omega
    exact ih e (by omega) (by omega)
  | case2 x h8 =>
    refine ⟨e, ?_, ?_, by rwa [A385109, if_neg h8]⟩
    all_goals rcases e with _ | _ | _ | e <;> simp [pow_succ', mul_assoc] at h <;> omega

lemma key (n x g : ℕ) (hg : n % 2 + g = 2) (h : 9 * x + 3 + 2 ^ g = 2 ^ (3 * n + 2 * g)) : a n = x := by
  have h1 : (-1 : ℤ) ^ n = 2 * g - 3 ∧ (2 : ℚ) ^ g = 2 * g := by
    rw [neg_one_pow_eq_pow_mod_two, show n % 2 = 2 - g by omega]
    obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
    all_goals norm_num
  have h2 : (-1 : ℚ) ^ n = 2 * g - 3 := by exact_mod_cast h1.1
  rw [a, h1.1, h2, show 3 * (n : ℤ) + 3 + (2 * g - 3) = (3 * n + 2 * g : ℕ) by push_cast; ring, zpow_natCast,
    show (2 : ℚ) ^ (3 * n + 2 * g) = 9 * x + 3 + 2 * g by rw [← h1.2]; exact_mod_cast h.symm]
  ring

end OMA.P_oeis_a350053

open OMA.S_oeis_a350053 OMA.P_oeis_a350053 in
theorem OMA.solution : type_of% @OMA.S_oeis_a350053.main := by
  refine ⟨Set.ext fun v => ⟨?_, ?_⟩, fun n _ => ?_⟩
  · rintro ⟨x, ⟨hx, (h : P x 3)⟩, rfl⟩
    have hx1 : x ≠ 1 := by rintro rfl; simp [P_one] at h
    obtain ⟨e, y, hy, he⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * x + 1) (by omega)
    rw [Nat.odd_iff] at hy
    rw [P_odd x 2 hx hx1, he, P_pow] at h
    have hy1 : y ≠ 1 := by rintro rfl; simp [P_one] at h
    obtain ⟨f, z, hz, hf⟩ := Nat.exists_eq_two_pow_mul_odd (n := 3 * y + 1) (by omega)
    rw [Nat.odd_iff] at hz
    rw [P_odd y 1 hy hy1, hf, P_pow] at h
    obtain rfl : z = 1 := by_contra fun hz1 => by
      obtain ⟨k, h1, -, h3⟩ := (P_odd z 0 hz hz1).1 h
      simp [Finset.range_add_one, Finset.filter_insert, h1] at h3
    rw [mul_one] at hf
    obtain ⟨g, hg0, hg3, hr⟩ := R_red y x e hy hx he
    have h9 : 9 * A385109 x + 3 + 2 ^ g = 2 ^ (f + g) := by rw [pow_add, ← hf]; linarith
    have h6 : (f + g) % 6 + g = 6 := by
      have : ∀ s < 6, ∀ t < 3, 0 < t → (2 : ZMod 9) ^ s = 3 + 2 ^ t → s + t = 6 := by decide
      refine this _ (Nat.mod_lt _ (by norm_num)) g hg3 hg0 ?_
      rw [← pow_eq_pow_mod _ (by decide : (2 : ZMod 9) ^ 6 = 1)]
      simpa [show (9 : ZMod 9) = 0 from rfl] using (congrArg (Nat.cast : ℕ → ZMod 9) h9).symm
    have : f ≠ 2 := by rintro rfl; omega
    have h8 : 3 * (f / 3) + g = f := by omega
    exact ⟨f / 3, by omega, key _ _ g (by omega) (by rwa [two_mul, ← add_assoc, h8])⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, n % 2 + g = 2 := ⟨2 - n % 2, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, 64 ^ (n / 2) = 9 * u + 1 :=
      ⟨64 ^ (n / 2) / 9, by
        have : 64 ^ (n / 2) % 9 = 1 := by rw [Nat.pow_mod]; norm_num
        omega⟩
    have h1 : 2 ^ (3 * n + g) = 2 ^ (6 - 2 * g) * (9 * u + 1) := by
      rw [← hu, show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_mul, ← pow_add]; congr 1; omega
    obtain ⟨x, y, e1, e2, h2, h3, h4, h5, h7⟩ : ∃ x y, 3 * x + 1 = 2 ^ g * y ∧ 3 * y + 1 = 2 ^ (3 * n + g) ∧
        x % 2 = 1 ∧ x ≠ 1 ∧ y % 2 = 1 ∧ y ≠ 1 ∧ x % 8 ≠ 5 := by
      refine ⟨2 ^ g * (2 ^ (3 * n + g) / 3) / 3, 2 ^ (3 * n + g) / 3, ?_⟩
      have h0 : 2 ^ 4 ≤ 2 ^ (3 * n + g) := Nat.pow_le_pow_right two_pos (by omega)
      rw [h1] at h0 ⊢
      obtain rfl | rfl : g = 1 ∨ g = 2 := by omega
      all_goals norm_num at h0 ⊢; omega
    refine ⟨x, ⟨h2, show P x 3 from ?_⟩, ?_⟩
    · rw [P_odd x 2 h2 h3, e1, P_pow, P_odd y 1 h4 h5, e2, ← mul_one (2 ^ _), P_pow, P_one]
    · rw [A385109, if_neg h7, key n x g hg (by rw [two_mul, ← add_assoc, pow_add, ← e2]; linarith)]
  · rcases Nat.even_or_odd n with h | h <;>
      norm_num [a, h.neg_one_pow, h.add_one.neg_one_pow, mul_add, zpow_add₀, zpow_mul] <;>
      linarith [one_le_pow₀ (n := n) (by norm_num : (1 : ℚ) ≤ 8)]
