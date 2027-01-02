import OMAStatements.S_oeis_a000089

namespace OMA.OeisA000089
open ArithmeticFunction OMA.S_oeis_a000089 Finset

noncomputable def r (n : ℕ) : ℕ := Nat.card {x : ZMod n // x ^ 2 + 1 = 0}

lemma a_eq_r (n : ℕ) (hn : n ≠ 0) : a n = r n := by
  have : NeZero n := ⟨hn⟩
  have root (x : ℕ) : (x ^ 2 + 1) % n = 0 ↔ (x : ZMod n) ^ 2 + 1 = 0 := by
    rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]; simp
  simp only [a, r, coe_mk, hn, if_false, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg _ (card_nbij' (↑) ZMod.val ?_ ?_ ?_ ?_) <;> intro x hx <;>
    simp_all [ZMod.val_lt, Nat.mod_eq_of_lt]

lemma r_mul {m n : ℕ} (h : m.Coprime n) : r (m * n) = r m * r n := by
  let e := ZMod.chineseRemainder h
  simp only [r, ← Nat.card_prod]
  exact Nat.card_congr ((e.toEquiv.subtypeEquiv fun x => by
    rw [← map_eq_zero_iff e e.injective]; simp [Prod.ext_iff]).trans Equiv.subtypeProdEquivProd)

lemma a_mult : IsMultiplicative a :=
  IsMultiplicative.iff_ne_zero.mpr ⟨rfl, fun hm hn h => by simp [a_eq_r, hm, hn, r_mul h]⟩

lemma a_two_pow {k : ℕ} (hk : 2 ≤ k) : a (2 ^ k) = 0 := by
  have : IsEmpty {z : ZMod (2 ^ k) // z ^ 2 + 1 = 0} := ⟨fun ⟨y, hy⟩ => by
    have key : ∀ z : ZMod 4, z ^ 2 + 1 ≠ 0 := by decide
    let f := ZMod.castHom (show 4 ∣ 2 ^ k from pow_dvd_pow 2 hk) (ZMod 4)
    exact key (f y) (by simpa using congrArg f hy)⟩
  simp [a_eq_r, r]

lemma a_pow_odd {p k : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hk : 1 ≤ k) : a (p ^ k) = 1 + chi p := by
  have := Fact.mk hp
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow (by omega) hp.one_lt⟩
  have hodd := hp.odd_of_ne_two h2
  rw [a_eq_r _ (pow_ne_zero _ hp.ne_zero), r, chi]
  split_ifs with h1
  · have := IsLocalRing.of_surjective' _ (ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) k))
    obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (show p % 4 ≠ 3 by omega)
    have h3 : p ∣ y.val ^ 2 + 1 := by
      rw [← ZMod.natCast_eq_zero_iff]; simp [sq, ← hy]
    have h4 := dvd_sub_pow_of_dvd_sub (p := p) (a := (y.val : ZMod (p ^ k)) ^ 2) (b := -1)
      (by simpa using Nat.cast_dvd_cast (α := ZMod (p ^ k)) h3) (k - 1)
    rw [Nat.sub_add_cancel hk, ← Nat.cast_pow p, ZMod.natCast_self, zero_dvd_iff,
      hodd.pow.neg_one_pow] at h4
    obtain ⟨x, hx⟩ : ∃ x : ZMod (p ^ k), x ^ 2 + 1 = 0 :=
      ⟨(y.val : ZMod (p ^ k)) ^ p ^ (k - 1), by rw [pow_right_comm]; linear_combination h4⟩
    have h2x : IsUnit (2 * x) := by
      refine .mul ?_ (.of_mul_eq_one (-x) (by linear_combination -hx))
      exact_mod_cast (ZMod.isUnit_iff_coprime 2 (p ^ k)).mpr (Nat.coprime_two_left.mpr hodd.pow)
    have key (z : ZMod (p ^ k)) : z ∈ ({x, -x} : Finset _) ↔ z ^ 2 + 1 = 0 := by
      rw [mem_insert, mem_singleton]
      refine ⟨by rintro (rfl | rfl) <;> simpa using hx, fun hz => ?_⟩
      have e : (x - z) * (x + z) = 0 := by linear_combination hx - hz
      rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add
        (show IsUnit (x - z + (x + z)) by convert h2x using 1; ring) with h | h
      · exact .inr (by linear_combination h.mul_right_eq_zero.mp e)
      · exact .inl (by linear_combination -h.mul_left_eq_zero.mp e)
    rw [Nat.subtype_card _ key, card_pair fun e => h2x.ne_zero (by linear_combination e)]
    rfl
  · have : IsEmpty {z : ZMod (p ^ k) // z ^ 2 + 1 = 0} := ⟨fun ⟨y, hy⟩ => by
      have := hp.eq_two_or_odd.resolve_left h2
      refine ZMod.mod_four_ne_three_of_sq_eq_neg_one (p := p)
        (y := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p) y) ?_ (by omega)
      rw [← map_pow, eq_neg_of_add_eq_zero_left hy, map_neg, map_one]⟩
    simp

def h : ArithmeticFunction ℤ :=
  liouville.pmul (prodPrimeFactors fun p => if p ≠ 2 then 1 + chi p else 1)

lemma h_mult : IsMultiplicative h := isMultiplicative_liouville.pmul (.prodPrimeFactors _)

lemma h_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    h (p ^ (k + 1)) = (-1) ^ (k + 1) * if p ≠ 2 then 1 + chi p else 1 := by
  have := pow_ne_zero (k + 1) hp.ne_zero
  rw [h, pmul_apply, liouville_apply this, prodPrimeFactors_apply this,
    cardFactors_apply_prime_pow hp, Nat.primeFactors_prime_pow k.succ_ne_zero hp, prod_singleton]

lemma abs_h {n : ℕ} (hn : n ≠ 0) : |h n| = A091400 n := by
  simp [h, liouville_apply, prodPrimeFactors_apply, hn, abs_prod, A091400, prod_filter]
  exact prod_congr rfl fun p _ => by unfold chi; split_ifs <;> norm_num

lemma ah_one : a * h = 1 := by
  rw [IsMultiplicative.eq_iff_eq_on_prime_powers _ (a_mult.mul h_mult) _ isMultiplicative_one]
  intro p i hp
  rcases i with _ | m
  · simp [a_mult.map_one, h_mult.map_one]
  rw [one_apply_ne (Nat.one_lt_pow m.succ_ne_zero hp.one_lt).ne', mul_apply,
    Nat.sum_divisorsAntidiagonal (a · * h ·), Nat.sum_divisors_prime_pow hp,
    sum_congr rfl fun x hx => by rw [Nat.pow_div (mem_range_succ_iff.mp hx) hp.pos],
    sum_range_succ', pow_zero, a_mult.map_one, one_mul, Nat.sub_zero]
  by_cases h2 : p = 2
  · subst h2
    have H (k) : h (2 ^ k) = (-1) ^ k := by cases k <;> simp [h_pow hp, h_mult.map_one]
    rw [sum_range_succ', sum_eq_zero, zero_add, H, H, pow_succ]
    · simp [show a 2 = 1 from rfl]
      ring
    · intro x _
      rw [a_two_pow (by omega), zero_mul]
  have T (n : ℕ) : ∑ i ∈ range (n + 1), h (p ^ (n - i)) = (-chi p) ^ n := by
    induction n with
    | zero => simp [h_mult.map_one]
    | succ n ih =>
      rw [sum_range_succ']
      simp only [Nat.add_sub_add_right, ih, Nat.sub_zero, h_pow hp, if_pos h2]
      unfold chi
      split_ifs <;> ring
  have e := T (m + 1)
  rw [sum_range_succ'] at e
  simp only [a_pow_odd hp h2 (Nat.le_add_left 1 _), Nat.add_sub_add_right, ← mul_sum, T,
    Nat.sub_zero] at e ⊢
  linear_combination e

end OMA.OeisA000089

open OMA.OeisA000089 in
theorem OMA.solution : type_of% @OMA.S_oeis_a000089.main := by
  intro g hg n hn
  rw [show g = h by rw [← one_mul g, ← ah_one, mul_comm _ h, mul_assoc, hg, mul_one]]
  exact abs_h (by omega)
