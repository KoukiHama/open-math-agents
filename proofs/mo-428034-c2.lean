import OMAStatements.S_mo_428034_c2
-- Problem: mo-428034-c2
-- Upstream: open-math-agents statements/mo-428034-c2.lean (declaration OMA.S_mo_428034_c2.main)
-- Credit: @kkvirani (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
From `x y x⁻¹ = y²` one gets `x^k y x^(-k) = y^(2^k)` (induction, `conj_pow`); at `k = ord(x)` this gives `y = y^(2^ord x)`, so `ord(y) ∣ 2^(ord x) - 1`. Hence `ord(a(i+1)) ∣ 2^(ord a(i)) - 1` for all `i`. If some `a i ≠ 1`, let `p` be the least prime dividing some `ord(a i)` (`Nat.find`) and `j = i - 1`. Then `p ∣ 2^(ord a j) - 1`, so `p` is odd and `2^(ord a j) = 1` in `ZMod p`; thus `d = ord(2) ∈ ZMod p` divides both `ord(a j)` and `p - 1` and `d ≠ 1`. A prime `q ∣ d` divides `ord(a j)` and `q ≤ p - 1 < p`, contradicting minimality.
-/

namespace OMA.P4280

lemma key {G : Type} [Group G] [Finite G] (x y : G) (h : x * y * x⁻¹ = y ^ 2) :
    orderOf y ∣ 2 ^ orderOf x - 1 := by
  have hk : ∀ k : ℕ, x ^ k * y * (x ^ k)⁻¹ = y ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc x ^ (k + 1) * y * (x ^ (k + 1))⁻¹ = x * (x ^ k * y * (x ^ k)⁻¹) * x⁻¹ := by group
        _ = (x * y * x⁻¹) ^ (2 ^ k) := by rw [ih, conj_pow]
        _ = y ^ (2 ^ (k + 1)) := by rw [h, ← pow_mul, pow_succ']
  have h1 := hk (orderOf x)
  rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at h1
  apply orderOf_dvd_of_pow_eq_one
  have hpos : 1 ≤ 2 ^ orderOf x := Nat.one_le_two_pow
  have : y ^ (2 ^ orderOf x - 1) * y = 1 * y := by
    rw [← pow_succ, Nat.sub_add_cancel hpos, one_mul]; exact h1.symm
  exact mul_right_cancel this

theorem sol_aux :
    ∀ {G : Type} [Group G] [Finite G] (n : ℕ) [NeZero n] (a : ZMod n → G),
      (∀ i : ZMod n, a i * a (i + 1) * (a i)⁻¹ = a (i + 1) ^ 2) →
      ∀ i : ZMod n, a i = 1 := by
  intro G _ _ n _ a h
  classical
  by_contra hne
  push Not at hne
  have hex : ∃ p, p.Prime ∧ ∃ i, p ∣ orderOf (a i) := by
    obtain ⟨i0, hi0⟩ := hne
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (fun h1 => hi0 (orderOf_eq_one_iff.1 h1))
    exact ⟨p, hp, i0, hd⟩
  obtain ⟨hpp, i, hpi⟩ := Nat.find_spec hex
  set p := Nat.find hex with hpdef
  set j := i - 1
  have hij : i = j + 1 := by simp [j]
  have hdiv : p ∣ 2 ^ orderOf (a j) - 1 := hpi.trans (hij ▸ key _ _ (h j))
  set o := orderOf (a j)
  have ho : 0 < o := orderOf_pos (a j)
  have hpos : 1 ≤ 2 ^ o := Nat.one_le_two_pow
  have hp2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hdiv
    have h2 : 2 ∣ 2 ^ o := dvd_pow_self 2 ho.ne'
    have := Nat.dvd_sub h2 hdiv
    rw [show 2 ^ o - (2 ^ o - 1) = 1 by omega] at this
    omega
  have := Fact.mk hpp
  have hz : (2 : ZMod p) ^ o = 1 := by
    have := (ZMod.natCast_eq_zero_iff (2 ^ o - 1) p).2 hdiv
    rw [Nat.cast_sub hpos] at this
    push_cast at this
    exact sub_eq_zero.1 this
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h0)
    have := Nat.le_of_dvd (by norm_num) this
    have := hpp.two_le
    omega
  have hd1 : orderOf (2 : ZMod p) ∣ o := orderOf_dvd_of_pow_eq_one hz
  have hd2 : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h20
  have hne1 : orderOf (2 : ZMod p) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    have : (1 : ZMod p) = 0 := by
      have e : (2 : ZMod p) = 1 + 1 := by norm_num
      rw [e] at h1
      simp at h1
    exact one_ne_zero this
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne1
  have hqp : p ≤ q := Nat.find_min' hex ⟨hq, j, hqd.trans hd1⟩
  have hp1 : 0 < p - 1 := by have := hpp.two_le; omega
  have := Nat.le_of_dvd hp1 (hqd.trans hd2)
  omega

end OMA.P4280

theorem OMA.solution : type_of% @OMA.S_mo_428034_c2.main := OMA.P4280.sol_aux
