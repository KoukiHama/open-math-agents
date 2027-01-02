-- Credit: @CainMinami
import OMAReductions.R_oeis_a290735_R1_H3_R1_H2_R1

/-!
Finite verification of `OMA.R_oeis_a290735_R1_H3_R1_H2_R1.H1` (`306 < k ≤ 612`,
maximum degree `3 * 612 + 2 = 1838`).

We pack power-series coefficients up to degree 1838 in base `2^96` (each digit
fits strictly below `2^95`, checked via a single bitwise mask so additions are
carry-free). A single linear pass over `m = 0, ..., 42` proposes and certifies
each stage `∏_{j ≤ m} (1 - X^(2j+1))⁻¹` and `(den m)⁻¹` modulo `X^1839` via
multiplication back by `1 - X^(2m+1)`, accumulating even-`m` and odd-`m`
contributions into two packed integers `e` and `o`. Finally, one global carry-free
identity `(o + ones) + r = e` certifies `a(n) ≥ 1` simultaneously for all
`0 ≤ n ≤ 1838`.
-/

namespace A290735_H1

open PowerSeries
open OMA.S_oeis_a290735 (den term)

private def W : ℕ := 96
private def N : ℕ := 1838
private def N1 : ℕ := 1839
private def M : ℕ := 43

private def powAux (a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n =>
    if n == 0 then 1
    else
      let h := powAux a fuel (n / 2)
      if n % 2 == 0 then h * h else a * (h * h)

private def powFast (a n : ℕ) : ℕ := powAux a 12 n

private def base : ℕ := 2 ^ W
private def half : ℕ := 2 ^ (W - 1)
private def bound : ℕ := powFast base N1
private def ones : ℕ := (bound - 1) / (base - 1)
private def mask : ℕ := half * ones
private def safe (z : ℕ) : Bool := Nat.beq (z &&& mask) 0
private def digit (z n : ℕ) : ℕ := z / base ^ n % base

private def stepAux (z s : ℕ) : ℕ → ℕ
  | 0 => z
  | fuel + 1 =>
    if N < s then z
    else stepAux ((z + powFast base s * z) % bound) (2 * s) fuel

private def step (z s : ℕ) : ℕ := stepAux z s 12

private def valid (x s y : ℕ) : Bool :=
  safe x && safe y && Nat.beq ((x + powFast base s * y) % bound) y

private def runAux : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, e, o =>
    let o1 := o + ones
    let r := e - o1
    safe o1 && safe r && Nat.beq (o1 + r) e
  | fuel + 1, m, st, e, o =>
    let s := 2 * m + 1
    let st' := step st s
    let inv := step st' s
    let sh := (powFast base (m * (m + 1)) * inv) % bound
    if valid st s st' && valid st' s inv then
      if m % 2 == 0 then
        let e' := e + sh
        if safe e' then runAux fuel (m + 1) st' e' o else false
      else
        let o' := o + sh
        if safe o' then runAux fuel (m + 1) st' e o' else false
    else false

private lemma powAux_eq (a : ℕ) : ∀ fuel n : ℕ, n < 2 ^ fuel → powAux a fuel n = a ^ n
  | 0, n, hn => by
    have h0 : n = 0 := by omega
    subst h0
    rfl
  | fuel + 1, n, hn => by
    unfold powAux
    by_cases h0 : n = 0
    · subst h0
      simp
    · simp only [beq_iff_eq, h0, ↓reduceIte]
      have hhalf : n / 2 < 2 ^ fuel := by
        rw [Nat.pow_succ] at hn
        omega
      rw [powAux_eq a fuel (n / 2) hhalf]
      by_cases he : n % 2 = 0
      · simp only [he, ↓reduceIte, ← pow_add]
        congr 1
        omega
      · simp only [he, ↓reduceIte, ← pow_add, ← pow_succ']
        congr 1
        omega

private lemma powFast_eq (a : ℕ) {n : ℕ} (hn : n < 4096) : powFast a n = a ^ n :=
  powAux_eq a 12 n hn

private lemma base_pos : 0 < base := by decide
private lemma one_lt_base : 1 < base := by decide
private lemma half_pos : 0 < half := by decide
private lemma one_lt_half : 1 < half := by decide
private lemma base_eq_two_mul_half : base = 2 * half := by decide
private lemma bound_eq : bound = base ^ N1 := powFast_eq base (by decide)

private lemma geom_sum_mul_sub_one (b t : ℕ) (hb : 1 ≤ b) :
    (∑ i ∈ Finset.range t, b ^ i) * (b - 1) = b ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    have hpow : 1 ≤ b ^ t := Nat.one_le_pow t b (by omega)
    have hmul : b ^ t * (b - 1) = b ^ (t + 1) - b ^ t := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ]
    rw [hmul]
    have hle : b ^ t ≤ b ^ (t + 1) := by
      rw [pow_succ]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega

private lemma ones_eq_sum : ones = ∑ i ∈ Finset.range N1, base ^ i := by
  unfold ones
  rw [bound_eq]
  have h1 : 1 ≤ base := by decide
  have hgt : 0 < base - 1 := by decide
  rw [← geom_sum_mul_sub_one base N1 h1, Nat.mul_div_cancel _ hgt]

private lemma geomSum_succ' (b t : ℕ) :
    ∑ i ∈ Finset.range (t + 1), b ^ i = 1 + b * ∑ i ∈ Finset.range t, b ^ i := by
  rw [Finset.sum_range_succ', pow_zero, add_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

private lemma digit_geomSum (n : ℕ) :
    ∀ t : ℕ, n < t → digit (∑ i ∈ Finset.range t, base ^ i) n = 1 := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [geomSum_succ', digit, pow_zero, Nat.div_one, mul_comm, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt one_lt_base]
  | succ n ih =>
    intro t ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [geomSum_succ', digit, pow_succ', ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt one_lt_base, zero_add]
    exact ih t' (by omega)

private lemma digit_ones {n : ℕ} (hn : n < N1) : digit ones n = 1 := by
  rw [ones_eq_sum]
  exact digit_geomSum n N1 hn

private lemma testBit_geomSum (n : ℕ) :
    ∀ t : ℕ, n < t → (∑ i ∈ Finset.range t, base ^ i).testBit (W * n) = true := by
  induction n with
  | zero =>
    intro t ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [geomSum_succ', mul_zero, Nat.testBit_eq_decide_div_mod_eq, pow_zero, Nat.div_one]
    have h2 : base = 2 * half := base_eq_two_mul_half
    rw [h2, mul_assoc, mul_comm 2, Nat.add_mul_mod_self_right]
    decide
  | succ n ih =>
    intro t ht
    obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
    rw [geomSum_succ', Nat.testBit_eq_decide_div_mod_eq]
    have hexp : W * (n + 1) = W + W * n := by ring
    rw [hexp, pow_add, ← Nat.div_div_eq_div_mul]
    have hdiv : (1 + base * ∑ i ∈ Finset.range t', base ^ i) / 2 ^ W =
        ∑ i ∈ Finset.range t', base ^ i := by
      change (1 + base * ∑ i ∈ Finset.range t', base ^ i) / base = _
      rw [Nat.add_mul_div_left _ _ base_pos, Nat.div_eq_of_lt one_lt_base, zero_add]
    rw [hdiv, ← Nat.testBit_eq_decide_div_mod_eq]
    exact ih t' (by omega)

private lemma mask_testBit {n : ℕ} (hn : n < N1) :
    mask.testBit (W - 1 + W * n) = true := by
  unfold mask
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_add]
  change decide (half * ones / (half * 2 ^ (W * n)) % 2 = 1) = true
  rw [Nat.mul_div_mul_left _ _ half_pos, ← Nat.testBit_eq_decide_div_mod_eq, ones_eq_sum]
  exact testBit_geomSum n N1 hn

private lemma digit_lt_half {z n : ℕ} (hz : safe z = true) (hn : n < N1) :
    digit z n < half := by
  unfold safe at hz
  rw [Nat.beq_eq] at hz
  have hbit := congrArg (fun x : ℕ => x.testBit (W - 1 + W * n)) hz
  simp only [Nat.zero_testBit, Nat.testBit_and, mask_testBit hn, Bool.and_true] at hbit
  rw [Nat.testBit_eq_decide_div_mod_eq, add_comm (W - 1), pow_add, pow_mul] at hbit
  change decide (z / (base ^ n * half) % 2 = 1) = false at hbit
  rw [← Nat.div_div_eq_div_mul] at hbit
  set q := z / base ^ n
  have hqmod : q / half % 2 = 0 := by
    have hlt := Nat.mod_lt (q / half) (by decide : 0 < 2)
    have hne : q / half % 2 ≠ 1 := fun he => by
      rw [he] at hbit
      exact Bool.noConfusion hbit
    omega
  have hqhalf : q / half = 2 * (q / half / 2) := by
    have := Nat.div_add_mod (q / half) 2
    omega
  have hqeq : q = (q / half / 2) * base + q % half := by
    have h1 := Nat.div_add_mod q half
    rw [hqhalf] at h1
    have h2 : base = 2 * half := base_eq_two_mul_half
    conv_lhs => rw [← h1]
    rw [h2]
    ring
  unfold digit
  change q % base < half
  rw [hqeq, add_comm, Nat.add_mul_mod_self_right]
  have hmod_lt : q % half < half := Nat.mod_lt q half_pos
  have hmod_lt_base : q % half < base := by
    have h2 : base = 2 * half := base_eq_two_mul_half
    omega
  rw [Nat.mod_eq_of_lt hmod_lt_base]
  exact hmod_lt

private lemma digit_zero (n : ℕ) : digit 0 n = 0 := by
  simp [digit]

private lemma digit_one (n : ℕ) : digit 1 n = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    simp [digit, Nat.mod_eq_of_lt one_lt_base]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, digit]
    have hgt : 1 < base ^ (n + 1) := by
      rw [pow_succ']
      exact lt_of_lt_of_le one_lt_base (Nat.le_mul_of_pos_right _ (Nat.pow_pos base_pos))
    rw [Nat.div_eq_of_lt hgt, Nat.zero_mod]

private lemma digit_clip (z : ℕ) {n : ℕ} (hn : n < N1) :
    digit (z % bound) n = digit z n := by
  unfold digit
  have hsplit : bound = base ^ n * (base * base ^ (N1 - n - 1)) := by
    rw [bound_eq, ← pow_succ', ← pow_add]
    congr 1
    omega
  have hz : z = z % bound + z / bound * bound := by
    have := Nat.div_add_mod z bound
    linarith
  conv_rhs => rw [hz]
  rw [hsplit]
  have hmul : z / (base ^ n * (base * base ^ (N1 - n - 1))) *
      (base ^ n * (base * base ^ (N1 - n - 1))) =
      base ^ n * (z / (base ^ n * (base * base ^ (N1 - n - 1))) *
        (base * base ^ (N1 - n - 1))) := by ring
  rw [hmul, Nat.add_mul_div_left _ _ (Nat.pow_pos base_pos)]
  have hmul2 : z / (base ^ n * (base * base ^ (N1 - n - 1))) *
      (base * base ^ (N1 - n - 1)) =
      (z / (base ^ n * (base * base ^ (N1 - n - 1))) * base ^ (N1 - n - 1)) * base := by ring
  rw [hmul2, Nat.add_mul_mod_self_right]

private lemma digit_shift (z s n : ℕ) :
    digit (base ^ s * z) n = if s ≤ n then digit z (n - s) else 0 := by
  by_cases h : s ≤ n
  · rw [if_pos h]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, digit, digit, pow_add,
      Nat.mul_div_mul_left _ _ (Nat.pow_pos base_pos)]
  · rw [if_neg h, digit]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n + 1 ≤ s by omega)
    rw [hd, pow_add, pow_succ, mul_assoc, mul_assoc,
      Nat.mul_div_cancel_left _ (Nat.pow_pos base_pos), mul_comm base, Nat.mul_mod_left]

private lemma digit_add {x y n : ℕ} (h : ∀ i ≤ n, digit x i + digit y i < base) :
    digit (x + y) n = digit x n + digit y n := by
  have hdiv : ∀ i ≤ n, (x + y) / base ^ i = x / base ^ i + y / base ^ i := by
    intro i hi
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih (by omega),
        Nat.add_div_eq_of_add_mod_lt (h i (by omega)),
        Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul]
  unfold digit
  rw [hdiv n le_rfl, Nat.add_mod_of_add_mod_lt (h n le_rfl)]

private noncomputable def toPS (z : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (digit z n : ℚ)

private def EqMod (f g : PowerSeries ℚ) : Prop :=
  ∀ n < N1, PowerSeries.coeff n f = PowerSeries.coeff n g

private lemma EqMod.trans {f g h : PowerSeries ℚ} (h1 : EqMod f g) (h2 : EqMod g h) :
    EqMod f h :=
  fun n hn => (h1 n hn).trans (h2 n hn)

private lemma EqMod.mul_left {f g : PowerSeries ℚ} (c : PowerSeries ℚ) (h : EqMod f g) :
    EqMod (c * f) (c * g) := by
  intro n hn
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [h p.2 (by omega)]

private lemma valid_toPS {x s y : ℕ} (hs : s < 4096) (hv : valid x s y = true) :
    EqMod ((1 - PowerSeries.X ^ s) * toPS y) (toPS x) := by
  unfold valid at hv
  simp only [Bool.and_eq_true, Nat.beq_eq] at hv
  rcases hv with ⟨⟨hx, hy⟩, heq⟩
  rw [powFast_eq base hs] at heq
  intro n hn
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']
  unfold toPS
  simp only [PowerSeries.coeff_mk]
  have hcarry : ∀ i ≤ n, digit x i + digit (base ^ s * y) i < base := by
    intro i hi
    have hxi : digit x i < half := digit_lt_half hx (by omega)
    have hyi : digit (base ^ s * y) i < half := by
      rw [digit_shift]
      split_ifs with hsi
      · exact digit_lt_half hy (by omega)
      · exact half_pos
    have h2 : base = 2 * half := base_eq_two_mul_half
    omega
  have hyn : digit y n = digit x n + if s ≤ n then digit y (n - s) else 0 := by
    conv_lhs => rw [← heq]
    rw [digit_clip _ hn, digit_add hcarry, digit_shift]
  split_ifs with hsn
  · rw [if_pos hsn] at hyn
    rw [hyn]
    push_cast
    ring
  · rw [if_neg hsn, add_zero] at hyn
    rw [hyn]
    ring

private lemma constantCoeff_den_eq_one (m : ℕ) :
    PowerSeries.constantCoeff (den m) = 1 := by
  unfold den
  rw [map_mul, map_prod]
  have h1 : ∀ k : ℕ,
      PowerSeries.constantCoeff ((1 : PowerSeries ℚ) - PowerSeries.X ^ (2 * k + 1)) = 1 := by
    intro k
    rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by omega), sub_zero]
  rw [h1 m, mul_one]
  exact Finset.prod_eq_one fun j _ => h1 j

private noncomputable def P (m : ℕ) : PowerSeries ℚ :=
  ∏ j ∈ Finset.range m, ((1 : PowerSeries ℚ) - PowerSeries.X ^ (2 * j + 1))

private lemma runAux_spec : ∀ fuel m st e o : ℕ,
    m + fuel = M →
    (∀ n < N1, digit st n < half) →
    (∀ n < N1, digit e n < half) →
    (∀ n < N1, digit o n < half) →
    EqMod (P m * toPS st) 1 →
    (∀ n < N1, (digit e n : ℚ) - (digit o n : ℚ) =
      ∑ j ∈ Finset.range m, PowerSeries.coeff n (term j)) →
    runAux fuel m st e o = true →
    ∀ n < N1, (1 : ℚ) ≤ ∑ j ∈ Finset.range M, PowerSeries.coeff n (term j)
  | 0, m, st, e, o, hsum, _, _, ho, _, hacc, hrun => by
    have hm : m = M := by omega
    subst hm
    unfold runAux at hrun
    simp only [Bool.and_eq_true, Nat.beq_eq] at hrun
    rcases hrun with ⟨⟨ho1, hr⟩, heq⟩
    intro n hn
    have hcarry1 : ∀ i ≤ n, digit o i + digit ones i < base := by
      intro i hi
      have hoi : digit o i < half := ho i (by omega)
      have h1i : digit ones i = 1 := digit_ones (by omega)
      have h2 : base = 2 * half := base_eq_two_mul_half
      have hh : 1 < half := one_lt_half
      omega
    have ho1_digit : digit (o + ones) n = digit o n + 1 := by
      rw [digit_add hcarry1, digit_ones hn]
    have hcarry2 : ∀ i ≤ n, digit (o + ones) i + digit (e - (o + ones)) i < base := by
      intro i hi
      have h1i : digit (o + ones) i < half := digit_lt_half ho1 (by omega)
      have h2i : digit (e - (o + ones)) i < half := digit_lt_half hr (by omega)
      have h2 : base = 2 * half := base_eq_two_mul_half
      omega
    have he_digit : digit e n = digit o n + 1 + digit (e - (o + ones)) n := by
      conv_lhs => rw [← heq]
      rw [digit_add hcarry2, ho1_digit]
    have hle : digit o n + 1 ≤ digit e n := by omega
    have hq : ((digit o n : ℚ) + 1) ≤ (digit e n : ℚ) := by exact_mod_cast hle
    rw [← hacc n hn]
    linarith
  | fuel + 1, m, st, e, o, hsum, _, he, ho, hP, hacc, hrun => by
    have hm_lt : m < M := by omega
    have hs_lt : 2 * m + 1 < 4096 := by
      have : M = 43 := rfl
      omega
    have hsh_lt : m * (m + 1) < 4096 := by
      have : M = 43 := rfl
      nlinarith
    unfold runAux at hrun
    dsimp only at hrun
    set s := 2 * m + 1
    set st' := step st s
    set inv := step st' s
    set sh := (powFast base (m * (m + 1)) * inv) % bound
    by_cases hv : (valid st s st' && valid st' s inv) = true
    · rw [if_pos hv] at hrun
      simp only [Bool.and_eq_true] at hv
      rcases hv with ⟨hv1, hv2⟩
      have hst'_safe : safe st' = true := by
        unfold valid at hv1
        simp only [Bool.and_eq_true] at hv1
        exact hv1.1.2
      have hinv_safe : safe inv = true := by
        unfold valid at hv2
        simp only [Bool.and_eq_true] at hv2
        exact hv2.1.2
      have hst'_lt : ∀ n < N1, digit st' n < half := fun n hn => digit_lt_half hst'_safe hn
      have hinv_lt : ∀ n < N1, digit inv n < half := fun n hn => digit_lt_half hinv_safe hn
      have hP1 : EqMod (P (m + 1) * toPS st') 1 := by
        have hstep1 : EqMod ((1 - PowerSeries.X ^ s) * toPS st') (toPS st) :=
          valid_toPS hs_lt hv1
        have hmul := EqMod.mul_left (P m) hstep1
        have hassoc : P (m + 1) * toPS st' = P m * ((1 - PowerSeries.X ^ s) * toPS st') := by
          unfold P
          rw [Finset.prod_range_succ, mul_assoc]
        rw [hassoc]
        exact hmul.trans hP
      have hden_inv : EqMod (den m * toPS inv) 1 := by
        have hstep2 : EqMod ((1 - PowerSeries.X ^ s) * toPS inv) (toPS st') :=
          valid_toPS hs_lt hv2
        have hmul := EqMod.mul_left (P (m + 1)) hstep2
        have hassoc : den m * toPS inv = P (m + 1) * ((1 - PowerSeries.X ^ s) * toPS inv) := by
          unfold den P
          rw [mul_assoc]
        rw [hassoc]
        exact hmul.trans hP1
      have hinv_eq : EqMod (toPS inv) (den m)⁻¹ := by
        have hmul := EqMod.mul_left (den m)⁻¹ hden_inv
        have hne : PowerSeries.constantCoeff (den m) ≠ 0 := by
          rw [constantCoeff_den_eq_one]
          norm_num
        have hcancel : (den m)⁻¹ * (den m * toPS inv) = toPS inv := by
          rw [← mul_assoc, mul_comm (den m)⁻¹, PowerSeries.mul_inv_cancel _ hne, one_mul]
        rw [hcancel, mul_one] at hmul
        exact hmul
      have hsh_digit : ∀ n < N1,
          digit sh n = if m * (m + 1) ≤ n then digit inv (n - m * (m + 1)) else 0 := by
        intro n hn
        change digit ((powFast base (m * (m + 1)) * inv) % bound) n = _
        rw [powFast_eq base hsh_lt, digit_clip _ hn, digit_shift]
      have hsh_lt_half : ∀ n < N1, digit sh n < half := by
        intro n hn
        rw [hsh_digit n hn]
        split_ifs with hle
        · exact hinv_lt _ (by omega)
        · exact half_pos
      have hsh_coeff : ∀ n < N1,
          (digit sh n : ℚ) =
            PowerSeries.coeff n (PowerSeries.X ^ (m * (m + 1)) * (den m)⁻¹) := by
        intro n hn
        rw [PowerSeries.coeff_X_pow_mul', hsh_digit n hn]
        split_ifs with hle
        · have h := hinv_eq (n - m * (m + 1)) (by omega)
          unfold toPS at h
          simpa only [PowerSeries.coeff_mk] using h
        · simp
      have hterm_coeff : ∀ n < N1,
          PowerSeries.coeff n (term m) = (-1 : ℚ) ^ m * (digit sh n : ℚ) := by
        intro n hn
        unfold term
        rw [mul_assoc]
        have hC : ((-1 : PowerSeries ℚ) ^ m) = PowerSeries.C ((-1 : ℚ) ^ m) := by simp
        rw [hC, PowerSeries.coeff_C_mul, ← hsh_coeff n hn]
      by_cases hpar : m % 2 = 0
      · simp only [beq_iff_eq, hpar, ↓reduceIte] at hrun
        by_cases hse : safe (e + sh) = true
        · rw [if_pos hse] at hrun
          have he'_lt : ∀ n < N1, digit (e + sh) n < half :=
            fun n hn => digit_lt_half hse hn
          have hacc' : ∀ n < N1, (digit (e + sh) n : ℚ) - (digit o n : ℚ) =
              ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff n (term j) := by
            intro n hn
            have hcarry : ∀ i ≤ n, digit e i + digit sh i < base := by
              intro i hi
              have hei := he i (by omega)
              have hsi := hsh_lt_half i (by omega)
              have h2 : base = 2 * half := base_eq_two_mul_half
              omega
            rw [digit_add hcarry, Finset.sum_range_succ, ← hacc n hn, hterm_coeff n hn]
            have hsign : (-1 : ℚ) ^ m = 1 := by
              obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
              rw [pow_mul]
              norm_num
            rw [hsign, one_mul]
            push_cast
            ring
          exact runAux_spec fuel (m + 1) st' (e + sh) o (by omega) hst'_lt he'_lt ho hP1 hacc' hrun
        · rw [if_neg hse] at hrun
          exact Bool.noConfusion hrun
      · simp only [beq_iff_eq, hpar, ↓reduceIte] at hrun
        by_cases hso : safe (o + sh) = true
        · rw [if_pos hso] at hrun
          have ho'_lt : ∀ n < N1, digit (o + sh) n < half :=
            fun n hn => digit_lt_half hso hn
          have hacc' : ∀ n < N1, (digit e n : ℚ) - (digit (o + sh) n : ℚ) =
              ∑ j ∈ Finset.range (m + 1), PowerSeries.coeff n (term j) := by
            intro n hn
            have hcarry : ∀ i ≤ n, digit o i + digit sh i < base := by
              intro i hi
              have hoi := ho i (by omega)
              have hsi := hsh_lt_half i (by omega)
              have h2 : base = 2 * half := base_eq_two_mul_half
              omega
            rw [digit_add hcarry, Finset.sum_range_succ, ← hacc n hn, hterm_coeff n hn]
            have hsign : (-1 : ℚ) ^ m = -1 := by
              obtain ⟨q, rfl⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
              rw [pow_succ, pow_mul]
              norm_num
            rw [hsign]
            push_cast
            ring
          exact runAux_spec fuel (m + 1) st' e (o + sh) (by omega) hst'_lt he ho'_lt hP1 hacc' hrun
        · rw [if_neg hso] at hrun
          exact Bool.noConfusion hrun
    · rw [if_neg hv] at hrun
      exact Bool.noConfusion hrun

private theorem run_ok : runAux M 0 1 0 0 = true := by decide

private lemma bound_all (n : ℕ) (hn : n < N1) :
    (1 : ℚ) ≤ ∑ j ∈ Finset.range M, PowerSeries.coeff n (term j) := by
  refine runAux_spec M 0 1 0 0 (by omega) ?_ ?_ ?_ ?_ ?_ run_ok n hn
  · intro i _
    rw [digit_one]
    split_ifs
    · exact one_lt_half
    · exact half_pos
  · intro i _
    rw [digit_zero]
    exact half_pos
  · intro i _
    rw [digit_zero]
    exact half_pos
  · intro i _
    unfold P toPS
    rw [Finset.prod_range_zero, one_mul, PowerSeries.coeff_mk, PowerSeries.coeff_one, digit_one]
    split_ifs <;> simp
  · intro i _
    simp [digit_zero]

private lemma coeff_term_eq_zero_of_lt {m n : ℕ} (hmn : n < m * (m + 1)) :
    PowerSeries.coeff n (term m) = 0 := by
  unfold term
  rw [mul_assoc]
  have hC : ((-1 : PowerSeries ℚ) ^ m) = PowerSeries.C ((-1 : ℚ) ^ m) := by simp
  rw [hC, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]

end A290735_H1

theorem OMA.solution : OMA.R_oeis_a290735_R1_H3_R1_H2_R1.H1 := by
  intro k _ hhi
  have hn : 3 * k + 2 < 1839 := by omega
  have hsqrt : Nat.sqrt (3 * k + 2) + 1 ≤ 43 := by
    have hlt : Nat.sqrt (3 * k + 2) < 43 := Nat.sqrt_lt'.mpr (by omega)
    omega
  have hsum :
      ∑ m ∈ Finset.range (Nat.sqrt (3 * k + 2) + 1),
        PowerSeries.coeff (3 * k + 2) (OMA.S_oeis_a290735.term m) =
      ∑ m ∈ Finset.range 43,
        PowerSeries.coeff (3 * k + 2) (OMA.S_oeis_a290735.term m) := by
    refine Finset.sum_subset (Finset.range_mono hsqrt) ?_
    intro m _ hm
    rw [Finset.mem_range] at hm
    have hlt_sq : 3 * k + 2 < (Nat.sqrt (3 * k + 2) + 1) ^ 2 := Nat.lt_succ_sqrt' (3 * k + 2)
    have hge : Nat.sqrt (3 * k + 2) + 1 ≤ m := by omega
    have hsq : (Nat.sqrt (3 * k + 2) + 1) ^ 2 ≤ m * (m + 1) := by nlinarith
    exact A290735_H1.coeff_term_eq_zero_of_lt (by omega)
  rw [hsum]
  exact A290735_H1.bound_all (3 * k + 2) hn
