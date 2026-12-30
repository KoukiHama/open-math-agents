import OMAReductions.R_Erdos693_erdos_693_R3

-- Reduction Erdos693.erdos_693.R3.H1.R1 of step Erdos693.erdos_693.R3.H1
-- Credit: @KoukiHama

/-!
# Aligned blocks and broad divisor bands for the unbalanced range

At integer scale T it suffices to consider aligned blocks of length T^c
starting in [2^T, 2^(T+1) + T^c). Only one divisor in the entire band
[T^j, T^(j+1)) is needed. In particular the divisor range now has ratio T.
Split at the sixth root of 2^T. Both tests use integer arithmetic and omit
the blocks whose normalized endpoints have a divisor anywhere in the
wider band [T^(j-c), T^(j+1)). Bands with j at most c are automatic.

To see why such a coarse scale suffices, divide X by A = 3 Q^4 for a power
of two Q near the bit length of X. In the smaller problem use the binary
logarithm T of the quotient and choose j from y/Q^3. A suitable factor of
A moves any divisor from that band into the OPEN window (y, 2y), including
the power-of-two boundary case. The error is at most 144 L^(c+4), where
L is the integer binary logarithm of X. Both interior estimates remain open.
-/

namespace OMA.R_Erdos693_erdos_693_R3_H1_R1

open Filter

-- Crossing y by repeated doubling may land on the forbidden endpoint 2*y.
-- In that case the preceding multiple is exactly y. Use 3*y/2 instead.
private lemma fill_band {q d y : ℕ} (hd : 0 < d) (lo : d < y) (hi : y < 2^q*d) :
    ∃ c : ℕ, c ∣ 3 * 2^q ∧ y < c*d ∧ c*d < 2*y := by
  let i := Nat.log 2 (y/d)
  have yd : 0 < y/d := Nat.div_pos lo.le hd
  have l : 2^i*d ≤ y :=
    (Nat.mul_le_mul_right d (Nat.pow_log_le_self 2 yd.ne')).trans (Nat.div_mul_le_self _ _)
  have r : y < 2^(i+1)*d :=
    (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)
  have iq : i < q := Nat.log_lt_of_lt_pow yd.ne' ((Nat.div_lt_iff_lt_mul hd).mpr hi)
  rcases l.eq_or_lt with e | lt
  · have ip : i ≠ 0 := by
      intro ez
      simp only [ez, pow_zero, one_mul] at e
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero ip
    rw [hk, pow_succ, mul_comm _ 2, mul_assoc] at e
    refine ⟨3 * 2^k, mul_dvd_mul_left _ (pow_dvd_pow _ (by omega : k ≤ q)), ?_⟩
    rw [mul_assoc]
    omega
  · refine ⟨2^(i+1), dvd_mul_of_dvd_right (pow_dvd_pow _ iq) 3, r, ?_⟩
    rw [pow_succ, mul_comm _ 2, mul_assoc]
    omega

private lemma align {W L : ℕ} (hL : 0 < L) :
    ∃ m : ℕ, W ≤ m*L ∧ m*L < W+L := by
  refine ⟨(W+L-1)/L, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := W+L-1) hL
    omega
  · have := Nat.div_mul_le_self (W+L-1) L
    omega

private lemma band_index {T Q y : ℕ} (hT : 2 ≤ T) (hQ : T ≤ Q) (hy : Q^4 ≤ y) :
    ∃ j : ℕ, 1 ≤ j ∧ T^j * Q^3 ≤ y ∧ y < T^(j+1) * Q^3 := by
  have qp : 0 < Q := by omega
  have q3 : 0 < Q^3 := by positivity
  have lower : T ≤ y / Q^3 := by
    rw [Nat.le_div_iff_mul_le q3]
    exact (Nat.mul_le_mul_right _ hQ).trans (by simpa [pow_succ', mul_assoc] using hy)
  refine ⟨Nat.log T (y/Q^3), Nat.log_pos hT lower, ?_, ?_⟩
  · rw [← Nat.le_div_iff_mul_le q3]
    exact Nat.pow_log_le_self _ (by omega)
  · exact (Nat.div_lt_iff_lt_mul q3).mp (Nat.lt_pow_succ_log_self hT _)

-- Any endpoint divisor in one of c+1 consecutive bands can be shifted
-- into the j-th band since the endpoint already has the factor T^c.
private lemma endpoint {T c j m d : ℕ} (hT : 2 ≤ T)
    (lo : T^(j-c) ≤ d) (hi : d < T^(j+1)) (dv : d ∣ m) :
    ∃ b : ℕ, T^j ≤ b ∧ b < T^(j+1) ∧ b ∣ m * T^c := by
  have tp : 0 < T := by omega
  have dp : 0 < d := (pow_pos tp _).trans_le lo
  let i := Nat.log T d
  have l : j-c ≤ i := Nat.le_log_of_pow_le hT lo
  have r : i < j+1 := Nat.log_lt_of_lt_pow dp.ne' hi
  refine ⟨d*T^(j-i), ?_, ?_, mul_dvd_mul dv (pow_dvd_pow T (by omega : j-i ≤ c))⟩
  · have e : T^i * T^(j-i) = T^j := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    exact e.ge.trans (Nat.mul_le_mul_right _ (Nat.pow_log_le_self T dp.ne'))
  · have e : T^(i+1) * T^(j-i) = T^(j+1) := by rw [← pow_add, show i+1+(j-i) = j+1 by omega]
    exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self hT d) (pow_pos tp (j-i))).trans_eq e

private lemma block_hit {T W c j : ℕ} (hT : 2 ≤ T)
    (lo : 2^T ≤ W) (hi : W < 2^(T+1))
    (core : ∀ m : ℕ, c < j → 2^T ≤ m*T^c → m*T^c < 2^(T+1)+T^c →
      (∀ d : ℕ, T^(j-c) ≤ d → d < T^(j+1) → ¬d ∣ m ∧ ¬d ∣ m+1) →
      ∃ z d : ℕ, m*T^c < z ∧ z < (m+1)*T^c ∧ T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z) :
    ∃ z d : ℕ, W ≤ z ∧ z ≤ W+2*T^c ∧ T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z := by
  have tp : 0 < T := by omega
  obtain ⟨m, lm, rm⟩ := align (W := W) (pow_pos tp c)
  have stop : (m+1)*T^c ≤ W+2*T^c := by rw [add_mul, one_mul]; omega
  have start : m*T^c ≤ (m+1)*T^c := by rw [add_mul, one_mul]; omega
  by_cases h : ∃ d : ℕ, T^(j-c) ≤ d ∧ d < T^(j+1) ∧ (d ∣ m ∨ d ∣ m+1)
  · obtain ⟨d, dl, dr, left | right⟩ := h
    · obtain ⟨b, bl, br, bd⟩ := endpoint hT dl dr left
      exact ⟨_, b, lm, start.trans stop, bl, br, bd⟩
    · obtain ⟨b, bl, br, bd⟩ := endpoint hT dl dr right
      exact ⟨_, b, lm.trans start, stop, bl, br, bd⟩
  have cj : c < j := by
    by_contra! bad
    have one : 1 < T^(j+1) := one_lt_pow₀ hT (by omega)
    exact h ⟨1, by rw [Nat.sub_eq_zero_of_le bad, pow_zero], one, Or.inl (one_dvd _)⟩
  obtain ⟨z, d, sz, ez, dl, dr, dv⟩ := core m cj (lo.trans lm) (by omega)
    (fun d l r => ⟨fun b => h ⟨d, l, r, .inl b⟩, fun b => h ⟨d, l, r, .inr b⟩⟩)
  exact ⟨z, d, lm.trans sz.le, ez.le.trans stop, dl, dr, dv⟩

private lemma lift_hit {Q T y j d z r : ℕ} (hT : 2 ≤ T) (hQ : T ≤ Q) (q : Q = 2^r)
    (lo : T^j * Q^3 ≤ y) (hi : y < T^(j+1) * Q^3)
    (dl : T^j ≤ d) (dr : d < T^(j+1)) (dv : d ∣ z) :
    ∃ b : ℕ, y < b ∧ b < 2*y ∧ b ∣ (3*Q^4)*z := by
  have qp : 0 < Q := by omega
  have tp : 0 < T := by omega
  have dp := (pow_pos tp j).trans_le dl
  have l : d < y := by
    rw [pow_succ] at dr
    exact dr.trans_le ((Nat.mul_le_mul_left _ (hQ.trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) _))).trans lo)
  have u : y < Q^4*d := by
    rw [pow_succ] at hi
    refine hi.trans_le ?_
    calc
      T^j * T * Q^3 ≤ d * Q * Q^3 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul dl hQ)
      _ = _ := by ring
  have eq : Q^4 = 2^(r*4) := by rw [q, pow_mul]
  rw [eq] at u ⊢
  obtain ⟨a, ad, al, ar⟩ := fill_band dp l u
  exact ⟨a*d, al, ar, mul_dvd_mul ad dv⟩

-- Shifting the divisor scale down by three Q-factors pays for
-- the four Q-factors in the rescaling of the ambient interval.
private lemma within_shell {Q T y j X W : ℕ} (hQ : 3 ≤ Q) (tq : T ≤ Q)
    (lo : T^j * Q^3 ≤ y) (cube : y^3 ≤ X) (hx : X < 3*Q^4*W)
    (hi : W < 2^(T+1)) : (T^(j+1))^3 ≤ 2^T := by
  have qp : 0 < Q := by omega
  have six : 6 ≤ Q^2 := by nlinarith
  have bound : T^(j+1)*Q^2 ≤ y := by
    rw [pow_succ]
    calc
      T^j * T * Q^2 ≤ T^j * Q * Q^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ tq)
      _ = T^j * Q^3 := by ring
      _ ≤ y := lo
  apply Nat.le_of_mul_le_mul_right _ (pow_pos qp 6)
  calc
    (T^(j+1))^3 * Q^6 = (T^(j+1)*Q^2)^3 := by ring
    _ ≤ y^3 := Nat.pow_le_pow_left bound _
    _ ≤ X := cube
    _ ≤ 3*Q^4*W := hx.le
    _ ≤ 3*Q^4*2^(T+1) := Nat.mul_le_mul_left _ hi.le
    _ = 2^T * Q^4 * 6 := by rw [pow_succ]; ring
    _ ≤ 2^T * Q^4 * Q^2 := Nat.mul_le_mul_left _ six
    _ = 2^T * Q^6 := by ring

private lemma large_quotient {Q y X W : ℕ} (hQ : 3 ≤ Q) (hy : Q^4 ≤ y)
    (cube : y^3 ≤ X) (hx : X < 3*Q^4*W) : Q ≤ W := by
  have qp : 0 < Q := by omega
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*Q^4 by positivity)
  calc
    3*Q^4*Q ≤ Q*Q^4*Q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQ)
    _ = Q^6 := by ring
    _ ≤ Q^12 := Nat.pow_le_pow_right qp (by decide)
    _ = (Q^4)^3 := by ring
    _ ≤ y^3 := Nat.pow_le_pow_left hy _
    _ ≤ X := cube
    _ ≤ _ := hx.le

private lemma log_estimate {X L : ℕ} (hl : 288 ≤ L) (hx : 2^L ≤ X) (c : ℕ) :
    ((144*L^(c+4) : ℕ) : ℝ) ≤ (Real.log X)^(1+2*(c+4)) := by
  have lower := Real.log_le_log (show 0 < (2:ℝ)^L by positivity)
    (show (2:ℝ)^L ≤ X by exact_mod_cast hx)
  rw [Real.log_pow] at lower
  have ll : (288:ℝ) ≤ L := by exact_mod_cast hl
  have two : (L:ℝ) ≤ 2 * Real.log X := by nlinarith [Real.log_two_gt_d9]
  have big : 144 ≤ Real.log X := by linarith
  have sq : (L:ℝ) ≤ (Real.log X)^2 := by nlinarith
  rw [pow_add (Real.log X) 1, pow_one, pow_mul (Real.log X) 2]
  push_cast
  exact mul_le_mul big (pow_le_pow_left₀ (by positivity) sq _) (by positivity) (by linarith)

private lemma short_transfer {X L Q W T c z : ℕ} (hl : 1 ≤ L) (q : Q ≤ 2*L)
    (t : T ≤ L) (w : 3*Q^4*W ≤ X+3*Q^4)
    (hz : z ≤ W+2*T^c) : 3*Q^4*z ≤ X+144*L^(c+4) := by
  have l1 : 1 ≤ L^c := Nat.one_le_pow c L hl
  have h := Nat.pow_le_pow_left t c
  calc
    3*Q^4*z ≤ 3*Q^4*(W+2*T^c) := Nat.mul_le_mul_left _ hz
    _ = 3*Q^4*W + 3*Q^4*(2*T^c) := by ring
    _ ≤ X+3*Q^4+3*Q^4*(2*T^c) := Nat.add_le_add_right w _
    _ = X+3*Q^4*(1+2*T^c) := by ring
    _ ≤ X+3*(2*L)^4*(3*L^c) := Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _)) (by omega)) _
    _ = _ := by rw [pow_add]; ring

-- When y < Q^4 the very next multiple of y+1 suffices.
private lemma small_hit {X L Q y c : ℕ} (hl : 1 ≤ L) (q : Q ≤ 2*L)
    (hy : 2 ≤ y) (small : y < Q^4) :
    ∃ z d : ℕ, X ≤ z ∧ z ≤ X+144*L^(c+4) ∧ y < d ∧ d < 2*y ∧ d ∣ z := by
  obtain ⟨m, lo, hi⟩ := align (W := X) (L := y+1) (by omega)
  have hp := Nat.pow_le_pow_left q 4
  have base : L^4 ≤ L^(c+4) := Nat.pow_le_pow_right hl (by omega)
  have up : y+1 ≤ 144*L^(c+4) := by
    rw [mul_pow] at hp
    norm_num at hp
    omega
  exact ⟨m*(y+1), y+1, lo, by omega, by omega, by omega, dvd_mul_left _ _⟩

/-- Bands with upper edge at most the sixth root of the shell base.
Only aligned blocks whose endpoints both missed the wider band are tested. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ᶠ T : ℕ in atTop, ∀ j : ℕ,
    (T^(j+1))^6 ≤ 2^T →
    ∀ m : ℕ, c < j → 2^T ≤ m*T^c → m*T^c < 2^(T+1)+T^c →
      (∀ d : ℕ, T^(j-c) ≤ d → d < T^(j+1) → ¬d ∣ m ∧ ¬d ∣ m+1) →
      ∃ z d : ℕ, m*T^c < z ∧ z < (m+1)*T^c ∧ T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z

/-- Bands between the sixth-root and cube-root cutoffs.
Only aligned blocks whose endpoints both missed the wider band are tested. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ᶠ T : ℕ in atTop, ∀ j : ℕ,
    2^T < (T^(j+1))^6 → (T^(j+1))^3 ≤ 2^T →
    ∀ m : ℕ, c < j → 2^T ≤ m*T^c → m*T^c < 2^(T+1)+T^c →
      (∀ d : ℕ, T^(j-c) ≤ d → d < T^(j+1) → ¬d ∣ m ∧ ¬d ∣ m+1) →
      ∃ z d : ℕ, m*T^c < z ∧ z < (m+1)*T^c ∧ T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z

theorem main : H1 → H2 → OMA.R_Erdos693_erdos_693_R3.H1 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨ta, ha⟩ := eventually_atTop.mp ha
  obtain ⟨tb, hb⟩ := eventually_atTop.mp hb
  let c := max a b
  let t := max 2 (max ta tb)
  refine ⟨1+2*(c+4), eventually_atTop.mpr ⟨2^(288+2^t), ?_⟩⟩
  intro X xbig y hy cube
  let L := Nat.log 2 X
  have big : 288+2^t ≤ L := Nat.le_log_of_pow_le (by decide) xbig
  have lbig : 288 ≤ L := (Nat.le_add_right _ _).trans big
  have lp : 0 < L := by omega
  have xp : 0 < X := lt_of_lt_of_le (by positivity) xbig
  let r := Nat.log 2 L + 1
  let Q := 2^r
  have lq : L < Q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  have ql : Q ≤ 2*L := by
    dsimp only [Q, r]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 lp.ne')
  have q3 : 3 ≤ Q := by omega
  suffices goal : ∃ z d : ℕ, X ≤ z ∧ z ≤ X+144*L^(c+4) ∧ y < d ∧ d < 2*y ∧ d ∣ z by
    obtain ⟨z, d, l, u, rest⟩ := goal
    refine ⟨z, d, l, ?_, rest⟩
    have bound := log_estimate lbig (Nat.pow_log_le_self 2 xp.ne') c
    exact le_trans (by exact_mod_cast u : (z:ℝ) ≤ X + ((144*L^(c+4) : ℕ) : ℝ))
      (add_le_add_right bound _)
  by_cases small : y < Q^4
  · exact small_hit lp ql hy small
  let A := 3*Q^4
  let W := X / A + 1
  let T := Nat.log 2 W
  have ap : 1 < A := by
    have : 0 < Q^4 := by positivity
    dsimp only [A]
    omega
  have wlo : X < A*W := Nat.lt_mul_div_succ X (by omega)
  have whi : A*W ≤ X+A := by
    dsimp only [W]
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have wx : W ≤ X := Nat.div_lt_self xp ap
  have qw : Q ≤ W := large_quotient q3 (le_of_not_gt small) cube wlo
  have tl : T ≤ L := Nat.log_mono_right wx
  have tq : T ≤ Q := tl.trans lq.le
  have tt : t ≤ T := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have hT : 2 ≤ T := (le_max_left _ _).trans tt
  have wl : 2^T ≤ W := Nat.pow_log_le_self 2 (by omega)
  have wu : W < 2^(T+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) W
  obtain ⟨j, _, lo, hi⟩ := band_index hT tq (le_of_not_gt small)
  have shell := within_shell q3 tq lo cube wlo wu
  have hit : ∃ z d : ℕ, W ≤ z ∧ z ≤ W+2*T^c ∧ T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z := by
    rcases le_or_gt ((T^(j+1))^6) (2^T) with low | high
    · obtain ⟨z, d, l, u, rest⟩ := block_hit hT wl wu
        (ha T (le_trans (le_trans (le_max_left ta tb) (le_max_right _ _)) tt) j low)
      have inc : T^a ≤ T^c := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      exact ⟨z, d, l, by omega, rest⟩
    · obtain ⟨z, d, l, u, rest⟩ := block_hit hT wl wu
        (hb T (le_trans (le_trans (le_max_right ta tb) (le_max_right _ _)) tt) j high shell)
      have inc : T^b ≤ T^c := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      exact ⟨z, d, l, by omega, rest⟩
  obtain ⟨z, d, l, u, dl, dr, dv⟩ := hit
  obtain ⟨f, fl, fr, fd⟩ := lift_hit hT tq (show Q = 2^r from rfl) lo hi dl dr dv
  exact ⟨A*z, f, wlo.le.trans (Nat.mul_le_mul_left _ l),
    short_transfer lp ql tl whi u, fl, fr, fd⟩

end OMA.R_Erdos693_erdos_693_R3_H1_R1
