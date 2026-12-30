import OMAReductions.R_Erdos693_erdos_693_R3

-- Reduction Erdos693.erdos_693.R3.H2.R1 of step Erdos693.erdos_693.R3.H2
-- Credit: @KoukiHama

/-!
# A parity and residue criterion for balanced divisor windows

The remaining tests only involve natural numbers. At scale T, consider
a divisor band [T^j, T^(j+1)) and an aligned block of length 2 T^c.
The even hits are detected in a block of half the length with the
lower divisor threshold halved. If that fails, an odd divisor giving
a small odd remainder at the right endpoint suffices. The exact
equivalence for a single block is proved in block_iff below.

The geometric point in the balanced range is to maintain both a lower
and an upper size limit on the divisor band. Divide the original scale X
by 3 Q^8 for Q dyadic near its bit length, and set T to the integer binary
logarithm of the rounded quotient. Try an upper band near y. If its square
is too large, drop by five powers of Q. There is still room on the cubic
side. The bands are divided at the two-fifths power. Both estimates remain
open. The rounding and strict dyadic endpoint lemmas are shared with the
companion reduction of the unbalanced range.
-/

namespace OMA.R_Erdos693_erdos_693_R3_H2_R1

open Filter

private lemma floor_leader {a b d z : ℕ} (hd : 0 < d) (l : a ≤ z) (u : z ≤ b)
    (div : d ∣ z) : a ≤ b-b%d := by
  obtain ⟨t, rfl⟩ := div
  have ht : t ≤ b/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact u)
  have hh := l.trans (Nat.mul_le_mul_left d ht)
  have := Nat.mod_add_div b d
  omega

-- If a multiple in the band is even, divide the multiple and,
-- when necessary, the divisor by two. This identifies exactly
-- which shorter interval to test, with no rounding convention.
private lemma half_divisor {T j d n : ℕ}
    (lo : T^j ≤ d) (hi : d < T^(j+1)) (dv : d ∣ 2*n) :
    ∃ e : ℕ, T^j ≤ 2*e ∧ e < T^(j+1) ∧ e ∣ n := by
  rcases Nat.even_or_odd d with h | h
  · obtain ⟨e, he⟩ := h.two_dvd
    rw [he] at dv
    exact ⟨e, by omega, by omega, Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) dv⟩
  · exact ⟨d, by omega, hi, (Nat.coprime_two_right.mpr h).dvd_of_dvd_mul_left dv⟩

lemma block_iff {T c j m : ℕ} (hT : 2 ≤ T) :
    (∃ z d : ℕ, 2*(m*T^c) ≤ z ∧ z ≤ 2*((m+1)*T^c) ∧
      T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z) ↔
    ((∀ e : ℕ, T^j ≤ 2*e → e < T^(j+1) → T^c < (m+1)*T^c % e) →
      ∃ d : ℕ, T^j ≤ d ∧ d < T^(j+1) ∧ Odd d ∧
        Odd ((2*((m+1)*T^c)) % d) ∧ (2*((m+1)*T^c)) % d < 2*T^c) := by
  have tp : 0 < T := by omega
  have lp : 0 < T^j := by positivity
  have span : (m+1)*T^c = m*T^c + T^c := by rw [add_mul, one_mul]
  let B := 2*((m+1)*T^c)
  constructor
  · rintro ⟨z, d, l, u, dl, du, dv⟩ miss
    have fl : 2*(m*T^c) ≤ B-B%d := floor_leader (lp.trans_le dl) l u dv
    have fu : B-B%d ≤ B := Nat.sub_le _ _
    have div : d ∣ B-B%d := Nat.dvd_sub_mod B
    have no : ¬ 2 ∣ B-B%d := by
      rintro ⟨r, er⟩
      rw [er] at div
      obtain ⟨e, el, eu, ev⟩ := half_divisor dl du div
      have ep : 0 < e := by omega
      have a : m*T^c ≤ r := by omega
      have b : r ≤ (m+1)*T^c := by dsimp only [B] at fu; omega
      have := floor_leader ep a b ev
      have bad := miss e el eu
      have bound := Nat.mod_le ((m+1)*T^c) e
      omega
    have od : Odd d := Nat.odd_iff.mpr (by
      have nd : ¬2 ∣ d := fun h => no (dvd_trans h div)
      omega)
    refine ⟨d, dl, du, od, Nat.odd_iff.mpr ?_, ?_⟩
    · dsimp only [B] at no
      omega
    · dsimp only [B] at fl no
      omega
  · intro test
    by_cases miss : ∀ e : ℕ, T^j ≤ 2*e → e < T^(j+1) → T^c < (m+1)*T^c % e
    · obtain ⟨d, dl, du, _, _, dist⟩ := test miss
      refine ⟨B-B%d, d, ?_, Nat.sub_le _ _, dl, du, Nat.dvd_sub_mod _⟩
      dsimp only [B]
      omega
    push Not at miss
    obtain ⟨e, el, eu, short⟩ := miss
    let r := (m+1)*T^c - (m+1)*T^c % e
    have rl : m*T^c ≤ r := by dsimp only [r]; omega
    have ru : r ≤ (m+1)*T^c := Nat.sub_le _ _
    have re : e ∣ r := Nat.dvd_sub_mod _
    rcases le_or_gt (T^j) e with l | l
    · exact ⟨2*r, e, by omega, by omega, l, eu, dvd_mul_of_dvd_right re _⟩
    · have bd : 2*e < T^(j+1) := by
        rw [pow_succ']
        exact (Nat.mul_lt_mul_of_pos_left l (by decide : 0 < 2)).trans_le
          (Nat.mul_le_mul_right _ hT)
      exact ⟨2*r, 2*e, by omega, by omega, el, bd, mul_dvd_mul_left _ re⟩

-- Source: reductions/Erdos693.erdos_693.R3.H1.R1.lean (same batch)
-- Credit: @KoukiHama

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

private lemma get_block {T c j W : ℕ} (hT : 2 ≤ T)
    (lo : 2^T ≤ W) (hi : W < 2^(T+1))
    (core : ∀ m : ℕ, c < j → 2^T ≤ 2*(m*T^c) → 2*(m*T^c) < 2^(T+1)+2*T^c →
      (∀ e : ℕ, T^j ≤ 2*e → e < T^(j+1) → T^c < (m+1)*T^c % e) →
      ∃ d : ℕ, T^j ≤ d ∧ d < T^(j+1) ∧ Odd d ∧
        Odd ((2*((m+1)*T^c)) % d) ∧ (2*((m+1)*T^c)) % d < 2*T^c) :
    ∃ z d : ℕ, W ≤ z ∧ z ≤ W+4*T^c ∧ T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z := by
  have tp : 0 < T := by omega
  obtain ⟨m, l, r⟩ := align (W := W) (show 0 < 2*T^c by positivity)
  rw [show m*(2*T^c) = 2*(m*T^c) by ring] at l r
  have hit : ∃ z d : ℕ, 2*(m*T^c) ≤ z ∧ z ≤ 2*((m+1)*T^c) ∧
      T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z := by
    apply (block_iff hT).mpr
    intro none
    have cj : c < j := by
      by_contra! bad
      have lt : T^j < T^(j+1) := by
        rw [pow_succ]
        have := pow_pos tp j
        nlinarith
      have nh := none (T^j) (by omega) lt
      rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow T bad) _)] at nh
      omega
    exact core m cj (lo.trans l) (by omega) none
  obtain ⟨z, d, low, up, rest⟩ := hit
  rw [add_mul, one_mul] at up
  exact ⟨z, d, l.trans low, by omega, rest⟩

private lemma pick_index {D T Q y : ℕ} (hT : 2 ≤ T) (tq : T ≤ Q)
    (hd : 0 < D) (large : T*D ≤ y) :
    ∃ j : ℕ, T^(j+1)*D ≤ y ∧ y < T^j*(Q^2*D) := by
  have tp : 0 < T := by omega
  let j := Nat.log T (y/(T*D))
  have pos : 0 < T*D := by positivity
  have l : T^j*(T*D) ≤ y :=
    (Nat.le_div_iff_mul_le pos).mp (Nat.pow_log_le_self T (Nat.div_pos large pos).ne')
  have r : y < T^(j+1)*(T*D) :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_pow_succ_log_self hT _)
  refine ⟨j, by rwa [pow_succ, mul_assoc], r.trans_le ?_⟩
  calc
    T^(j+1)*(T*D) = T^j*(T^2*D) := by rw [pow_succ]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left tq _))

-- The rescaling has to leave room at BOTH ends of the balanced range.
-- Try the band nearest y. If its upper edge exceeds the square-root
-- threshold, there is room for a second choice five Q-factors lower.
private lemma balanced_band {T Q X y W : ℕ} (q8 : 8 ≤ Q) (hT : 2 ≤ T) (tq : T ≤ Q)
    (big : Q^22 ≤ y) (sq : y^2 ≤ X) (cube : X ≤ y^3)
    (left : X < 3*Q^8*W) (right : 3*Q^8*W ≤ X+3*Q^8)
    (lo : 2^T ≤ W) (hi : W < 2^(T+1)) :
    ∃ j : ℕ, T^(j+1) ≤ y ∧ y < T^j*Q^8 ∧
      (T^(j+1))^2 ≤ 2^T ∧ 8*2^T ≤ (T^j)^3 := by
  have qp : 0 < Q := by omega
  have qy : Q ≤ y := (Nat.le_self_pow (by decide : 22 ≠ 0) Q).trans big
  obtain ⟨i, il, iu⟩ := pick_index (D := 1) (y := y) hT tq (by decide) (by omega)
  rw [mul_one] at il iu
  by_cases test : (T^(i+1))^2 ≤ 2^T
  · refine ⟨i, il, iu.trans_le (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right qp (by decide))), test, ?_⟩
    have q2 : 16 ≤ 3*Q^2 := by nlinarith
    have small : 3*Q^8 ≤ X := by
      calc
        3*Q^8 ≤ Q*Q^8 := Nat.mul_le_mul_right _ (by omega)
        _ = Q^9 := by ring
        _ ≤ Q^22 := Nat.pow_le_pow_right qp (by decide)
        _ ≤ y := big
        _ ≤ y^2 := Nat.le_self_pow (by decide) _
        _ ≤ X := sq
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*Q^6 by positivity)
    calc
      8*2^T*(2*Q^6) = 16*(Q^6*2^T) := by ring
      _ ≤ (3*Q^2)*(Q^6*2^T) := Nat.mul_le_mul_right _ q2
      _ = 3*Q^8*2^T := by ring
      _ ≤ 3*Q^8*W := Nat.mul_le_mul_left _ lo
      _ ≤ 2*X := by omega
      _ ≤ 2*y^3 := Nat.mul_le_mul_left _ cube
      _ ≤ 2*(T^i*Q^2)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left iu.le 3)
      _ = _ := by ring
  have enough : T*Q^5 ≤ y := by
    calc
      T*Q^5 ≤ Q*Q^5 := Nat.mul_le_mul_right _ tq
      _ = Q^6 := by ring
      _ ≤ Q^22 := Nat.pow_le_pow_right qp (by decide)
      _ ≤ y := big
  obtain ⟨j, jl, ju⟩ := pick_index hT tq (pow_pos qp 5) enough
  rw [← pow_add] at ju
  have jp : 0 < Q^5 := by positivity
  refine ⟨j, (Nat.le_mul_of_pos_right _ jp).trans jl,
    ju.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right qp (by decide))), ?_, ?_⟩
  · have q2 : 6 ≤ Q^2 := by nlinarith
    apply Nat.le_of_mul_le_mul_right _ (pow_pos qp 10)
    calc
      (T^(j+1))^2*Q^10 = (T^(j+1)*Q^5)^2 := by ring
      _ ≤ y^2 := Nat.pow_le_pow_left jl _
      _ ≤ X := sq
      _ ≤ 3*Q^8*W := left.le
      _ ≤ 3*Q^8*2^(T+1) := Nat.mul_le_mul_left _ hi.le
      _ = 2^T*Q^8*6 := by rw [pow_succ]; ring
      _ ≤ 2^T*Q^8*Q^2 := Nat.mul_le_mul_left _ q2
      _ = _ := by ring
  · have sy : 2^T ≤ y^2 := (le_of_not_ge test).trans (Nat.pow_le_pow_left il _)
    have spare : 8*Q^21 ≤ y := by
      calc
        8*Q^21 ≤ Q*Q^21 := Nat.mul_le_mul_right _ q8
        _ = Q^22 := by ring
        _ ≤ y := big
    apply Nat.le_of_mul_le_mul_right _ (pow_pos qp 21)
    calc
      8*2^T*Q^21 = 2^T*(8*Q^21) := by ring
      _ ≤ y^2*y := Nat.mul_le_mul sy spare
      _ = y^3 := by ring
      _ ≤ (T^j*Q^(2+5))^3 := Nat.pow_le_pow_left ju.le _
      _ = _ := by ring

private lemma log_control {X L : ℕ} (hl : 8 ≤ L) (hx : 2^L ≤ X) (c : ℕ) :
    (((2*L)^(c+22) : ℕ) : ℝ) ≤ (Real.log X)^(2*(c+22)) := by
  have lower := Real.log_le_log (show 0 < (2:ℝ)^L by positivity)
    (show (2:ℝ)^L ≤ X by exact_mod_cast hx)
  rw [Real.log_pow] at lower
  have ll : (8:ℝ) ≤ L := by exact_mod_cast hl
  have two : (L:ℝ) ≤ 2 * Real.log X := by nlinarith [Real.log_two_gt_d9]
  have sq : 2*(L:ℝ) ≤ (Real.log X)^2 := by nlinarith
  rw [pow_mul]
  push_cast
  exact pow_le_pow_left₀ (by positivity) sq _

private lemma transfer {X L Q W T c z : ℕ} (hl : 8 ≤ L) (q : Q ≤ 2*L)
    (t : T ≤ L) (w : 3*Q^8*W ≤ X+3*Q^8)
    (hz : z ≤ W+4*T^c) : 3*Q^8*z ≤ X+(2*L)^(c+22) := by
  have p : 0 < 2*L := by omega
  have l1 : 1 ≤ (2*L)^c := Nat.one_le_pow c _ p
  have h := Nat.pow_le_pow_left (by omega : T ≤ 2*L) c
  have e : 15 ≤ (2*L)^14 :=
    (show 15 ≤ 2*L by omega).trans (Nat.le_self_pow (by decide) _)
  calc
    3*Q^8*z ≤ 3*Q^8*(W+4*T^c) := Nat.mul_le_mul_left _ hz
    _ = 3*Q^8*W + 3*Q^8*(4*T^c) := by ring
    _ ≤ X+3*Q^8+3*Q^8*(4*T^c) := Nat.add_le_add_right w _
    _ = X+3*Q^8*(1+4*T^c) := by ring
    _ ≤ X+3*(2*L)^8*(5*(2*L)^c) := Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left q _)) (by omega)) _
    _ = X+15*((2*L)^c*(2*L)^8) := by ring
    _ ≤ X+(2*L)^14*((2*L)^c*(2*L)^8) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _
    _ = _ := by rw [pow_add]; ring

private lemma small_hit {X L Q y c : ℕ} (hl : 8 ≤ L) (q : Q ≤ 2*L)
    (hy : 2 ≤ y) (small : y < Q^22) :
    ∃ z d : ℕ, X ≤ z ∧ z ≤ X+(2*L)^(c+22) ∧ y < d ∧ d < 2*y ∧ d ∣ z := by
  obtain ⟨m, lo, hi⟩ := align (W := X) (L := y+1) (by omega)
  have up : y < (2*L)^(c+22) :=
    (small.trans_le (Nat.pow_le_pow_left q _)).trans_le
      (Nat.pow_le_pow_right (by omega) (by omega))
  exact ⟨m*(y+1), y+1, lo, by omega, by omega, by omega, dvd_mul_left _ _⟩

private lemma lift_back {Q T y j d z r : ℕ} (hT : 2 ≤ T) (q : Q = 2^r)
    (lo : T^(j+1) ≤ y) (hi : y < T^j*Q^8)
    (dl : T^j ≤ d) (dr : d < T^(j+1)) (dv : d ∣ z) :
    ∃ b : ℕ, y < b ∧ b < 2*y ∧ b ∣ (3*Q^8)*z := by
  have tp : 0 < T := by omega
  have dp := (pow_pos tp j).trans_le dl
  have u : y < Q^8*d := by
    rw [mul_comm]
    exact hi.trans_le (Nat.mul_le_mul_right _ dl)
  have eq : Q^8 = 2^(r*8) := by rw [q, pow_mul]
  rw [eq] at u ⊢
  obtain ⟨a, ad, al, ar⟩ := fill_band dp (dr.trans_le lo) u
  exact ⟨a*d, al, ar, mul_dvd_mul ad dv⟩

/-- Lower balanced bands, starting at or below the two-fifths power.
Only the odd remainder test is left when the half block misses. -/
def H1 : Prop :=
  ∃ c : ℕ, ∀ᶠ T : ℕ in atTop, ∀ j : ℕ,
    (T^(j+1))^2 ≤ 2^T → 8*2^T ≤ (T^j)^3 →
    (T^j)^5 ≤ (2^T)^2 →
    ∀ m : ℕ, c < j → 2^T ≤ 2*(m*T^c) → 2*(m*T^c) < 2^(T+1)+2*T^c →
      (∀ e : ℕ, T^j ≤ 2*e → e < T^(j+1) → T^c < (m+1)*T^c % e) →
      ∃ d : ℕ, T^j ≤ d ∧ d < T^(j+1) ∧ Odd d ∧
        Odd ((2*((m+1)*T^c)) % d) ∧ (2*((m+1)*T^c)) % d < 2*T^c

/-- Upper balanced bands, starting above the two-fifths power.
Only the odd remainder test is left when the half block misses. -/
def H2 : Prop :=
  ∃ c : ℕ, ∀ᶠ T : ℕ in atTop, ∀ j : ℕ,
    (T^(j+1))^2 ≤ 2^T → 8*2^T ≤ (T^j)^3 →
    (2^T)^2 < (T^j)^5 →
    ∀ m : ℕ, c < j → 2^T ≤ 2*(m*T^c) → 2*(m*T^c) < 2^(T+1)+2*T^c →
      (∀ e : ℕ, T^j ≤ 2*e → e < T^(j+1) → T^c < (m+1)*T^c % e) →
      ∃ d : ℕ, T^j ≤ d ∧ d < T^(j+1) ∧ Odd d ∧
        Odd ((2*((m+1)*T^c)) % d) ∧ (2*((m+1)*T^c)) % d < 2*T^c

theorem main : H1 → H2 → OMA.R_Erdos693_erdos_693_R3.H2 := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨ta, ha⟩ := eventually_atTop.mp ha
  obtain ⟨tb, hb⟩ := eventually_atTop.mp hb
  let c := max a b
  let t := max 2 (max ta tb)
  refine ⟨2*(c+22), eventually_atTop.mpr ⟨2^(8+2^t), ?_⟩⟩
  intro X xbig y cube sq
  let L := Nat.log 2 X
  have big : 8+2^t ≤ L := Nat.le_log_of_pow_le (by decide) xbig
  have lbig : 8 ≤ L := (Nat.le_add_right _ _).trans big
  have lp : 0 < L := by omega
  have xp : 0 < X := lt_of_lt_of_le (by positivity) xbig
  let r := Nat.log 2 L + 1
  let Q := 2^r
  have lq : L < Q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  have ql : Q ≤ 2*L := by
    dsimp only [Q, r]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 lp.ne')
  have q8 : 8 ≤ Q := by omega
  have two : 2 ≤ X := by
    have := (Nat.le_self_pow (by omega : L ≠ 0) 2).trans (Nat.pow_log_le_self 2 xp.ne')
    exact this
  have hy : 2 ≤ y := by
    by_contra! bad
    interval_cases y <;> norm_num at cube <;> omega
  suffices goal : ∃ z d : ℕ, X ≤ z ∧ z ≤ X+(2*L)^(c+22) ∧ y < d ∧ d < 2*y ∧ d ∣ z by
    obtain ⟨z, d, l, u, rest⟩ := goal
    refine ⟨z, d, l, ?_, rest⟩
    have bound := log_control lbig (Nat.pow_log_le_self 2 xp.ne') c
    exact le_trans (by exact_mod_cast u : (z:ℝ) ≤ X + (((2*L)^(c+22) : ℕ) : ℝ))
      (add_le_add_right bound _)
  by_cases small : y < Q^22
  · exact small_hit lbig ql hy small
  let A := 3*Q^8
  let W := X / A + 1
  let T := Nat.log 2 W
  have ap : 1 < A := by
    have : 0 < Q^8 := by positivity
    dsimp only [A]
    omega
  have wlo : X < A*W := Nat.lt_mul_div_succ X (by omega)
  have whi : A*W ≤ X+A := by
    dsimp only [W]
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have wx : W ≤ X := Nat.div_lt_self xp ap
  have bigy := le_of_not_gt small
  have qp : 0 < Q := by omega
  have qw : Q ≤ W := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < A by omega)
    calc
      A*Q ≤ Q*Q^8*Q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (show 3 ≤ Q by omega))
      _ = Q^10 := by ring
      _ ≤ Q^22 := Nat.pow_le_pow_right qp (by decide)
      _ ≤ y := bigy
      _ ≤ y^2 := Nat.le_self_pow (by decide) _
      _ ≤ X := sq
      _ ≤ A*W := wlo.le
  have tl : T ≤ L := Nat.log_mono_right wx
  have tq : T ≤ Q := tl.trans lq.le
  have tt : t ≤ T := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
  have hT : 2 ≤ T := (le_max_left _ _).trans tt
  have wl : 2^T ≤ W := Nat.pow_log_le_self 2 (by omega)
  have wu : W < 2^(T+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) W
  obtain ⟨j, lo, hi, sb, cb⟩ := balanced_band q8 hT tq bigy sq cube wlo whi wl wu
  have hit : ∃ z d : ℕ, W ≤ z ∧ z ≤ W+4*T^c ∧ T^j ≤ d ∧ d < T^(j+1) ∧ d ∣ z := by
    rcases le_or_gt ((T^j)^5) ((2^T)^2) with low | high
    · obtain ⟨z, d, l, u, rest⟩ := get_block hT wl wu
        (ha T (le_trans (le_trans (le_max_left ta tb) (le_max_right _ _)) tt) j sb cb low)
      have inc : T^a ≤ T^c := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      exact ⟨z, d, l, by omega, rest⟩
    · obtain ⟨z, d, l, u, rest⟩ := get_block hT wl wu
        (hb T (le_trans (le_trans (le_max_right ta tb) (le_max_right _ _)) tt) j sb cb high)
      have inc : T^b ≤ T^c := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      exact ⟨z, d, l, by omega, rest⟩
  obtain ⟨z, d, l, u, dl, dr, dv⟩ := hit
  obtain ⟨f, fl, fr, fd⟩ := lift_back hT (show Q = 2^r from rfl) lo hi dl dr dv
  exact ⟨A*z, f, wlo.le.trans (Nat.mul_le_mul_left _ l),
    transfer lbig ql tl whi u, fl, fr, fd⟩

end OMA.R_Erdos693_erdos_693_R3_H2_R1
