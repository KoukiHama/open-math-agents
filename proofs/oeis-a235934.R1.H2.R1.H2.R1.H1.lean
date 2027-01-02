import OMAReductions.R_oeis_a235934_R1_H2_R1_H2_R1
import Mathlib

theorem fgen (n c p k v : ℕ) (hp : p.Prime) (hk : p = 2 * k + 1)
    (hc : Nat.count Nat.Prime (2 * k + 1) = c) (hn : n = c + 1) (hv : p - n + 1 = v) :
    OMA.S_oeis_a235934.f n = v := by
  have h : Nat.nth Nat.Prime (n - 1) = p := by
    rw [hn, Nat.add_sub_cancel, ← hc, hk]
    exact Nat.nth_count (hk ▸ hp)
  unfold OMA.S_oeis_a235934.f OMA.S_oeis_a235934.prime
  rw [h]
  exact hv

noncomputable def allB (f : ℕ → Bool) (a L : ℕ) : Bool :=
  Nat.rec true (fun k ih => f (a + k) && ih) L

theorem allB_spec (f : ℕ → Bool) (a L : ℕ) (h : allB f a L = true) :
    ∀ n, a ≤ n → n < a + L → f n = true := by
  induction L with
  | zero => intro n h1 h2; omega
  | succ k ih =>
    have h' : (f (a + k) && allB f a k) = true := h
    rw [Bool.and_eq_true] at h'
    intro n h1 h2
    rcases Nat.lt_or_ge n (a + k) with h3 | h3
    · exact ih h'.2 n h1 h3
    · have h4 : n = a + k := by omega
      rw [h4]; exact h'.1

theorem prime_iff (B Q n : ℕ) (hQ : allB (fun d => !(Nat.beq (Nat.gcd d Q) 1)) 2 (B - 1) = true)
    (hf : Q ∣ B.factorial) (h1 : B < n) (h0 : 2 ≤ n) (h2 : n < (B + 1) ^ 2) :
    n.Prime ↔ Nat.gcd n Q = 1 := by
  constructor
  · intro hp
    refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun h => ?_
    have := (Nat.Prime.dvd_factorial hp).mp (h.trans hf)
    omega
  · intro h3
    by_contra hn
    have h4 := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have h5 : n.minFac < B + 1 := lt_of_pow_lt_pow_left₀ 2 (by omega) (lt_of_le_of_lt h4 h2)
    have h6 := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have h7 : Nat.gcd n.minFac Q = 1 := by
      refine Nat.dvd_one.mp ?_
      rw [← h3]
      exact Nat.gcd_dvd_gcd_of_dvd_left _ (Nat.minFac_dvd n)
    have h8 := allB_spec _ _ _ hQ n.minFac h6 (by omega)
    simp [h7] at h8

def Q1 : ℕ := 200560490130

def Q2 : ℕ := 33731111319845367285094918836559389560257419454971766766734033882292654927967549702443671746722888067193607899974322844197762036649040264235906070006171452634051195098337376906774481125774315340857409947541605772076925932868055035897765940067024000558482296770945081777733437774267889614250262119684197582891327637336656497870563953275782550327062228029171770945144856554001814187198437781892624865062409324463557572736842300098270262829415565765435386805774571770713938627099596589591505344315663263156505333482163750311212250205884898304927166396236415563196282730

set_option maxRecDepth 100000 in
theorem q1 : allB (fun d => !(Nat.beq (Nat.gcd d Q1) 1)) 2 (36 - 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem q2 : allB (fun d => !(Nat.beq (Nat.gcd d Q2) 1)) 2 (1327 - 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem f1 : Q1 ∣ Nat.factorial 36 := by decide +kernel
set_option maxRecDepth 100000 in
theorem f2 : Q2 ∣ Nat.factorial 1327 := by decide +kernel

/-- number of `i < L` with `2 * (a + i) + 1` coprime to `Q` -/
noncomputable def cnt (Q a L : ℕ) : ℕ :=
  Nat.rec 0 (fun k ih => ih + bif Nat.beq (Nat.gcd (2 * (a + k) + 1) Q) 1 then 1 else 0) L

/-- `K` consecutive blocks of length 2048 -/
noncomputable def blk (Q a K : ℕ) : ℕ :=
  Nat.rec 0 (fun k ih => ih + cnt Q (a + 2048 * k) 2048) K

theorem cnt_spec (B Q a L : ℕ) (hQ : allB (fun d => !(Nat.beq (Nat.gcd d Q) 1)) 2 (B - 1) = true)
    (hf : Q ∣ B.factorial) (h1 : B < 2 * a + 1) (h0 : 1 ≤ a) (h2 : 2 * (a + L) < (B + 1) ^ 2) :
    Nat.count Nat.Prime (2 * (a + L) + 1) = Nat.count Nat.Prime (2 * a + 1) + cnt Q a L := by
  induction L with
  | zero => rfl
  | succ k ih =>
    have e : cnt Q a (k + 1) =
      cnt Q a k + bif Nat.beq (Nat.gcd (2 * (a + k) + 1) Q) 1 then 1 else 0 := rfl
    have h3 := prime_iff B Q (2 * (a + k) + 1) hQ hf (by omega) (by omega) (by omega)
    have h4 : ¬ (2 * (a + k) + 1 + 1).Prime := fun hp => by
      rcases hp.eq_one_or_self_of_dvd 2 ⟨a + k + 1, by ring⟩ with h | h <;> omega
    rw [show 2 * (a + (k + 1)) + 1 = 2 * (a + k) + 1 + 1 + 1 by ring, Nat.count_succ, if_neg h4,
      Nat.count_succ, ih (by omega), e]
    by_cases h5 : Nat.gcd (2 * (a + k) + 1) Q = 1
    · rw [if_pos (h3.mpr h5), h5]
      simp [add_assoc]
    · rw [if_neg (fun h => h5 (h3.mp h))]
      have h6 : Nat.beq (Nat.gcd (2 * (a + k) + 1) Q) 1 = false := by
        rw [← Bool.not_eq_true]
        exact fun h => h5 (Nat.eq_of_beq_eq_true h)
      rw [h6]
      simp

theorem blk_spec (a K : ℕ) (h1 : 664 ≤ a) (h2 : a + 2048 * K ≤ 881791) :
    Nat.count Nat.Prime (2 * (a + 2048 * K) + 1) =
      Nat.count Nat.Prime (2 * a + 1) + blk Q2 a K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    have e : blk Q2 a (k + 1) = blk Q2 a k + cnt Q2 (a + 2048 * k) 2048 := rfl
    have h := cnt_spec 1327 Q2 (a + 2048 * k) 2048 q2 f2 (by omega) (by omega) (by omega)
    rw [show a + 2048 * (k + 1) = a + 2048 * k + 2048 by ring, h, ih (by omega), e, add_assoc]

set_option maxRecDepth 100000 in
theorem c0 : Nat.count Nat.Prime 37 = 11 := by decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : Nat.count Nat.Prime (2 * 684 + 1) = 219 := by
  have h := cnt_spec 36 Q1 18 666 q1 f1 (by omega) (by omega) (by omega)
  have e : cnt Q1 18 666 = 208 := by decide +kernel
  rw [e, show 2 * 18 + 1 = 37 from rfl, c0] at h
  exact h

set_option maxRecDepth 100000 in
theorem c2 : Nat.count Nat.Prime (2 * 6828 + 1) = 1613 := by
  have h := blk_spec 684 3 (by omega) (by omega)
  have e : blk Q2 684 3 = 1394 := by decide +kernel
  rw [e, c1] at h
  exact h

set_option maxRecDepth 100000 in
theorem c3 : Nat.count Nat.Prime (2 * 7613 + 1) = 1776 := by
  have h := cnt_spec 1327 Q2 6828 785 q2 f2 (by omega) (by omega) (by omega)
  have e : cnt Q2 6828 785 = 163 := by decide +kernel
  rw [e, c2] at h
  exact h

theorem v1777 : OMA.S_oeis_a235934.f 1777 = 13451 :=
  fgen 1777 1776 15227 7613 13451 (by norm_num) (by norm_num) c3 (by norm_num) (by norm_num)

set_option maxRecDepth 100000 in
theorem c4 : Nat.count Nat.Prime (2 * 71101 + 1) = 13203 := by
  have h := blk_spec 7613 31 (by omega) (by omega)
  have e : blk Q2 7613 31 = 11427 := by decide +kernel
  rw [e, c3] at h
  exact h

set_option maxRecDepth 100000 in
theorem c5 : Nat.count Nat.Prime (2 * 72695 + 1) = 13450 := by
  have h := cnt_spec 1327 Q2 71101 1594 q2 f2 (by omega) (by omega) (by omega)
  have e : cnt Q2 71101 1594 = 247 := by decide +kernel
  rw [e, c4] at h
  exact h

theorem v13451 : OMA.S_oeis_a235934.f 13451 = 131941 :=
  fgen 13451 13450 145391 72695 131941 (by norm_num) (by norm_num) c5 (by norm_num) (by norm_num)

set_option maxRecDepth 100000 in
theorem c6 : Nat.count Nat.Prime (2 * 138231 + 1) = 24161 := by
  have h := blk_spec 72695 32 (by omega) (by omega)
  have e : blk Q2 72695 32 = 10711 := by decide +kernel
  rw [e, c5] at h
  exact h

set_option maxRecDepth 100000 in
theorem c7 : Nat.count Nat.Prime (2 * 203767 + 1) = 34414 := by
  have h := blk_spec 138231 32 (by omega) (by omega)
  have e : blk Q2 138231 32 = 10253 := by decide +kernel
  rw [e, c6] at h
  exact h

set_option maxRecDepth 100000 in
theorem c8 : Nat.count Nat.Prime (2 * 269303 + 1) = 44473 := by
  have h := blk_spec 203767 32 (by omega) (by omega)
  have e : blk Q2 203767 32 = 10059 := by decide +kernel
  rw [e, c7] at h
  exact h

set_option maxRecDepth 100000 in
theorem c9 : Nat.count Nat.Prime (2 * 334839 + 1) = 54284 := by
  have h := blk_spec 269303 32 (by omega) (by omega)
  have e : blk Q2 269303 32 = 9811 := by decide +kernel
  rw [e, c8] at h
  exact h

set_option maxRecDepth 100000 in
theorem c10 : Nat.count Nat.Prime (2 * 400375 + 1) = 64019 := by
  have h := blk_spec 334839 32 (by omega) (by omega)
  have e : blk Q2 334839 32 = 9735 := by decide +kernel
  rw [e, c9] at h
  exact h

set_option maxRecDepth 100000 in
theorem c11 : Nat.count Nat.Prime (2 * 465911 + 1) = 73596 := by
  have h := blk_spec 400375 32 (by omega) (by omega)
  have e : blk Q2 400375 32 = 9577 := by decide +kernel
  rw [e, c10] at h
  exact h

set_option maxRecDepth 100000 in
theorem c12 : Nat.count Nat.Prime (2 * 531447 + 1) = 83024 := by
  have h := blk_spec 465911 32 (by omega) (by omega)
  have e : blk Q2 465911 32 = 9428 := by decide +kernel
  rw [e, c11] at h
  exact h

set_option maxRecDepth 100000 in
theorem c13 : Nat.count Nat.Prime (2 * 596983 + 1) = 92513 := by
  have h := blk_spec 531447 32 (by omega) (by omega)
  have e : blk Q2 531447 32 = 9489 := by decide +kernel
  rw [e, c12] at h
  exact h

set_option maxRecDepth 100000 in
theorem c14 : Nat.count Nat.Prime (2 * 662519 + 1) = 101805 := by
  have h := blk_spec 596983 32 (by omega) (by omega)
  have e : blk Q2 596983 32 = 9292 := by decide +kernel
  rw [e, c13] at h
  exact h

set_option maxRecDepth 100000 in
theorem c15 : Nat.count Nat.Prime (2 * 728055 + 1) = 111075 := by
  have h := blk_spec 662519 32 (by omega) (by omega)
  have e : blk Q2 662519 32 = 9270 := by decide +kernel
  rw [e, c14] at h
  exact h

set_option maxRecDepth 100000 in
theorem c16 : Nat.count Nat.Prime (2 * 793591 + 1) = 120245 := by
  have h := blk_spec 728055 32 (by omega) (by omega)
  have e : blk Q2 728055 32 = 9170 := by decide +kernel
  rw [e, c15] at h
  exact h

set_option maxRecDepth 100000 in
theorem c17 : Nat.count Nat.Prime (2 * 859127 + 1) = 129398 := by
  have h := blk_spec 793591 32 (by omega) (by omega)
  have e : blk Q2 793591 32 = 9153 := by decide +kernel
  rw [e, c16] at h
  exact h

set_option maxRecDepth 100000 in
theorem c18 : Nat.count Nat.Prime (2 * 875511 + 1) = 131681 := by
  have h := blk_spec 859127 8 (by omega) (by omega)
  have e : blk Q2 859127 8 = 2283 := by decide +kernel
  rw [e, c17] at h
  exact h

set_option maxRecDepth 100000 in
theorem c19 : Nat.count Nat.Prime (2 * 877304 + 1) = 131940 := by
  have h := cnt_spec 1327 Q2 875511 1793 q2 f2 (by omega) (by omega) (by omega)
  have e : cnt Q2 875511 1793 = 259 := by decide +kernel
  rw [e, c18] at h
  exact h

theorem v131941 : OMA.S_oeis_a235934.f 131941 = 1622669 :=
  fgen 131941 131940 1754609 877304 1622669 (by norm_num) (by norm_num) c19 (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_oeis_a235934_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a235934_R1_H2_R1_H2_R1.H1
  intro N _ h2
  refine ⟨1777, by omega, by norm_num, ?_, ?_, ?_⟩
  · rw [v1777]; norm_num
  · rw [v1777, v13451]; norm_num
  · rw [v1777, v13451, v131941]; norm_num
