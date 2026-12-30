import OMAReductions.R_Erdos693_erdos_693_R2

-- Reduction Erdos693.erdos_693.R2.H2.R1 of step Erdos693.erdos_693.R2.H2
-- Credit: @KoukiHama

/-
It suffices to control gaps for k = 2 with left endpoint x ≤ n²/(log₂ n)^P,
for any one positive P. We split these at x² = n³. Both estimates remain open.

The R3 discussion by @MikhailLevit1987 suggests reducing to the square.
Below we shorten even that range. For a late cut x choose a dyadic Q just
above L^(3P+1), L = Nat.log 2 n, and compress by A = 3Q. At the compressed
cut W = x/A + 1 take t = n/Q and the complementary scale N = W/(2t).
Now there is room for two hits using only the shortened square at N.
Swapping the cofactors handles a possible endpoint 2t. Finally a divisor
of 3Q moves the new divisor strictly inside (n,2n), even at dyadic ties.
Very small t uses the next multiple of n+1 directly. The exponent stays
independent of k, while the threshold may depend on k.
-/

namespace OMA.R_Erdos693_erdos_693_R2_H2_R1

open Finset Erdos693

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos693.erdos_693.R3.lean#L121-L139 (via LTS Wiki)
-- Credit: @MikhailLevit1987
private lemma cof_bound {n N W x z q e : ℕ} (hn : 1 ≤ n) (hNmul : N * (2 * n) ≤ x)
    (hNlt : x < 2 * n * (N + 1)) (hN : 2 * W + 2 ≤ N) (hz1 : x ≤ z)
    (hz2 : z ≤ x + (2 * W + 1)) (hq1 : N < q) (hq2 : q < 2 * N) (hz : z = q * e) :
    n < e ∧ e ≤ 2 * n := by
  constructor
  · by_contra h
    have h' : e ≤ n := not_lt.mp h
    have h1 : q * e ≤ q * n := Nat.mul_le_mul_left _ h'
    have h2 : (q + 1) * n ≤ (2 * N) * n := Nat.mul_le_mul_right _ hq2
    have h3 : (q + 1) * n = q * n + n := by ring
    have h4 : (2 * N) * n = N * (2 * n) := by ring
    rw [h3, h4] at h2
    linarith
  · by_contra h
    have h' : 2 * n < e := not_le.mp h
    have h1 : (N + 1) * (2 * n + 1) ≤ q * e := Nat.mul_le_mul hq1 h'
    have h2 : (N + 1) * (2 * n + 1) = 2 * n * (N + 1) + N + 1 := by ring
    rw [h2] at h1
    linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos693.erdos_693.R3.lean#L143-L171 (via LTS Wiki)
-- Credit: @MikhailLevit1987
private lemma swap_two_points {n N W x z1 q1 z2 q2 : ℕ} (hn : 1 ≤ n) (hW : 4 * W + 4 ≤ n)
    (hNmul : N * (2 * n) ≤ x) (hNlt : x < 2 * n * (N + 1)) (hN : 2 * W + 2 ≤ N)
    (hz1a : x ≤ z1) (hz1b : z1 ≤ x + W) (hq1a : N < q1) (hq1b : q1 < 2 * N)
    (hq1c : q1 ∣ z1)
    (hz2a : z1 + 1 ≤ z2) (hz2b : z2 ≤ z1 + 1 + W) (hq2a : N < q2) (hq2b : q2 < 2 * N)
    (hq2c : q2 ∣ z2) :
    ∃ z d : ℕ, x ≤ z ∧ z ≤ x + (4 * W + 3) ∧ n < d ∧ d < 2 * n ∧ d ∣ z := by
  obtain ⟨e1, he1⟩ := hq1c
  obtain ⟨e2, he2⟩ := hq2c
  obtain ⟨he1a, he1b⟩ :=
    cof_bound hn hNmul hNlt hN hz1a (by omega) hq1a hq1b he1
  obtain ⟨he2a, he2b⟩ :=
    cof_bound hn hNmul hNlt hN (by omega) (by omega) hq2a hq2b he2
  by_cases h1 : e1 = 2 * n
  · by_cases h2 : e2 = 2 * n
    · exfalso
      rw [h1] at he1
      rw [h2] at he2
      have hlt : q1 < q2 := by
        by_contra h
        have h' : q2 ≤ q1 := not_lt.mp h
        have : q2 * (2 * n) ≤ q1 * (2 * n) := Nat.mul_le_mul_right _ h'
        omega
      have h3 : (q1 + 1) * (2 * n) ≤ q2 * (2 * n) := Nat.mul_le_mul_right _ hlt
      have h4 : (q1 + 1) * (2 * n) = q1 * (2 * n) + 2 * n := by ring
      rw [h4] at h3
      omega
    · exact ⟨z2, e2, by omega, by omega, he2a, by omega, Dvd.intro_left q2 he2.symm⟩
  · exact ⟨z1, e1, hz1a, by omega, he1a, by omega, Dvd.intro_left q1 he1.symm⟩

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


private lemma mem_set {k n x : ℕ} :
    x ∈ divisorWindowSet k n ↔ n ≤ x ∧ x ≤ n^k ∧
      ∃ d : ℕ, n < d ∧ d < 2*n ∧ d ∣ x := by
  rw [divisorWindowSet, mem_filter, mem_Icc]
  simp only [Finset.Nonempty, mem_filter, mem_Ioo, and_assoc]

private lemma last_hit {n : ℕ} (hn : 2 ≤ n) :
    n^2-1 ∈ divisorWindowSet 2 n := by
  have b : n+1 ≤ n^2 := by nlinarith
  refine mem_set.mpr ⟨by omega, by omega, n+1, by omega, by omega, n-1, ?_⟩
  rw [Nat.mul_sub, mul_one]
  have : (n+1)*n = n^2+n := by ring
  omega

private lemma inclusions {n k x : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (h : x ∈ divisorWindowSet 2 n) : x ∈ divisorWindowSet k n := by
  obtain ⟨l,u,d⟩ := mem_set.mp h
  exact mem_set.mpr ⟨l,u.trans (Nat.pow_le_pow_right (by omega) hk),d⟩

private lemma early_gap {k n x y : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n) (hx : x+1 < n^2)
    (h : ConsecutiveIn (divisorWindowSet k n) x y) :
    ConsecutiveIn (divisorWindowSet 2 n) x y := by
  obtain ⟨l,r,xy,none⟩ := h
  have upper : y ≤ n^2 := by
    by_contra! bad
    exact none (n^2-1) (inclusions hn hk (last_hit hn)) (by omega) (by omega)
  obtain ⟨lx,_,dx⟩ := mem_set.mp l
  obtain ⟨ly,_,dy⟩ := mem_set.mp r
  exact ⟨mem_set.mpr ⟨lx,by omega,dx⟩, mem_set.mpr ⟨ly,upper,dy⟩, xy,
    fun z hz => none z (inclusions hn hk hz)⟩

-- Locate the consecutive pair straddling an arbitrary cut in a finite set.
private lemma bracket {S : Finset ℕ} {a b u : ℕ} (ha : a ∈ S) (hb : b ∈ S)
    (al : a < u) (br : u ≤ b) :
    ∃ x y, ConsecutiveIn S x y ∧ x < u ∧ u ≤ y := by
  let A := S.filter (· < u)
  let B := S.filter (u ≤ ·)
  have hA : A.Nonempty := ⟨a, mem_filter.mpr ⟨ha, al⟩⟩
  have hB : B.Nonempty := ⟨b, mem_filter.mpr ⟨hb, br⟩⟩
  obtain ⟨hx,xu⟩ := mem_filter.mp (A.max'_mem hA)
  obtain ⟨hy,uy⟩ := mem_filter.mp (B.min'_mem hB)
  refine ⟨_, _, ⟨hx, hy, xu.trans_le uy, ?_⟩, xu, uy⟩
  intro z hz l r
  rcases lt_or_ge z u with zl | zu
  · exact l.not_ge (A.le_max' z (mem_filter.mpr ⟨hz, zl⟩))
  · exact r.not_ge (B.min'_le z (mem_filter.mpr ⟨hz, zu⟩))

private lemma log_of_power {k n : ℕ} (hk : 0 < k) (hn : 2*k ≤ Nat.log 2 n) :
    Nat.log 2 (n^k) ≤ (Nat.log 2 n)^2 := by
  let L := Nat.log 2 n
  have p : 0 < L := by omega
  have up : n < 2^(L+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have bound : n^k < 2^((L+1)*k) := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left up hk.ne'
  have low : (L+1)*k ≤ L^2 := by
    calc
      _ ≤ (2*L)*k := Nat.mul_le_mul_right _ (by omega)
      _ = L*(2*k) := by ring
      _ ≤ L*L := Nat.mul_le_mul_left _ hn
      _ = _ := by ring
  exact (Nat.log_lt_of_lt_pow' (show (L+1)*k ≠ 0 by positivity) bound).le.trans low

private lemma get_next {N P E u B : ℕ} (hn : 2 ≤ N) (lo : N+1 < u) (hi : u ≤ N^2-1)
    (cut : u*(Nat.log 2 N)^P ≤ N^2)
    (cap : (Nat.log 2 N)^E ≤ B)
    (gap : ∀ a b : ℕ, ConsecutiveIn (divisorWindowSet 2 N) a b →
      a*(Nat.log 2 N)^P ≤ N^2 → b-a ≤ (Nat.log 2 N)^E) :
    ∃ z d : ℕ, u ≤ z ∧ z ≤ u+B ∧ N < d ∧ d < 2*N ∧ d ∣ z := by
  have first : N+1 ∈ divisorWindowSet 2 N :=
    mem_set.mpr ⟨by omega, by nlinarith, N+1, by omega, by omega, dvd_refl _⟩
  obtain ⟨a,b,h,au,ub⟩ := bracket first (last_hit hn) lo hi
  have g := gap a b h ((Nat.mul_le_mul_right _ au.le).trans cut)
  obtain ⟨d, dl, dr, dv⟩ := (mem_set.mp h.2.1).2.2
  exact ⟨b,d,ub,by omega,dl,dr,dv⟩

-- The complementary parameter N is large enough to put two cuts
-- strictly inside its shortened square range.
private lemma geometry {t M W N : ℕ} (tp : 2 ≤ t) (mp : 1 ≤ M)
    (room : 64*M*t^2 ≤ W) (defN : N = W/(2*t)) :
    32*M*t ≤ N ∧ N+1 < W ∧ 8*M*W ≤ N^2 := by
  have large : 32*M*t ≤ N := by
    rw [defN, Nat.le_div_iff_mul_le (by omega)]
    exact le_trans (le_of_eq (by ring)) room
  have tn : 32*t ≤ N := (Nat.mul_le_mul_right t (show 32 ≤ 32*M by omega)).trans large
  have floor : N*(2*t) ≤ W := by rw [defN]; exact Nat.div_mul_le_self _ _
  have ceil : W < 2*t*(N+1) := by rw [defN]; exact Nat.lt_mul_div_succ _ (by omega)
  have nw : N+1 < W := by nlinarith
  refine ⟨large, nw, ?_⟩
  have small : W ≤ 4*t*N := by nlinarith
  calc
    8*M*W ≤ 8*M*(4*t*N) := Nat.mul_le_mul_left _ small
    _ = 32*M*t*N := by ring
    _ ≤ N*N := Nat.mul_le_mul_right _ large
    _ = N^2 := by ring

private lemma make_room {Q R M n x t W : ℕ}
    (hp : 0 < Q) (rp : 0 < R) (size : 192*R*M ≤ Q)
    (h : n^2 < x*R) (tn : Q*t ≤ n) (aw : x < 3*Q*W) :
    64*M*t^2 ≤ W := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3*Q*R by positivity)
  calc
    64*M*t^2*(3*Q*R) = 192*R*M*(Q*t^2) := by ring
    _ ≤ Q*(Q*t^2) := Nat.mul_le_mul_right _ size
    _ = (Q*t)^2 := by ring
    _ ≤ n^2 := Nat.pow_le_pow_left tn 2
    _ ≤ x*R := h.le
    _ ≤ (3*Q*W)*R := Nat.mul_le_mul_right _ aw.le
    _ = _ := by ring

private lemma compressed_hit {B M W N P E t : ℕ}
    (bp : 1 ≤ B) (mp : 1 ≤ M) (tb : 4*B+4 ≤ t)
    (room : 64*M*t^2 ≤ W) (defN : N = W/(2*t))
    (pm : (Nat.log 2 N)^P ≤ M) (cap : (Nat.log 2 N)^E ≤ B)
    (gap : ∀ a b : ℕ, ConsecutiveIn (divisorWindowSet 2 N) a b →
      a*(Nat.log 2 N)^P ≤ N^2 → b-a ≤ (Nat.log 2 N)^E) :
    ∃ z d : ℕ, W ≤ z ∧ z ≤ W+(4*B+3) ∧ t < d ∧ d < 2*t ∧ d ∣ z := by
  obtain ⟨large,nw,short⟩ := geometry (by omega : 2 ≤ t) mp room defN
  have nt : 32*t ≤ N :=
    (Nat.mul_le_mul_right t (show 32 ≤ 32*M by omega)).trans large
  have next (u : ℕ) (l : W ≤ u) (r : u ≤ W+B+1) :
      ∃ z d : ℕ, u ≤ z ∧ z ≤ u+B ∧ N < d ∧ d < 2*N ∧ d ∣ z := by
    have slack : 2*W < N^2 := by nlinarith
    have cut : u*(Nat.log 2 N)^P ≤ N^2 := by
      calc
        _ ≤ 2*W*M := Nat.mul_le_mul (by omega) pm
        _ ≤ 8*M*W := by nlinarith
        _ ≤ N^2 := short
    exact get_next (by omega) (by omega) (by omega) cut cap gap
  obtain ⟨a, p, la, ua, pl, pu, pd⟩ := next W le_rfl (by omega)
  obtain ⟨b, q, lb, ub, ql, qu, qd⟩ := next (a+1) (by omega) (by omega)
  have l : N*(2*t) ≤ W := by rw [defN]; exact Nat.div_mul_le_self _ _
  have r : W < 2*t*(N+1) := by rw [defN]; exact Nat.lt_mul_div_succ _ (by omega)
  exact swap_two_points (by omega) tb l r (by omega) la ua pl pu pd lb ub ql qu qd

private lemma expand_hit {B x n Q t W z d s : ℕ} (bp : 1 ≤ B) (q2 : 2 ≤ Q)
    (power : Q = 2^s) (tn : Q*t ≤ n) (nt : n < Q*(t+1))
    (aw : x < 3*Q*W) (wa : 3*Q*W ≤ x+3*Q)
    (l : W ≤ z) (r : z ≤ W+(4*B+3)) (dl : t < d) (dr : d < 2*t) (dv : d ∣ z) :
    ∃ v f : ℕ, x < v ∧ v ≤ x + 24*Q*B ∧ n < f ∧ f < 2*n ∧ f ∣ v := by
  have dn := dr.trans_le ((Nat.mul_le_mul_right t q2).trans tn)
  have nd := nt.trans_le (Nat.mul_le_mul_left Q dl)
  rw [power] at nd
  obtain ⟨c, cd, cl, cr⟩ := fill_band (by omega) dn nd
  rw [← power] at cd
  refine ⟨3*Q*z, c*d, aw.trans_le (Nat.mul_le_mul_left _ l), ?_,
    cl, cr, mul_dvd_mul cd dv⟩
  calc
    3*Q*z ≤ 3*Q*(W+(4*B+3)) := Nat.mul_le_mul_left _ r
    _ = 3*Q*W+3*Q*(4*B+3) := by ring
    _ ≤ x+3*Q+3*Q*(4*B+3) := Nat.add_le_add_right wa _
    _ ≤ x+24*Q*B := by nlinarith

private lemma late_hit {P E N₀ k n x : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    (lk : 2*k ≤ Nat.log 2 n) (lt : 192 ≤ Nat.log 2 n) (threshold : N₀ ≤ Nat.log 2 n)
    (start : n ≤ x) (stop : x ≤ n^k) (late : n^2 < x*(Nat.log 2 n)^P)
    (gap : ∀ N ≥ N₀, ∀ a b : ℕ, ConsecutiveIn (divisorWindowSet 2 N) a b →
      a*(Nat.log 2 N)^P ≤ N^2 → b-a ≤ (Nat.log 2 N)^E) :
    ∃ v f : ℕ, x < v ∧ v ≤ x + (Nat.log 2 n)^((3*P+1)+(2*E+1)+1) ∧
      n < f ∧ f < 2*n ∧ f ∣ v := by
  let L := Nat.log 2 n
  let R := L^P
  let M := L^(2*P)
  let B := L^(2*E+1)
  let V := L^(3*P+1)
  let s := Nat.log 2 V + 1
  let Q := 2^s
  have lp : 0 < L := by omega
  have rp : 0 < R := pow_pos lp _
  have mp : 0 < M := pow_pos lp _
  have vp : 0 < V := pow_pos lp _
  have lb : L ≤ B := Nat.le_self_pow (by omega) _
  have bp : 1 ≤ B := by omega
  have vq : V < Q := Nat.lt_pow_succ_log_self (by decide : 1 < 2) V
  have qv : Q ≤ 2*V := by
    dsimp only [Q,s]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 vp.ne')
  have qp : 2 ≤ Q := by omega
  have size : 192*R*M ≤ Q := by
    calc
      192*R*M ≤ L*R*M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ lt)
      _ = V := by
        dsimp only [R, M, V]
        rw [mul_assoc, ← pow_add, ← pow_succ', show P+2*P+1 = 3*P+1 by omega]
      _ ≤ Q := vq.le
  have pay : 24*Q*B ≤ L^((3*P+1)+(2*E+1)+1) := by
    calc
      24*Q*B ≤ 24*(2*V)*B := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ qv)
      _ = V*B*48 := by ring
      _ ≤ V*B*L := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by rw [pow_succ, pow_add L (3*P+1)]
  let t := n/Q
  have tn : Q*t ≤ n := Nat.mul_div_le _ _
  have nt : n < Q*(t+1) := Nat.lt_mul_div_succ n (by omega)
  by_cases small : t < 4*B+4
  · have low : n+1 ≤ 24*Q*B := by
      calc
        n+1 ≤ Q*(t+1) := nt
        _ ≤ Q*(24*B) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    refine ⟨(n+1)*(x/(n+1)+1), n+1, Nat.lt_mul_div_succ x (by omega), ?_,
      by omega, by omega, dvd_mul_right _ _⟩
    rw [mul_add, mul_one]
    exact Nat.add_le_add (Nat.mul_div_le _ _) (low.trans pay)
  let W := x/(3*Q)+1
  let N := W/(2*t)
  have aw : x < 3*Q*W := Nat.lt_mul_div_succ x (by positivity)
  have wa : 3*Q*W ≤ x+3*Q := by
    dsimp only [W]
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have room := make_room (by omega) rp size late tn aw
  have defN : N = W/(2*t) := rfl
  have nt' := (geometry (by omega : 2 ≤ t) mp room defN).1
  have nt'' : 32*t ≤ N := (Nat.mul_le_mul_right _ (show 32 ≤ 32*M by omega)).trans nt'
  have n0 : N₀ ≤ N := by omega
  have wx : W ≤ x := Nat.div_lt_self (by omega) (by omega)
  have nx : N ≤ x := (Nat.div_le_self W (2*t)).trans wx
  have nl : Nat.log 2 N ≤ L^2 :=
    (Nat.log_mono_right (nx.trans stop)).trans (log_of_power (by omega) lk)
  have bound (i : ℕ) : (Nat.log 2 N)^i ≤ L^(2*i) := by
    rw [pow_mul L]
    exact Nat.pow_le_pow_left nl i
  have cap : (Nat.log 2 N)^E ≤ B :=
    (bound E).trans (Nat.pow_le_pow_right lp (Nat.le_succ _))
  obtain ⟨z,d,l,r,dl,dr,dv⟩ := compressed_hit bp mp (by omega) room defN
    (bound P) cap (gap N n0)
  obtain ⟨v,f,l',r',rest⟩ := expand_hit bp qp (show Q = 2^s from rfl) tn nt aw wa l r dl dr dv
  exact ⟨v,f,l',r'.trans (Nat.add_le_add_left pay x),rest⟩

/-- Initial part of the square, up to the three-halves scale. -/
def H1 : Prop :=
  ∃ C N : ℕ, ∀ n ≥ N, ∀ x y : ℕ, ConsecutiveIn (divisorWindowSet 2 n) x y →
    x^2 ≤ n^3 → y - x ≤ (Nat.log 2 n)^C

/-- Between the three-halves scale and a log-shortened square.
The amount of shortening may be chosen as part of the proof. -/
def H2 : Prop :=
  ∃ P C N : ℕ, 1 ≤ P ∧ ∀ n ≥ N, ∀ x y : ℕ, ConsecutiveIn (divisorWindowSet 2 n) x y →
    n^3 < x^2 → x*(Nat.log 2 n)^P ≤ n^2 → y - x ≤ (Nat.log 2 n)^C

theorem main : H1 → H2 → OMA.R_Erdos693_erdos_693_R2.H2 := by
  rintro ⟨a,u,A⟩ ⟨P,b,v,pp,B⟩
  let E := max a b
  let N₀ := max 2 (max u v)
  have gap : ∀ N ≥ N₀, ∀ x y : ℕ, ConsecutiveIn (divisorWindowSet 2 N) x y →
      x*(Nat.log 2 N)^P ≤ N^2 → y-x ≤ (Nat.log 2 N)^E := by
    intro N hN x y h cut
    have root : 2 ≤ N := (le_max_left _ _).trans hN
    have lp : 0 < Nat.log 2 N := Nat.log_pos (by decide) root
    rcases le_or_gt (x^2) (N^3) with sm|lg
    · exact (A N (by omega) x y h sm).trans (Nat.pow_le_pow_right lp (le_max_left _ _))
    · exact (B N (by omega) x y h lg cut).trans (Nat.pow_le_pow_right lp (le_max_right _ _))
  refine ⟨(3*P+1)+(2*E+1)+1, ?_⟩
  intro k hk
  refine ⟨2^(192+2*k+N₀), ?_⟩
  intro n big x y h
  have hL := Nat.le_log_of_pow_le (by decide : 1<2) big
  have hn : 2 ≤ n := (show 2 ≤ Nat.log 2 n by omega).trans (Nat.log_le_self 2 _)
  have lg : 192 ≤ Nat.log 2 n := by omega
  have ht : N₀ ≤ Nat.log 2 n := by omega
  have start := (mem_set.mp h.1).1
  have stop := (mem_set.mp h.1).2.1
  by_cases cut : x*(Nat.log 2 n)^P ≤ n^2
  · have h2 : 2 ≤ (Nat.log 2 n)^P := (show 2 ≤ Nat.log 2 n by omega).trans
      (Nat.le_self_pow (by omega) _)
    have sm := (Nat.mul_le_mul_left x h2).trans cut
    have hx : x+1 < n^2 := by omega
    have t := gap n (ht.trans (Nat.log_le_self 2 _)) x y (early_gap hk hn hx h) cut
    exact t.trans (Nat.pow_le_pow_right (by omega) (by omega))
  · obtain ⟨z,f,xz,uz,l,r,dv⟩ := late_hit hn hk (by omega) lg ht start stop (lt_of_not_ge cut) gap
    have yz : y ≤ z := by
      by_contra! zy
      have yu := (mem_set.mp h.2.1).2.1
      exact h.2.2.2 z (mem_set.mpr ⟨by omega,by omega,f,l,r,dv⟩) xz zy
    omega

end OMA.R_Erdos693_erdos_693_R2_H2_R1
