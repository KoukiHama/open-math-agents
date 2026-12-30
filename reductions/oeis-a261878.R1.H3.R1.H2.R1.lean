import OMAReductions.R_oeis_a261878_R1_H3_R1

-- Reduction oeis-a261878.R1.H3.R1.H2.R1 of step oeis-a261878.R1.H3.R1.H2
-- Credit: @KoukiHama

/-!
# A moment sieve for shifted reciprocal powers

Write D for the length difference and t for the shift in the parent
crossing criterion. Reduce the grid by g = gcd(D,t), so D = g a and
t = g b. Equality forces a linear relation in the first moments
modulo a, and a cubic relation in the first three moments modulo a^4.
These are integer tests. The underlying series identities hold exactly
in a ring with a nilpotent variable, and need no analytic remainder.

If g = 1, each exponent gives a unique residue for the shift, and must
itself be coprime to D. For g > 1 the gcd of the exponent with a must
divide g. Both remaining questions ask to exclude ties only after
the integer tests. The tests are necessary and need not be sufficient.
-/

namespace OMA.R_oeis_a261878_R1_H3_R1_H2_R1
open Finset OMA.S_oeis_a261878

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bda752bb9ec07c5149add5e493011a571ee627a5/reductions/oeis-a261878.R1.H3.R1.lean#L21-L29
-- Credit: @KoukiHama
private lemma pos_term {a b i : ℕ} (h : b < a) (hi : 1 ≤ i) :
    b < a*i := h.trans_le (Nat.le_mul_of_pos_right a hi)

private lemma residue {a b i : ℕ} (h : b < a) (hi : 1 ≤ i) :
    a*i-b ≡ a-b [MOD a] := by
  apply Nat.ModEq.add_right_cancel (Nat.ModEq.refl b)
  rw [Nat.sub_add_cancel (pos_term h hi).le, Nat.sub_add_cancel h.le]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right a i)).trans
    (Nat.modEq_zero_iff_dvd.mpr (dvd_refl a)).symm

-- Keep rational cross-multiplication and modular arithmetic separate.
-- If each denominator turns its local weight into the same constant c,
-- equality of rational sums implies equality of the weights modulo a^q.
private lemma lift_block {a b m q : ℕ} (h : b < a) (cop : Nat.Coprime a b)
    (P : ℕ → ZMod (a^q)) (c : ZMod (a^q))
    (step : ∀ i : ℕ, 1 ≤ i → ((a : ZMod (a^q)) * i - b)^m * P i = c)
    (T : Finset ℕ) (pos : ∀ i ∈ T, 1 ≤ i) :
    ∃ d n : ℕ, Nat.Coprime a d ∧
      (d : ℚ) * (∑ i ∈ T, (1 : ℚ) / ((a : ℚ) * i - b)^m) = n ∧
      (n : ZMod (a^q)) * c = d * ∑ i ∈ T, P i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1,0, by simp, by simp, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨d,n,cd,en,pn⟩ := ih (fun j hj => pos j (mem_insert_of_mem hj))
    have ip := pos i (mem_insert_self i T)
    have pi' := pos_term h ip
    have ci : Nat.Coprime a (a*i-b) := by
      rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, (residue h ip).gcd_eq]
      exact ((Nat.coprime_self_sub_right h.le).mpr cop).symm
    let e := (a*i-b)^m
    have ep : 0 < e := pow_pos (Nat.sub_pos_of_lt pi') _
    refine ⟨d*e, d+n*e, cd.mul_right (ci.pow_right m), ?_, ?_⟩
    · have cast : (e : ℚ) = ((a : ℚ) * i - b)^m := by
        simp only [e, Nat.cast_pow, Nat.cast_sub pi'.le, Nat.cast_mul]
      have ne : (e : ℚ) ≠ 0 := by exact_mod_cast ep.ne'
      rw [Finset.sum_insert hi, ← cast, Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
        mul_add, mul_assoc, mul_one_div_cancel ne, mul_one]
      rw [mul_comm (d : ℚ) (e : ℚ), mul_assoc, en, mul_comm (e : ℚ)]
    · have ei : (e : ZMod (a^q)) * P i = c := by
        unfold e
        rw [Nat.cast_pow, Nat.cast_sub pi'.le, Nat.cast_mul]
        exact step i ip
      rw [sum_insert hi, Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
      linear_combination -(d : ZMod (a^q)) * ei + (e : ZMod (a^q)) * pn

private lemma transport {a b m q u v w z : ℕ} (h : b < a) (cop : Nat.Coprime a b)
    (hu : 1 ≤ u) (hw : 1 ≤ w) (eq : S a b m u v = S a b m w z)
    (P : ℕ → ZMod (a^q)) (c : ZMod (a^q))
    (step : ∀ i : ℕ, 1 ≤ i → ((a : ZMod (a^q)) * i - b)^m * P i = c) :
    ∑ i ∈ Icc u v, P i = ∑ i ∈ Icc w z, P i := by
  obtain ⟨d,n,cd,en,pn⟩ := lift_block h cop P c step (Icc u v)
    (fun i hi => hu.trans (mem_Icc.mp hi).1)
  obtain ⟨e,k,ce,ek,pk⟩ := lift_block h cop P c step (Icc w z)
    (fun i hi => hw.trans (mem_Icc.mp hi).1)
  have cross : n * e = k * d := by
    have eq' : (n : ℚ) * e = (k : ℚ) * d := by
      change (d : ℚ) * S a b m u v = n at en
      change (e : ℚ) * S a b m w z = k at ek
      rw [← en, ← ek, eq]
      ring
    exact_mod_cast eq'
  have cross' : (n : ZMod (a^q)) * e = (k : ZMod (a^q)) * d := by
    simpa only [Nat.cast_mul] using congrArg (fun r : ℕ => (r : ZMod (a^q))) cross
  have unit := (ZMod.isUnit_iff_coprime (d*e) (a^q)).mpr
    ((cd.mul_right ce).symm.pow_right q)
  apply unit.mul_left_cancel
  rw [Nat.cast_mul]
  linear_combination -(e : ZMod (a^q)) * pn + (d : ZMod (a^q)) * pk + c * cross'

-- Two identities in rings with a nilpotent variable.
private lemma lin_series {R : Type} [CommRing R] (b x : R)
    (nil : x^2 = 0) (m : ℕ) :
    (x-b)^m * (b + m*x) = (-b)^m * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    have H : (x-b) * (b + ((m+1 : ℕ) : R)*x) = -b * (b + m*x) := by
      rw [Nat.cast_add, Nat.cast_one]
      linear_combination (m+1 : R) * nil
    rw [pow_succ (x-b) m, pow_succ (-b) m, mul_assoc, H, mul_left_comm, ih]
    ring

set_option maxHeartbeats 600000 in
private lemma cubic_series {R : Type} [CommRing R] (b x : R)
    (nil : x^4 = 0) (m : ℕ) :
    (x-b)^m * (b^3 + m*x*b^2 + ((m+1).choose 2 : R)*x^2*b +
      ((m+2).choose 3 : R)*x^3) = (-b)^m * b^3 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have p2 : (m+1+1).choose 2 = m+1 + (m+1).choose 2 := by
      simpa only [Nat.choose_one_right] using Nat.choose_succ_succ (m+1) 1
    have p3 : (m+1+2).choose 3 = (m+2).choose 2 + (m+2).choose 3 :=
      Nat.choose_succ_succ (m+2) 2
    have H : (x-b) * (b^3 + ((m+1 : ℕ) : R)*x*b^2 + ((m+1+1).choose 2 : R)*x^2*b +
          ((m+1+2).choose 3 : R)*x^3) =
        -b * (b^3 + (m : R)*x*b^2 + ((m+1).choose 2 : R)*x^2*b +
          ((m+2).choose 3 : R)*x^3) := by
      rw [p3, p2]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination ((m : R) + 1 + ((m+1).choose 2 : R) +
        ((m+2).choose 3 : R)) * nil
    rw [pow_succ (x-b) m, pow_succ (-b) m, mul_assoc, H, mul_left_comm, ih]
    ring

private lemma first_test {a b m u v w z g : ℕ}
    (h : b < a) (cop : Nat.Coprime a b) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (balance : z+1-w = (v+1-u) + a*g)
    (eq : S a b m u v = S a b m w z) :
    m*(∑ i ∈ Icc u v, i) ≡ g*b + m*(∑ i ∈ Icc w z, i) [MOD a] := by
  have e := transport (q := 2) h cop hu hw eq
    (fun i => (b : ZMod (a^2)) + m * ((a : ZMod (a^2)) * i))
    ((-(b : ZMod (a^2)))^m * b) (by
      intro i _
      apply lin_series
      rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul])
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.card_Icc, ← mul_sum] at e
  have A : (v+1-u)*b + m*(a*(∑ i ∈ Icc u v, i)) ≡
      (z+1-w)*b + m*(a*(∑ i ∈ Icc w z, i)) [MOD a^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    exact e
  rw [balance, sq] at A
  apply Nat.ModEq.mul_left_cancel' (show a ≠ 0 by omega)
  apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl ((v+1-u)*b))
  convert A using 1 <;> ring

private lemma third_test {a b m u v w z : ℕ}
    (h : b < a) (cop : Nat.Coprime a b) (hu : 1 ≤ u) (hw : 1 ≤ w)
    (eq : S a b m u v = S a b m w z) :
    let F := fun i : ℕ => b^3 + m*(a*i)*b^2 +
       (m+1).choose 2 * (a*i)^2 * b + (m+2).choose 3 * (a*i)^3
    (∑ i ∈ Icc u v, F i) ≡ ∑ i ∈ Icc w z, F i [MOD a^4] := by
  intro F
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_sum, Nat.cast_sum]
  apply transport h cop hu hw eq (fun i => (F i : ZMod (a^4))) ((-(b : ZMod (a^4)))^m * b^3)
  intro i _
  simp only [F, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  apply cubic_series
  rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bda752bb9ec07c5149add5e493011a571ee627a5/reductions/oeis-a261878.R1.H3.R1.lean#L159-L205
-- Credit: @KoukiHama
private lemma posQ {a b i : ℕ} (h : b < a) (hi : 1 ≤ i) :
    0 < (a : ℚ) * i - b := sub_pos.mpr (by exact_mod_cast pos_term h hi)


private lemma crosses_once {a b u v w z k m : ℕ} (h : b < a) (hu : 1 ≤ u)
    (uv : u ≤ v) (vw : v < w) (wz : w ≤ z) (lt : k < m)
    (hle : S a b k w z ≤ S a b k u v) : S a b m w z < S a b m u v := by
  let D := fun i : ℕ => (a : ℚ)*i-b
  have V : 0 < D v := posQ h (hu.trans uv)
  have W : 0 < D w := posQ h (by omega)
  have mono (i j : ℕ) (l : i ≤ j) : D i ≤ D j :=
    sub_le_sub (mul_le_mul_of_nonneg_left (by exact_mod_cast l) (by positivity)) le_rfl
  have gap : D v < D w := by
    have ap : 0 < (a : ℚ) := by exact_mod_cast (show 0 < a by omega)
    have d : (v : ℚ) < w := by exact_mod_cast vw
    dsimp only [D]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left d ap) _
  have right : 0 < S a b k w z := by
    apply Finset.sum_pos
    · intro i hi
      exact one_div_pos.mpr (pow_pos (posQ h (show 1 ≤ i from
        (show 1 ≤ w by omega).trans (mem_Icc.mp hi).1)) _)
    · exact ⟨w, mem_Icc.mpr ⟨le_rfl, wz⟩⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le lt.le
  have pn : 0 < n := by omega
  subst m
  have frac (x y : ℚ) : 1 / (x*y) = 1/x/y := by simp [div_eq_mul_inv, mul_comm]
  calc
    S a b (k+n) w z ≤ S a b k w z / D w ^ n := by
      unfold S
      rw [Finset.sum_div]
      apply sum_le_sum
      intro i hi
      have ip := W.trans_le (mono w i (mem_Icc.mp hi).1)
      change 1 / D i ^ (k+n) ≤ 1 / D i ^ k / D w ^ n
      rw [pow_add, frac]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos W n)
        (pow_le_pow_left₀ W.le (mono w i (mem_Icc.mp hi).1) _)
    _ < S a b k w z / D v ^ n :=
      div_lt_div_of_pos_left right (pow_pos V n) (pow_lt_pow_left₀ gap V.le pn.ne')
    _ ≤ S a b k u v / D v ^ n := div_le_div_of_nonneg_right hle (pow_pos V n).le
    _ ≤ S a b (k+n) u v := by
      unfold S
      rw [Finset.sum_div]
      apply sum_le_sum
      intro i hi
      have ip : 0 < D i := posQ h (hu.trans (mem_Icc.mp hi).1)
      change 1 / D i ^ k / D v ^ n ≤ 1 / D i ^ (k+n)
      rw [pow_add, frac]
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos ip n)
        (pow_le_pow_left₀ ip.le (mono i v (mem_Icc.mp hi).2) _)


private lemma at_crossing {a b u v w z N : ℕ}
    (h : b < a) (hu : 1 ≤ u) (uv : u ≤ v) (vw : v < w) (wz : w ≤ z) :
    let B := (range N).filter (fun j => S a b j u v < S a b j w z)
    B.card < N → S a b B.card w z ≤ S a b B.card u v := by
  intro B hN
  by_contra! bad
  have sub : range (B.card + 1) ⊆ B := by
    intro j hj
    have hj' := mem_range.mp hj
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rcases (show j ≤ B.card by omega).eq_or_lt with rfl | lt
    · exact bad
    · by_contra! opp
      exact (crosses_once h hu uv vw wz lt opp).not_ge bad.le
  have C := card_le_card sub
  rw [card_range] at C
  omega

private lemma remove_scale {a b m u v w z g : ℕ} (gp : 0 < g)
    (eq : S (g*a) (g*b) m u v = S (g*a) (g*b) m w z) :
    S a b m u v = S a b m w z := by
  have scale (l r) : S (g*a) (g*b) m l r = S a b m l r / (g : ℚ)^m := by
    unfold S
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.cast_mul, Nat.cast_mul, mul_assoc, ← mul_sub, mul_pow]
    simp [div_eq_mul_inv, mul_comm]
  rw [scale, scale] at eq
  exact (div_left_inj' (by positivity : (g : ℚ)^m ≠ 0)).mp eq

private lemma forced_residue {a b x y : ℕ} (h : b < a) (e : x ≡ b + y [MOD a]) :
    (a + x - y % a) % a = b := by
  have ap : 0 < a := Nat.zero_lt_of_lt h
  have yi := Nat.mod_lt y ap
  apply Nat.ModEq.eq_of_lt_of_lt _ (Nat.mod_lt _ ap) h
  refine (Nat.mod_modEq _ a).trans ?_
  apply Nat.ModEq.add_right_cancel (Nat.mod_modEq y a)
  rw [Nat.sub_add_cancel (by omega : y % a ≤ a + x)]
  have ax : a+x ≡ x [MOD a] := by
    simp [Nat.ModEq]
  exact ax.trans e

private lemma exponent_test {a b m g x y : ℕ} (cop : Nat.Coprime a b)
    (e : m*x ≡ g*b + m*y [MOD a]) : Nat.gcd m a ∣ g := by
  have ma := Nat.gcd_dvd_left m a
  have aa := Nat.gcd_dvd_right m a
  have f := (e.dvd_iff aa).mp (dvd_mul_of_dvd_left ma x)
  exact (cop.of_dvd_left aa).dvd_of_dvd_mul_right
    ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_left ma y)).mpr f)

/-- For a primitive shift each eligible exponent has only one candidate.
The expression for b uses an extra D so natural subtraction is exact. -/
def H1 : Prop :=
  ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z → v+1-u < z+1-w →
    let L := v+1-u
    let D := z+1-w-L
    let N := (v*D-1)/(L*(w-v))+1
    ∀ m : ℕ, 2 ≤ m → m < N → Nat.Coprime m D →
      let b := (D + m*(∑ i ∈ Icc u v, i) - (m*(∑ i ∈ Icc w z, i))%D)%D
      let F := fun i : ℕ => b^3 + m*(D*i)*b^2 +
       (m+1).choose 2 * (D*i)^2 * b + (m+2).choose 3 * (D*i)^3
      0 < b → Nat.Coprime D b →
      ((range N).filter (fun j => S D b j u v < S D b j w z)).card = m →
      (∑ i ∈ Icc u v, F i) ≡ ∑ i ∈ Icc w z, F i [MOD D^4] →
      S D b m u v ≠ S D b m w z

/-- In the remaining case the stride is a proper divisor. We test
both the linear and the cubic congruence at the reduced stride. -/
def H2 : Prop :=
  ∀ u v w z : ℕ, 1 ≤ u → u ≤ v → v < w → w ≤ z → v+1-u < z+1-w →
    let L := v+1-u
    let D := z+1-w-L
    let N := (v*D-1)/(L*(w-v))+1
    ∀ a b g : ℕ, 1 < g → a*g = D → 0 < b → b < a → Nat.Coprime a b →
      let k := ((range N).filter (fun j => S D (g*b) j u v < S D (g*b) j w z)).card
      let F := fun i : ℕ => b^3 + k*(a*i)*b^2 +
       (k+1).choose 2 * (a*i)^2 * b + (k+2).choose 3 * (a*i)^3
      2 ≤ k → k < N → Nat.gcd k a ∣ g →
      k*(∑ i ∈ Icc u v, i) ≡ g*b + k*(∑ i ∈ Icc w z, i) [MOD a] →
      (∑ i ∈ Icc u v, F i) ≡ ∑ i ∈ Icc w z, F i [MOD a^4] →
      S a b k u v ≠ S a b k w z

theorem main : H1 → H2 → OMA.R_oeis_a261878_R1_H3_R1.H2 := by
  intro hp hi u v w z hu uv vw wz lengths L D N t tp td k km kn
  have hw : 1 ≤ w := by omega
  have rev := at_crossing (N := N) td hu uv vw wz kn
  refine lt_of_le_of_ne rev (fun e => ?_)
  have tie : S D t k u v = S D t k w z := e.symm
  have R : z+1-w = L+D := by dsimp only [D, L]; omega
  by_cases primitive : Nat.Coprime D t
  · have f := first_test (g := 1) td primitive hu hw
      (show z+1-w = v+1-u + D*1 by rw [mul_one]; exact R) tie
    have mc : Nat.Coprime k D := Nat.dvd_one.mp (exponent_test primitive f)
    rw [one_mul] at f
    have bt := forced_residue td f
    have claim := hp u v w z hu uv vw wz lengths k km kn mc
    dsimp only at claim
    rw [bt] at claim
    exact claim tp primitive rfl (third_test td primitive hu hw tie) tie
  · let g := Nat.gcd D t
    let a := D / g
    let b := t / g
    have gp : 0 < g := Nat.gcd_pos_of_pos_right D tp
    have big : 1 < g := by
      have : g ≠ 1 := primitive
      omega
    have ag : a*g = D := Nat.div_mul_cancel (Nat.gcd_dvd_left D t)
    have ga : g*a = D := (mul_comm g a).trans ag
    have gb : g*b = t := (mul_comm g b).trans (Nat.div_mul_cancel (Nat.gcd_dvd_right D t))
    have bp : 0 < b := Nat.pos_of_ne_zero (fun eb => by rw [eb, mul_zero] at gb; omega)
    have small : b < a := lt_of_mul_lt_mul_left (by rw [gb,ga]; exact td : g*b < g*a)
      (Nat.zero_le _)
    have cop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd gp
    have B : S a b k u v = S a b k w z := remove_scale gp (by rw [ga,gb]; exact tie)
    have f := first_test (g := g) small cop hu hw
      (show z+1-w = v+1-u + a*g by rw [ag]; exact R) B
    have claim := hi u v w z hu uv vw wz lengths a b g big ag bp small cop
    dsimp only at claim
    have gd := exponent_test cop f
    rw [gb] at claim f
    exact claim km kn gd f (third_test small cop hu hw B) B

end OMA.R_oeis_a261878_R1_H3_R1_H2_R1
