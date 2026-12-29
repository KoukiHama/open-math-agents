import OMAReductions.R_oeis_a396363_R2

-- Reduction oeis-a396363.R2.H2.R1 of step oeis-a396363.R2.H2
-- Credit: @KoukiHama

/-!
# A Fourier criterion for an earlier matching suffix

For Charles L. Hohn's OEIS A396363, the interior case needs a match
strictly before 4^(k-1). We certify 101 through 120 by direct witnesses.
For larger k use m = W(3) + 3^k h, where W is a binary word read from
the low end and h runs from 1 to Q. The quotient formulation also
appears in the sibling reduction by @para1lel (PR #288386), crediting
@PythonProgrammer77 and @wzwzwz9394.

Here we factor the full sum over words by orthogonality. A dyadic window
kills a complete subgroup of nontrivial frequencies. It suffices to
bound two signed sums of the remaining products, separating even and odd
frequencies. The bounds are on norms *after* summation. They are open
estimates. No assumption about the particular base 3,4 match is needed.
-/

namespace OMA.R_oeis_a396363_R2_H2_R1

open OMA.S_oeis_a396363 Finset AddChar

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/oeis-a396363.R2.H1.R1.lean#L126-L160 (via LTS Wiki)
-- Adapted from @para1lel with the smaller upper bound for the interior interval.
lemma before_lower_edge {k h : ℕ} {w : List ℕ} (hw : w.length = k)
    (valid : ∀ x ∈ w, x < 2) (pos : 1 ≤ h) (small : 3^k * (h+1) ≤ 4^(k-1))
    (eq : ((Nat.ofDigits (3 : ℕ) w : ℕ) : ZMod (2^k)) + 3^k * h = (Nat.ofDigits (2 : ℕ) w : ℕ)) :
    ∃ m : ℕ, 0 < m ∧ m < 4^(k-1) ∧ SharesDigits m 2 3 k := by
  let m := Nat.ofDigits 3 w + 3^k * h
  have v3 : ∀ x ∈ w, x < 3 := fun x hx => (valid x hx).trans (by decide)
  have bd3 := Nat.ofDigits_lt_base_pow_length (by decide) v3
  have bd2 := Nat.ofDigits_lt_base_pow_length (by decide) valid
  rw [hw] at bd3 bd2
  have big : 3^k ≤ m := by
    exact le_trans (Nat.le_mul_of_pos_right _ pos) (Nat.le_add_left _ _)
  have get (b : ℕ) (hb : 1 < b) (le : b ≤ 3) (v : ∀ x ∈ w, x < b)
      (rem : m % b^k = Nat.ofDigits b w) :
      k ≤ (Nat.digits b m).length ∧ (Nat.digits b m).take k = w := by
    have len : k ≤ (Nat.digits b m).length := by
      have t := (Nat.lt_digits_length_iff hb m).mpr
        (((Nat.pow_le_pow_left le k).trans big) : b^k ≤ m)
      omega
    refine ⟨len,Nat.injOn_ofDigits hb k ?_ ⟨hw,v⟩ ?_⟩
    · exact ⟨by simp [List.length_take,Nat.min_eq_left len],
        fun x hx => Nat.digits_lt_base hb (List.mem_of_mem_take hx)⟩
    · exact (Nat.self_mod_pow_eq_ofDigits_take _ _ hb).symm.trans rem
  have eq2 : m ≡ Nat.ofDigits 2 w [MOD 2^k] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    dsimp [m]
    push_cast at eq ⊢
    exact eq
  obtain ⟨l2,h2⟩ := get 2 (by decide) (by decide) valid (Eq.trans eq2 (Nat.mod_eq_of_lt bd2))
  obtain ⟨l3,h3⟩ := get 3 (by decide) le_rfl v3 (by
    dsimp [m]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bd3])
  refine ⟨m,lt_of_lt_of_le (by positivity) big,?_,by decide,by decide,l2,l3,h2.trans h3.symm⟩
  dsimp [m]
  rw [Nat.mul_add, Nat.mul_one] at small
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/afa4d8f4f4f6551a1ccf86150851100b48b6bc97/reductions/oeis-a396363.R2.H1.R1.lean#L226-L303 (via LTS Wiki)
-- Adapted from @para1lel with the smaller upper bound for the interior interval.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 2400000 in
lemma interval (k : ℕ) (lo : 101 ≤ k) (hi : k ≤ 120) :
    ∃ m : ℕ, 0 < m ∧ m < 4^(k-1) ∧ SharesDigits m 2 3 k := by
  let ws : List ℕ := [
    1010078240586282490330588436295262786633583793351614062109580,
    3909061818510005726313975066049275418790209485243626143797660,
    3909061818510005726313975066049275418790209485243626143797660,
    3909061818510005726313975066049275418790209485243626143797660,
    3909061818510005726313975066049275418790209485243626143797660,
    70928499310835240287897294516599550963963837659676984654007976,
    4760630751685478219521109054639976080930321759693223193222661604,
    4760630751685478219521109054639976080930321759693223193222661604,
    17317414048205786077110970235915986985836669190722287010817794464,
    17317414048205786077110970235915986985836669190722287010817794464,
    424526311124873502211092782610291214840190683402614536524089328428,
    424526311124873502211092782610291214840190683402614536524089328428,
    424526311124873502211092782610291214840190683402614536524089328428,
    424526311124873502211092782610291214840190683402614536524089328428,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596,
    208903022192996965839344699319507869430135489256980894443924136904596]
  let test := fun i : ℕ =>
    let n := ws[i]?.getD 0
    let j := 101+i
    decide (0 < n ∧ n < 4^(j-1) ∧ j ≤ (Nat.digits 2 n).length ∧
      j ≤ (Nat.digits 3 n).length ∧ (Nat.digits 2 n).take j = (Nat.digits 3 n).take j)
  have all : (List.range 20).all test = true := by
    unfold test ws
    decide +kernel
  have passed := List.all_eq_true.mp all (k-101) (List.mem_range.mpr (by omega))
  dsimp only [test] at passed
  rw [show 101+(k-101) = k by omega] at passed
  obtain ⟨p,b,l,u,h⟩ := of_decide_eq_true passed
  exact ⟨_,p,b,by decide,by decide,l,u,h⟩

/-- A dyadic interval of positive quotients fits strictly below the lower endpoint. -/
lemma scale_bound (k : ℕ) (hk : 121 ≤ k) :
    3^k * (2^(2 * (k/5) - 3) + 1) ≤ 4^(k-1) := by
  have base (d r : ℕ) : 3^(5*d+r) * 2^(2*d) ≤ 4^(5*d+r) := by
    rw [pow_add, pow_add, pow_mul, pow_mul, pow_mul, mul_right_comm]
    exact Nat.mul_le_mul (by rw [← mul_pow]; exact Nat.pow_le_pow_left (by decide) d)
      (Nat.pow_le_pow_left (by decide) r)
  have p := base (k/5) (k%5)
  rw [show 5 * (k/5) + k%5 = k by omega] at p
  have q : 1 ≤ 2^(2*(k/5)-3) := Nat.one_le_pow _ _ (by decide)
  have r : 4 * (2^(2*(k/5)-3) + 1) ≤ 2^(2*(k/5)) := by
    calc
      _ ≤ 2^3 * 2^(2*(k/5)-3) := by omega
      _ = _ := by rw [←pow_add, show 3+(2*(k/5)-3)=2*(k/5) by omega]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 4)
  rw [mul_left_comm, ←pow_succ', show k-1+1=k by omega]
  exact (Nat.mul_le_mul_left _ r).trans p

/-- The complete geometric progression kills all nonzero characters of order dividing Q. -/
lemma quotient_zero {k Q : ℕ} (j : ZMod (2^k)) (hj : j ≠ 0) (hQ : (Q : ZMod (2^k)) * j = 0) :
    (∑ a ∈ range Q, ZMod.stdAddChar (j * (3^k * ((a : ZMod (2^k)) + 1)))) = 0 := by
  let x := (3 : ZMod (2^k)) ^ k * j
  have hx : x ≠ 0 := by
    have unit : IsUnit (3 : ZMod (2^k)) := by
      simpa using (ZMod.isUnit_iff_coprime 3 (2^k)).mpr
        ((by decide : Nat.Coprime 3 2).pow_right k)
    exact mt (unit.pow k).mul_right_eq_zero.mp hj
  have hv : ZMod.stdAddChar x ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := 2^k)).map_zero_eq_one]
    exact fun h => hx (ZMod.injective_stdAddChar h)
  have hz : ZMod.stdAddChar x ^ Q = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul]
    unfold x
    rw [mul_left_comm, hQ, mul_zero, AddChar.map_zero_eq_one]
  have hs : (∑ a ∈ range Q, ZMod.stdAddChar x ^ a) = 0 := by
    apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hv)
    rw [geom_sum_mul, hz, sub_self]
  have step (a : ℕ) : ZMod.stdAddChar (j * (3^k * ((a : ZMod (2^k)) + 1))) =
      ZMod.stdAddChar x ^ a * ZMod.stdAddChar x := by
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, nsmul_eq_mul]
    unfold x
    congr 1
    ring
  simp_rw [step, ← Finset.sum_mul, hs, zero_mul]

/-- If no binary word cancels x, the corresponding Fourier coefficient sum is zero.
Peel off the most significant bit, using additive orthogonality for the empty word. -/
lemma no_word {N : ℕ} [NeZero N] (l : ℕ) (x : ZMod N)
    (bad : ∀ w : List ℕ, w.length = l → (∀ d ∈ w, d < 2) →
      x + ((Nat.ofDigits (3 : ℕ) w : ℕ) : ZMod N) - (Nat.ofDigits (2 : ℕ) w : ℕ) ≠ 0) :
    (∑ j : ZMod N, ZMod.stdAddChar (j * x) *
      ∏ i ∈ range l, (1 + ZMod.stdAddChar (j * (3^i - 2^i)))) = 0 := by
  induction l generalizing x with
  | zero =>
    have hx : x ≠ 0 := by simpa using bad [] rfl (by simp)
    simp only [range_zero, prod_empty, mul_one]
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), if_neg hx, Nat.cast_zero]
  | succ l ih =>
    have z := ih x (by
      intro w hw hd h
      apply bad (w ++ [0]) (by simp [hw]) (by
        intro d hmem
        rcases List.mem_append.mp hmem with h' | h'
        · exact hd d h'
        · rw [List.mem_singleton.mp h']
          decide)
      rw [Nat.ofDigits_append_zero, Nat.ofDigits_append_zero]
      exact h)
    have o := ih (x + (3^l - 2^l)) (by
      intro w hw hd h
      apply bad (w ++ [1]) (by simp [hw]) (by
        intro d hmem
        rcases List.mem_append.mp hmem with h' | h'
        · exact hd d h'
        · rw [List.mem_singleton.mp h']
          decide)
      rw [Nat.ofDigits_append, Nat.ofDigits_append, hw]
      simp only [Nat.ofDigits_singleton, mul_one, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      convert h using 1
      ring)
    have zo := congrArg₂ (· + ·) z o
    rw [add_zero] at zo
    rw [← zo, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [prod_range_succ, mul_add j x, AddChar.map_add_eq_mul]
    ring

lemma no_lift {k Q : ℕ}
    (bad : ∀ a ∈ range Q, ∀ w : List ℕ, w.length = k → (∀ d ∈ w, d < 2) →
      3^k * ((a : ZMod (2^k))+1) + ((Nat.ofDigits (3 : ℕ) w : ℕ) : ZMod (2^k)) -
        (Nat.ofDigits (2 : ℕ) w : ℕ) ≠ 0) :
    (∑ j : ZMod (2^k), (∑ a ∈ range Q, ZMod.stdAddChar (j * (3^k * ((a : ZMod (2^k))+1)))) *
      ∏ i ∈ range k, (1 + ZMod.stdAddChar (j * (3^i - 2^i)))) = 0 := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun a ha => no_word k _ (bad a ha)

/-- A split signed estimate suffices. Any nonzero mode killed by Q contributes
nothing. On the others split by parity, which separates the primitive characters. -/
lemma split_sum {k Q : ℕ} (F : ZMod (2^k) → ℂ)
    (atZero : F 0 = (Q : ℂ) * 2^k)
    (kill : ∀ j, j ≠ 0 → (Q : ZMod (2^k)) * j = 0 → F j = 0)
    (ev : 2 * ‖∑ j ∈ (univ.filter fun j : ZMod (2^k) => (Q : ZMod (2^k)) * j ≠ 0)
      with j.val % 2 = 0, F j‖ < (Q : ℝ) * 2^k)
    (od : 2 * ‖∑ j ∈ (univ.filter fun j : ZMod (2^k) => (Q : ZMod (2^k)) * j ≠ 0)
      with ¬ j.val % 2 = 0, F j‖ < (Q : ℝ) * 2^k) :
    (∑ j, F j) ≠ 0 := by
  let s := univ.filter fun j : ZMod (2^k) => (Q : ZMod (2^k)) * j ≠ 0
  have cut : (∑ j ∈ s, F j) = ∑ j ∈ univ.erase 0, F j := by
    apply Finset.sum_subset
    · intro j hj
      have h := (mem_filter.mp hj).2
      exact mem_erase.mpr ⟨fun e => h (by rw [e, mul_zero]), mem_univ _⟩
    · intro j hj h
      apply kill j (mem_erase.mp hj).1
      by_contra hn
      exact h (mem_filter.mpr ⟨mem_univ _, hn⟩)
  let E := ∑ j ∈ s with j.val % 2 = 0, F j
  let O := ∑ j ∈ s with ¬ j.val % 2 = 0, F j
  have split : E + O = ∑ j ∈ s, F j :=
    Finset.sum_filter_add_sum_filter_not s (fun j => j.val % 2 = 0) F
  intro H
  rw [← Finset.add_sum_erase univ F (mem_univ 0), ← cut, ← split, atZero] at H
  have lower := congrArg norm (eq_neg_of_add_eq_zero_left H)
  rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat, norm_neg] at lower
  change 2 * ‖E‖ < _ at ev
  change 2 * ‖O‖ < _ at od
  linarith [norm_add_le E O]

/-- Control the contribution of the nonprimitive modes left after geometric cancellation. -/
def H1 : Prop := ∀ k : ℕ, 121 ≤ k →
  let Q : ℕ := 2^(2 * (k/5) - 3)
  let S := univ.filter fun j : ZMod (2^k) => (Q : ZMod (2^k)) * j ≠ 0
  let F := fun j : ZMod (2^k) =>
    (∑ a ∈ range Q, ZMod.stdAddChar (j * (3^k * ((a : ZMod (2^k))+1)))) *
    ∏ i ∈ range k, (1 + ZMod.stdAddChar (j * (3^i - 2^i)))
  2 * ‖∑ j ∈ S with j.val % 2 = 0, F j‖ < (Q : ℝ) * 2^k

/-- Control the primitive modes, which measure the imbalance between the two lifts. -/
def H2 : Prop := ∀ k : ℕ, 121 ≤ k →
  let Q : ℕ := 2^(2 * (k/5) - 3)
  let S := univ.filter fun j : ZMod (2^k) => (Q : ZMod (2^k)) * j ≠ 0
  let F := fun j : ZMod (2^k) =>
    (∑ a ∈ range Q, ZMod.stdAddChar (j * (3^k * ((a : ZMod (2^k))+1)))) *
    ∏ i ∈ range k, (1 + ZMod.stdAddChar (j * (3^i - 2^i)))
  2 * ‖∑ j ∈ S with ¬ j.val % 2 = 0, F j‖ < (Q : ℝ) * 2^k

theorem main : H1 → H2 → OMA.R_oeis_a396363_R2.H2 := by
  intro even odd k n hk lower _ _
  suffices ∃ m : ℕ, 0 < m ∧ m < 4^(k-1) ∧ SharesDigits m 2 3 k by
    obtain ⟨m,hp,hm,hs⟩ := this
    exact ⟨m,2,3,hp,hm.trans_le lower,hs⟩
  rcases le_or_gt k 120 with hs | hs
  · exact interval k hk hs
  let Q : ℕ := 2^(2 * (k/5) - 3)
  let F := fun j : ZMod (2^k) =>
    (∑ a ∈ range Q, ZMod.stdAddChar (j * (3^k * ((a : ZMod (2^k))+1)))) *
    ∏ i ∈ range k, (1 + ZMod.stdAddChar (j * (3^i - 2^i)))
  have atZero : F 0 = (Q : ℂ) * 2^k := by
    simp only [F, zero_mul, AddChar.map_zero_eq_one, sum_const, card_range,
      nsmul_eq_mul, mul_one, prod_const]
    norm_num
  have kill (j : ZMod (2^k)) (hj : j ≠ 0) (ht : (Q : ZMod (2^k)) * j = 0) :
      F j = 0 := by
    unfold F
    rw [quotient_zero j hj ht, zero_mul]
  have nz := split_sum F atZero kill (even k hs) (odd k hs)
  by_contra none
  apply nz
  apply no_lift (k := k) (Q := Q)
  intro a ha w hw hd he
  apply none
  refine before_lower_edge (h := a+1) hw hd (by omega) ?_ ?_
  · have al : a+1 ≤ Q := mem_range.mp ha
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right al 1)).trans (scale_bound k hs)
  · rw [Nat.cast_add, Nat.cast_one, add_comm]
    exact sub_eq_zero.mp he

end OMA.R_oeis_a396363_R2_H2_R1
