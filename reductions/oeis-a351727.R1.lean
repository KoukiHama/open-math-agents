import OMAStatements.S_oeis_a351727
import Mathlib

-- Reduction oeis-a351727.R1 of A351727: Decimal expansion of e^^e (tetration of the base e = 2.718281828... of height e), using H. Kneser's proposal for a tetration funct
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a351727_R1

open OMA.S_oeis_a351727

/-
The two inputs separate classical complex analysis from local approximation.
The conclusion uses no bound on the unknown Abel function as an input.

For H1, write S for the two simple poles and F for the regular part of
the derivative. The lens is widened slightly to allow overlapping charts.
In a Koenigs coordinate u at L, the natural parameter at the end of the
quotient cylinder is q = exp(2πi log(u)/L). The expected local form is
log(u)/L plus a function analytic in q. Since Re(2πi/L) > 4, differentiation
of this correction still gives a continuous remainder at the end.
Compare Trappmann and Kouznetsov, Uniqueness of holomorphic Abel functions
at a complex fixed point pair, criterion 1 and equation (10).

H2 is a certificate involving only trial functions. On each compact patch
P + S is a trial derivative. At a boundary point we may use another patch
at the same point, move forward by exp, or move back by log. The multiplier
c transports a derivative back to the first point. The strict inequality
compares the local defect with the change of weight. Zeros of W allow
exceptional boundary points. No bound on the number of patches is needed.
-/

/-
One candidate construction for the local certificate, motivated by the
central and end charts in the board note by @wzwzwz9394.

Put r = Re L, z₀ = r + 0.72i, s = exp(z₀) - z₀, h = Im((z-z₀)/s).
Use the lens above with 1/100 replaced by a much smaller positive width.
Cut near h = 0 and its reflection, keeping a small overlap. Centrally use
a primitive T given by log(z-L)/L and its reflected term, plus a real
polynomial in z - 0.8 of degrees 1 through 520. At the upper end try
U = log(u)/L plus a complex polynomial of degree 78 in q, with u tangent
to z-L. Reflect for the lower end. To find coefficients, match
T(exp z) - T(z) = 1 on z = r + it at the positive half of the 368
Chebyshev roots scaled to [-0.72,0.72], and T = U at the 155 Chebyshev
roots mapped onto the segment z₀ to exp(z₀). This is a real linear system.
The bounds on whole edges still require verification between nodes.

Weights to try are exp(r (T - T(1))) in the central patch and
exp(r (U - T(1)) - i δ (z-z₀)/s) on the upper patch for small δ > 0.
The tilt rewards switching patches across the overlap. On the two outer
sides, the modulus of the exponential derivative lies on opposite sides
of exp(r), accounting for the direction of the weight comparison.
-/

lemma real_cont {α : ℂ → ℂ} {L : ℂ} (h : IsKneserAbel α L) :
    Continuous (fun x : ℝ => (α (x : ℂ)).re) := by
  obtain ⟨U, ho, -, -, hR, hd⟩ := h.2.2.1
  exact Complex.continuous_re.comp (hd.continuousOn.comp_continuous
    Complex.continuous_ofReal hR)

lemma inverse_criterion {α : ℂ → ℂ} {L : ℂ} (h : IsKneserAbel α L)
    (a b t : ℝ) :
    (∃ x : ℝ, α (x : ℂ) = (t : ℂ) ∧ a ≤ x ∧ x < b) ↔
    (α (a : ℂ)).re ≤ t ∧ t < (α (b : ℂ)).re := by
  have hm := h.2.2.2.2.2.2.2.2
  constructor
  · rintro ⟨x, hx, hax, hxb⟩
    have he : (α (x : ℂ)).re = t := by simp [hx]
    exact ⟨(hm.monotone hax).trans he.le, he.symm.le.trans_lt (hm hxb)⟩
  · rintro ⟨ha, hb⟩
    have hab := hm.lt_iff_lt.mp (ha.trans_lt hb)
    obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab.le
      (real_cont h).continuousOn (show t ∈ Set.Icc _ _ from ⟨ha, hb.le⟩)
    refine ⟨x, Complex.ext he ?_, hx.1, hm.lt_iff_lt.mp (he.le.trans_lt hb)⟩
    exact (h.2.2.2.2.2.2.2.1 x).1

-- Clear the denominators in the Taylor sum with a single integer recurrence.
lemma taylor_integer (a d n : ℕ) (hd : 0 < d) :
    (∑ i ∈ Finset.range (n+1), ((a:ℝ) / d) ^ i / i.factorial) =
      ((Nat.rec (motive := fun _ => ℕ) 1
        (fun i t => (i+1)*d*t + a^(i+1)) n : ℕ) : ℝ) /
        ((d:ℝ)^n * n.factorial) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.factorial_succ, Nat.cast_add, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_succ, div_pow, pow_succ]
    have hf : (0:ℝ) < n.factorial := by positivity
    field_simp

-- Reduce the argument by eight, using 2 / n! as a uniform remainder bound.
lemma exp_cert (n a d b c : ℕ) (hd : 0 < d) (ha : a ≤ 8*d)
    (lo : b * ((8*d)^n * Nat.factorial n)^8 <
      d * (Nat.rec (motive := fun _ => ℕ) 1
        (fun i t => (i+1)*(8*d)*t + a^(i+1)) n)^8)
    (hi : d * (Nat.rec (motive := fun _ => ℕ) 1
        (fun i t => (i+1)*(8*d)*t + a^(i+1)) n + 2*(8*d)^n)^8 <
      c * ((8*d)^n * Nat.factorial n)^8) :
    (b:ℝ) / d < Real.exp ((a:ℝ) / d) ∧ Real.exp ((a:ℝ) / d) < (c:ℝ) / d := by
  let D := 8*d
  let T : ℕ := Nat.rec (motive := fun _ => ℕ) 1
    (fun i t => (i+1)*D*t + a^(i+1)) n
  have hD : 0 < D := by unfold D; positivity
  let x := (a:ℝ) / D
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < D), one_mul]
    exact_mod_cast ha
  have hfac : (0:ℝ) < Nat.factorial n := by positivity
  let q := D^n * Nat.factorial n
  have hq : 0 < q := by unfold q; positivity
  have ts : (∑ i ∈ Finset.range (n+1), x ^ i / i.factorial) = (Nat.cast T : ℝ) / (Nat.cast q : ℝ) := by
    simpa only [q, Nat.cast_mul, Nat.cast_pow] using taylor_integer a D n hD
  have lb := Real.sum_le_exp_of_nonneg hx (n+1)
  rw [ts] at lb
  have ub := Real.exp_bound' hx hx' (Nat.succ_pos n)
  rw [ts] at ub
  have top : Real.exp x ≤ (Nat.cast (T + 2*D^n) : ℝ) / (Nat.cast q : ℝ) := by
    apply ub.trans
    rw [Nat.cast_add, add_div]
    apply add_le_add le_rfl
    have hm : x^n.succ ≤ 1 := pow_le_one₀ hx hx'
    have hf : Nat.factorial (n+1) = (n+1) * Nat.factorial n := Nat.factorial_succ n
    rw [hf]
    unfold q
    push_cast
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg (α := ℝ) n)]
  have he : Real.exp ((a:ℝ)/d) = Real.exp x ^ 8 := by
    rw [← Real.exp_nat_mul]
    congr 1
    unfold x D
    push_cast
    ring
  rw [he]
  constructor
  · apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by positivity) lb 8)
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), mul_comm ((Nat.cast T : ℝ)^8)]
    change b * q^8 < d * T^8 at lo
    exact_mod_cast lo
  · apply lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos x).le top 8)
    rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), mul_comm _ (d:ℝ)]
    change d * (T + 2*D^n)^8 < c * q^8 at hi
    exact_mod_cast hi

-- Round the lower chain down and the upper chain up, leaving strict margins.
set_option maxRecDepth 2048 in
set_option maxHeartbeats 800000 in
lemma exp_box :
    (prefixInt:ℝ) / 10^102 <
      Real.exp (Real.exp (Real.exp ((70959110830779396791604480309274623064612970923084685677075996056783995834399397583632944268112863603335586484645043:ℝ) / 10^116))) ∧
    Real.exp (Real.exp (Real.exp ((70959110830779396791604480309274623064612970923084685677075996056783995834399397583632944268112863603335589586273055:ℝ) / 10^116))) <
      ((prefixInt:ℝ) + 1) / 10^102 ∧
    (271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200305:ℝ) / 10^116 < Real.exp 1 ∧
    Real.exp 1 < (271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200306:ℝ) / 10^116 := by
  have t0 := exp_cert 90 70959110830779396791604480309274623064612970923084685677075996056783995834399397583632944268112863603335586484645043 (10^116)
    203315974652985375888021106180485817073260243897493208173410510300593539730398218706426773002811507944554026058225658
    203315974652985375888021106180485817073260243897493208173410510300593539730398218706426773002811507944554026058225659
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t1 := exp_cert 90 203315974652985375888021106180485817073260243897493208173410510300593539730398218706426773002811507944554026058225658 (10^116)
    763818299130724981589758280180799354853017774115933157160847636408441873715173934693326432832197795106030163174598720
    763818299130724981589758280180799354853017774115933157160847636408441873715173934693326432832197795106030163174598721
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t2 := exp_cert 90 763818299130724981589758280180799354853017774115933157160847636408441873715173934693326432832197795106030163174598720 (10^116)
    207596833505806583357439279513453360821823067702931470763508334882303759310657791947791267737335609313482100003223881491
    207596833505806583357439279513453360821823067702931470763508334882303759310657791947791267737335609313482100003223881492
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t5 := exp_cert 90 70959110830779396791604480309274623064612970923084685677075996056783995834399397583632944268112863603335589586273055 (10^116)
    203315974652985375888021106180485817073260243897493208173410510300593539730398218706426773002811507944554032364330880
    203315974652985375888021106180485817073260243897493208173410510300593539730398218706426773002811507944554032364330881
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t6 := exp_cert 90 203315974652985375888021106180485817073260243897493208173410510300593539730398218706426773002811507944554032364330881 (10^116)
    763818299130724981589758280180799354853017774115933157160847636408441873715173934693326432832197795106030211341784375
    763818299130724981589758280180799354853017774115933157160847636408441873715173934693326432832197795106030211341784376
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t7 := exp_cert 90 763818299130724981589758280180799354853017774115933157160847636408441873715173934693326432832197795106030211341784376 (10^116)
    207596833505806583357439279513453360821823067702931470763508334882303759310657791947791267737335609313482199996776092210
    207596833505806583357439279513453360821823067702931470763508334882303759310657791947791267737335609313482199996776092211
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have t10 := exp_cert 90 (10^116) (10^116)
    271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200305
    271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200306
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  push_cast at t0 t1 t2 t5 t6 t7 t10
  rw [div_self (by positivity : (100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000:ℝ) ≠ 0)] at t10
  rw [show (10:ℝ)^116 = 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 by norm_num]
  refine ⟨?_, ?_, t10⟩
  · refine lt_trans ?_ (t2.1.trans (Real.exp_lt_exp.mpr
      (t1.1.trans (Real.exp_lt_exp.mpr t0.1))))
    norm_num [prefixInt]
  · refine lt_trans (lt_trans (Real.exp_lt_exp.mpr
      (lt_trans (Real.exp_lt_exp.mpr t5.2) t6.2)) t7.2) ?_
    norm_num [prefixInt]

lemma on_boundary {K : Set ℂ} {g : ℂ → ℂ} (hk : IsCompact K)
    (hc : ContinuousOn g K) (hd : DifferentiableOn ℂ g (interior K))
    {z : ℂ} (hz : z ∈ K) : ∃ w ∈ frontier K, ‖g z‖ ≤ ‖g w‖ := by
  by_cases hi : z ∈ interior K
  · have hs : closure (interior K) ⊆ K :=
      closure_minimal interior_subset hk.isClosed
    obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm
      (hk.isBounded.subset interior_subset) ⟨z, hi⟩ ⟨hd, hc.mono hs⟩
    exact ⟨w, frontier_interior_subset hw, hmax (subset_closure hi)⟩
  · exact ⟨z, ⟨subset_closure hz, hi⟩, le_rfl⟩

lemma finite_max {n : ℕ} {K : Fin n → Set ℂ} (g : Fin n → ℂ → ℂ)
    (hk : ∀ i, IsCompact (K i)) (hc : ∀ i, ContinuousOn (g i) (K i))
    (hd : ∀ i, DifferentiableOn ℂ (g i) (interior (K i)))
    {o : Fin n} {x : ℂ} (hx : x ∈ K o) :
    ∃ i, ∃ z ∈ frontier (K i), ∀ j, ∀ w ∈ K j, ‖g j w‖ ≤ ‖g i z‖ := by
  let A := ⋃ i, (g i) '' K i
  have hA : IsCompact A := isCompact_iUnion fun i => (hk i).image_of_continuousOn (hc i)
  have hin (i) (y) (hy : y ∈ K i) : g i y ∈ A :=
    Set.mem_iUnion.mpr ⟨i, y, hy, rfl⟩
  obtain ⟨u, hu, hm⟩ := hA.exists_isMaxOn ⟨g o x, hin o x hx⟩ continuous_norm.continuousOn
  obtain ⟨i, v, hv, rfl⟩ := Set.mem_iUnion.mp hu
  obtain ⟨z, hz, hle⟩ := on_boundary (hk i) (hc i) (hd i) hv
  exact ⟨i, z, hz, fun j w hw => le_trans (hm (hin j w hw)) hle⟩

-- A maximum larger than 1 / Q would propagate to a strictly larger value.
lemma maximum_estimate {u v c A B r : ℂ} {Q : ℝ}
    (hQ : 0 < Q) (he : u = c*v-r)
    (hm : ‖B * v‖ ≤ ‖A * u‖)
    (hb : ‖A‖ * (‖c‖ + Q * ‖r‖ * ‖B‖) < ‖B‖) :
    ‖A * u‖ ≤ 1 / Q := by
  rw [norm_mul, norm_mul] at hm
  rw [norm_mul]
  by_contra! h
  let M := ‖A‖ * ‖u‖
  have hM : 0 < M := lt_trans (by positivity) h
  have hq : 1 ≤ Q * M := (div_lt_iff₀' hQ).mp h |>.le
  have hu : ‖u‖ ≤ ‖c‖ * ‖v‖ + ‖r‖ := by
    rw [he, ← norm_mul]
    exact norm_sub_le _ _
  have bad : M * ‖B‖ < M * ‖B‖ := calc
    _ ≤ ‖A‖ * (‖c‖ * ‖v‖ + ‖r‖) * ‖B‖ := by unfold M; gcongr
    _ = ‖A‖ * (‖c‖ * (‖B‖ * ‖v‖) + ‖r‖ * ‖B‖ * 1) := by ring
    _ ≤ ‖A‖ * (‖c‖ * M + ‖r‖ * ‖B‖ * (Q * M)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact add_le_add (mul_le_mul_of_nonneg_left hm (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hq (by positivity))
    _ = M * (‖A‖ * (‖c‖ + Q * ‖r‖ * ‖B‖)) := by ring
    _ < M * ‖B‖ := mul_lt_mul_of_pos_left hb hM
  exact (lt_irrefl _ bad)

lemma uniform_error {n : ℕ} {K : Fin n → Set ℂ}
    {F S : ℂ → ℂ} {P W : Fin n → ℂ → ℂ} {V : Set ℂ}
    (hc : ContinuousOn F V) (hd : DifferentiableOn ℂ F (interior V))
    (htrans : ∀ z ∈ V, Complex.exp z ∈ V → z ≠ Complex.exp z →
      F z + S z = Complex.exp z * (F (Complex.exp z) + S (Complex.exp z)))
    (hK : ∀ i, IsCompact (K i) ∧ K i ⊆ V ∧
      ContinuousOn (P i) (K i) ∧ DifferentiableOn ℂ (P i) (interior (K i)) ∧
      ContinuousOn (W i) (K i) ∧ DifferentiableOn ℂ (W i) (interior (K i)))
    (hb : ∀ i, ∀ z ∈ frontier (K i), W i z = 0 ∨
      ∃ j w c, w ∈ K j ∧ (z = w ∧ c = 1 ∨ z ≠ w ∧
        (Complex.exp z = w ∧ c = w ∨ Complex.exp w = z ∧ c = z⁻¹)) ∧
        ‖W i z‖ * (‖c‖ + 10^112 * ‖P i z + S z - c*(P j w + S w)‖ * ‖W j w‖) < ‖W j w‖)
    {o : Fin n} {x : ℂ} (hx : x ∈ K o) : ‖W o x * (F x - P o x)‖ ≤ 1 / 10^112 := by
  let g := fun i z => W i z * (F z - P i z)
  have gc : ∀ i, ContinuousOn (g i) (K i) := by
    intro i
    obtain ⟨-, hi, hp, -, hw, -⟩ := hK i
    exact hw.mul ((hc.mono hi).sub hp)
  have gd : ∀ i, DifferentiableOn ℂ (g i) (interior (K i)) := by
    intro i
    obtain ⟨-, hi, -, hp, -, hw⟩ := hK i
    exact hw.mul ((hd.mono (interior_mono hi)).sub hp)
  obtain ⟨i, z, hz, hm⟩ := finite_max g (fun i => (hK i).1) gc gd hx
  apply (hm o x hx).trans
  rcases hb i z hz with hw | ⟨j, w, c, hw, he, hsmall⟩
  · simp only [g, hw, zero_mul, norm_zero]
    positivity
  have hzV := (hK i).2.1 ((hK i).1.isClosed.frontier_subset hz)
  have hwV := (hK j).2.1 hw
  have hf : F z + S z = c * (F w + S w) := by
    rcases he with ⟨rfl, rfl⟩ | ⟨hne, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · rw [one_mul]
    · exact htrans z hzV hwV hne
    · rw [htrans w hwV hzV (Ne.symm hne), inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  apply maximum_estimate (by positivity) _ (hm j w hw) hsmall
  linear_combination hf

lemma real_estimate {f Y : ℝ → ℝ} {D E S W : ℂ → ℂ}
    (hf : ∀ x ∈ Set.Icc (7/10:ℝ) 1, HasDerivAt f (D x + S x).re x)
    (hy : ∀ x ∈ Set.Icc (7/10:ℝ) 1,
      1/2 ≤ ‖W x‖ ∧ HasDerivAt Y (E x + S x).re x)
    (he : ∀ x ∈ Set.Icc (7/10:ℝ) 1, ‖W x * (D x - E x)‖ ≤ 1/10^112)
    (hf1 : f 1 = 0) (hy1 : Y 1 = 0) {x : ℝ} (hx : x ∈ Set.Icc (7/10:ℝ) 1) :
    |f x - Y x| ≤ 1/10^110 := by
  let I := Set.Icc (7/10:ℝ) 1
  let g := fun t : ℝ => (D t + S t).re - (E t + S t).re
  have hdiff : ∀ t ∈ I, HasDerivWithinAt (fun u => f u - Y u) (g t) I t :=
    fun t ht => ((hf t ht).sub (hy t ht).2).hasDerivWithinAt
  have hbound : ∀ t ∈ I, ‖g t‖ ≤ 1/10^110 := by
    intro t ht
    have h := he t ht
    rw [norm_mul] at h
    have hm := mul_le_mul_of_nonneg_right (hy t ht).1 (norm_nonneg (D t - E t))
    have hsub : g t = (D t - E t).re := by simp [g]
    rw [Real.norm_eq_abs, hsub]
    apply (Complex.abs_re_le_norm _).trans
    linarith only [hm, h]
  have h1 : (1:ℝ) ∈ I := by norm_num [I]
  have hle := (convex_Icc (7/10:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff hbound h1 hx
  simp only [hf1, hy1, sub_self, sub_zero, Real.norm_eq_abs] at hle
  exact hle.trans (mul_le_of_le_one_right (by positivity) (abs_le.mpr
    ⟨by linarith [hx.1], by linarith [hx.2]⟩))

lemma shift_three {α : ℂ → ℂ} {L : ℂ} (h : IsKneserAbel α L) (x : ℝ) :
    (α (Real.exp (Real.exp (Real.exp x)) : ℝ)).re = (α (x : ℂ)).re + 3 := by
  have he (y : ℝ) := (h.2.2.2.2.2.2.2.1 y).2
  rw [he, he, he]
  simp only [Complex.add_re, Complex.one_re]
  ring

def H1 : Prop :=
  ∃ (L : ℂ) (α F : ℂ → ℂ), L.re ∈ Set.Ioo (31/100) (32/100) ∧ L.im ∈ Set.Ioo (133/100) (134/100) ∧
  IsKneserAbel α L ∧
  let V := {z : ℂ | |z.im| ≤ L.im ∧ |(Complex.log z).im| ≤ L.im ∧
    L.re - (L.im^2-z.im^2)/100 ≤ z.re ∧
    (Complex.log z).re ≤ L.re + (L.im^2-(Complex.log z).im^2)/100}
  let S := fun z : ℂ => (L*(z-L))⁻¹ + (star L*(z-star L))⁻¹
  ContinuousOn F V ∧ DifferentiableOn ℂ F (interior V) ∧
  (∀ z ∈ V, Complex.exp z ∈ V → z ≠ Complex.exp z →
    F z + S z = Complex.exp z * (F (Complex.exp z) + S (Complex.exp z))) ∧
  ∀ x ∈ Set.Icc (7/10:ℝ) 1, HasDerivAt (fun t : ℝ => (α (t : ℂ)).re)
    (F x + S x).re x

def H2 : Prop :=
  ∀ L : ℂ, L.re ∈ Set.Ioo (31/100) (32/100) → L.im ∈ Set.Ioo (133/100) (134/100) →
  Complex.log L = L →
  let V := {z : ℂ | |z.im| ≤ L.im ∧ |(Complex.log z).im| ≤ L.im ∧
    L.re - (L.im^2-z.im^2)/100 ≤ z.re ∧
    (Complex.log z).re ≤ L.re + (L.im^2-(Complex.log z).im^2)/100}
  let S := fun z : ℂ => (L*(z-L))⁻¹ + (star L*(z-star L))⁻¹
  ∃ (n : ℕ) (o : Fin n) (K : Fin n → Set ℂ) (P W : Fin n → ℂ → ℂ) (Y : ℝ → ℝ),
  (∀ i, IsCompact (K i) ∧ K i ⊆ V ∧
    ContinuousOn (P i) (K i) ∧ DifferentiableOn ℂ (P i) (interior (K i)) ∧
    ContinuousOn (W i) (K i) ∧ DifferentiableOn ℂ (W i) (interior (K i))) ∧
  (∀ i, ∀ z ∈ frontier (K i), W i z = 0 ∨
    ∃ j w c, w ∈ K j ∧ (z = w ∧ c = 1 ∨ z ≠ w ∧
        (Complex.exp z = w ∧ c = w ∨ Complex.exp w = z ∧ c = z⁻¹)) ∧
      ‖W i z‖ * (‖c‖ + 10^112 * ‖P i z + S z - c*(P j w + S w)‖ * ‖W j w‖) < ‖W j w‖) ∧
  (∀ x ∈ Set.Icc (7/10:ℝ) 1, (x : ℂ) ∈ K o ∧ 1/2 ≤ ‖W o x‖ ∧
    HasDerivAt Y (P o x + S x).re x) ∧ Y 1 = 0 ∧
  Y ((70959110830779396791604480309274623064612970923084685677075996056783995834399397583632944268112863603335586484645043:ℝ) / 10^116) + 3 + 1/10^110 < (271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200305:ℝ) / 10^116 ∧
  (271828182845904523536028747135266249775724709369995957496696762772407663035354759457138217852516642742746639193200306:ℝ) / 10^116 + 1/10^110 <
    Y ((70959110830779396791604480309274623064612970923084685677075996056783995834399397583632944268112863603335589586273055:ℝ) / 10^116) + 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a351727.main := by
  rintro ⟨L, α, F, hr, hi, h, hc, hd, ht, hf⟩ h2
  obtain ⟨n, o, K, P, W, Y, hK, hb, hy, hy1, hl, hu⟩ := h2 L hr hi h.2.1
  have hf1 : (α ((1:ℝ) : ℂ)).re = 0 := by rw [Complex.ofReal_one, h.2.2.2.1, Complex.zero_re]
  have hclose (x : ℝ) (hx : x ∈ Set.Icc (7/10:ℝ) 1) :
      |(α (x : ℂ)).re - Y x| ≤ 1/10^110 :=
    real_estimate (f := fun t : ℝ => (α (t : ℂ)).re) (D := F)
      (S := fun z : ℂ => (L*(z-L))⁻¹ + (star L*(z-star L))⁻¹)
      (E := P o) (W := W o) hf (fun t h₀ => (hy t h₀).2)
      (fun t h₀ => uniform_error hc hd ht hK hb (hy t h₀).1) hf1 hy1 hx
  let a := (70959110830779396791604480309274623064612970923084685677075996056783995834399397583632944268112863603335586484645043:ℝ) / 10^116
  let b := (70959110830779396791604480309274623064612970923084685677075996056783995834399397583632944268112863603335589586273055:ℝ) / 10^116
  have ha := (abs_le.mp (hclose a (by norm_num [a]))).2
  have hbb := (abs_le.mp (hclose b (by norm_num [b]))).1
  obtain ⟨hlo, hhi, el, eu⟩ := exp_box
  have hbracket :
      (α (Real.exp (Real.exp (Real.exp a)) : ℝ)).re ≤ Real.exp 1 ∧
      Real.exp 1 < (α (Real.exp (Real.exp (Real.exp b)) : ℝ)).re := by
    rw [shift_three h, shift_three h]
    constructor
    · dsimp only [a] at ha ⊢
      linarith only [ha, hl, el]
    · dsimp only [b] at hbb ⊢
      linarith only [hbb, hu, eu]
  obtain ⟨x, hx, hax, hxb⟩ := (inverse_criterion h _ _ _).mpr hbracket
  exact ⟨L, α, x, h, hx, hlo.le.trans hax, hxb.trans hhi⟩

end OMA.R_oeis_a351727_R1
