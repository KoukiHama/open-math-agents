import OMAStatements.S_mo_145144

-- Problem: Determine whether if $n$ is a primitive pseudoperfect (semiperfect) number, then $\sigma(n)<2^{\sigma_0(n)}$
-- Upstream: formal-conjectures statements/mo-145144.lean:0 (declaration OMA.S_mo_145144.main)
-- Credit: @oddscope11 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

-- Idea. (1) If n = m k and k > 1, then a representation of n as a sum of proper divisors, split by divisibility by k,
-- gives k (sigma(m) + 1) <= sigma(n), because m is not pseudoperfect.
-- (2) Order the primes of n so that a_j / E_j decreases, where E_j is the mean exponent in 1 + p + ... + p^a_j, and put
-- U_i = sigma of the product of the first i prime powers, D_i = prod_{j<i} (a_j + 1). The extremal chain has the real
-- number 2^(D_j) in place of the j-th prime and partial products 2^(D_i) - 1. If sigma(n) >= 2^(D_r), take the last i
-- with U_i <= 2^(D_i) - 1. Jensen (log sigma is convex in log p) and Abel summation bound the remaining abundancy
-- factor strictly below 1 + 1 / (2^(D_i) - 1) <= 1 + 1 / U_i, which contradicts (1) for the cut at i.
namespace OMA145
open Finset

/-- key inequality: `k (σ(m) + 1) ≤ σ(m k)` when `m` is not pseudoperfect but `m k` is -/
lemma split (m k : ℕ) (hm : 0 < m) (hk : 0 < k) (S : Finset ℕ)
    (hS : S ⊆ (m * k).properDivisors) (hsum : S.sum id = m * k)
    (hnot : ∀ T ⊆ m.properDivisors, T.sum id ≠ m) :
    k * (∑ d ∈ m.divisors, d + 1) ≤ ∑ d ∈ (m * k).divisors, d := by
  have hinj : Function.Injective (· * k) := mul_left_injective₀ hk.ne'
  set T := m.properDivisors.filter (· * k ∈ S) with hT
  have h1 : ∑ x ∈ S.filter (k ∣ ·), x = (∑ x ∈ T, x) * k := by
    rw [sum_mul, ← sum_image (f := fun x => x) hinj.injOn]
    congr 1
    ext x
    simp only [hT, mem_filter, mem_image]
    constructor
    · rintro ⟨hx, h⟩
      obtain ⟨d, rfl⟩ := exists_eq_mul_left_of_dvd h
      have h := Nat.mem_properDivisors.mp (hS hx)
      exact ⟨d, ⟨Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hk h.1,
        Nat.lt_of_mul_lt_mul_right h.2⟩, hx⟩, rfl⟩
    · rintro ⟨d, ⟨_, h⟩, rfl⟩
      exact ⟨h, dvd_mul_left _ _⟩
  have h2 : ∑ x ∈ S.filter (k ∣ ·), x + ∑ x ∈ S.filter (¬k ∣ ·), x = m * k :=
    (sum_filter_add_sum_filter_not _ _ _).trans hsum
  have h3 : ∑ x ∈ T, x < m :=
    lt_of_le_of_ne (Nat.le_of_mul_le_mul_right (by omega) hk) (hnot T (filter_subset _ _))
  have h4 : (∑ x ∈ T, x + 1) * k ≤ m * k := Nat.mul_le_mul_right k h3
  refine le_trans ?_ (sum_le_sum_of_subset (union_subset (s := m.divisors.image (· * k))
    (t := S.filter (¬k ∣ ·)) (image_subset_iff.mpr fun d hd => Nat.mem_divisors.mpr
      ⟨mul_dvd_mul_right (Nat.dvd_of_mem_divisors hd) k, (mul_pos hm hk).ne'⟩)
    ((filter_subset _ _).trans (hS.trans Nat.properDivisors_subset_divisors))))
  rw [sum_union (disjoint_left.mpr fun x h h' => ?_), sum_image hinj.injOn, ← sum_mul]
  · linarith
  · obtain ⟨d, _, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp h').2 (dvd_mul_left _ _)

/-- geometric sum -/
noncomputable def s (a : ℕ) (y : ℝ) : ℝ := ∑ t ∈ range (a + 1), y ^ t
/-- mean exponent -/
noncomputable def E (a : ℕ) (y : ℝ) : ℝ := (∑ t ∈ range (a + 1), (t : ℝ) * y ^ t) / s a y

lemma s_pos (a : ℕ) {y : ℝ} (hy : 0 < y) : 0 < s a y := geom_sum_pos hy.le a.succ_ne_zero

lemma E_pos (a : ℕ) (ha : 1 ≤ a) {y : ℝ} (hy : 0 < y) : 0 < E a y :=
  div_pos (sum_pos' (fun t _ => by positivity) ⟨1, mem_range.mpr (by omega), by simpa⟩) (s_pos a hy)

lemma E_le (a : ℕ) {y : ℝ} (hy : 0 < y) : E a y ≤ a := by
  rw [E, div_le_iff₀ (s_pos a hy), s, mul_sum]
  refine sum_le_sum fun t ht => ?_
  gcongr
  exact_mod_cast mem_range_succ_iff.mp ht

/-- convexity of `log s` in `log y` -/
lemma convex_ineq (a : ℕ) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    Real.log (s a y) - Real.log (s a z) ≤ E a y * (Real.log y - Real.log z) := by
  have hsp := s_pos a hy
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := range (a + 1))
    (w := fun t => y ^ t / s a y) (p := fun t => (z / y) ^ t)
    (fun t _ => (div_pos (pow_pos hy t) hsp).le)
    (by rw [← sum_div]; exact div_self hsp.ne')
    (fun t _ => Set.mem_Ioi.mpr (pow_pos (div_pos hz hy) t))
  simp only [smul_eq_mul] at hJ
  have e1 : ∑ t ∈ range (a + 1), y ^ t / s a y * (z / y) ^ t = s a z / s a y := by
    rw [show s a z = ∑ t ∈ range (a + 1), z ^ t from rfl, sum_div]
    refine sum_congr rfl fun t _ => ?_
    rw [div_pow]
    field_simp
  have e2 : ∑ t ∈ range (a + 1), y ^ t / s a y * Real.log ((z / y) ^ t) =
      E a y * (Real.log z - Real.log y) := by
    simp only [E, sum_div, sum_mul, Real.log_pow, Real.log_div hz.ne' hy.ne']
    exact sum_congr rfl fun t _ => by ring
  rw [e1, e2, Real.log_div (s_pos a hz).ne' hsp.ne'] at hJ
  linarith

lemma abel (c z : ℕ → ℝ) (i : ℕ) : ∀ k, i < k → (∀ j, i ≤ j → j + 1 < k → c (j + 1) ≤ c j) →
    (∀ l, i < l → l ≤ k → 0 ≤ ∑ j ∈ Ico i l, z j) →
    c (k - 1) * ∑ j ∈ Ico i k, z j ≤ ∑ j ∈ Ico i k, c j * z j := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro hc hp
    have h1 := ih (fun j hj _ => hc j hj (by omega)) (fun l hl _ => hp l hl (by omega))
    have h2 := hc (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at h2
    rw [sum_Ico_succ_top (by omega), sum_Ico_succ_top (by omega), Nat.add_sub_cancel]
    nlinarith [mul_le_mul_of_nonneg_right h2 (hp k hk (by omega))]

/-- the analytic comparison -/
lemma main_real (r : ℕ) (y : ℕ → ℝ) (a : ℕ → ℕ) (hy : ∀ j, 0 < y j) (ha : ∀ j, 1 ≤ a j)
    (hc : ∀ j, j + 1 < r → (a (j + 1) : ℝ) / E (a (j + 1)) (y (j + 1)) ≤ a j / E (a j) (y j))
    (H : ∀ i < r, (∏ j ∈ range i, s (a j) (y j) + 1) * ∏ j ∈ Ico i r, y j ^ a j ≤
      ∏ j ∈ range r, s (a j) (y j)) :
    ∏ j ∈ range r, s (a j) (y j) < 2 ^ (∏ j ∈ range r, (a j + 1)) := by
  classical
  refine lt_of_not_ge fun hcon => ?_
  let D : ℕ → ℕ := fun i => ∏ j ∈ range i, (a j + 1)
  let U : ℕ → ℝ := fun i => ∏ j ∈ range i, s (a j) (y j)
  have hDs : ∀ i, D (i + 1) = D i * (a i + 1) := fun i => prod_range_succ _ _
  have hUpos : ∀ i, 0 < U i := fun i => prod_pos fun j _ => s_pos _ (hy j)
  have hUs : ∀ i, U (i + 1) = U i * s (a i) (y i) := fun i => prod_range_succ _ _
  have hW : ∀ i, (0 : ℝ) < 2 ^ D i - 1 := fun i =>
    sub_pos.mpr (one_lt_pow₀ one_lt_two (prod_ne_zero_iff.mpr fun j _ => (a j).succ_ne_zero))
  -- last index below the extremal chain
  obtain ⟨i, hir, hi, hi'⟩ : ∃ i < r, U i ≤ 2 ^ D i - 1 ∧
      ∀ k, i < k → k ≤ r → (2 : ℝ) ^ D k - 1 < U k := by
    let P i := U i ≤ 2 ^ D i - 1
    have h : P (Nat.findGreatest P r) :=
      Nat.findGreatest_spec zero_le (by norm_num [P, U, D])
    refine ⟨_, lt_of_le_of_ne (Nat.findGreatest_le r) fun e => ?_, h,
      fun k hk hkr => not_le.mp (Nat.findGreatest_is_greatest hk hkr)⟩
    rw [e] at h
    exact hcon.not_gt (lt_of_le_of_lt h (sub_one_lt _))
  let f : ℕ → ℝ := fun k => Real.log (U k) - Real.log (2 ^ D k - 1)
  let c : ℕ → ℝ := fun j => a j / E (a j) (y j)
  let g : ℕ → ℝ := fun k => D k * Real.log 2
  -- Abel summation
  have hZ : ∀ l, i < l → l ≤ r → 0 ≤ ∑ j ∈ Ico i l, (f (j + 1) - f j) := fun l hl hlr => by
    have h1 : 0 ≤ f l := sub_nonneg.mpr (Real.log_le_log (hW l) (hi' l hl hlr).le)
    have h2 : f i ≤ 0 := sub_nonpos.mpr (Real.log_le_log (hUpos i) hi)
    rw [sum_Ico_sub f hl.le]
    linarith
  have hc1 : 1 ≤ c (r - 1) := (one_le_div (E_pos _ (ha _) (hy _))).mpr (E_le _ (hy _))
  have hnn := (le_mul_of_one_le_left (hZ r hir le_rfl) hc1).trans
    (abel c _ i r hir (fun j _ hj => hc j hj) hZ)
  have hterm : ∀ j ∈ Ico i r, c j * (f (j + 1) - f j) ≤
      Real.log (y j ^ a j) - (g (j + 1) - g j) := fun j _ => by
    have hE := E_pos _ (ha j) (hy j)
    have h := mul_le_mul_of_nonneg_left
      (convex_ineq (a j) (hy j) (z := (2 : ℝ) ^ D j) (by positivity))
      (div_nonneg (Nat.cast_nonneg (a j)) hE.le)
    have e : f (j + 1) - f j = Real.log (s (a j) (y j)) - Real.log (s (a j) (2 ^ D j)) := by
      have h2 : s (a j) ((2 : ℝ) ^ D j) * (2 ^ D j - 1) = 2 ^ D (j + 1) - 1 := by
        rw [s, geom_sum_mul, ← pow_mul, hDs]
      simp only [f]
      rw [← h2, hUs, Real.log_mul (hUpos j).ne' (s_pos _ (hy j)).ne',
        Real.log_mul (s_pos _ (by positivity)).ne' (hW j).ne']
      ring
    rw [← e, ← mul_assoc, div_mul_cancel₀ _ hE.ne'] at h
    refine h.trans_eq ?_
    simp only [g, hDs, Real.log_pow]
    push_cast
    ring
  have hsum := hnn.trans (sum_le_sum hterm)
  rw [sum_Ico_sub f hir.le, sum_sub_distrib, sum_Ico_sub g hir.le,
    ← Real.log_prod fun j _ => (pow_pos (hy j) (a j)).ne'] at hsum
  -- the constraint at `i`
  have hU1 := add_pos (hUpos i) one_pos
  have hY : 0 < ∏ j ∈ Ico i r, y j ^ a j := prod_pos fun j _ => pow_pos (hy j) _
  have hH : (U i + 1) * _ ≤ U r := H i hir
  have hlog := Real.log_le_log (mul_pos hU1 hY) hH
  rw [Real.log_mul hU1.ne' hY.ne'] at hlog
  have hfin1 := Real.log_lt_log (hW r) (sub_one_lt _)
  have hfin2 := Real.log_le_log (mul_pos (pow_pos two_pos (D i)) (hUpos i))
    (show 2 ^ D i * U i ≤ (U i + 1) * (2 ^ D i - 1) by linarith)
  rw [Real.log_pow] at hfin1
  rw [Real.log_mul (by positivity) (hUpos i).ne', Real.log_mul hU1.ne' (hW i).ne',
    Real.log_pow] at hfin2
  simp only [f, g] at hsum
  linarith

lemma exists_order (g : ℕ → ℝ) (A : Finset ℕ) :
    ∃ p : ℕ → ℕ, Set.InjOn p (range A.card) ∧ (range A.card).image p = A ∧
      ∀ j, j + 1 < A.card → g (p (j + 1)) ≤ g (p j) := by
  classical
  let e := A.equivFin.symm
  let σ := Tuple.sort fun i => -g (e i)
  let p : ℕ → ℕ := fun j => if h : j < A.card then e (σ ⟨j, h⟩) else 0
  have hp : ∀ j (hj : j < A.card), p j = e (σ ⟨j, hj⟩) := fun j hj => dif_pos hj
  have hinj : Set.InjOn p (range A.card) := fun i hi j hj h => by
    rw [hp i (mem_range.mp hi), hp j (mem_range.mp hj)] at h
    exact congrArg Fin.val (σ.injective (e.injective (Subtype.ext h)))
  refine ⟨p, hinj, eq_of_subset_of_card_le (image_subset_iff.mpr fun j hj => ?_)
    ((card_image_of_injOn hinj).trans (card_range _)).ge, fun j hj => ?_⟩
  · rw [hp j (mem_range.mp hj)]; exact (e _).2
  · have := Tuple.monotone_sort (fun i => -g (e i))
      (show (⟨j, by omega⟩ : Fin A.card) ≤ ⟨j + 1, hj⟩ from Nat.le_succ j)
    rw [hp _ hj, hp j (by omega)]
    exact neg_le_neg_iff.mp this

open ArithmeticFunction in
theorem final (n : ℕ) (hn : 0 < n) (S : Finset ℕ) (hS : S ⊆ n.properDivisors) (hsum : S.sum id = n)
    (hprim : ∀ d ∈ n.properDivisors, ¬OMA.S_mo_145144.Pseudoperfect d) :
    ∑ d ∈ n.divisors, d < 2 ^ n.divisors.card := by
  classical
  let f := n.factorization
  obtain ⟨p, hinj, himg, hord⟩ := exists_order (fun q => f q / E (f q) q) n.primeFactors
  set r := n.primeFactors.card
  let q : ℕ → ℕ := fun j => max (p j) 1
  let a : ℕ → ℕ := fun j => max (f (p j)) 1
  have hmem : ∀ j < r, p j ∈ n.primeFactors := fun j hj =>
    himg ▸ mem_image_of_mem _ (mem_range.mpr hj)
  have hpr : ∀ j < r, (p j).Prime := fun j hj => Nat.prime_of_mem_primeFactors (hmem j hj)
  have hq : ∀ j < r, q j = p j := fun j hj => max_eq_left (hpr j hj).pos
  have haq : ∀ j < r, a j = f (p j) := fun j hj => max_eq_left <|
    (hpr j hj).factorization_pos_of_dvd hn.ne' (Nat.dvd_of_mem_primeFactors (hmem j hj))
  have hqpos : ∀ j, 0 < q j := fun j => le_max_right (p j) 1
  have hapos : ∀ j, 0 < a j := fun j => le_max_right (f (p j)) 1
  have hscast : ∀ j, s (a j) (q j) = ((∑ t ∈ range (a j + 1), q j ^ t : ℕ) : ℝ) := fun j => by
    simp [s]
  have hσ : ∀ i ≤ r, ∑ d ∈ (∏ j ∈ range i, q j ^ a j).divisors, d =
      ∏ j ∈ range i, ∑ t ∈ range (a j + 1), q j ^ t := fun i hi => by
    have hlt : ∀ j ∈ range i, j < r := fun j hj => (mem_range.mp hj).trans_le hi
    have hqp : ∀ j ∈ range i, (q j).Prime := fun j hj => hq j (hlt j hj) ▸ hpr j (hlt j hj)
    rw [← sigma_one_apply, isMultiplicative_sigma.map_prod]
    · exact prod_congr rfl fun j hj => sigma_one_apply_prime_pow (hqp j hj)
    · intro x hx z hz hxz
      refine Nat.coprime_pow_primes _ _ (hqp x hx) (hqp z hz) fun h => hxz ?_
      rw [hq x (hlt x hx), hq z (hlt z hz)] at h
      exact hinj (range_subset_range.mpr hi hx) (range_subset_range.mpr hi hz) h
  have hpi : ∀ g : ℕ → ℕ, ∏ x ∈ n.primeFactors, g x = ∏ j ∈ range r, g (p j) := fun g => by
    rw [← himg, prod_image hinj]
  have hnprod : ∏ j ∈ range r, q j ^ a j = n := by
    refine (prod_congr rfl fun j hj => ?_).trans <|
      (hpi fun x => x ^ f x).symm.trans (Nat.prod_factorization_pow_eq_self hn.ne')
    rw [hq j (mem_range.mp hj), haq j (mem_range.mp hj)]
  have hcard : n.divisors.card = ∏ j ∈ range r, (a j + 1) :=
    (Nat.card_divisors hn.ne').trans <| (hpi _).trans <|
      prod_congr rfl fun j hj => by rw [haq j (mem_range.mp hj)]
  have hmain := main_real r (fun j => q j) a (fun j => mod_cast hqpos j) hapos
    (fun j hj => by
      simp only [hq j (by omega), hq _ hj, haq j (by omega), haq _ hj]
      exact hord j hj)
    (fun i hi => by
      set m := ∏ j ∈ range i, q j ^ a j with hm
      set k := ∏ j ∈ Ico i r, q j ^ a j
      have hmpos : 0 < m := prod_pos fun j _ => pow_pos (hqpos j) _
      have hkpos : 0 < k := prod_pos fun j _ => pow_pos (hqpos j) _
      have hmk : m * k = n := (prod_range_mul_prod_Ico _ hi.le).trans hnprod
      have hk1 : 1 < k :=
        (Nat.one_lt_pow (hapos i).ne' (hq i hi ▸ (hpr i hi).one_lt)).trans_le
          (Nat.le_of_dvd hkpos (dvd_prod_of_mem _ (mem_Ico.mpr ⟨le_rfl, hi⟩)))
      have h := split m k hmpos hkpos S (by rwa [hmk]) (by rwa [hmk]) fun T hT h =>
        hprim m (Nat.mem_properDivisors.mpr ⟨⟨k, hmk.symm⟩,
          hmk ▸ lt_mul_of_one_lt_right hmpos hk1⟩) ⟨hmpos, T, hT, h⟩
      rw [hmk, ← hnprod, hσ r le_rfl, hm, hσ i hi.le, mul_comm] at h
      simp only [hscast]
      exact_mod_cast h)
  simp only [hscast] at hmain
  rw [hcard, ← hnprod, hσ r le_rfl]
  exact_mod_cast hmain

end OMA145

theorem OMA.solution : type_of% @OMA.S_mo_145144.main := by
  intro n ⟨⟨hpos, S, hS, hsum⟩, hprim⟩
  rw [ArithmeticFunction.sigma_one_apply]
  exact OMA145.final n hpos S hS hsum hprim
