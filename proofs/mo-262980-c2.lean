import OMAStatements.S_mo_262980_c2

section

open Finset MvPolynomial OMA.S_mo_262980_c2

namespace CubeApprox

variable {n : ℕ}

abbrev Cube (n : ℕ) := Fin n → Bool
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

noncomputable def lin (a : Fin n → ℝ) (x : Cube n) : ℝ :=
  ∑ i, a i * vertex x i

def flip (i : Fin n) : Equiv.Perm (Cube n) :=
  Equiv.piCongrRight (Function.update (fun _ => Equiv.refl _) i Equiv.boolNot)

lemma vertex_flip (x : Cube n) (i j : Fin n) :
    vertex (flip i x) j = if j = i then -vertex x j else vertex x j := by
  by_cases h : j = i <;> cases hx : x j <;> simp_all [flip, vertex, Pi.map]

lemma lin_flip (a : Fin n → ℝ) (x : Cube n) (i : Fin n) :
    lin a (flip i x) = lin a x - 2 * (a i * vertex x i) := by
  have h (j) : a j * vertex (flip i x) j =
      a j * vertex x j - if j = i then 2 * (a j * vertex x j) else 0 := by
    rw [vertex_flip]; split <;> ring
  simp [lin, h]

lemma pairing (a : Fin n → ℝ) (F : Cube n → ℝ) :
    2 * ∑ x, F x * lin a x = ∑ x, ∑ i, (F x - F (flip i x)) * (a i * vertex x i) := by
  simp only [lin, mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset (Cube n)))]
  refine sum_congr rfl fun i _ => ?_
  have h := Equiv.sum_comp (flip i) fun x => F x * (a i * vertex x i)
  simp only [vertex_flip, if_true, mul_neg, sum_neg_distrib] at h
  simp only [sub_mul, sum_sub_distrib, ← mul_sum]
  linarith

lemma const_cube (n : ℕ) (r : ℝ) : ∑ _x : Cube n, r = 2^n * r := by
  simp [Cube]

lemma moment (a : Fin n → ℝ) : ∑ x, lin a x^2 = 2^n * ∑ i, a i^2 := by
  have h := pairing a (lin a)
  have e (x : Cube n) (i) : (lin a x - lin a (flip i x)) * (a i * vertex x i) = 2 * a i^2 := by
    rw [lin_flip]; unfold vertex; split <;> ring
  simp only [e, ← mul_sum, const_cube, ← sq] at h
  linarith

noncomputable def cap (r x : ℝ) := max (-r) (min r x)

lemma clip_step (s w : ℝ) :
    (if |s| ≤ 1 then cap 1 w^2 else 0) ≤ (cap 2 s - cap 2 (s - 2 * w)) * cap 1 w := by
  have h : 0 ≤ cap 1 w ∧ cap 2 (s - 2 * w) + (if |s| ≤ 1 then cap 1 w else 0) ≤ cap 2 s ∨
      cap 1 w ≤ 0 ∧ cap 2 s ≤ cap 2 (s - 2 * w) + (if |s| ≤ 1 then cap 1 w else 0) := by
    simp only [cap, abs_le]; grind
  split_ifs at h ⊢ <;> rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> nlinarith

/- 对每一条边配对，截断线性形式与截断权重的相关性控制阈值附近的质量。 -/
lemma near_bound (a : Fin n → ℝ) (b t : ℝ) (ht : 0 < t) (ha : ∑ i, cap 1 (a i)^2 = t^2) :
    (∑ x, if |lin a x + b| ≤ 1 then (1 : ℝ) else 0) * t ≤ 4 * 2^n := by
  let c := fun i => cap 1 (a i)
  let F := fun x => cap 2 (lin a x + b)
  have hlow : (∑ x, if |lin a x + b| ≤ 1 then (1 : ℝ) else 0) * t^2 ≤ 2 * ∑ x, F x * lin c x := by
    rw [pairing, sum_mul]
    refine sum_le_sum fun x _ => ?_
    rw [← ha, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h := clip_step (lin a x + b) (a i * vertex x i)
    have e : cap 1 (a i * vertex x i) = c i * vertex x i ∧ (c i * vertex x i)^2 = c i^2 := by
      unfold vertex c cap; split <;> simp <;> grind
    rw [e.1, e.2] at h
    rw [ite_mul, one_mul, zero_mul]
    unfold F
    rw [lin_flip, sub_add_eq_add_sub]
    exact h
  have hu : ∑ x, t * (F x * lin c x) ≤ ∑ x, (t^2 + lin c x^2) := by
    refine sum_le_sum fun x _ => ?_
    have h : -2 ≤ F x ∧ F x ≤ 2 := by unfold F cap; grind
    nlinarith only [sq_nonneg (t * F x - 2 * lin c x),
      mul_le_mul_of_nonneg_left (sq_le_sq' h.1 h.2) (sq_nonneg t)]
  rw [← mul_sum, sum_add_distrib, const_cube, moment, show ∑ i, c i^2 = t^2 from ha] at hu
  refine le_of_mul_le_mul_right ?_ (sq_pos_of_pos ht)
  linarith only [hu, mul_le_mul_of_nonneg_left hlow ht.le]

lemma interpolate (z : Fin n → ℤ) (D : ℕ) (g : ℤ → ℝ) :
    ∃ p : Poly n, p.totalDegree ≤ 2 * D ∧ ∀ (x : Cube n) (k : ℤ), |(k : ℝ)| ≤ D →
      lin (fun i => (z i : ℝ)) x = k → eval (vertex x) p = g k := by
  let S := Icc (-(D : ℤ)) D
  let L : Poly n := ∑ i, C (z i : ℝ) * X i
  let P := Lagrange.interpolate S (fun j : ℤ => (j : ℝ)) g
  have hv : Set.InjOn (fun j : ℤ => (j : ℝ)) S := Int.cast_injective.injOn
  have hP : P.natDegree ≤ 2 * D := Polynomial.natDegree_le_of_degree_le <|
    (Lagrange.degree_interpolate_le g hv).trans <| Nat.cast_le.2 <| by
      simp only [S, Int.card_Icc]; omega
  have hL : L.totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  refine ⟨Polynomial.aeval L P, ?_, fun x k hk hx => ?_⟩
  · rw [Polynomial.aeval_eq_sum_range]
    refine totalDegree_finsetSum_le fun j hj => (totalDegree_smul_le _ _).trans <|
      (totalDegree_pow _ _).trans <| (Nat.mul_le_mul le_rfl hL).trans ?_
    rw [mem_range] at hj; omega
  · have h : MvPolynomial.aeval (vertex x) L = k := by simpa [L, lin] using hx
    rw [← aeval_eq_eval, ← Polynomial.aeval_algHom_apply, h]
    exact Lagrange.eval_interpolate_at_node g hv (mem_Icc.2 (by exact_mod_cast abs_le.1 hk))

/- 在指定坐标上逐个分支，每次只增加一次。 -/
lemma branch (H : Finset (Fin n)) (a : Fin n → ℝ) (z : Fin n → ℤ) (D : ℕ) (g : ℝ → ℤ → ℝ) :
    ∃ p : Poly n, p.totalDegree ≤ H.card + 2 * D ∧ ∀ (x : Cube n) (k : ℤ), |(k : ℝ)| ≤ D →
      lin (fun i => (z i : ℝ)) x = k → eval (vertex x) p = g (∑ i ∈ H, a i * vertex x i) k := by
  induction H using Finset.induction_on generalizing g with
  | empty => simpa using interpolate z D (g 0)
  | @insert i H hi ih =>
    obtain ⟨p, hp, ep⟩ := ih fun s => g (a i + s)
    obtain ⟨q, hq, eq⟩ := ih fun s => g (-a i + s)
    let A : Poly n := (1/2 : ℝ) • (X i + 1)
    have hA : A.totalDegree ≤ 1 :=
      (totalDegree_smul_le _ _).trans ((totalDegree_add _ _).trans (by simp))
    refine ⟨q + A * (p - q), ?_, fun x k hk hx => ?_⟩
    · have h := (totalDegree_sub p q).trans (max_le hp hq)
      rw [card_insert_of_notMem hi]
      exact (totalDegree_add _ _).trans (max_le (by omega) ((totalDegree_mul _ _).trans (by omega)))
    · rw [map_add, map_mul, map_sub, ep x k hk hx, eq x k hk hx, sum_insert hi]
      cases he : x i <;> norm_num [A, vertex, he]

lemma mass (a : Fin n → ℝ) (S : Finset (Fin n)) (h : ∀ i ∈ S, 1 ≤ |a i|) :
    (S.card : ℝ) ≤ ∑ i, cap 1 (a i)^2 := by
  refine (nsmul_one _).ge.trans <| (card_nsmul_le_sum S (fun i => cap 1 (a i)^2) 1 fun i hi => ?_).trans <|
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have : 1 ≤ cap 1 (a i) ∨ cap 1 (a i) ≤ -1 := by
    have := le_abs.1 (h i hi); unfold cap; grind
  cases this <;> nlinarith

lemma scale (a : Fin n → ℝ) (t : ℝ) (ht : 0 < t)
    (h : ⌈t^2⌉₊ < (univ.filter fun i => a i ≠ 0).card) :
    ∃ u : ℝ, 0 < u ∧ ∑ i, cap 1 (u * a i)^2 = t^2 := by
  let M := ∑ i, |a i|⁻¹
  have hM : 0 ≤ M := sum_nonneg fun _ _ => by positivity
  let f := fun u : ℝ => ∑ i, cap 1 (u * a i)^2
  have hf : Continuous f := by unfold f cap; fun_prop
  have hf0 : f 0 = 0 := by norm_num [f, cap]
  have hfm : t^2 ≤ f M := by
    refine (Nat.ceil_le.1 h.le).trans (mass (fun i => M * a i) _ fun i hi => ?_)
    have hi' : 0 < |a i| := abs_pos.2 (mem_filter.1 hi).2
    rw [abs_mul, abs_of_nonneg hM, ← inv_mul_cancel₀ hi'.ne']
    gcongr
    exact single_le_sum (f := fun j => |a j|⁻¹) (fun _ _ => by positivity) (mem_univ i)
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hM hf.continuousOn ⟨hf0.trans_le (sq_nonneg t), hfm⟩
  refine ⟨u, hu.1.lt_of_ne ?_, he⟩
  rintro rfl
  exact (sq_pos_of_pos ht).ne (hf0.symm.trans he)

lemma sparse (a : Fin n → ℝ) (b ε : ℝ) (hε : 0 < ε) (d : ℕ)
    (h : (univ.filter fun i => a i ≠ 0).card ≤ d) :
    ∃ p : Poly n, p.totalDegree ≤ d ∧ (1 - ε) * 2^n ≤
      ((univ.filter fun x : Cube n => eval (vertex x) p = threshold a b x).card : ℝ) := by
  obtain ⟨p, hp, ep⟩ := branch (univ.filter fun i => a i ≠ 0) a 0 0 fun s _ => if 0 ≤ s + b then 1 else 0
  have hex (x : Cube n) : eval (vertex x) p = threshold a b x := by
    rw [ep x 0 (by simp) (by simp [lin]), sum_filter_of_ne fun _ _ => left_ne_zero_of_mul]
    rfl
  refine ⟨p, hp.trans h, ?_⟩
  rw [filter_true_of_mem fun x _ => hex x]
  simpa using mul_le_of_le_one_left (pow_nonneg zero_le_two n) (sub_le_self 1 hε.le)

/- 能量归一化后，超出截断值的部分只涉及至多 t² 个坐标。
截断部分乘以 R 后向下取整，两个二阶矩分别控制插值范围与取整误差。 -/
lemma normalized (a : Fin n → ℝ) (b ε t : ℝ) (ht : 1 ≤ t) (hε : 6 ≤ ε * t)
    (ha : ∑ i, cap 1 (a i)^2 = t^2) :
    ∃ p : Poly n, p.totalDegree ≤ ⌈t^2⌉₊ + 2 * ⌈(t^2 + 1) * (t * Real.sqrt (n + 1))⌉₊ ∧
      (1 - ε) * 2^n ≤
        ((univ.filter fun x : Cube n => eval (vertex x) p = threshold a b x).card : ℝ) := by
  let c := fun i => cap 1 (a i)
  let H := univ.filter fun i => 1 < |a i|
  let R := t * Real.sqrt (n + 1)
  let z := fun i => ⌊R * c i⌋
  let e := fun i => R * c i - z i
  have ht' : 0 < t := by linarith
  have hR : 0 < R := mul_pos ht' (by positivity)
  obtain ⟨p, hp, ep⟩ := branch H (fun i => a i - c i) z ⌈(t^2 + 1) * R⌉₊
    fun s k => if 0 ≤ (s + b) * R + k then 1 else 0
  have hH : H.card ≤ ⌈t^2⌉₊ := by
    exact_mod_cast ((mass a H fun i hi => (mem_filter.1 hi).2.le).trans_eq ha).trans (Nat.le_ceil _)
  refine ⟨p, hp.trans (Nat.add_le_add_right hH _), ?_⟩
  have he : (∑ i, e i^2) * t^2 ≤ R^2 := by
    have h : ∑ i, e i^2 ≤ ∑ _i : Fin n, (1 : ℝ) := sum_le_sum fun i _ =>
      pow_le_one₀ (Int.fract_nonneg (R * c i)) (Int.fract_lt_one _).le
    simp at h
    unfold R
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_comm (t^2)]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have tail (s r : ℝ) (hr : 0 < r) (h : s * t^2 ≤ r^2) (hs : 0 ≤ s) :
      2^n * s / r^2 * t ≤ 2^n := by
    rw [mul_div_assoc, mul_assoc, div_mul_eq_mul_div]
    refine mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 ?_)
    exact (mul_le_mul_of_nonneg_left (le_self_pow₀ ht two_ne_zero) hs).trans h
  have key (y r : ℝ) (hr : 0 < r) (h : ¬ |y| ≤ r) : 1 ≤ (y / r)^2 := by
    rw [one_le_sq_iff_one_le_abs, abs_div, abs_of_pos hr, one_le_div hr]
    exact (not_le.1 h).le
  have h : ∑ _x : Cube n, (1 : ℝ) ≤ ∑ x, ((if eval (vertex x) p = threshold a b x then 1 else 0) +
      (if |lin a x + b| ≤ 1 then 1 else 0) + (lin c x / t^2)^2 + (lin e x / R)^2) := by
    refine sum_le_sum fun x _ => ?_
    have h1 : (0 : ℝ) ≤ if eval (vertex x) p = threshold a b x then 1 else 0 := by positivity
    have h2 : (0 : ℝ) ≤ if |lin a x + b| ≤ 1 then 1 else 0 := by positivity
    have h3 := sq_nonneg (lin c x / t^2)
    have h4 := sq_nonneg (lin e x / R)
    by_cases hx : |lin a x + b| ≤ 1
    · rw [if_pos hx]; linarith
    by_cases hc : |lin c x| ≤ t^2
    swap
    · linarith [key _ _ (pow_pos ht' 2) hc]
    by_cases he' : |lin e x| ≤ R
    swap
    · linarith [key _ _ hR he']
    obtain ⟨k, hk⟩ : ∃ k : ℤ, lin (fun i => (z i : ℝ)) x = k :=
      ⟨∑ i, z i * if x i then 1 else -1, by simp [lin, vertex, apply_ite]⟩
    have hdiff : lin e x = R * lin c x - k := by
      simp [← hk, lin, e, sub_mul, mul_sum, mul_assoc]
    have hk' : |(k : ℝ)| ≤ ⌈(t^2 + 1) * R⌉₊ := by
      refine le_trans ?_ (Nat.le_ceil _)
      rw [show (k : ℝ) = R * lin c x - lin e x by linarith]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos hR]
      linarith [mul_le_mul_of_nonneg_left hc hR.le]
    have hpart : ∑ i ∈ H, (a i - c i) * vertex x i = lin a x - lin c x := by
      simp only [lin, ← sum_sub_distrib, ← sub_mul]
      refine sum_filter_of_ne fun i _ h => lt_of_not_ge fun h' => h ?_
      have := abs_le.1 h'
      rw [show c i = a i by unfold c cap; grind, sub_self, zero_mul]
    have hP : eval (vertex x) p = threshold a b x := by
      rw [ep x k hk' hk, hpart, show threshold a b x = if 0 ≤ lin a x + b then 1 else 0 from rfl]
      refine if_congr ?_ rfl rfl
      rw [show (lin a x - lin c x + b) * R + k = (lin a x + b) * R - lin e x by rw [hdiff]; ring]
      have := abs_le.1 he'
      rcases lt_abs.1 (not_le.1 hx) with h | h <;> have := mul_lt_mul_of_pos_right h hR <;>
        constructor <;> intro <;> linarith
    rw [if_pos hP]; linarith
  have h1 := near_bound a b t ht' ha
  simp only [sum_add_distrib, sum_boole, div_pow, ← sum_div, moment, const_cube,
    show ∑ i, c i^2 = t^2 from ha] at h h1
  refine le_of_mul_le_mul_right ?_ ht'
  linarith [mul_le_mul_of_nonneg_right h ht'.le, tail _ _ (pow_pos ht' 2) (sq (t^2)).ge (sq_nonneg t),
    tail _ R hR he (sum_nonneg fun _ _ => sq_nonneg _),
    mul_le_mul_of_nonneg_right hε (pow_nonneg zero_le_two n : (0 : ℝ) ≤ 2^n)]

end CubeApprox

open CubeApprox in
theorem OMA.solution : type_of% @OMA.S_mo_262980_c2.main := by
  intro n a b ε hε
  let t := max 1 (6 / ε)
  have ht : 1 ≤ t := le_max_left _ _
  have ht' : 0 < t := by linarith
  have hεt : 6 ≤ ε * t := (div_le_iff₀' hε).1 (le_max_right _ _)
  by_cases hs : (univ.filter fun i => a i ≠ 0).card ≤ ⌈t^2⌉₊
  · exact sparse a b ε hε _ (hs.trans (Nat.le_add_right _ _))
  obtain ⟨u, hu, he⟩ := scale a t ht' (lt_of_not_ge hs)
  have h := normalized (fun i => u * a i) (u * b) ε t ht hεt he
  rwa [show threshold (fun i => u * a i) (u * b) = threshold a b from funext fun x => by
    simp only [threshold, mul_assoc, ← mul_sum, ← mul_add, mul_nonneg_iff_of_pos_left hu]] at h

end
