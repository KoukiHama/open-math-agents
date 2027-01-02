import OMAStatements.S_arxiv_2512_24346_c2

open MvPolynomial Equiv
namespace KP

/-- polynomials in y_0..y_k -/
abbrev PP (k : ℕ) (R : Type) [CommRing R] := MvPolynomial (Fin (k + 1)) R

theorem dd_dvd {k : ℕ} {R : Type} [CommRing R] (a b : Fin (k + 1)) (f : PP k R) :
    (X a - X b : PP k R) ∣ f - rename (swap a b) f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    have : p + q - rename (swap a b) (p + q) = (p - rename (swap a b) p) + (q - rename (swap a b) q) := by
      rw [map_add]; ring
    rw [this]; exact dvd_add hp hq
  | mul_X p n hp =>
    have h1 : (X a - X b : PP k R) ∣ X n - X (swap a b n) := by
      rw [swap_apply_def]
      split_ifs with h h'
      · rw [h]
      · rw [h', ← neg_sub (X a : PP k R) (X b)]; exact (dvd_neg).2 dvd_rfl
      · simp
    have : p * X n - rename (swap a b) (p * X n) =
        (p - rename (swap a b) p) * X n + rename (swap a b) p * (X n - X (swap a b n)) := by
      rw [map_mul, rename_X]; ring
    rw [this]; exact dvd_add (hp.mul_right _) (h1.mul_left _)

/-- divided difference in y_i, y_{i+1} -/
noncomputable def dd {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (f : PP k R) : PP k R :=
  Classical.choose (dd_dvd i.castSucc i.succ f)

theorem dd_spec {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (f : PP k R) :
    (X i.castSucc - X i.succ) * dd i f = f - rename (swap i.castSucc i.succ) f :=
  (Classical.choose_spec (dd_dvd i.castSucc i.succ f)).symm

theorem dd_XX_ne {k : ℕ} {R : Type} [CommRing R] [IsDomain R] {a b : Fin (k + 1)} (h : a ≠ b) :
    (X a - X b : PP k R) ≠ 0 := by
  rw [sub_ne_zero]
  intro h'
  exact h (X_injective h')

theorem dd_X_ne {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) :
    (X i.castSucc - X i.succ : PP k R) ≠ 0 :=
  dd_XX_ne (Fin.castSucc_lt_succ).ne

theorem dd_uniq {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (f g : PP k R)
    (h : (X i.castSucc - X i.succ) * g = f - rename (swap i.castSucc i.succ) f) : dd i f = g :=
  mul_left_cancel₀ (dd_X_ne i) ((dd_spec i f).trans h.symm)

theorem dd_add {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (f g : PP k R) :
    dd i (f + g) = dd i f + dd i g := by
  apply dd_uniq
  rw [mul_add, dd_spec, dd_spec, map_add]; ring

theorem dd_zero {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) :
    dd i (0 : PP k R) = 0 := by
  apply dd_uniq; simp

theorem dd_sub {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (f g : PP k R) :
    dd i (f - g) = dd i f - dd i g := by
  apply dd_uniq
  rw [mul_sub, dd_spec, dd_spec, map_sub]; ring

theorem dd_sum {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) {ι : Type} (s : Finset ι)
    (F : ι → PP k R) : dd i (∑ c ∈ s, F c) = ∑ c ∈ s, dd i (F c) :=
  map_sum (AddMonoidHom.mk' (dd i) (dd_add i)) F s

theorem dd_C_mul {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (c : R) (f : PP k R) :
    dd i (C c * f) = C c * dd i f := by
  apply dd_uniq
  rw [map_mul, rename_C, ← mul_sub, ← dd_spec]; ring

theorem dd_X_mul {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (b : Fin (k + 1)) (g : PP k R) :
    dd i (X b * g) = X (swap i.castSucc i.succ b) * dd i g + (if b = i.castSucc then g else 0)
      - (if b = i.succ then g else 0) := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  apply dd_uniq
  rw [map_mul, rename_X]
  have := dd_spec i g
  by_cases h1 : b = i.castSucc
  · subst h1
    rw [if_pos rfl, if_neg hne, swap_apply_left]
    linear_combination (X i.succ) * this
  · by_cases h2 : b = i.succ
    · subst h2
      rw [if_neg h1, if_pos rfl, swap_apply_right]
      linear_combination (X i.castSucc) * this
    · rw [if_neg h1, if_neg h2, swap_apply_of_ne_of_ne h1 h2]
      linear_combination (X b) * this

theorem dd_map {k : ℕ} {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (φ : R →+* S)
    (i : Fin k) (f : PP k R) : map φ (dd i f) = dd i (map φ f) := by
  symm
  apply dd_uniq
  have := congrArg (map φ) (dd_spec i f)
  rw [map_mul, map_sub, map_sub, map_X, map_X, map_rename] at this
  exact this

theorem dd_symm {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (f : PP k R) :
    rename (swap i.castSucc i.succ) (dd i f) = dd i f := by
  apply mul_left_cancel₀ (dd_X_ne i)
  have h := congrArg (rename (swap i.castSucc i.succ)) (dd_spec i f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, swap_apply_left, swap_apply_right, rename_rename,
    ← Perm.coe_mul, swap_mul_self, Perm.coe_one, rename_id_apply] at h
  linear_combination (-1 : PP k R) * h - dd_spec i f

theorem dd_dd {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (f : PP k R) :
    dd i (dd i f) = 0 := by
  apply dd_uniq
  rw [dd_symm]; simp

theorem dd_swap_comm {k : ℕ} (i j : Fin k) (h : i.val + 1 < j.val) :
    swap i.castSucc i.succ * swap j.castSucc j.succ =
      swap j.castSucc j.succ * swap i.castSucc i.succ := by
  have e1 : j.castSucc ≠ i.castSucc := by simp [Fin.ext_iff]; omega
  have e2 : j.castSucc ≠ i.succ := by simp [Fin.ext_iff]; omega
  have e3 : j.succ ≠ i.castSucc := by simp [Fin.ext_iff]; omega
  have e4 : j.succ ≠ i.succ := by simp [Fin.ext_iff]; omega
  have : Perm.Disjoint (swap i.castSucc i.succ) (swap j.castSucc j.succ) := by
    intro x
    by_cases h1 : x = i.castSucc
    · right; subst h1; exact swap_apply_of_ne_of_ne e1.symm e3.symm
    · by_cases h2 : x = i.succ
      · right; subst h2; exact swap_apply_of_ne_of_ne e2.symm e4.symm
      · left; exact swap_apply_of_ne_of_ne h1 h2
  exact this.commute

theorem dd_comm {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i j : Fin k)
    (h : i.val + 1 < j.val) (f : PP k R) : dd i (dd j f) = dd j (dd i f) := by
  have e1 : j.castSucc ≠ i.castSucc := by simp [Fin.ext_iff]; omega
  have e2 : j.castSucc ≠ i.succ := by simp [Fin.ext_iff]; omega
  have e3 : j.succ ≠ i.castSucc := by simp [Fin.ext_iff]; omega
  have e4 : j.succ ≠ i.succ := by simp [Fin.ext_iff]; omega
  have hs := dd_swap_comm i j h
  apply mul_left_cancel₀ (dd_X_ne i)
  apply mul_left_cancel₀ (dd_X_ne j)
  have a1 := dd_spec i (dd j f)
  have a2 := dd_spec j (dd i f)
  have b1 := dd_spec i f
  have b2 := dd_spec j f
  have c1 := congrArg (rename (swap j.castSucc j.succ)) b1
  have c2 := congrArg (rename (swap i.castSucc i.succ)) b2
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename, ← Perm.coe_mul] at c1 c2
  rw [swap_apply_of_ne_of_ne e1.symm e3.symm, swap_apply_of_ne_of_ne e2.symm e4.symm] at c1
  rw [swap_apply_of_ne_of_ne e1 e2, swap_apply_of_ne_of_ne e3 e4, hs] at c2
  linear_combination (X j.castSucc - X j.succ) * a1 - (X i.castSucc - X i.succ) * a2 + b2 - c2 - b1 + c1

theorem dd_swap_braid {k : ℕ} {a b c : Fin (k + 1)} (e1 : a ≠ b) (e2 : b ≠ c) (e3 : a ≠ c) :
    swap a b * (swap b c * swap a b) = swap b c * (swap a b * swap b c) := by
  have h1 := swap_mul_swap_mul_swap e1 e3
  have h2 := swap_mul_swap_mul_swap e2.symm e3.symm
  rw [swap_comm c b, swap_comm b a] at h2
  rw [← mul_assoc, ← mul_assoc, h2, h1, swap_comm]

theorem dd_braid {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i j : Fin k)
    (h : i.succ = j.castSucc) (f : PP k R) : dd i (dd j (dd i f)) = dd j (dd i (dd j f)) := by
  have e1 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  have e2 : i.succ ≠ j.succ := by rw [h]; exact (Fin.castSucc_lt_succ).ne
  have e3 : i.castSucc ≠ j.succ := by
    have := congrArg Fin.val h
    simp [Fin.ext_iff] at this ⊢; omega
  have hs := dd_swap_braid e1 e2 e3
  have d1 := dd_spec i f
  have d2 := dd_spec j (dd i f)
  have d3 := dd_spec i (dd j (dd i f))
  have f1 := dd_spec j f
  have f2 := dd_spec i (dd j f)
  have f3 := dd_spec j (dd i (dd j f))
  have y1 := dd_symm i f
  have y2 := dd_symm j f
  rw [← h] at d2 f1 f3 y2
  have SA : rename (R := R) (swap i.castSucc i.succ) (X i.castSucc) = X i.succ := by
    rw [rename_X, swap_apply_left]
  have SB : rename (R := R) (swap i.castSucc i.succ) (X i.succ) = X i.castSucc := by
    rw [rename_X, swap_apply_right]
  have SD : rename (R := R) (swap i.castSucc i.succ) (X j.succ) = X j.succ := by
    rw [rename_X, swap_apply_of_ne_of_ne e3.symm e2.symm]
  have TA : rename (R := R) (swap i.succ j.succ) (X i.castSucc) = X i.castSucc := by
    rw [rename_X, swap_apply_of_ne_of_ne e1 e3]
  have TB : rename (R := R) (swap i.succ j.succ) (X i.succ) = X j.succ := by
    rw [rename_X, swap_apply_left]
  have TD : rename (R := R) (swap i.succ j.succ) (X j.succ) = X i.succ := by
    rw [rename_X, swap_apply_right]
  have hS : rename (R := R) (swap i.castSucc i.succ) (rename (swap i.succ j.succ)
      (rename (swap i.castSucc i.succ) f)) = rename (swap i.succ j.succ) (rename (swap i.castSucc i.succ)
      (rename (swap i.succ j.succ) f)) := by
    simp only [rename_rename, ← Perm.coe_mul]
    rw [hs]
  generalize rename (R := R) (swap i.castSucc i.succ) = S at *
  generalize rename (R := R) (swap i.succ j.succ) = T at *
  have z1 := congrArg T d1
  have z2 := congrArg S d2
  have z3 := congrArg S z1
  have w1 := congrArg S f1
  have w2 := congrArg T f2
  have w3 := congrArg T w1
  simp only [map_mul, map_sub, SA, SB, SD, TA, TB, TD] at z1 z2 z3 w1 w2 w3
  apply mul_left_cancel₀ (dd_XX_ne (R := R) e1)
  apply mul_left_cancel₀ (dd_XX_ne (R := R) e2)
  apply mul_left_cancel₀ (dd_XX_ne (R := R) e3)
  generalize (X i.castSucc : PP k R) = A at *
  generalize (X i.succ : PP k R) = B at *
  generalize (X j.succ : PP k R) = D at *
  linear_combination (A-D)*(B-D)*d3 + (A-D)*d2 - (B-D)*z2 - z1 - (B-D)*y1 + z3 + d1
    - ((A-D)*(A-B)*f3 + (A-D)*f2 - (A-B)*w2 - w1 - (A-B)*y2 + w3 + f1) - hS

/-- measure for the recursion -/
def ddv_M {k : ℕ} (v : Perm (Fin (k + 1))) : ℕ := ∑ p : Fin (k + 1), p.val * (k - (v⁻¹ p).val)

theorem ddv_M_lt {k : ℕ} (i : Fin k) (v : Perm (Fin (k + 1))) (h : v⁻¹ i.succ < v⁻¹ i.castSucc) :
    ddv_M (swap i.castSucc i.succ * v) < ddv_M v := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  have e1 : ddv_M (swap i.castSucc i.succ * v) =
      ∑ p : Fin (k + 1), (swap i.castSucc i.succ p).val * (k - (v⁻¹ p).val) := by
    unfold ddv_M
    rw [← Equiv.sum_comp (swap i.castSucc i.succ)]
    apply Finset.sum_congr rfl
    intro p _
    rw [mul_inv_rev, swap_inv, Perm.mul_apply, swap_apply_self]
  have e2 : ((ddv_M (swap i.castSucc i.succ * v) : ℕ) : ℤ) - (ddv_M v : ℕ) =
      ∑ p : Fin (k + 1), ((if i.castSucc = p then ((k - (v⁻¹ p).val : ℕ) : ℤ) else 0)
        - (if i.succ = p then ((k - (v⁻¹ p).val : ℕ) : ℤ) else 0)) := by
    rw [e1]
    unfold ddv_M
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rw [← sub_mul]
    by_cases h1 : p = i.castSucc
    · subst h1
      rw [swap_apply_left, if_pos rfl, if_neg hne.symm]; simp
    · by_cases h2 : p = i.succ
      · subst h2
        rw [swap_apply_right, if_pos rfl, if_neg hne]; simp
      · rw [swap_apply_of_ne_of_ne h1 h2, if_neg (Ne.symm h1), if_neg (Ne.symm h2)]; simp
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq] at e2
  simp only [Finset.mem_univ, if_true] at e2
  have h3 : (v⁻¹ i.succ).val < (v⁻¹ i.castSucc).val := h
  have h4 := (v⁻¹ i.castSucc).isLt
  omega

theorem ddv_eq_one {k : ℕ} (v : Perm (Fin (k + 1)))
    (h : ¬ ∃ i : Fin k, v⁻¹ i.succ < v⁻¹ i.castSucc) : v = 1 := by
  have h1 : StrictMono (v⁻¹ : Perm (Fin (k + 1))) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    refine lt_of_le_of_ne (not_lt.1 fun hh => h ⟨i, hh⟩) ?_
    intro h2
    exact (Fin.castSucc_lt_succ (i := i)).ne ((v⁻¹).injective h2)
  have h2 : (StrictMono.orderIsoOfSurjective _ h1 (v⁻¹).surjective) = OrderIso.refl _ :=
    Subsingleton.elim _ _
  have h3 : v⁻¹ = 1 := by
    ext x
    have := congrArg (fun e : Fin (k + 1) ≃o Fin (k + 1) => e x) h2
    simpa using congrArg Fin.val this
  exact inv_eq_one.1 h3

/-- divided difference operator of a permutation v (positions → values) -/
noncomputable def ddv {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (v : Perm (Fin (k + 1))) (f : PP k R) : PP k R :=
  if h : ∃ i : Fin k, v⁻¹ i.succ < v⁻¹ i.castSucc then
    dd h.choose (ddv (swap h.choose.castSucc h.choose.succ * v) f) else f
termination_by ddv_M v
decreasing_by exact ddv_M_lt _ _ h.choose_spec

theorem ddv_one {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (f : PP k R) : ddv 1 f = f := by
  rw [ddv, dif_neg]
  rintro ⟨i, h⟩
  exact absurd h (not_lt.2 (Fin.castSucc_lt_succ).le)

theorem ddv_ex {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (v : Perm (Fin (k + 1)))
    (h : ∃ i : Fin k, v⁻¹ i.succ < v⁻¹ i.castSucc) :
    ∃ i : Fin k, v⁻¹ i.succ < v⁻¹ i.castSucc ∧ ∀ f : PP k R,
      ddv v f = dd i (ddv (swap i.castSucc i.succ * v) f) :=
  ⟨h.choose, h.choose_spec, fun f => by rw [ddv, dif_pos h]⟩

theorem ddv_inv_mul {k : ℕ} (i : Fin k) (v : Perm (Fin (k + 1))) (x : Fin (k + 1)) :
    (swap i.castSucc i.succ * v)⁻¹ x = v⁻¹ (swap i.castSucc i.succ x) := by
  rw [mul_inv_rev, swap_inv, Perm.mul_apply]

theorem ddv_diamond {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (v : Perm (Fin (k + 1)))
    (IH : ∀ u : Perm (Fin (k + 1)), ddv_M u < ddv_M v → ∀ i : Fin k, u⁻¹ i.succ < u⁻¹ i.castSucc →
      ∀ f : PP k R, ddv u f = dd i (ddv (swap i.castSucc i.succ * u) f))
    (i j : Fin k) (hij : i.val < j.val) (hi : v⁻¹ i.succ < v⁻¹ i.castSucc)
    (hj : v⁻¹ j.succ < v⁻¹ j.castSucc) (f : PP k R) :
    dd i (ddv (swap i.castSucc i.succ * v) f) = dd j (ddv (swap j.castSucc j.succ * v) f) := by
  have Mi := ddv_M_lt i v hi
  have Mj := ddv_M_lt j v hj
  rcases Nat.lt_or_ge (i.val + 1) j.val with h | h
  · have e1 : j.castSucc ≠ i.castSucc := by simp [Fin.ext_iff]; omega
    have e2 : j.castSucc ≠ i.succ := by simp [Fin.ext_iff]; omega
    have e3 : j.succ ≠ i.castSucc := by simp [Fin.ext_iff]; omega
    have e4 : j.succ ≠ i.succ := by simp [Fin.ext_iff]; omega
    have h1 : (swap i.castSucc i.succ * v)⁻¹ j.succ < (swap i.castSucc i.succ * v)⁻¹ j.castSucc := by
      rw [ddv_inv_mul, ddv_inv_mul, swap_apply_of_ne_of_ne e1 e2, swap_apply_of_ne_of_ne e3 e4]
      exact hj
    have h2 : (swap j.castSucc j.succ * v)⁻¹ i.succ < (swap j.castSucc j.succ * v)⁻¹ i.castSucc := by
      rw [ddv_inv_mul, ddv_inv_mul, swap_apply_of_ne_of_ne e1.symm e3.symm,
        swap_apply_of_ne_of_ne e2.symm e4.symm]
      exact hi
    rw [IH _ Mi j h1 f, IH _ Mj i h2 f, dd_comm i j h, ← mul_assoc, ← mul_assoc, dd_swap_comm i j h]
  · have h : i.succ = j.castSucc := by
      ext; simp; omega
    have e1 : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
    have e2 : i.succ ≠ j.succ := by rw [h]; exact (Fin.castSucc_lt_succ).ne
    have e3 : i.castSucc ≠ j.succ := by
      have := congrArg Fin.val h
      simp [Fin.ext_iff] at this ⊢; omega
    have b := fun f : PP k R => dd_braid i j h f
    have IHj := fun u hu => IH u hu j
    rw [← h] at hj Mj IHj ⊢
    have hij' := hj.trans hi
    have h1 : (swap i.castSucc i.succ * v)⁻¹ j.succ < (swap i.castSucc i.succ * v)⁻¹ i.succ := by
      rw [ddv_inv_mul, ddv_inv_mul, swap_apply_of_ne_of_ne e3.symm e2.symm, swap_apply_right]
      exact hij'
    have h2 : (swap i.succ j.succ * v)⁻¹ i.succ < (swap i.succ j.succ * v)⁻¹ i.castSucc := by
      rw [mul_inv_rev, swap_inv, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne e1 e3,
        swap_apply_left]
      exact hij'
    have M1 := ddv_M_lt j (swap i.castSucc i.succ * v) (by rw [← h]; exact h1)
    have M2 := ddv_M_lt i (swap i.succ j.succ * v) h2
    rw [← h] at M1
    have h3 : (swap i.succ j.succ * (swap i.castSucc i.succ * v))⁻¹ i.succ <
        (swap i.succ j.succ * (swap i.castSucc i.succ * v))⁻¹ i.castSucc := by
      rw [mul_inv_rev, swap_inv, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne e1 e3,
        swap_apply_left, ddv_inv_mul, ddv_inv_mul, swap_apply_of_ne_of_ne e3.symm e2.symm,
        swap_apply_left]
      exact hj
    have h4 : (swap i.castSucc i.succ * (swap i.succ j.succ * v))⁻¹ j.succ <
        (swap i.castSucc i.succ * (swap i.succ j.succ * v))⁻¹ i.succ := by
      rw [ddv_inv_mul, ddv_inv_mul, swap_apply_of_ne_of_ne e3.symm e2.symm, swap_apply_right,
        mul_inv_rev, swap_inv, Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne e1 e3,
        swap_apply_right]
      exact hi
    rw [IHj _ Mi h1 f, IH _ (M1.trans Mi) i h3 f, IH _ Mj i h2 f, IHj _ (M2.trans Mj) h4 f, b]
    have hs := congrArg (fun w => w * v) (dd_swap_braid e1 e2 e3)
    simp only [mul_assoc] at hs ⊢
    rw [hs]

theorem ddv_step {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (n : ℕ) : ∀ (v : Perm (Fin (k + 1))),
    ddv_M v = n → ∀ i : Fin k, v⁻¹ i.succ < v⁻¹ i.castSucc → ∀ f : PP k R,
      ddv v f = dd i (ddv (swap i.castSucc i.succ * v) f) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv i hi f
    subst hv
    have IH := fun u hu => ih (ddv_M u) hu u rfl
    obtain ⟨j, hj, e⟩ := ddv_ex (R := R) v ⟨i, hi⟩
    rw [e]
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (ddv_diamond v IH i j h hi hj f).symm
    · rw [Fin.ext h]
    · exact ddv_diamond v IH j i h hj hi f

theorem ddv_asc {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (v : Perm (Fin (k + 1)))
    (h : v⁻¹ i.castSucc < v⁻¹ i.succ) (f : PP k R) :
    dd i (ddv v f) = ddv (swap i.castSucc i.succ * v) f := by
  rw [ddv_step _ (swap i.castSucc i.succ * v) rfl i _ f, ← mul_assoc, swap_mul_self, one_mul]
  rw [ddv_inv_mul, ddv_inv_mul, swap_apply_left, swap_apply_right]
  exact h

theorem ddv_desc {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (v : Perm (Fin (k + 1)))
    (h : v⁻¹ i.succ < v⁻¹ i.castSucc) (f : PP k R) : dd i (ddv v f) = 0 := by
  rw [ddv_step _ v rfl i h f, dd_dd]

theorem ddv_induct {k : ℕ} (P : Perm (Fin (k + 1)) → Prop) (h1 : P 1)
    (hs : ∀ (i : Fin k) (v : Perm (Fin (k + 1))), v⁻¹ i.castSucc < v⁻¹ i.succ → P v →
      P (swap i.castSucc i.succ * v)) (v : Perm (Fin (k + 1))) : P v := by
  induction hn : ddv_M v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    subst hn
    by_cases h : ∃ i : Fin k, v⁻¹ i.succ < v⁻¹ i.castSucc
    · obtain ⟨i, hi⟩ := h
      have := hs i (swap i.castSucc i.succ * v) (by
        rw [ddv_inv_mul, ddv_inv_mul, swap_apply_left, swap_apply_right]; exact hi)
        (ih _ (ddv_M_lt i v hi) _ rfl)
      rwa [← mul_assoc, swap_mul_self, one_mul] at this
    · rw [ddv_eq_one v h]; exact h1

theorem ddv_add {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (v : Perm (Fin (k + 1))) (f g : PP k R) :
    ddv v (f + g) = ddv v f + ddv v g := by
  induction v using ddv_induct with
  | h1 => simp only [ddv_one]
  | hs i v h ih => rw [← ddv_asc i v h, ← ddv_asc i v h, ← ddv_asc i v h, ih, dd_add]

theorem ddv_C_mul {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (v : Perm (Fin (k + 1))) (c : R) (f : PP k R) :
    ddv v (C c * f) = C c * ddv v f := by
  induction v using ddv_induct with
  | h1 => simp only [ddv_one]
  | hs i v h ih => rw [← ddv_asc i v h, ← ddv_asc i v h, ih, dd_C_mul]

theorem ddv_map {k : ℕ} {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (φ : R →+* S)
    (v : Perm (Fin (k + 1))) (f : PP k R) : map φ (ddv v f) = ddv v (map φ f) := by
  induction v using ddv_induct with
  | h1 => simp only [ddv_one]
  | hs i v h ih => rw [← ddv_asc i v h, ← ddv_asc i v h, dd_map, ih]

theorem ddv_inv_self {k : ℕ} (v : Perm (Fin (k + 1))) (x : Fin (k + 1)) : v⁻¹ (v x) = x := by simp

theorem ddv_self_inv {k : ℕ} (v : Perm (Fin (k + 1))) (x : Fin (k + 1)) : v (v⁻¹ x) = x := by simp

theorem ddv_swap_val {n : ℕ} (a c x : Fin n) :
    (x.val = a.val ∧ (swap a c x).val = c.val) ∨ (x.val = c.val ∧ (swap a c x).val = a.val) ∨
      (x.val ≠ a.val ∧ x.val ≠ c.val ∧ (swap a c x).val = x.val) := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · left; exact ⟨congrArg Fin.val h1, rfl⟩
  · right; left; exact ⟨congrArg Fin.val h2, rfl⟩
  · right; right; exact ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), rfl⟩

/-- v * swap a c is covered by v in Bruhat order, a < c -/
def Cov {k : ℕ} (v : Perm (Fin (k + 1))) (a c : Fin (k + 1)) : Prop :=
  a < c ∧ v c < v a ∧ ∀ e, a < e → e < c → ¬ (v c < v e ∧ v e < v a)

theorem ddv_cov {k : ℕ} (i : Fin k) (v : Perm (Fin (k + 1)))
    (h : v⁻¹ i.castSucc < v⁻¹ i.succ) (a c : Fin (k + 1)) :
    Cov (swap i.castSucc i.succ * v) a c ↔
      (Cov v a c ∧ (v * swap a c)⁻¹ i.castSucc < (v * swap a c)⁻¹ i.succ) ∨
      (a = v⁻¹ i.castSucc ∧ c = v⁻¹ i.succ) := by
  obtain ⟨α, hα⟩ : ∃ α, α = v⁻¹ i.castSucc := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = v⁻¹ i.succ := ⟨_, rfl⟩
  have key : ∀ e, ((v e).val = i.val ∧ e.val = α.val ∧ ((swap i.castSucc i.succ * v) e).val = i.val + 1) ∨
      ((v e).val = i.val + 1 ∧ e.val = β.val ∧ ((swap i.castSucc i.succ * v) e).val = i.val) ∨
      ((v e).val ≠ i.val ∧ (v e).val ≠ i.val + 1 ∧ e.val ≠ α.val ∧ e.val ≠ β.val ∧
        ((swap i.castSucc i.succ * v) e).val = (v e).val) := by
    intro e
    rw [Perm.mul_apply]
    by_cases h1 : v e = i.castSucc
    · left
      refine ⟨by rw [h1]; rfl, ?_, by rw [h1, swap_apply_left]; rfl⟩
      rw [hα, ← h1, ddv_inv_self]
    · by_cases h2 : v e = i.succ
      · right; left
        refine ⟨by rw [h2]; rfl, ?_, by rw [h2, swap_apply_right]; rfl⟩
        rw [hβ, ← h2, ddv_inv_self]
      · right; right
        refine ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), fun h => h1 ?_, fun h => h2 ?_, ?_⟩
        · rw [Fin.ext h, hα, ddv_self_inv]
        · rw [Fin.ext h, hβ, ddv_self_inv]
        · rw [swap_apply_of_ne_of_ne h1 h2]
  rw [mul_inv_rev, swap_inv, Perm.mul_apply, Perm.mul_apply, ← hα, ← hβ]
  rw [← hα, ← hβ] at h
  have vα : v α = i.castSucc := by rw [hα, ddv_self_inv]
  have vβ : v β = i.succ := by rw [hβ, ddv_self_inv]
  have uα : (swap i.castSucc i.succ * v) α = i.succ := by rw [Perm.mul_apply, vα, swap_apply_left]
  have uβ : (swap i.castSucc i.succ * v) β = i.castSucc := by rw [Perm.mul_apply, vβ, swap_apply_right]
  generalize swap i.castSucc i.succ * v = u at *
  have L : ∀ e e', ¬ (e = α ∧ e' = β) → ¬ (e = β ∧ e' = α) → (u e < u e' ↔ v e < v e') := by
    intro e e' n1 n2
    have k1 := key e
    have k2 := key e'
    rw [Fin.ext_iff, Fin.ext_iff] at n1 n2
    rw [Fin.lt_def, Fin.lt_def]
    clear key hα hβ h vα vβ uα uβ
    rcases k1 with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p4, p5, p3⟩ <;>
      rcases k2 with ⟨q1, q2, q3⟩ | ⟨q1, q2, q3⟩ | ⟨q1, q2, q4, q5, q3⟩ <;> rw [p3, q3] <;> omega
  have hlt : i.castSucc < i.succ := Fin.castSucc_lt_succ
  have hnone : ∀ x : Fin (k + 1), i.castSucc < x → ¬ x < i.succ := fun x h1 h2 => by
    rw [Fin.lt_def, Fin.val_castSucc] at h1
    rw [Fin.lt_def, Fin.val_succ] at h2
    omega
  clear key hα hβ
  by_cases hac : a = α ∧ c = β
  · obtain ⟨rfl, rfl⟩ := hac
    refine ⟨fun _ => Or.inr ⟨rfl, rfl⟩, fun _ => ⟨h, ?_, fun e _ _ he => ?_⟩⟩
    · rw [uα, uβ]; exact hlt
    · rw [uα, uβ] at he; exact hnone _ he.1 he.2
  · have hca : a < c → ¬ (c = α ∧ a = β) := fun h1 h2 => by
      rw [h2.1, h2.2] at h1; exact lt_asymm h h1
    constructor
    · rintro ⟨h1, h2, h3⟩
      have g2 := (L c a (fun h' => hca h1 h') (fun h' => hac ⟨h'.2, h'.1⟩)).1 h2
      refine Or.inl ⟨⟨h1, g2, fun e he1 he2 he => h3 e he1 he2 ⟨(L c e ?_ ?_).2 he.1, (L e a ?_ ?_).2 he.2⟩⟩, ?_⟩
      · rintro ⟨rfl, rfl⟩; exact lt_asymm h he2
      · rintro ⟨rfl, rfl⟩; rw [vα, vβ] at he; exact lt_asymm hlt he.1
      · rintro ⟨rfl, rfl⟩; exact lt_asymm h he1
      · rintro ⟨rfl, rfl⟩; rw [vα, vβ] at he; exact lt_asymm hlt he.2
      · rcases eq_or_ne a α with rfl | a1
        · have c1 : c ≠ β := fun h' => hac ⟨rfl, h'⟩
          rw [swap_apply_left, swap_apply_of_ne_of_ne h.ne' c1.symm]
          refine lt_of_le_of_ne (not_lt.1 fun h' => h3 β h h' ⟨?_, by rw [uα, uβ]; exact hlt⟩) c1
          refine lt_of_le_of_ne (not_lt.1 fun h4 => ?_) fun h4 => c1 (u.injective h4)
          rw [uβ] at h4; rw [uα] at h2; exact hnone _ h4 h2
        · rcases eq_or_ne a β with rfl | a2
          · rw [swap_apply_left, swap_apply_of_ne_of_ne h.ne (h.trans h1).ne]; exact h.trans h1
          · rcases eq_or_ne c α with rfl | c1
            · rw [swap_apply_right, swap_apply_of_ne_of_ne a2.symm h.ne']; exact h1.trans h
            · rcases eq_or_ne c β with rfl | c2
              · rw [swap_apply_right, swap_apply_of_ne_of_ne a1.symm c1.symm]
                refine lt_of_le_of_ne (not_lt.1 fun h' => h3 α h' h ⟨by rw [uα, uβ]; exact hlt, ?_⟩) a1.symm
                refine lt_of_le_of_ne (not_lt.1 fun h4 => ?_) fun h4 => a1 (u.injective h4).symm
                rw [uα] at h4; rw [uβ] at h2; exact hnone _ h2 h4
              · rw [swap_apply_of_ne_of_ne a1.symm c1.symm, swap_apply_of_ne_of_ne a2.symm c2.symm]; exact h
    · rintro (⟨⟨h1, h2, h3⟩, h4⟩ | hh)
      · refine ⟨h1, (L c a (fun h' => hca h1 h') (fun h' => hac ⟨h'.2, h'.1⟩)).2 h2, fun e he1 he2 he =>
          h3 e he1 he2 ⟨(L c e ?_ ?_).1 he.1, (L e a ?_ ?_).1 he.2⟩⟩
        · rintro ⟨rfl, rfl⟩; exact lt_asymm h he2
        · rintro ⟨rfl, rfl⟩
          rw [swap_apply_right, swap_apply_of_ne_of_ne he1.ne' he2.ne] at h4
          exact lt_asymm h4 he1
        · rintro ⟨rfl, rfl⟩; exact lt_asymm h he1
        · rintro ⟨rfl, rfl⟩
          rw [swap_apply_left, swap_apply_of_ne_of_ne he1.ne' he2.ne] at h4
          exact lt_asymm h4 he2
      · exact absurd hh hac

open Classical in
theorem ddv_X_mul {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (v : Perm (Fin (k + 1))) (a : Fin (k + 1)) (f : PP k R) :
    ddv v (X a * f) = X (v a) * ddv v f
      + (∑ c, if Cov v a c then ddv (v * swap a c) f else 0)
      - (∑ c, if Cov v c a then ddv (v * swap a c) f else 0) := by
  induction v using ddv_induct with
  | h1 =>
    have h : ∀ a c : Fin (k + 1), ¬ Cov 1 a c := fun a c h => lt_asymm h.1 h.2.1
    simp only [ddv_one, h, if_false, Finset.sum_const_zero, Perm.coe_one, id, add_zero, sub_zero]
  | hs i v h ih =>
    have hst : ∀ a c, dd i (ddv (v * swap a c) f) =
        if (v * swap a c)⁻¹ i.castSucc < (v * swap a c)⁻¹ i.succ then
          ddv (swap i.castSucc i.succ * v * swap a c) f else 0 := by
      intro a c
      split_ifs with h1
      · rw [ddv_asc i _ h1, mul_assoc]
      · refine ddv_desc i _ (lt_of_le_of_ne (not_lt.1 h1) fun h2 => ?_) f
        exact (Fin.castSucc_lt_succ (i := i)).ne ((v * swap a c)⁻¹.injective h2).symm
    have hab : swap i.castSucc i.succ * v * swap (v⁻¹ i.castSucc) (v⁻¹ i.succ) = v := by
      ext x
      congr 1
      rw [Perm.mul_apply, Perm.mul_apply]
      have : v (swap (v⁻¹ i.castSucc) (v⁻¹ i.succ) x) = swap i.castSucc i.succ (v x) := by
        rw [swap_apply_def, swap_apply_def]
        simp only [Perm.eq_inv_iff_eq]
        split_ifs <;> simp
      rw [this, swap_apply_self]
    have hnc : ¬ Cov v (v⁻¹ i.castSucc) (v⁻¹ i.succ) := by
      intro h1
      have := h1.2.1
      rw [ddv_self_inv, ddv_self_inv] at this
      exact lt_asymm this (Fin.castSucc_lt_succ)
    have term : ∀ a c, (if Cov (swap i.castSucc i.succ * v) a c then
          ddv (swap i.castSucc i.succ * v * swap a c) f else 0) =
        dd i (if Cov v a c then ddv (v * swap a c) f else 0) +
          if a = v⁻¹ i.castSucc ∧ c = v⁻¹ i.succ then ddv v f else 0 := by
      intro a c
      by_cases h1 : a = v⁻¹ i.castSucc ∧ c = v⁻¹ i.succ
      · rw [if_pos ((ddv_cov i v h a c).2 (Or.inr h1)), if_pos h1, h1.1, h1.2, if_neg hnc, hab,
          dd_zero, zero_add]
      · rw [if_neg h1, add_zero]
        by_cases h2 : Cov v a c
        · rw [if_pos h2, hst]
          refine if_congr ?_ rfl rfl
          rw [ddv_cov i v h a c]
          simp only [h1, h2, or_false, true_and]
        · rw [if_neg h2, dd_zero, if_neg]
          rw [ddv_cov i v h a c]
          simp only [h1, h2, or_false, false_and, not_false_iff]
    have S1 : (∑ c, if Cov (swap i.castSucc i.succ * v) a c then
          ddv (swap i.castSucc i.succ * v * swap a c) f else 0) =
        dd i (∑ c, if Cov v a c then ddv (v * swap a c) f else 0) +
          if v a = i.castSucc then ddv v f else 0 := by
      rw [Finset.sum_congr rfl fun c _ => term a c, Finset.sum_add_distrib, dd_sum]
      congr 1
      have h0 : a = v⁻¹ i.castSucc ↔ v a = i.castSucc := Perm.eq_inv_iff_eq
      simp only [h0]
      by_cases h1 : v a = i.castSucc
      · simp only [h1, true_and, if_true, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [h1, false_and, if_false, Finset.sum_const_zero]
    have S2 : (∑ c, if Cov (swap i.castSucc i.succ * v) c a then
          ddv (swap i.castSucc i.succ * v * swap a c) f else 0) =
        dd i (∑ c, if Cov v c a then ddv (v * swap a c) f else 0) +
          if v a = i.succ then ddv v f else 0 := by
      simp only [swap_comm a]
      rw [Finset.sum_congr rfl fun c _ => term c a, Finset.sum_add_distrib, dd_sum]
      congr 1
      have h0 : a = v⁻¹ i.succ ↔ v a = i.succ := Perm.eq_inv_iff_eq
      simp only [h0]
      by_cases h1 : v a = i.succ
      · simp only [h1, and_true, if_true, Finset.sum_ite_eq', Finset.mem_univ]
      · simp only [h1, and_false, if_false, Finset.sum_const_zero]
    rw [S1, S2, ← ddv_asc i v h, ← ddv_asc i v h, ih, dd_sub, dd_add, dd_X_mul, Perm.mul_apply]
    ring

/-- E_j(z) = ∑ C(j,i) (k+1-j)(k+2-j)...(k-j+i) z^(j-i) -/
noncomputable def E (k j : ℕ) (R : Type) [CommRing R] : Polynomial R :=
  ∑ i ∈ Finset.range (j + 1), Polynomial.C ((j.choose i * (k + 1 - j).ascFactorial i : ℕ) : R) * Polynomial.X ^ (j - i)

/-- the class X(y) = ∏_a E_{k-a}(y_a) -/
noncomputable def XX (k : ℕ) (R : Type) [CommRing R] : PP k R :=
  ∏ a : Fin (k + 1), Polynomial.aeval (X a) (E k (k - a.val) R)

/-- D_v = (∂_v X)(0) -/
noncomputable def D {k : ℕ} (R : Type) [CommRing R] [IsDomain R] (v : Perm (Fin (k + 1))) : R :=
  constantCoeff (ddv v (XX k R))

/-! ### normalisation -/

noncomputable def nm_G {k : ℕ} (v : Perm (Fin (k + 1))) (f : PP k ℚ) : ℚ := constantCoeff (ddv v f)

theorem nm_G_add {k : ℕ} (v : Perm (Fin (k + 1))) (f g : PP k ℚ) : nm_G v (f + g) = nm_G v f + nm_G v g := by
  simp [nm_G, ddv_add]

theorem nm_G_C_mul {k : ℕ} (v : Perm (Fin (k + 1))) (c : ℚ) (f : PP k ℚ) : nm_G v (C c * f) = c * nm_G v f := by
  simp [nm_G, ddv_C_mul]

open Classical in
theorem nm_G_X_mul {k : ℕ} (v : Perm (Fin (k + 1))) (a : Fin (k + 1)) (f : PP k ℚ) :
    nm_G v (X a * f) = (∑ c, if Cov v a c then nm_G (v * swap a c) f else 0)
      - (∑ c, if Cov v c a then nm_G (v * swap a c) f else 0) := by
  simp only [nm_G, ddv_X_mul, map_sub, map_add, map_mul, constantCoeff_X, zero_mul, zero_add, map_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;> split_ifs <;> simp

theorem nm_cov_flip {k : ℕ} (v : Perm (Fin (k + 1))) (a c : Fin (k + 1)) :
    Cov (v * swap a c) a c ↔ Cov (Fin.revPerm * v) a c := by
  unfold Cov
  refine and_congr_right fun hac => ?_
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, Fin.revPerm_apply, Fin.rev_lt_rev]
  refine and_congr_right fun _ => forall_congr' fun e => forall_congr' fun h1 => forall_congr' fun h2 => ?_
  rw [swap_apply_of_ne_of_ne h1.ne' h2.ne]
  tauto

theorem nm_cov_flip' {k : ℕ} (v : Perm (Fin (k + 1))) (a c : Fin (k + 1)) :
    Cov (v * swap a c) c a ↔ Cov (Fin.revPerm * v) c a := by
  rw [swap_comm]; exact nm_cov_flip v c a

noncomputable def nm_B {k : ℕ} (f h : PP k ℚ) : ℚ := ∑ v : Perm (Fin (k + 1)), nm_G v f * nm_G (Fin.revPerm * v) h

theorem nm_B_X {k : ℕ} (a : Fin (k + 1)) (f h : PP k ℚ) : nm_B (X a * f) h = nm_B f (X a * h) := by
  classical
  unfold nm_B
  simp only [nm_G_X_mul, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Perm (Fin (k + 1))))]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Fintype.sum_equiv (Equiv.mulRight (swap a c)) _ _ fun v => ?_
    have h := nm_cov_flip (v * swap a c) a c
    rw [mul_assoc, swap_mul_self, mul_one] at h
    simp only [Equiv.coe_mulRight, mul_assoc, swap_mul_self, mul_one]
    by_cases hc : Cov v a c
    · rw [if_pos hc, if_pos (h.1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (h.2 h'))]; simp
  · rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Perm (Fin (k + 1))))]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine Fintype.sum_equiv (Equiv.mulRight (swap a c)) _ _ fun v => ?_
    have h := nm_cov_flip' (v * swap a c) a c
    rw [mul_assoc, swap_mul_self, mul_one] at h
    simp only [Equiv.coe_mulRight, mul_assoc, swap_mul_self, mul_one]
    by_cases hc : Cov v c a
    · rw [if_pos hc, if_pos (h.1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc (h.2 h'))]; simp

theorem nm_B_eq {k : ℕ} (f : PP k ℚ) : ∀ h : PP k ℚ, nm_B f h = nm_B 1 (f * h) := by
  induction f using MvPolynomial.induction_on with
  | C c =>
    intro h
    have := fun v : Perm (Fin (k + 1)) => nm_G_C_mul v c 1
    simp only [mul_one] at this
    simp only [nm_B, this, nm_G_C_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  | add p q hp hq =>
    intro h
    have h1 : nm_B (p + q) h = nm_B p h + nm_B q h := by
      simp only [nm_B, nm_G_add, add_mul, Finset.sum_add_distrib]
    have h2 : nm_B 1 ((p + q) * h) = nm_B 1 (p * h) + nm_B 1 (q * h) := by
      simp only [nm_B, nm_G_add, add_mul, mul_add, Finset.sum_add_distrib]
    rw [h1, h2, hp, hq]
  | mul_X p a hp =>
    intro h
    rw [mul_comm p, nm_B_X, hp]
    congr 1; ring

theorem nm_ind {k : ℕ} {P : Perm (Fin (k + 1)) → Prop} (h1 : P 1)
    (hs : ∀ (i : Fin k) (u : Perm (Fin (k + 1))), u⁻¹ i.castSucc < u⁻¹ i.succ → P u →
      P (swap i.castSucc i.succ * u)) : ∀ v, P v := by
  have wf : WellFounded (InvImage (· < ·) fun v : Perm (Fin (k + 1)) => toLex (⇑v⁻¹)) :=
    InvImage.wf _ wellFounded_lt
  intro v
  induction v using wf.induction with
  | _ v ih =>
  by_cases hv : ∀ i : Fin k, v⁻¹ i.castSucc < v⁻¹ i.succ
  · have hm : StrictMono (⇑v⁻¹) := Fin.strictMono_iff_lt_succ.2 hv
    have : (⇑v⁻¹) = id := hm.eq_id
    have h2 : v⁻¹ = 1 := Equiv.ext fun x => congrFun this x
    rw [inv_eq_one] at h2
    rw [h2]; exact h1
  · push Not at hv
    obtain ⟨i, hi⟩ := hv
    have hlt : v⁻¹ i.succ < v⁻¹ i.castSucc :=
      lt_of_le_of_ne hi fun h => (Fin.castSucc_lt_succ (i := i)).ne' (v⁻¹.injective h)
    have e : v = swap i.castSucc i.succ * (swap i.castSucc i.succ * v) := by
      rw [← mul_assoc, swap_mul_self, one_mul]
    rw [e]
    refine hs i _ ?_ (ih _ ?_)
    · simpa [mul_inv_rev] using hlt
    · show toLex _ < toLex _
      have := Pi.lex_desc (f := ⇑v⁻¹) (Fin.castSucc_lt_succ (i := i)).le hlt
      simpa [mul_inv_rev, Perm.coe_mul] using this

theorem nm_ne {k : ℕ} (i : Fin k) : (X i.castSucc - X i.succ : PP k ℚ) ≠ 0 := by
  rw [sub_ne_zero]
  exact fun h => (Fin.castSucc_lt_succ (i := i)).ne (X_injective h)

theorem nm_dd_mul {k : ℕ} (i : Fin k) (S f : PP k ℚ) (hS : rename (swap i.castSucc i.succ) S = S) :
    dd i (S * f) = S * dd i f := by
  apply mul_left_cancel₀ (nm_ne i)
  rw [dd_spec, map_mul, hS, mul_left_comm, dd_spec]; ring

theorem nm_dd_zero {k : ℕ} (i : Fin k) (S : PP k ℚ) (hS : rename (swap i.castSucc i.succ) S = S) :
    dd i S = 0 := by
  apply mul_left_cancel₀ (nm_ne i)
  rw [dd_spec, hS]; ring

theorem nm_dd_swap {k : ℕ} (i : Fin k) (f : PP k ℚ) :
    dd i (rename (swap i.castSucc i.succ) f) = C (-1) * dd i f := by
  apply mul_left_cancel₀ (nm_ne i)
  rw [dd_spec, rename_rename, ← Perm.coe_mul, swap_mul_self, mul_left_comm, dd_spec]
  simp

theorem nm_ddv_one {k : ℕ} (v : Perm (Fin (k + 1))) : ddv v (1 : PP k ℚ) = if v = 1 then 1 else 0 := by
  induction v using nm_ind with
  | h1 => simp [ddv_one]
  | hs i u hu ih =>
    rw [← ddv_asc i u hu, ih]
    have h0 : dd i (if u = 1 then (1 : PP k ℚ) else 0) = 0 := by
      apply nm_dd_zero; split_ifs <;> simp
    rw [h0, if_neg]
    intro h
    have h2 : u⁻¹ = swap i.castSucc i.succ := (eq_inv_of_mul_eq_one_left h).symm
    rw [h2] at hu
    simp at hu
    exact absurd hu (by simp [Fin.lt_def])

theorem nm_B_one {k : ℕ} (g : PP k ℚ) : nm_B 1 g = nm_G Fin.revPerm g := by
  unfold nm_B
  rw [Finset.sum_eq_single 1]
  · simp [nm_G, nm_ddv_one]
  · intro v _ hv; simp [nm_G, nm_ddv_one, hv]
  · simp

theorem nm_ddv_symm {k : ℕ} (S f : PP k ℚ) (hS : ∀ i : Fin k, rename (swap i.castSucc i.succ) S = S)
    (v : Perm (Fin (k + 1))) : ddv v (S * f) = S * ddv v f := by
  induction v using nm_ind with
  | h1 => simp [ddv_one]
  | hs i u hu ih => rw [← ddv_asc i u hu, ih, nm_dd_mul i _ _ (hS i), ddv_asc i u hu]

theorem nm_right {k : ℕ} (i : Fin k) (f : PP k ℚ) (v : Perm (Fin (k + 1))) :
    v i.castSucc < v i.succ → ddv v (dd i f) = ddv (v * swap i.castSucc i.succ) f := by
  induction v using nm_ind with
  | h1 =>
    intro _
    rw [ddv_one, one_mul]
    conv_lhs => rw [← ddv_one f]
    rw [ddv_asc i 1 (by simp), mul_one]
  | hs j u hu ih =>
    intro hv
    have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
    have hj : j.castSucc < j.succ := Fin.castSucc_lt_succ
    have key : ¬ (u i.castSucc = j.castSucc ∧ u i.succ = j.succ) := by
      rintro ⟨h1, h2⟩
      simp only [Perm.mul_apply, h1, h2, swap_apply_left, swap_apply_right] at hv
      exact absurd hv (not_lt.2 hj.le)
    have hui : u i.castSucc < u i.succ := by
      by_contra hcon
      have hlt : u i.succ < u i.castSucc :=
        lt_of_le_of_ne (not_lt.1 hcon) fun h => hi.ne' (u.injective h)
      have h3 : u i.succ = j.castSucc ∧ u i.castSucc = j.succ := by
        simp only [Perm.mul_apply, swap_apply_def] at hv
        have e1 : ∀ x : Fin (k + 1), x = j.castSucc ↔ x.val = j.val := fun x => by simp [Fin.ext_iff]
        have e2 : ∀ x : Fin (k + 1), x = j.succ ↔ x.val = j.val + 1 := fun x => by simp [Fin.ext_iff]
        simp only [e1, e2] at hv ⊢
        rw [Fin.lt_def] at hv hlt
        split_ifs at hv <;> simp at hv <;> omega
      have h4 : u⁻¹ j.castSucc = i.succ := by rw [← h3.1]; simp
      have h5 : u⁻¹ j.succ = i.castSucc := by rw [← h3.2]; simp
      rw [h4, h5] at hu
      exact absurd hu (not_lt.2 hi.le)
    rw [← ddv_asc j u hu, ih hui, ddv_asc j _ ?_, mul_assoc]
    rw [mul_inv_rev, Perm.mul_apply, Perm.mul_apply, swap_inv]
    have h6 : ¬ (u⁻¹ j.castSucc = i.castSucc ∧ u⁻¹ j.succ = i.succ) := by
      rintro ⟨h1, h2⟩
      exact key ⟨by rw [← h1]; simp, by rw [← h2]; simp⟩
    generalize u⁻¹ j.castSucc = x at *
    generalize u⁻¹ j.succ = y at *
    have e1 : ∀ x : Fin (k + 1), x = i.castSucc ↔ x.val = i.val := fun x => by simp [Fin.ext_iff]
    have e2 : ∀ x : Fin (k + 1), x = i.succ ↔ x.val = i.val + 1 := fun x => by simp [Fin.ext_iff]
    simp only [swap_apply_def]
    simp only [e1, e2] at h6 ⊢
    rw [Fin.lt_def] at hu ⊢
    split_ifs <;> simp <;> omega

/-- top coefficient functional -/
noncomputable def nm_T {k : ℕ} : PP k ℚ →ₗ[ℚ] ℚ where
  toFun f := nm_G Fin.revPerm f
  map_add' f g := nm_G_add _ f g
  map_smul' c f := by simp only [MvPolynomial.smul_eq_C_mul, nm_G_C_mul, RingHom.id_apply, smul_eq_mul]

theorem nm_T_adj {k : ℕ} (i : Fin k) (f : PP k ℚ) :
    nm_T (rename (swap i.castSucc i.succ) f) = - nm_T f := by
  have h (g : PP k ℚ) : ddv Fin.revPerm g = ddv (Fin.revPerm * swap i.castSucc i.succ) (dd i g) := by
    rw [nm_right, mul_assoc, swap_mul_self, mul_one]
    simp only [Perm.mul_apply, swap_apply_left, swap_apply_right, Fin.revPerm_apply, Fin.rev_lt_rev]
    exact Fin.castSucc_lt_succ
  show constantCoeff _ = - constantCoeff _
  rw [h, nm_dd_swap, ddv_C_mul, h f]; simp

theorem nm_T_perm {k : ℕ} (σ : Perm (Fin (k + 1))) :
    ∀ f : PP k ℚ, nm_T (rename σ f) = ((Perm.sign σ : ℤ) : ℚ) * nm_T f := by
  have hσ : σ ∈ Submonoid.closure (Set.range fun i : Fin k => swap i.castSucc i.succ) := by
    rw [Perm.mclosure_swap_castSucc_succ]; trivial
  induction hσ using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    intro f
    simp only [nm_T_adj, Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]; simp
  | one => intro f; simp
  | mul x y _ _ hx hy =>
    intro f
    rw [Perm.coe_mul, ← rename_rename, hx, hy, Perm.sign_mul]; push_cast; ring

theorem nm_T_eq {k : ℕ} (a b : Fin (k + 1)) (hab : a ≠ b) (f : PP k ℚ) (hf : rename (swap a b) f = f) :
    nm_T f = 0 := by
  have := nm_T_perm (swap a b) f
  rw [hf, Perm.sign_swap hab] at this
  push_cast at this; linarith

theorem nm_G_pow {k : ℕ} (m : ℕ) : ∀ (v : Perm (Fin (k + 1))) (f : PP k ℚ), (v 0).val < m →
    nm_G v (X 0 ^ m * f) = 0 := by
  classical
  induction m with
  | zero => intro v f h; omega
  | succ m ih =>
    intro v f h
    rw [pow_succ', mul_assoc, nm_G_X_mul, Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
    · intro c _
      rw [if_neg]; intro hc; exact absurd hc.1 (by simp)
    · intro c _
      split_ifs with hc
      · apply ih
        have := hc.2.1
        rw [Fin.lt_def] at this
        simp; omega
      · rfl

theorem nm_T_pow {k : ℕ} (a : Fin (k + 1)) (f : PP k ℚ) : nm_T (X a ^ (k + 1) * f) = 0 := by
  have h := nm_T_perm (swap 0 a) (X a ^ (k + 1) * f)
  rw [map_mul, map_pow, rename_X, swap_apply_right] at h
  have h0 : nm_T (X 0 ^ (k + 1) * rename (swap 0 a) f) = 0 := nm_G_pow _ _ _ (Fin.is_lt _)
  rw [h0] at h
  have hs : ((Perm.sign (swap 0 a) : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast (Perm.sign (swap 0 a)).ne_zero
  exact (mul_eq_zero.1 h.symm).resolve_left hs

theorem nm_T_symm {k : ℕ} (S f : PP k ℚ) (hS : ∀ i : Fin k, rename (swap i.castSucc i.succ) S = S) :
    nm_T (S * f) = constantCoeff S * nm_T f := by
  show constantCoeff _ = _ * constantCoeff _
  rw [nm_ddv_symm S f hS, map_mul]

/-- inner step of the staircase evaluation -/
theorem nm_stair_step {k : ℕ} (p : Fin (k + 1)) (g : PP k ℚ)
    (hg : ∀ w : Perm (Fin (k + 1)), (∀ e, e ≤ p → w e = e) → (∀ a b, p < a → a < b → w b < w a) → nm_G w g = 1)
    (j : ℕ) : ∀ w : Perm (Fin (k + 1)), (∀ e, e < p → w e = e) → (w p).val = p.val + j →
      (∀ a b, p < a → a < b → w b < w a) → nm_G w (X p ^ j * g) = 1 := by
  classical
  induction j with
  | zero =>
    intro w h1 h2 h3
    rw [pow_zero, one_mul]
    refine hg w (fun e he => ?_) h3
    rcases he.lt_or_eq with h | h
    · exact h1 e h
    · subst h; exact Fin.ext (by simpa using h2)
  | succ j ih =>
    intro w h1 h2 h3
    have hlt : p.val + j < k + 1 := by have := (w p).is_lt; omega
    obtain ⟨c0, hc0⟩ := w.surjective ⟨p.val + j, hlt⟩
    have hc0v : (w c0).val = p.val + j := by rw [hc0]
    have hpc : p < c0 := by
      by_contra hcon
      rcases (not_lt.1 hcon).lt_or_eq with h | h
      · have := h1 c0 h
        rw [this] at hc0v; rw [Fin.lt_def] at h; omega
      · subst h; omega
    rw [pow_succ', mul_assoc, nm_G_X_mul, Finset.sum_eq_single c0, Finset.sum_eq_zero, sub_zero, if_pos]
    · apply ih
      · intro e he
        rw [Perm.mul_apply, swap_apply_of_ne_of_ne he.ne (he.trans hpc).ne, h1 e he]
      · simp [hc0v]
      · intro a b ha hab
        have hb := ha.trans hab
        have hba := h3 a b ha hab
        have hpa : (w p) ≠ w a := fun h => ha.ne (w.injective h)
        have hpb : (w p) ≠ w b := fun h => hb.ne (w.injective h)
        rw [Ne, Fin.ext_iff] at hpa hpb
        rw [Perm.mul_apply, Perm.mul_apply]
        by_cases hac : a = c0
        · subst hac
          rw [swap_apply_right, swap_apply_of_ne_of_ne hb.ne' hab.ne']
          rw [Fin.lt_def] at hba ⊢; omega
        · by_cases hbc : b = c0
          · subst hbc
            rw [swap_apply_right, swap_apply_of_ne_of_ne ha.ne' hab.ne]
            rw [Fin.lt_def] at hba ⊢; omega
          · rw [swap_apply_of_ne_of_ne ha.ne' hac, swap_apply_of_ne_of_ne hb.ne' hbc]; exact hba
    · refine ⟨hpc, by rw [Fin.lt_def]; omega, fun e he1 he2 h => ?_⟩
      obtain ⟨h4, h5⟩ := h
      rw [Fin.lt_def] at h4 h5; omega
    · intro c _
      rw [if_neg]
      intro hc
      have h4 := hc.1
      have h5 := hc.2.1
      rw [h1 c h4] at h5
      rw [Fin.lt_def] at h4 h5; omega
    · intro c _ hc
      rw [if_neg]
      intro h
      obtain ⟨h4, h5, h6⟩ := h
      have hne : w c ≠ w c0 := fun h => hc (w.injective h)
      rw [Ne, Fin.ext_iff] at hne
      rw [Fin.lt_def] at h5
      have h7 : c0 < c := by
        by_contra hcon
        have := h3 c c0 h4 (lt_of_le_of_ne (not_lt.1 hcon) hc)
        rw [Fin.lt_def] at this; omega
      refine h6 c0 hpc h7 ⟨?_, ?_⟩ <;> rw [Fin.lt_def] <;> omega
    · simp

theorem nm_stair {k : ℕ} (m : ℕ) : ∀ (w : Perm (Fin (k + 1))), m ≤ k + 1 →
    (∀ e : Fin (k + 1), e.val < k + 1 - m → w e = e) →
    (∀ a b : Fin (k + 1), k + 1 - m ≤ a.val → a < b → w b < w a) →
    nm_G w (∏ a ∈ Finset.univ.filter (fun a : Fin (k + 1) => k + 1 - m ≤ a.val), X a ^ (k - a.val)) = 1 := by
  induction m with
  | zero =>
    intro w _ h1 _
    have : w = 1 := Equiv.ext fun e => h1 e (by simpa using e.is_lt)
    subst this
    rw [Finset.prod_eq_one]
    · simp [nm_G, ddv_one]
    · intro x hx
      simp only [Finset.mem_filter] at hx
      have := x.is_lt
      omega
  | succ m ih =>
    intro w hm h1 h2
    set p : Fin (k + 1) := ⟨k - m, by omega⟩ with hp
    have hpv : p.val = k - m := rfl
    have hset : Finset.univ.filter (fun a : Fin (k + 1) => k + 1 - (m + 1) ≤ a.val) =
        insert p (Finset.univ.filter (fun a : Fin (k + 1) => k + 1 - m ≤ a.val)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, hpv]
      omega
    rw [hset, Finset.prod_insert (by simp [hpv]; omega)]
    refine nm_stair_step p _ ?_ (k - p.val) w ?_ ?_ ?_
    · intro u hu1 hu2
      refine ih u (by omega) ?_ ?_
      · intro e he; exact hu1 e (by rw [Fin.le_def]; omega)
      · intro a b ha hab; exact hu2 a b (by rw [Fin.lt_def]; omega) hab
    · intro e he; rw [Fin.lt_def] at he; exact h1 e (by omega)
    · -- w p = k
      have hle := p.is_lt
      obtain ⟨c, hc⟩ := w.surjective (Fin.last k)
      have : c = p := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h | h
        · have h3 := h1 c (by rw [Fin.lt_def] at h; omega)
          rw [h3] at hc; rw [Fin.lt_def] at h; rw [hc] at h; simp at h; omega
        · have h3 := h2 p c (by omega) h
          rw [hc] at h3
          exact absurd h3 (not_lt.2 (Fin.le_last _))
      rw [← this, hc]; rw [this]; simp; omega
    · intro a b ha hab
      rw [Fin.lt_def] at ha
      exact h2 a b (by omega) hab

theorem nm_T_stair (k : ℕ) : nm_T (∏ a : Fin (k + 1), X a ^ (k - a.val) : PP k ℚ) = 1 := by
  have h := nm_stair (k := k) (k + 1) Fin.revPerm le_rfl (fun e he => by omega)
    (fun a b _ hab => by simpa using hab)
  show nm_G Fin.revPerm _ = 1
  simpa using h

/-- polynomials with zero pairing against everything -/
def nm_J (k : ℕ) : Ideal (PP k ℚ) where
  carrier := {f | ∀ h, nm_T (f * h) = 0}
  add_mem' := fun {a b} ha hb h => by rw [add_mul, map_add, ha h, hb h, add_zero]
  zero_mem' := fun h => by rw [zero_mul, map_zero]
  smul_mem' := fun c x hx h => by rw [smul_eq_mul, mul_comm c x, mul_assoc]; exact hx _

theorem nm_T_congr {k : ℕ} (f g : PP k ℚ) (h : f - g ∈ nm_J k) : nm_T f = nm_T g := by
  have := h 1
  rw [mul_one, map_sub] at this; linarith

/-- coefficient vectors to polynomials in y_a -/
noncomputable def nm_L {k : ℕ} (a : Fin (k + 1)) : (Fin (k + 1) → ℚ) →ₗ[ℚ] PP k ℚ :=
  Fintype.linearCombination ℚ (fun b : Fin (k + 1) => (X a ^ (k - b.val) : PP k ℚ))

theorem nm_L_apply {k : ℕ} (a : Fin (k + 1)) (c : Fin (k + 1) → ℚ) :
    nm_L a c = ∑ b, C (c b) * X a ^ (k - b.val) := by
  simp [nm_L, Fintype.linearCombination_apply, MvPolynomial.smul_eq_C_mul]

theorem nm_L_mem {k : ℕ} (a : Fin (k + 1)) (p : Polynomial ℚ) :
    Polynomial.aeval (X a) p - nm_L a (fun b => p.coeff (k - b.val)) ∈ nm_J k := by
  rw [Polynomial.aeval_eq_sum_range' (n := (k + 1) + (p.natDegree + 1)) (by omega), Finset.sum_range_add,
    nm_L_apply]
  have h1 : ∑ b : Fin (k + 1), C (p.coeff (k - b.val)) * (X a : PP k ℚ) ^ (k - b.val) =
      ∑ i ∈ Finset.range (k + 1), p.coeff i • (X a : PP k ℚ) ^ i := by
    rw [Finset.sum_range]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun b => ?_
    rw [MvPolynomial.smul_eq_C_mul, Fin.revPerm_apply, Fin.val_rev, show k + 1 - (b.val + 1) = k - b.val by omega]
  rw [h1, add_sub_cancel_left]
  refine Ideal.sum_mem _ fun i _ => ?_
  intro h
  rw [pow_add, smul_mul_assoc, map_smul, mul_assoc, nm_T_pow, smul_zero]

noncomputable def nm_alt (k : ℕ) : (Fin (k + 1) → ℚ) [⋀^Fin (k + 1)]→ₗ[ℚ] ℚ :=
  { (nm_T (k := k)).compMultilinearMap
      ((MultilinearMap.mkPiAlgebra ℚ (Fin (k + 1)) (PP k ℚ)).compLinearMap (fun a => nm_L a)) with
    map_eq_zero_of_eq' := by
      intro v i j hv hij
      show nm_T (∏ a, nm_L a (v a)) = 0
      refine nm_T_eq i j hij _ ?_
      rw [map_prod]
      refine Fintype.prod_equiv (swap i j) _ _ fun a => ?_
      have : v (swap i j a) = v a := by
        rw [swap_apply_def]; split_ifs with h1 h2
        · rw [h1, hv]
        · rw [h2, hv]
        · rfl
      rw [this, nm_L_apply, nm_L_apply, map_sum]
      simp }

theorem nm_alt_apply {k : ℕ} (v : Fin (k + 1) → Fin (k + 1) → ℚ) :
    nm_alt k v = nm_T (∏ a, nm_L a (v a)) := rfl

theorem nm_det {k : ℕ} (g : Fin (k + 1) → Polynomial ℚ) :
    nm_T (∏ a, Polynomial.aeval (X a) (g a) : PP k ℚ) =
      Matrix.det (Matrix.of fun a b : Fin (k + 1) => (g a).coeff (k - b.val)) := by
  have h1 : nm_T (∏ a, Polynomial.aeval (X a) (g a) : PP k ℚ) =
      nm_T (∏ a, nm_L a (fun b => (g a).coeff (k - b.val))) := by
    apply nm_T_congr
    rw [← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun a _ => Ideal.Quotient.eq.2 (nm_L_mem a (g a))
  rw [h1, ← nm_alt_apply, AlternatingMap.eq_smul_basis_det (Pi.basisFun ℚ (Fin (k + 1))) (nm_alt k)]
  have h2 : nm_alt k (Pi.basisFun ℚ (Fin (k + 1))) = 1 := by
    rw [nm_alt_apply, ← nm_T_stair k]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [nm_L_apply, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h2, one_smul, Pi.basisFun_det_apply]

/-! determinant -/

noncomputable def nm_e (k A r : ℕ) : ℚ := ((Polynomial.X ^ r * (1 + Polynomial.X) ^ (k - r) : Polynomial ℚ).coeff A)

theorem nm_e_eq (k A r : ℕ) : nm_e k A r = if r ≤ A then ((k - r).choose (A - r) : ℚ) else 0 := by
  rw [nm_e, Polynomial.coeff_X_pow_mul', Polynomial.coeff_one_add_X_pow]

theorem nm_E_coeff (k A r : ℕ) (hA : A ≤ k) (hr : r ≤ k) :
    (E k A ℚ).coeff r = (A.factorial : ℚ) / r.factorial * nm_e k A r := by
  rw [nm_e_eq, E, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single (A - r)]
    · rw [if_pos (by omega), mul_one]
      have h1 := Nat.factorial_mul_ascFactorial (k - A) (A - r)
      rw [show k - A + (A - r) = k - r by omega, show k - A + 1 = k + 1 - A by omega] at h1
      have h2 := Nat.choose_mul_factorial_mul_factorial (show A - r ≤ A by omega)
      rw [show A - (A - r) = r by omega] at h2
      have h3 := Nat.choose_mul_factorial_mul_factorial (show A - r ≤ k - r by omega)
      rw [show k - r - (A - r) = k - A by omega] at h3
      have f1 : (r.factorial : ℚ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have f2 : ((k - A).factorial : ℚ) ≠ 0 := by exact_mod_cast (k - A).factorial_ne_zero
      have f3 : ((A - r).factorial : ℚ) ≠ 0 := by exact_mod_cast (A - r).factorial_ne_zero
      have h1' : ((k - A).factorial : ℚ) * ((k + 1 - A).ascFactorial (A - r) : ℚ) = (k - r).factorial := by
        exact_mod_cast h1
      have h2' : (A.choose (A - r) : ℚ) * (A - r).factorial * r.factorial = A.factorial := by exact_mod_cast h2
      have h3' : ((k - r).choose (A - r) : ℚ) * (A - r).factorial * (k - A).factorial = (k - r).factorial := by
        exact_mod_cast h3
      push_cast
      rw [← h2', div_mul_eq_mul_div, eq_div_iff f1]
      apply mul_right_cancel₀ f2
      linear_combination (A.choose (A - r) : ℚ) * r.factorial * (h1' - h3')
    · intro i hi hne
      rw [Finset.mem_range] at hi
      rw [if_neg (by omega), mul_zero]
    · intro h'; simp at h'
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg (by omega), mul_zero]

/-- truncated exp(-z) -/
noncomputable def nm_eps (k : ℕ) : Polynomial ℚ :=
  ∑ j ∈ Finset.range (k + 1), Polynomial.C ((-1) ^ j / (j.factorial : ℚ)) * Polynomial.X ^ j

theorem nm_eps_coeff (k m : ℕ) (hm : m ≤ k) : (nm_eps k).coeff m = (-1) ^ m / (m.factorial : ℚ) := by
  rw [nm_eps, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro i _ h; rw [if_neg h.symm, mul_zero]
  · intro h; simp at h; omega

theorem nm_choose_fact (i j : ℕ) : ((i + j).choose i : ℚ) = (i + j).factorial / (i.factorial * j.factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ i + j by omega)
  rw [show i + j - i = j by omega] at h
  have f1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have f2 : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  rw [eq_div_iff (mul_ne_zero f1 f2), ← mul_assoc]
  exact_mod_cast h

theorem nm_exp_poly (k m : ℕ) (hm : m ≤ k) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal m, ((m.choose x.1 : ℚ) * (-1) ^ x.1) •
      (Polynomial.X ^ x.2 * (1 + Polynomial.X) ^ (k - x.2) : Polynomial ℚ) =
    ((-1) ^ m : ℚ) • (1 + Polynomial.X) ^ (k - m) := by
  have h := (Commute.all (-(1 + Polynomial.X) : Polynomial ℚ) Polynomial.X).add_pow' m
  have h2 : (-(1 + Polynomial.X) + Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) := by
    simp
  rw [h2] at h
  have h3 : (((-1) ^ m : ℚ) • (1 + Polynomial.X) ^ (k - m) : Polynomial ℚ) =
      Polynomial.C (-1) ^ m * (1 + Polynomial.X) ^ (k - m) := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.C_pow]
  rw [h3, h, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [show k - x.2 = x.1 + (k - m) by omega, Polynomial.smul_eq_C_mul, nsmul_eq_mul, neg_pow (1 + Polynomial.X : Polynomial ℚ), pow_add]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast]
  ring

theorem nm_exp (k A m : ℕ) (hA : A ≤ k) (hm : m ≤ k) :
    (nm_eps k * E k A ℚ).coeff m =
      (A.factorial : ℚ) / (k - A).factorial * ((-1) ^ m * (E k (k - A) ℚ).coeff m) := by
  rw [Polynomial.coeff_mul, nm_E_coeff k (k - A) m (by omega) hm]
  have h := congrArg (fun p : Polynomial ℚ => p.coeff A) (nm_exp_poly k m hm)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul,
    Polynomial.coeff_one_add_X_pow] at h
  have h2 : nm_e k (k - A) m = ((k - m).choose A : ℚ) := by
    rw [nm_e_eq]
    split_ifs with h'
    · rw [show k - A - m = (k - m) - A by omega, Nat.choose_symm (by omega)]
    · rw [Nat.choose_eq_zero_of_lt (by omega)]; simp
  have f1 : (m.factorial : ℚ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have f2 : ((k - A).factorial : ℚ) ≠ 0 := by exact_mod_cast (k - A).factorial_ne_zero
  have h3 : (A.factorial : ℚ) / (k - A).factorial * ((-1) ^ m * ((k - A).factorial / m.factorial * nm_e k (k - A) m))
      = (A.factorial : ℚ) / m.factorial * ((-1) ^ m * ((k - m).choose A : ℚ)) := by
    rw [h2]; field_simp
  rw [h3, ← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [nm_eps_coeff k _ (by omega), nm_E_coeff k A _ hA (by omega), ← hx, nm_choose_fact, nm_e]
  have f3 : (x.1.factorial : ℚ) ≠ 0 := by exact_mod_cast x.1.factorial_ne_zero
  have f4 : (x.2.factorial : ℚ) ≠ 0 := by exact_mod_cast x.2.factorial_ne_zero
  have f5 : ((x.1 + x.2).factorial : ℚ) ≠ 0 := by exact_mod_cast (x.1 + x.2).factorial_ne_zero
  field_simp

theorem nm_biv {R : Type*} [CommRing R] (s t : R) (k r : ℕ) (hr : r ≤ k) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, ((r.choose x.1 : R) * (-1) ^ x.1) *
      ((t ^ x.2 * (1 + t) ^ (k - x.2)) * (s ^ x.1 * (1 + s) ^ (k - x.1))) =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, ((r.choose x.1 : R) * (-1) ^ x.1) *
      ((t ^ x.2 * (1 + t) ^ (k - r)) * (s ^ x.1 * (1 + s) ^ (k - r))) := by
  have h1 := (Commute.all (-(s * (1 + t))) (t * (1 + s))).add_pow' r
  have h2 := (Commute.all (-s) t).add_pow' r
  rw [show -(s * (1 + t)) + t * (1 + s) = -s + t by ring, h2] at h1
  have h3 := congrArg (fun x => ((1 + t) * (1 + s)) ^ (k - r) * x) h1
  simp only [Finset.mul_sum] at h3
  refine Eq.trans ?_ (h3.symm.trans ?_)
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [show k - x.2 = x.1 + (k - r) by omega, show k - x.1 = x.2 + (k - r) by omega, nsmul_eq_mul,
      neg_pow (s * (1 + t)), pow_add, pow_add, mul_pow, mul_pow, mul_pow]
    ring
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [nsmul_eq_mul, neg_pow s, mul_pow]
    ring

noncomputable def nm_Phi (A B : ℕ) : Polynomial (Polynomial ℚ) →ₗ[ℚ] ℚ :=
  (Polynomial.lcoeff ℚ A).comp ((Polynomial.lcoeff (Polynomial ℚ) B).restrictScalars ℚ)

theorem nm_Phi_apply (A B : ℕ) (c : ℚ) (p q : Polynomial ℚ) :
    nm_Phi A B (Polynomial.C (Polynomial.C c) * (Polynomial.C p * q.map Polynomial.C)) = c * (p.coeff A * q.coeff B) := by
  simp [nm_Phi, Polynomial.coeff_C_mul]

theorem nm_biv_coeff (k r A B : ℕ) (hr : r ≤ k) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, ((r.choose x.1 : ℚ) * (-1) ^ x.1) * (nm_e k A x.2 * nm_e k B x.1) =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, ((r.choose x.1 : ℚ) * (-1) ^ x.1) *
      ((Polynomial.X ^ x.2 * (1 + Polynomial.X) ^ (k - r) : Polynomial ℚ).coeff A *
       (Polynomial.X ^ x.1 * (1 + Polynomial.X) ^ (k - r) : Polynomial ℚ).coeff B) := by
  have h := congrArg (nm_Phi A B) (nm_biv (Polynomial.X : Polynomial (Polynomial ℚ)) (Polynomial.C Polynomial.X) k r hr)
  rw [map_sum, map_sum] at h
  have key (x : ℕ × ℕ) (n1 n2 : ℕ) : nm_Phi A B (((r.choose x.1 : Polynomial (Polynomial ℚ)) * (-1) ^ x.1) *
      ((Polynomial.C Polynomial.X ^ x.2 * (1 + Polynomial.C Polynomial.X) ^ n1) *
        (Polynomial.X ^ x.1 * (1 + Polynomial.X) ^ n2))) = ((r.choose x.1 : ℚ) * (-1) ^ x.1) *
      ((Polynomial.X ^ x.2 * (1 + Polynomial.X) ^ n1 : Polynomial ℚ).coeff A *
       (Polynomial.X ^ x.1 * (1 + Polynomial.X) ^ n2 : Polynomial ℚ).coeff B) := by
    rw [← nm_Phi_apply]
    congr 1
    simp only [map_mul, map_pow, map_add, map_neg, map_one, map_natCast, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_one, Polynomial.map_X]
  simp only [key] at h
  exact h

noncomputable def nm_Q (n : ℕ) : Polynomial ℚ := ∑ m ∈ Finset.range (n + 1), Polynomial.C ((n.choose m : ℚ) ^ 2) * Polynomial.X ^ m

theorem nm_Q_coeff (n m : ℕ) : (nm_Q n).coeff m = (n.choose m : ℚ) ^ 2 := by
  rw [nm_Q, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  rw [Finset.sum_eq_single m]
  · simp
  · intro i _ h; rw [if_neg h.symm, mul_zero]
  · intro h; rw [Finset.mem_range] at h; rw [Nat.choose_eq_zero_of_lt (by omega)]; simp

theorem nm_Q_eval (n : ℕ) : (nm_Q n).eval 1 = (n.centralBinom : ℚ) := by
  rw [nm_Q, Polynomial.eval_finsetSum, Nat.centralBinom, ← Nat.sum_range_choose_sq]
  simp

noncomputable def nm_P (k r : ℕ) : Polynomial ℚ := (-1 + Polynomial.X) ^ r * nm_Q (k - r)

theorem nm_P_coeff (k r A : ℕ) (hr : r ≤ k) (hA : A ≤ k) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal r, ((r.choose x.1 : ℚ) * (-1) ^ x.1) * (nm_e k A x.2 * nm_e k (k - A) x.1) =
      (nm_P k r).coeff A := by
  rw [nm_biv_coeff k r A (k - A) hr, nm_P, (Commute.all (-1 : Polynomial ℚ) Polynomial.X).add_pow' r, Finset.sum_mul,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have e1 : (r.choose x.1 • ((-1 : Polynomial ℚ) ^ x.1 * Polynomial.X ^ x.2) * nm_Q (k - r)) =
      Polynomial.C ((r.choose x.1 : ℚ) * (-1) ^ x.1) * (Polynomial.X ^ x.2 * nm_Q (k - r)) := by
    rw [nsmul_eq_mul]
    simp only [map_mul, map_pow, map_neg, map_one, map_natCast]; ring
  rw [e1, Polynomial.coeff_C_mul]
  congr 1
  rw [Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul', Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_one_add_X_pow, Polynomial.coeff_one_add_X_pow, nm_Q_coeff]
  by_cases h1 : x.2 ≤ A
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : x.1 ≤ k - A
    · rw [if_pos h2, show k - A - x.1 = (k - r) - (A - x.2) by omega, Nat.choose_symm (by omega)]; ring
    · rw [if_neg h2, Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [if_neg h1, if_neg h1, zero_mul]

theorem nm_P_det (k : ℕ) : Matrix.det (Matrix.of fun r A : Fin (k + 1) => (nm_P k r.val).coeff A.val) =
    ∏ r : Fin (k + 1), ((k - r.val).centralBinom : ℚ) := by
  have hdeg : ∀ r ≤ k, (nm_P k r).natDegree < k + 1 := by
    intro r hr
    have h1 : (nm_Q (k - r)).natDegree ≤ k - r := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      rw [Finset.mem_range] at hi
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have h2 : ((-1 + Polynomial.X : Polynomial ℚ) ^ r).natDegree ≤ r := by
      refine Polynomial.natDegree_pow_le.trans ?_
      have : (-1 + Polynomial.X : Polynomial ℚ).natDegree ≤ 1 := by compute_degree
      nlinarith
    have := Polynomial.natDegree_mul_le (p := (-1 + Polynomial.X : Polynomial ℚ) ^ r) (q := nm_Q (k - r))
    rw [nm_P]; omega
  let U : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := Matrix.of fun A j => (A.val.choose j.val : ℚ)
  have hU : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [U]
    · intro i j hij
      have : i < j := hij
      simp only [U, Matrix.of_apply]
      rw [Nat.choose_eq_zero_of_lt this]; simp
  have hmul : (Matrix.of fun r A : Fin (k + 1) => (nm_P k r.val).coeff A.val) * U =
      Matrix.of fun r j : Fin (k + 1) => (Polynomial.taylor 1 (nm_P k r.val)).coeff j.val := by
    ext r j
    rw [Matrix.mul_apply, Matrix.of_apply, Polynomial.taylor_coeff, Polynomial.hasseDeriv_apply,
      Polynomial.sum_over_range' _ _ (k + 1) (hdeg r.val (by omega)), Polynomial.eval_finsetSum, Finset.sum_range]
    · refine Finset.sum_congr rfl fun A _ => ?_
      simp [U, Polynomial.eval_monomial, mul_comm]
    · intro n; simp
  have hT : ∀ r, Polynomial.taylor 1 (nm_P k r) = Polynomial.X ^ r * Polynomial.taylor 1 (nm_Q (k - r)) := by
    intro r
    rw [nm_P, Polynomial.taylor_mul, Polynomial.taylor_pow]
    congr 2
    simp
  have h1 := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hU, mul_one] at h1
  rw [h1, Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_congr rfl fun r _ => ?_
    rw [Matrix.of_apply, hT, Polynomial.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, Polynomial.taylor_coeff_zero,
      nm_Q_eval]
  · intro i j hij
    have : j < i := hij
    rw [Fin.lt_def] at this
    rw [Matrix.of_apply, hT, Polynomial.coeff_X_pow_mul', if_neg (by omega)]

theorem nm_E_map (k j : ℕ) : (E k j ℤ).map (Int.castRingHom ℚ) = E k j ℚ := by
  rw [E, E, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  simp

theorem nm_XX_map (k : ℕ) : map (Int.castRingHom ℚ) (XX k ℤ) = XX k ℚ := by
  rw [XX, XX, map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← nm_E_map, Polynomial.aeval_eq_sum_range, Polynomial.aeval_def, Polynomial.eval₂_map,
    Polynomial.eval₂_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_X, map_C]
  rfl

theorem nm_D_cast {k : ℕ} (v : Perm (Fin (k + 1))) : ((D ℤ v : ℤ) : ℚ) = D ℚ v := by
  rw [D, D, ← nm_XX_map, ← ddv_map, constantCoeff_map]; rfl

theorem nm_rat (k : ℕ) :
    ∑ v : Perm (Fin (k + 1)), D ℚ v * D ℚ (Fin.revPerm * v) =
      nm_T (∏ a : Fin (k + 1), Polynomial.aeval (X a) (nm_eps k * E k (k - a.val) ℚ * E k (k - a.val) ℚ)) := by
  have h1 : ∑ v : Perm (Fin (k + 1)), D ℚ v * D ℚ (Fin.revPerm * v) = nm_T (XX k ℚ * XX k ℚ) := by
    have := nm_B_eq (XX k ℚ) (XX k ℚ)
    rw [nm_B_one] at this
    exact this
  have h2 := nm_T_symm (∏ a : Fin (k + 1), Polynomial.aeval (X a) (nm_eps k)) (XX k ℚ * XX k ℚ) (by
    intro i
    rw [map_prod]
    refine Fintype.prod_equiv (swap i.castSucc i.succ) _ _ fun a => ?_
    rw [← Polynomial.aeval_algHom_apply, rename_X])
  have h3 : constantCoeff (∏ a : Fin (k + 1), Polynomial.aeval (X a) (nm_eps k) : PP k ℚ) = 1 := by
    rw [map_prod]
    refine Finset.prod_eq_one fun a _ => ?_
    have h4 : constantCoeff (Polynomial.aeval (X a) (nm_eps k) : PP k ℚ) = (nm_eps k).coeff 0 := by
      rw [Polynomial.aeval_eq_sum_range, map_sum, Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [h4, nm_eps_coeff k 0 (Nat.zero_le _)]; simp
  rw [h1, ← one_mul (nm_T _), ← h3, ← h2, XX, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_mul, map_mul, mul_assoc]

theorem nm_entry (k A m : ℕ) (hA : A ≤ k) (hm : m ≤ k) :
    (nm_eps k * E k A ℚ * E k A ℚ).coeff m =
      ((A.factorial : ℚ) * A.factorial) * ((m.factorial : ℚ)⁻¹ * (nm_P k m).coeff A) := by
  rw [Polynomial.coeff_mul, ← nm_P_coeff k m A hm hA, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [nm_exp k A _ hA (by omega), nm_E_coeff k (k - A) _ (by omega) (by omega), nm_E_coeff k A _ hA (by omega),
    ← hx, nm_choose_fact]
  have f2 : ((k - A).factorial : ℚ) ≠ 0 := by exact_mod_cast (k - A).factorial_ne_zero
  have f3 : (x.1.factorial : ℚ) ≠ 0 := by exact_mod_cast x.1.factorial_ne_zero
  have f4 : (x.2.factorial : ℚ) ≠ 0 := by exact_mod_cast x.2.factorial_ne_zero
  have f5 : ((x.1 + x.2).factorial : ℚ) ≠ 0 := by exact_mod_cast (x.1 + x.2).factorial_ne_zero
  field_simp

theorem nm_prod_rev {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ a : Fin (k + 1), f (k - a.val) = ∏ i ∈ Finset.range (k + 1), f i := by
  rw [Finset.prod_range]
  refine Fintype.prod_equiv Fin.revPerm _ _ fun a => ?_
  rw [Fin.revPerm_apply, Fin.val_rev, show k + 1 - (a.val + 1) = k - a.val by omega]

theorem nm_final_det (k : ℕ) :
    Matrix.det (Matrix.of fun a b : Fin (k + 1) =>
      (nm_eps k * E k (k - a.val) ℚ * E k (k - a.val) ℚ).coeff (k - b.val)) =
    (∏ i ∈ Finset.range (k + 1), (i.factorial : ℚ)) * ∏ i ∈ Finset.range (k + 1), (i.centralBinom : ℚ) := by
  have h1 : (Matrix.of fun a b : Fin (k + 1) =>
      (nm_eps k * E k (k - a.val) ℚ * E k (k - a.val) ℚ).coeff (k - b.val)) =
      Matrix.of fun a b : Fin (k + 1) => (((k - a.val).factorial : ℚ) * (k - a.val).factorial) *
        (Matrix.of fun a b : Fin (k + 1) => (((k - b.val).factorial : ℚ)⁻¹) *
          (Matrix.of fun a b : Fin (k + 1) => (nm_P k (k - b.val)).coeff (k - a.val)) a b) a b := by
    ext a b
    simp only [Matrix.of_apply]
    rw [nm_entry k _ _ (by omega) (by omega)]
  have h2 : (Matrix.of fun a b : Fin (k + 1) => (nm_P k (k - b.val)).coeff (k - a.val)) =
      ((Matrix.of fun r A : Fin (k + 1) => (nm_P k r.val).coeff A.val).transpose).submatrix Fin.revPerm Fin.revPerm := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.revPerm_apply, Fin.val_rev]
    rw [show k + 1 - (a.val + 1) = k - a.val by omega, show k + 1 - (b.val + 1) = k - b.val by omega]
  rw [h1, Matrix.det_mul_column, Matrix.det_mul_row, h2, Matrix.det_submatrix_equiv_self, Matrix.det_transpose, nm_P_det,
    nm_prod_rev k (fun i => (i.factorial : ℚ) * i.factorial), nm_prod_rev k (fun i => (i.factorial : ℚ)⁻¹),
    nm_prod_rev k (fun i => (i.centralBinom : ℚ)), ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have f1 : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  field_simp

/-- normalisation -/
theorem norm_sum (k : ℕ) :
    ∑ v : Perm (Fin (k + 1)), D ℤ v * D ℤ (Fin.revPerm * v) =
      ((∏ i ∈ Finset.range (k + 1), i.factorial) * ∏ j ∈ Finset.Icc 1 k, j.centralBinom : ℕ) := by
  have h1 : ∏ i ∈ Finset.range (k + 1), i.centralBinom = ∏ j ∈ Finset.Icc 1 k, j.centralBinom := by
    rw [Finset.prod_range_succ', Nat.centralBinom_zero, mul_one, Finset.range_eq_Ico, Finset.prod_Ico_add']
    rfl
  have h2 := nm_rat k
  rw [nm_det, nm_final_det] at h2
  simp only [← nm_D_cast] at h2
  rw [← h1]
  have h3 : ((∑ v : Perm (Fin (k + 1)), D ℤ v * D ℤ (Fin.revPerm * v) : ℤ) : ℚ) =
      (((∏ i ∈ Finset.range (k + 1), i.factorial) * ∏ i ∈ Finset.range (k + 1), i.centralBinom : ℕ) : ℤ) := by
    push_cast
    exact h2
  exact_mod_cast h3

/-- q(b,a) = ∏_{b ≤ i < a} (i+1)(k-i) (0-based positions) -/
def qq (k b a : ℕ) : ℕ := ∏ i ∈ Finset.Ico b a, (i + 1) * (k - i)

/-- F has weight ≥ w: the coefficient of y^α is divisible by π^⌈(w-|α|)/m⌉ -/
def Wt {k : ℕ} {R : Type} [CommRing R] (π : R) (m w : ℕ) (F : PP k R) : Prop :=
  ∀ α : Fin (k + 1) →₀ ℕ, π ^ ((w - (∑ i, α i) + (m - 1)) / m) ∣ coeff α F

/-- same for one-variable polynomials -/
def Wt1 {R : Type} [CommRing R] (π : R) (m w : ℕ) (F : Polynomial R) : Prop :=
  ∀ i : ℕ, π ^ ((w - i + (m - 1)) / m) ∣ F.coeff i

/-- number of positions in later blocks -/
def aft {k : ℕ} (blk : Fin (k + 1) → ℕ) (a : Fin (k + 1)) : ℕ := (Finset.univ.filter fun c => blk a < blk c).card
/-- size of the block of a -/
def bsz {k : ℕ} (blk : Fin (k + 1) → ℕ) (a : Fin (k + 1)) : ℕ := (Finset.univ.filter fun c => blk c = blk a).card
/-- non-inversions of v between different blocks -/
def NC {k : ℕ} (blk : Fin (k + 1) → ℕ) (v : Perm (Fin (k + 1))) : ℕ :=
  (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2 ∧ blk p.1 ≠ blk p.2 ∧ v p.1 < v p.2).card

/-! ### Block part -/
section BlockPart
variable {k : ℕ} {R : Type} [CommRing R]

theorem bl_Wt_mono {π : R} {m w w' : ℕ} {F : PP k R} (h : Wt π m w F) (hw : w' ≤ w) : Wt π m w' F :=
  fun α => (pow_dvd_pow π (Nat.div_le_div_right (by omega))).trans (h α)

theorem bl_Wt_zero {π : R} {m : ℕ} (hm : 0 < m) (F : PP k R) : Wt π m 0 F := by
  intro α
  have h : (0 - (∑ i, α i) + (m - 1)) / m = 0 := Nat.div_eq_of_lt (by omega)
  rw [h, pow_zero]
  exact one_dvd _

theorem bl_Wt_zero' {π : R} {m w : ℕ} : Wt π m w (0 : PP k R) := by
  intro α
  rw [coeff_zero]
  exact dvd_zero _

theorem bl_Wt_add {π : R} {m w : ℕ} {F G : PP k R} (hF : Wt π m w F) (hG : Wt π m w G) :
    Wt π m w (F + G) := by
  intro α
  rw [coeff_add]
  exact dvd_add (hF α) (hG α)

theorem bl_Wt_sub {π : R} {m w : ℕ} {F G : PP k R} (hF : Wt π m w F) (hG : Wt π m w G) :
    Wt π m w (F - G) := by
  intro α
  rw [coeff_sub]
  exact dvd_sub (hF α) (hG α)

theorem bl_Wt_sum {ι : Type} {π : R} {m w : ℕ} (s : Finset ι) (f : ι → PP k R)
    (h : ∀ a ∈ s, Wt π m w (f a)) : Wt π m w (∑ a ∈ s, f a) := by
  intro α
  rw [coeff_sum]
  exact Finset.dvd_sum fun a ha => h a ha α

theorem bl_ceil {m : ℕ} (hm : 0 < m) (x y z : ℕ) (h : z ≤ x + y) :
    (z + (m - 1)) / m ≤ (x + (m - 1)) / m + (y + (m - 1)) / m := by
  have key : ∀ x : ℕ, x ≤ m * ((x + (m - 1)) / m) := by
    intro x
    have h1 := Nat.div_add_mod (x + (m - 1)) m
    have h2 := Nat.mod_lt (x + (m - 1)) hm
    omega
  have hx := key x
  have hy := key y
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hm]
  generalize (x + (m - 1)) / m = q1 at *
  generalize (y + (m - 1)) / m = q2 at *
  have h3 : (q1 + q2).succ * m = m * q1 + m * q2 + m := by rw [Nat.succ_eq_add_one]; ring
  rw [h3]
  omega

theorem bl_Wt_mul {π : R} {m w w' : ℕ} (hm : 0 < m) {F G : PP k R} (hF : Wt π m w F)
    (hG : Wt π m w' G) : Wt π m (w + w') (F * G) := by
  classical
  intro α
  rw [coeff_mul]
  refine Finset.dvd_sum fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  have hs : ∑ i, α i = ∑ i, x.1 i + ∑ i, x.2 i := by
    rw [← hx', ← Finset.sum_add_distrib]
    rfl
  refine (pow_dvd_pow π (bl_ceil hm (w - ∑ i, x.1 i) (w' - ∑ i, x.2 i) _ (by omega))).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (hF _) (hG _)

theorem bl_Wt_prod {ι : Type} {π : R} {m : ℕ} (hm : 0 < m) (s : Finset ι) (f : ι → PP k R) (w : ι → ℕ)
    (h : ∀ a ∈ s, Wt π m (w a) (f a)) : Wt π m (∑ a ∈ s, w a) (∏ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact bl_Wt_zero hm _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact bl_Wt_mul hm (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem bl_Wt_rename {π : R} {m w : ℕ} (σ : Perm (Fin (k + 1))) {F : PP k R} (hF : Wt π m w F) :
    Wt π m w (rename σ F) := by
  intro α
  have h1 : (α.mapDomain σ.symm).mapDomain σ = α := by
    rw [← Finsupp.mapDomain_comp]
    simp
  have h2 : ∑ i, α i = ∑ i, (α.mapDomain σ.symm) i := by
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := Finsupp.mapDomain_apply σ.symm.injective α (σ i)
    rw [Equiv.symm_apply_apply] at h
    exact h.symm
  have h3 := coeff_rename_mapDomain σ σ.injective F (α.mapDomain σ.symm)
  rw [h1] at h3
  rw [h3, h2]
  exact hF _

theorem bl_Wt_aeval {π : R} {m w : ℕ} (a : Fin (k + 1)) {p : Polynomial R} (hp : Wt1 π m w p) :
    Wt π m w (Polynomial.aeval (X a : PP k R) p) := by
  classical
  rw [Polynomial.aeval_eq_sum_range]
  refine bl_Wt_sum _ _ fun i _ => ?_
  intro α
  rw [coeff_smul, coeff_X_pow]
  split_ifs with h
  · have h1 : ∑ j, α j = i := by
      rw [← h]
      simp [Finsupp.single_apply]
    rw [h1, smul_eq_mul, mul_one]
    exact hp i
  · simp

theorem bl_sum_single (a : Fin (k + 1)) (α : Fin (k + 1) →₀ ℕ) :
    ∑ i, (Finsupp.single a 1 + α : Fin (k + 1) →₀ ℕ) i = 1 + ∑ i, α i := by
  simp [Finset.sum_add_distrib, Finsupp.single_apply]

theorem bl_Wt_div {π : R} {m w : ℕ} {a b : Fin (k + 1)} (hab : a ≠ b) {G : PP k R}
    (h : Wt π m (w + 1) ((X a - X b) * G)) : Wt π m w G := by
  classical
  have key : ∀ n, ∀ α : Fin (k + 1) →₀ ℕ, α b = n →
      π ^ ((w - (∑ i, α i) + (m - 1)) / m) ∣ coeff α G := by
    intro n
    induction n with
    | zero =>
      intro α hα
      have h1 := h (Finsupp.single a 1 + α)
      rw [bl_sum_single, sub_mul, coeff_sub, coeff_X_mul, coeff_X_mul', if_neg, sub_zero,
        show w + 1 - (1 + ∑ i, α i) = w - ∑ i, α i by omega] at h1
      · exact h1
      · simp [hα, hab]
    | succ n ih =>
      intro α hα
      obtain ⟨β, rfl⟩ : ∃ β, α = Finsupp.single b 1 + β := by
        refine ⟨α - Finsupp.single b 1, ?_⟩
        ext j
        by_cases hj : j = b
        · subst hj
          simp [hα]
        · simp [Ne.symm hj]
      have h1 := h (Finsupp.single a 1 + (Finsupp.single b 1 + β))
      have h2 := ih (Finsupp.single a 1 + β) (by
        simp [hab] at hα ⊢
        omega)
      rw [bl_sum_single, sub_mul, coeff_sub, coeff_X_mul, add_left_comm, coeff_X_mul, bl_sum_single,
        show w + 1 - (1 + (1 + ∑ i, β i)) = w - (1 + ∑ i, β i) by omega] at h1
      rw [bl_sum_single] at h2 ⊢
      have h3 := dvd_add h1 h2
      rwa [sub_add_cancel] at h3
  intro α
  exact key _ α rfl

/-! divided differences -/
variable [IsDomain R]

theorem bl_X_ne (i : Fin k) : (X i.castSucc - X i.succ : PP k R) ≠ 0 :=
  sub_ne_zero.2 fun h => (Fin.castSucc_lt_succ (i := i)).ne (X_injective h)

theorem bl_Wt_dd {π : R} {m w : ℕ} (hm : 0 < m) (i : Fin k) {F : PP k R} (hF : Wt π m w F) :
    Wt π m (w - 1) (dd i F) := by
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · subst h0
    exact bl_Wt_zero hm _
  · refine bl_Wt_div (Fin.castSucc_lt_succ (i := i)).ne ?_
    rw [dd_spec, Nat.sub_add_cancel h0]
    exact bl_Wt_sub hF (bl_Wt_rename _ hF)

theorem bl_dd_eq_zero (i : Fin k) {f : PP k R} (h : rename (swap i.castSucc i.succ) f = f) :
    dd i f = 0 := by
  have h1 := dd_spec i f
  rw [h, sub_self] at h1
  exact (mul_eq_zero.1 h1).resolve_left (bl_X_ne i)

theorem bl_dd_zero (i : Fin k) : dd i (0 : PP k R) = 0 := bl_dd_eq_zero i (map_zero _)

theorem bl_dd_add (i : Fin k) (f g : PP k R) : dd i (f + g) = dd i f + dd i g := by
  apply mul_left_cancel₀ (bl_X_ne i)
  rw [mul_add, dd_spec, dd_spec, dd_spec, map_add]
  ring

theorem bl_dd_mul (i : Fin k) (f g : PP k R) :
    dd i (f * g) = dd i f * g + rename (swap i.castSucc i.succ) f * dd i g := by
  apply mul_left_cancel₀ (bl_X_ne i)
  have h1 := dd_spec i f
  have h2 := dd_spec i g
  rw [dd_spec, map_mul]
  linear_combination (-g) * h1 - rename (swap i.castSucc i.succ) f * h2

theorem bl_rename_eq (i : Fin k) (f : PP k R) :
    rename (swap i.castSucc i.succ) f = f - (X i.castSucc - X i.succ) * dd i f := by
  rw [dd_spec]
  ring

theorem bl_ddv_zero (v : Perm (Fin (k + 1))) : ddv v (0 : PP k R) = 0 := by
  have h := ddv_add v (0 : PP k R) 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem bl_left (i : Fin k) (v : Perm (Fin (k + 1))) (h : v⁻¹ i.succ < v⁻¹ i.castSucc) (f : PP k R) :
    ddv v f = dd i (ddv (swap i.castSucc i.succ * v) f) := by
  rw [ddv_asc]
  · rw [← mul_assoc, swap_mul_self, one_mul]
  · simpa [mul_inv_rev] using h

end BlockPart

section BlockComb
variable {k : ℕ}

theorem bl_swap_lt (i : Fin k) {x y : Fin (k + 1)} (h : x < y)
    (hne : ¬ (x = i.castSucc ∧ y = i.succ)) :
    swap i.castSucc i.succ x < swap i.castSucc i.succ y := by
  simp only [swap_apply_def, Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h hne ⊢
  split_ifs <;> (try simp only [Fin.val_castSucc, Fin.val_succ]) <;> omega

theorem bl_inv_self (v : Perm (Fin (k + 1))) (a : Fin (k + 1)) : v⁻¹ (v a) = a :=
  Equiv.symm_apply_apply v a

theorem bl_self_inv (v : Perm (Fin (k + 1))) (a : Fin (k + 1)) : v (v⁻¹ a) = a :=
  Equiv.apply_symm_apply v a

/-- number of inversions -/
def bl_inv (v : Perm (Fin (k + 1))) : ℕ :=
  (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2 ∧ v p.2 < v p.1).card

theorem bl_inv_lt (i : Fin k) (v : Perm (Fin (k + 1))) (h : v⁻¹ i.succ < v⁻¹ i.castSucc) :
    bl_inv (swap i.castSucc i.succ * v) < bl_inv v := by
  unfold bl_inv
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(v⁻¹ i.succ, v⁻¹ i.castSucc), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h, ?_⟩
      simp only [bl_self_inv]
      exact Fin.castSucc_lt_succ
    · intro h1
      have h2 := (Finset.mem_filter.1 h1).2.2
      simp only [Perm.mul_apply, bl_self_inv, swap_apply_left, swap_apply_right] at h2
      exact absurd h2 (not_lt.2 Fin.castSucc_lt_succ.le)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [Perm.mul_apply, Perm.mul_apply] at hp
    refine ⟨hp.1, ?_⟩
    have h1 := bl_swap_lt i hp.2 (by
      rintro ⟨h1, h2⟩
      rw [swap_apply_eq_iff, swap_apply_left] at h1
      rw [swap_apply_eq_iff, swap_apply_right] at h2
      rw [← h1, ← h2] at h
      simp only [bl_inv_self] at h
      exact absurd hp.1 (not_lt.2 h.le))
    simpa using h1

theorem bl_NC_lt (blk : Fin (k + 1) → ℕ) (i : Fin k) (v : Perm (Fin (k + 1)))
    (h : v⁻¹ i.succ < v⁻¹ i.castSucc) (hb : blk (v⁻¹ i.succ) ≠ blk (v⁻¹ i.castSucc)) :
    NC blk v < NC blk (swap i.castSucc i.succ * v) := by
  unfold NC
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨(v⁻¹ i.succ, v⁻¹ i.castSucc), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h, hb, ?_⟩
      simp only [Perm.mul_apply, bl_self_inv, swap_apply_left, swap_apply_right]
      exact Fin.castSucc_lt_succ
    · intro h1
      have h2 := (Finset.mem_filter.1 h1).2.2.2
      simp only [bl_self_inv] at h2
      exact absurd h2 (not_lt.2 Fin.castSucc_lt_succ.le)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rw [Perm.mul_apply, Perm.mul_apply]
    refine ⟨hp.1, hp.2.1, bl_swap_lt i hp.2.2 ?_⟩
    rintro ⟨h1, h2⟩
    rw [← h1, ← h2] at h
    simp only [bl_inv_self] at h
    exact absurd hp.1 (not_lt.2 h.le)

theorem bl_ind {motive : Perm (Fin (k + 1)) → Prop} (h1 : motive 1)
    (hs : ∀ (i : Fin k) (v : Perm (Fin (k + 1))), v⁻¹ i.succ < v⁻¹ i.castSucc →
      motive (swap i.castSucc i.succ * v) → motive v) (v : Perm (Fin (k + 1))) : motive v := by
  induction hn : bl_inv v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases h : ∃ i : Fin k, v⁻¹ i.succ < v⁻¹ i.castSucc
    · obtain ⟨i, hi⟩ := h
      exact hs i v hi (ih _ (hn ▸ bl_inv_lt i v hi) _ rfl)
    · push Not at h
      have h2 : Monotone (id ∘ (v⁻¹ : Perm (Fin (k + 1)))) := Fin.monotone_iff_le_succ.2 h
      have h3 : Monotone (id ∘ (1 : Perm (Fin (k + 1)))) := monotone_id
      have h4 := Tuple.unique_monotone h2 h3
      have h5 : v⁻¹ = 1 := Equiv.ext fun a => congrFun h4 a
      rw [inv_eq_one.1 h5]
      exact h1

end BlockComb

section BlockMain
variable {k : ℕ} {R : Type} [CommRing R] [IsDomain R]

theorem bl_Wt_ddv {π : R} {m w : ℕ} (hm : 0 < m) {f : PP k R} (hf : Wt π m w f)
    (v : Perm (Fin (k + 1))) : Wt π m (w - bl_inv v) (ddv v f) := by
  refine bl_ind (motive := fun v => Wt π m (w - bl_inv v) (ddv v f)) ?_ ?_ v
  · rw [ddv_one]
    exact bl_Wt_mono hf (Nat.sub_le _ _)
  · intro i v hi ih
    rw [bl_left i v hi]
    have := bl_inv_lt i v hi
    exact bl_Wt_mono (bl_Wt_dd hm i ih) (by omega)

theorem bl_right (i : Fin k) (v : Perm (Fin (k + 1))) :
    ∀ (_ : v i.castSucc < v i.succ) (f : PP k R),
      ddv (v * swap i.castSucc i.succ) f = ddv v (dd i f) := by
  refine bl_ind (motive := fun v => ∀ (_ : v i.castSucc < v i.succ) (f : PP k R),
      ddv (v * swap i.castSucc i.succ) f = ddv v (dd i f)) ?_ ?_ v
  · intro _ f
    have h := ddv_asc i 1 (by simp) f
    rw [ddv_one, mul_one] at h
    rw [ddv_one, one_mul, h]
  · intro j v hj ih h f
    have h1 := ih (bl_swap_lt j h (by
      rintro ⟨h1, h2⟩
      rw [← h1, ← h2] at hj
      simp only [bl_inv_self] at hj
      exact absurd hj (not_lt.2 Fin.castSucc_lt_succ.le))) f
    rw [bl_left j v hj, ← h1, bl_left j (v * swap i.castSucc i.succ), mul_assoc]
    rw [mul_inv_rev, swap_inv]
    refine bl_swap_lt i hj ?_
    rintro ⟨h1, h2⟩
    rw [← h1, ← h2] at h
    simp only [bl_self_inv] at h
    exact absurd h (not_lt.2 Fin.castSucc_lt_succ.le)

theorem bl_vanish (i : Fin k) (v : Perm (Fin (k + 1))) (h : v i.succ < v i.castSucc) {f : PP k R}
    (h0 : dd i f = 0) : ddv v f = 0 := by
  have h1 := bl_right i (v * swap i.castSucc i.succ) (by simpa using h) f
  rwa [mul_assoc, swap_mul_self, mul_one, h0, bl_ddv_zero] at h1

/-- product of one-variable polynomials -/
noncomputable def bl_Phi (g : Fin (k + 1) → Polynomial R) : PP k R :=
  ∏ a, Polynomial.aeval (X a : PP k R) (g a)

omit [IsDomain R] in
theorem bl_Phi_rename (σ : Perm (Fin (k + 1))) (g : Fin (k + 1) → Polynomial R) :
    rename σ (bl_Phi g) = bl_Phi fun a => g (σ⁻¹ a) := by
  unfold bl_Phi
  rw [map_prod, ← Equiv.prod_comp σ fun a => Polynomial.aeval (X a : PP k R) (g (σ⁻¹ a))]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Polynomial.aeval_algHom_apply, rename_X, bl_inv_self]

/-- generators: internal divided differences of products whose common factors sit at the start of the blocks -/
def bl_Gen (π : R) (m : ℕ) (blk : Fin (k + 1) → ℕ) (P : ℕ → Polynomial R) : Set (PP k R) :=
  {g | ∃ (u : Perm (Fin (k + 1))) (T : Finset (Fin (k + 1))) (K : Fin (k + 1) → Polynomial R),
    (∀ a, blk (u a) = blk a) ∧
    (∀ i : Fin k, blk i.castSucc = blk i.succ → i.succ ∈ T → i.castSucc ∈ T) ∧
    (∀ a, Wt1 π m (aft blk a + bsz blk a) (K a)) ∧
    g = ddv u (bl_Phi fun a => if a ∈ T then P (blk a) else K a)}

theorem bl_blk_mono {blk : Fin (k + 1) → ℕ} (hblk : Monotone blk) {u : Perm (Fin (k + 1))}
    (hu : ∀ a, blk (u a) = blk a) {a c : Fin (k + 1)} (h : a < c) (h' : u c < u a) : blk a = blk c :=
  le_antisymm (hblk h.le) (by rw [← hu a, ← hu c]; exact hblk h'.le)

theorem bl_inc {blk : Fin (k + 1) → ℕ} (hblk : Monotone blk) (u : Perm (Fin (k + 1)))
    (T : Finset (Fin (k + 1)))
    (hT : ∀ i : Fin k, blk i.castSucc = blk i.succ → i.succ ∈ T → i.castSucc ∈ T)
    (hu : ∀ i : Fin k, blk i.castSucc = blk i.succ → i.succ ∈ T → u i.castSucc < u i.succ)
    (c : Fin (k + 1)) : ∀ a < c, blk a = blk c → c ∈ T → u a < u c := by
  induction c using Fin.induction with
  | zero => intro a ha; exact absurd ha (Fin.not_lt_zero a)
  | succ i ih =>
    intro a ha hb hc
    have h1 : a ≤ i.castSucc := Fin.le_castSucc_iff.2 ha
    have h2 : blk i.castSucc = blk i.succ :=
      le_antisymm (hblk Fin.castSucc_lt_succ.le) (hb ▸ hblk h1)
    rcases h1.eq_or_lt with h3 | h3
    · rw [h3]
      exact hu i h2 hc
    · exact (ih a h3 (hb.trans h2.symm) (hT i h2 hc)).trans (hu i h2 hc)

theorem bl_count {blk : Fin (k + 1) → ℕ} (u : Perm (Fin (k + 1))) (T : Finset (Fin (k + 1)))
    (h : ∀ a c, a < c → u c < u a → blk a = blk c ∧ ¬ (a ∈ T ∧ c ∈ T)) :
    bl_inv u ≤ ∑ e ∈ Finset.univ.filter (· ∉ T), bsz blk e := by
  classical
  unfold bl_inv bsz
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn
    (fun p => if p.1 ∉ T then ⟨p.1, p.2⟩ else ⟨p.2, p.1⟩) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    have h1 := h _ _ hp.1 hp.2
    by_cases h2 : p.1 ∈ T
    · have h3 : p.2 ∉ T := fun h3 => h1.2 ⟨h2, h3⟩
      simp [h2, h3, h1.1]
    · simp [h2, h1.1]
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
    have h1 := hp.1
    have h2 := hq.1
    dsimp only at hpq
    split_ifs at hpq with h3 h4 h4
    · simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
      exact Prod.ext hpq.2 hpq.1
    · simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
      rw [hpq.1, hpq.2] at h1
      exact absurd h1 (not_lt.2 h2.le)
    · simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
      rw [hpq.1, hpq.2] at h1
      exact absurd h1 (not_lt.2 h2.le)
    · simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
      exact Prod.ext hpq.1 hpq.2

theorem bl_Gen_Wt {π : R} {m : ℕ} (hm : 0 < m) {blk : Fin (k + 1) → ℕ} (hblk : Monotone blk)
    {P : ℕ → Polynomial R} (hP : ∀ a, Wt1 π m (aft blk a) (P (blk a))) {g : PP k R}
    (hg : g ∈ bl_Gen π m blk P) : Wt π m (∑ a, aft blk a) g := by
  classical
  obtain ⟨u, T, K, hu, hT, hK, rfl⟩ := hg
  by_cases h : ∃ i : Fin k, blk i.castSucc = blk i.succ ∧ i.succ ∈ T ∧ u i.succ < u i.castSucc
  · obtain ⟨i, h1, h2, h3⟩ := h
    rw [bl_vanish i u h3]
    · exact bl_Wt_zero'
    · apply bl_dd_eq_zero
      rw [bl_Phi_rename, swap_inv]
      congr 1
      funext a
      have h4 := hT i h1 h2
      by_cases ha : a = i.castSucc
      · subst ha
        simp [h2, h4, h1]
      · by_cases hb : a = i.succ
        · subst hb
          simp [h2, h4, h1]
        · rw [swap_apply_of_ne_of_ne ha hb]
  · push Not at h
    have hinc := bl_inc hblk u T hT fun i h1 h2 =>
      lt_of_le_of_ne (h i h1 h2) fun h3 => (Fin.castSucc_lt_succ (i := i)).ne (u.injective h3)
    have hc := bl_count (blk := blk) u T fun a c hac huc => by
      have hb := bl_blk_mono hblk hu hac huc
      exact ⟨hb, fun h1 => absurd (hinc c a hac hb h1.2) (not_lt.2 huc.le)⟩
    have hw : Wt π m (∑ a, if a ∈ T then aft blk a else aft blk a + bsz blk a)
        (bl_Phi fun a => if a ∈ T then P (blk a) else K a) := by
      refine bl_Wt_prod hm _ _ _ fun a _ => bl_Wt_aeval a ?_
      dsimp only
      split_ifs
      · exact hP a
      · exact hK a
    refine bl_Wt_mono (bl_Wt_ddv hm hw u) ?_
    have h5 : (∑ a, if a ∈ T then aft blk a else aft blk a + bsz blk a) =
        ∑ a, aft blk a + ∑ e ∈ Finset.univ.filter (· ∉ T), bsz blk e := by
      rw [Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ T <;> simp [ha]
    rw [h5]
    omega

theorem bl_I_Wt {π : R} {m : ℕ} (hm : 0 < m) {blk : Fin (k + 1) → ℕ} (hblk : Monotone blk)
    {P : ℕ → Polynomial R} (hP : ∀ a, Wt1 π m (aft blk a) (P (blk a))) {g : PP k R}
    (hg : g ∈ Ideal.span (bl_Gen π m blk P)) : Wt π m (∑ a, aft blk a) g := by
  refine Submodule.span_induction (p := fun g _ => Wt π m (∑ a, aft blk a) g) ?_ ?_ ?_ ?_ hg
  · intro x hx
    exact bl_Gen_Wt hm hblk hP hx
  · exact bl_Wt_zero'
  · intro x y _ _ hx hy
    exact bl_Wt_add hx hy
  · intro c x _ hx
    rw [smul_eq_mul]
    exact bl_Wt_mono (bl_Wt_mul hm (bl_Wt_zero hm c) hx) (by omega)

theorem bl_blk_swap {blk : Fin (k + 1) → ℕ} {i : Fin k} (hi : blk i.castSucc = blk i.succ)
    (a : Fin (k + 1)) : blk (swap i.castSucc i.succ a) = blk a := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, hi]
  · rw [h2, hi]
  · rfl

theorem bl_I_dd {π : R} {m : ℕ} {blk : Fin (k + 1) → ℕ} {P : ℕ → Polynomial R} {i : Fin k}
    (hi : blk i.castSucc = blk i.succ) {g : PP k R}
    (hg : g ∈ Ideal.span (bl_Gen π m blk P)) : dd i g ∈ Ideal.span (bl_Gen π m blk P) := by
  refine Submodule.span_induction (p := fun g _ => dd i g ∈ Ideal.span (bl_Gen π m blk P)) ?_ ?_ ?_ ?_ hg
  · rintro x ⟨u, T, K, hu, hT, hK, rfl⟩
    rcases lt_trichotomy (u⁻¹ i.castSucc) (u⁻¹ i.succ) with h | h | h
    · rw [ddv_asc i u h]
      refine Ideal.subset_span ⟨_, T, K, fun a => ?_, hT, hK, rfl⟩
      rw [Perm.mul_apply, bl_blk_swap hi, hu]
    · exact absurd (u⁻¹.injective h) (Fin.castSucc_lt_succ (i := i)).ne
    · rw [ddv_desc i u h]
      exact Ideal.zero_mem _
  · rw [bl_dd_zero]
    exact Ideal.zero_mem _
  · intro x y _ _ hx hy
    rw [bl_dd_add]
    exact Ideal.add_mem _ hx hy
  · intro c x hx' hx
    rw [smul_eq_mul, bl_dd_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx') (Ideal.mul_mem_left _ _ hx)

theorem bl_I_rename {π : R} {m : ℕ} {blk : Fin (k + 1) → ℕ} {P : ℕ → Polynomial R} {i : Fin k}
    (hi : blk i.castSucc = blk i.succ) {g : PP k R}
    (hg : g ∈ Ideal.span (bl_Gen π m blk P)) :
    rename (swap i.castSucc i.succ) g ∈ Ideal.span (bl_Gen π m blk P) := by
  rw [bl_rename_eq]
  exact Ideal.sub_mem _ hg (Ideal.mul_mem_left _ _ (bl_I_dd hi hg))

theorem bl_mix_mem {π : R} {m : ℕ} {blk : Fin (k + 1) → ℕ} {P : ℕ → Polynomial R}
    (T : Finset (Fin (k + 1))) (K : Fin (k + 1) → Polynomial R)
    (hK : ∀ a, Wt1 π m (aft blk a + bsz blk a) (K a)) :
    (bl_Phi fun a => if a ∈ T then P (blk a) else K a) ∈ Ideal.span (bl_Gen π m blk P) := by
  classical
  induction hn : (∑ a : Fin (k + 1), if a ∈ T then a.val else 0) using Nat.strong_induction_on
    generalizing T K with
  | _ n ih =>
    by_cases hT : ∀ i : Fin k, blk i.castSucc = blk i.succ → i.succ ∈ T → i.castSucc ∈ T
    · exact Ideal.subset_span ⟨1, T, K, fun a => rfl, hT, hK, (ddv_one _).symm⟩
    · push Not at hT
      obtain ⟨i, hi, h1, h2⟩ := hT
      have h3 := ih (∑ a : Fin (k + 1),
          if a ∈ Finset.univ.filter (fun b => swap i.castSucc i.succ b ∈ T) then a.val else 0) ?_
        (Finset.univ.filter fun b => swap i.castSucc i.succ b ∈ T)
        (fun a => K (swap i.castSucc i.succ a)) (fun a => ?_) rfl
      · have h4 := bl_I_rename hi h3
        rw [bl_Phi_rename, swap_inv] at h4
        convert h4 using 3 with a
        simp [bl_blk_swap hi]
      · rw [← hn, ← Equiv.sum_comp (swap i.castSucc i.succ)]
        refine Finset.sum_lt_sum (fun a _ => ?_) ⟨i.succ, Finset.mem_univ _, ?_⟩
        · by_cases ha : a ∈ T
          · have ha1 : a ≠ i.castSucc := fun h => h2 (h ▸ ha)
            by_cases ha2 : a = i.succ
            · subst ha2
              simp [h1]
            · simp [ha, swap_apply_of_ne_of_ne ha1 ha2]
          · simp [ha]
        · simp [h1]
      · have h4 := hK (swap i.castSucc i.succ a)
        have h5 := bl_blk_swap hi a
        unfold aft bsz at h4 ⊢
        rwa [h5] at h4

theorem bl_F_mem {π : R} {m : ℕ} {blk : Fin (k + 1) → ℕ} {p : Fin (k + 1) → Polynomial R}
    {P : ℕ → Polynomial R} {Q H : Fin (k + 1) → Polynomial R}
    (hp : ∀ a, p a = P (blk a) * Q a + H a)
    (hH : ∀ a, Wt1 π m (aft blk a + bsz blk a) (H a)) :
    (∏ a, Polynomial.aeval (X a : PP k R) (p a)) ∈ Ideal.span (bl_Gen π m blk P) := by
  classical
  simp only [hp, map_add]
  rw [Finset.prod_add]
  refine Ideal.sum_mem _ fun t _ => ?_
  have h1 : (∏ a ∈ t, Polynomial.aeval (X a : PP k R) (P (blk a) * Q a)) *
      ∏ a ∈ Finset.univ \ t, Polynomial.aeval (X a : PP k R) (H a) =
      (∏ a ∈ t, Polynomial.aeval (X a : PP k R) (Q a)) *
        bl_Phi fun a => if a ∈ t then P (blk a) else H a := by
    unfold bl_Phi
    rw [← Finset.prod_sdiff (Finset.subset_univ t)]
    have h2 : ∏ a ∈ Finset.univ \ t, Polynomial.aeval (X a : PP k R) (if a ∈ t then P (blk a) else H a) =
        ∏ a ∈ Finset.univ \ t, Polynomial.aeval (X a : PP k R) (H a) :=
      Finset.prod_congr rfl fun a ha => by rw [if_neg (Finset.mem_sdiff.1 ha).2]
    have h3 : ∏ a ∈ t, Polynomial.aeval (X a : PP k R) (if a ∈ t then P (blk a) else H a) =
        ∏ a ∈ t, Polynomial.aeval (X a : PP k R) (P (blk a)) :=
      Finset.prod_congr rfl fun a ha => by rw [if_pos ha]
    rw [h2, h3]
    simp only [map_mul, Finset.prod_mul_distrib]
    ring
  rw [h1]
  exact Ideal.mul_mem_left _ _ (bl_mix_mem t H hH)

theorem bl_ddv_mem {π : R} {m : ℕ} {blk : Fin (k + 1) → ℕ} (hblk : Monotone blk)
    {P : ℕ → Polynomial R} {f : PP k R} (hf : f ∈ Ideal.span (bl_Gen π m blk P))
    (v : Perm (Fin (k + 1))) :
    (∀ a, blk (v a) = blk a) → ddv v f ∈ Ideal.span (bl_Gen π m blk P) := by
  refine bl_ind (motive := fun v => (∀ a, blk (v a) = blk a) →
    ddv v f ∈ Ideal.span (bl_Gen π m blk P)) ?_ ?_ v
  · intro _
    rwa [ddv_one]
  · intro i v hi ih hv
    have h1 := hv (v⁻¹ i.castSucc)
    have h2 := hv (v⁻¹ i.succ)
    rw [bl_self_inv] at h1 h2
    have h3 : blk i.castSucc = blk i.succ :=
      le_antisymm (hblk Fin.castSucc_lt_succ.le) (by rw [h1, h2]; exact hblk hi.le)
    rw [bl_left i v hi]
    refine bl_I_dd h3 (ih fun a => ?_)
    rw [Perm.mul_apply, bl_blk_swap h3, hv]

theorem bl_NC_le {blk : Fin (k + 1) → ℕ} (hblk : Monotone blk) (v : Perm (Fin (k + 1))) :
    NC blk v ≤ ∑ a, aft blk a := by
  classical
  unfold NC aft
  rw [← Finset.card_sigma]
  refine Finset.card_le_card_of_injOn (fun p => ⟨p.1, p.2⟩) ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
    simpa using lt_of_le_of_ne (hblk hp.1.le) hp.2.1
  · intro p _ q _ hpq
    simp only [Sigma.mk.injEq, heq_eq_eq] at hpq
    exact Prod.ext hpq.1 hpq.2

theorem bl_main {π : R} {m : ℕ} (hm : 0 < m) {blk : Fin (k + 1) → ℕ} (hblk : Monotone blk)
    {P : ℕ → Polynomial R} (hP : ∀ a, Wt1 π m (aft blk a) (P (blk a))) {f : PP k R}
    (hf : f ∈ Ideal.span (bl_Gen π m blk P)) (v : Perm (Fin (k + 1))) :
    Wt π m (NC blk v) (ddv v f) := by
  induction hn : bl_inv v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases h : ∃ i : Fin k, v⁻¹ i.succ < v⁻¹ i.castSucc ∧ blk (v⁻¹ i.succ) ≠ blk (v⁻¹ i.castSucc)
    · obtain ⟨i, hi, hb⟩ := h
      have h1 := ih _ (hn ▸ bl_inv_lt i v hi) _ rfl
      have h2 := bl_NC_lt blk i v hi hb
      rw [bl_left i v hi]
      exact bl_Wt_mono (bl_Wt_dd hm i h1) (by omega)
    · push Not at h
      have h1 : Monotone (blk ∘ (v⁻¹ : Perm (Fin (k + 1)))) := by
        refine Fin.monotone_iff_le_succ.2 fun i => ?_
        rcases lt_or_ge (v⁻¹ i.succ) (v⁻¹ i.castSucc) with h2 | h2
        · exact (h i h2).ge
        · exact hblk h2
      have h2 : Monotone (blk ∘ (1 : Perm (Fin (k + 1)))) := hblk
      have h3 := Tuple.unique_monotone h1 h2
      refine bl_Wt_mono (bl_I_Wt hm hblk hP (bl_ddv_mem hblk hf v fun a => ?_)) (bl_NC_le hblk v)
      have h4 := congrFun h3 (v a)
      simpa using h4.symm

end BlockMain

/-- block bound -/
theorem block_bound {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (π : R) (hπ : π ≠ 0) (m : ℕ) (hm : 0 < m)
    (blk : Fin (k + 1) → ℕ) (hblk : Monotone blk) (p : Fin (k + 1) → Polynomial R)
    (P : ℕ → Polynomial R) (Q H : Fin (k + 1) → Polynomial R)
    (hp : ∀ a, p a = P (blk a) * Q a + H a)
    (hP : ∀ a, Wt1 π m (aft blk a) (P (blk a)))
    (hH : ∀ a, Wt1 π m (aft blk a + bsz blk a) (H a))
    (v : Perm (Fin (k + 1))) :
    Wt π m (NC blk v) (ddv v (∏ a, Polynomial.aeval (X a) (p a))) :=
  bl_main hm hblk hP (bl_F_mem hp hH) v

/-- q-integer [h] = 1 + t + ... + t^(h-1) -/
noncomputable def qn (h : ℕ) : Polynomial ℤ := ∑ i ∈ Finset.range h, Polynomial.X ^ i
/-- Gaussian binomial -/
noncomputable def gauss : ℕ → ℕ → Polynomial ℤ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, i + 1 => gauss j i + Polynomial.X ^ (i + 1) * gauss j (i + 1)
/-- t-deformation of E k j; setting t = 1 gives E k j -/
noncomputable def Et (k j : ℕ) : Polynomial (Polynomial ℤ) :=
  ∑ i ∈ Finset.range (j + 1), Polynomial.C (gauss j i * (∏ h ∈ Finset.range i, qn (k + 1 - j + h)) *
    Polynomial.X ^ ((j - i) * (k - j))) * Polynomial.X ^ (j - i)

theorem tp_qn_succ (a : ℕ) : qn (a + 1) = qn a + Polynomial.X ^ a := by
  unfold qn; rw [Finset.sum_range_succ]

theorem tp_qn_zero : qn 0 = 0 := by simp [qn]

theorem tp_qn_add (a b : ℕ) : qn (a + b) = qn a + Polynomial.X ^ a * qn b := by
  induction b with
  | zero => simp [tp_qn_zero]
  | succ b ih => rw [← add_assoc, tp_qn_succ, ih, tp_qn_succ, pow_add]; ring

theorem tp_X_pow (a : ℕ) : (Polynomial.X : Polynomial ℤ) ^ a = 1 + (Polynomial.X - 1) * qn a := by
  induction a with
  | zero => simp [tp_qn_zero]
  | succ a ih => rw [tp_qn_succ, pow_succ, mul_add, ih]; ring

theorem tp_qn_ne (a : ℕ) : qn (a + 1) ≠ 0 := by
  intro h
  have h2 := congrArg (Polynomial.eval 1) h
  simp [qn, Polynomial.eval_finsetSum] at h2
  have h3 : ((a : ℤ) + 1) ≠ 0 := by positivity
  exact h3 h2

theorem tp_gauss_zero (j i : ℕ) (h : j < i) : gauss j i = 0 := by
  induction j generalizing i with
  | zero => obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0); simp [gauss]
  | succ j ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    simp only [gauss]
    rw [ih i (by omega), ih (i + 1) (by omega)]; simp

noncomputable def tp_fac (i : ℕ) : Polynomial ℤ := ∏ h ∈ Finset.range i, qn (h + 1)

theorem tp_fac_succ (i : ℕ) : tp_fac (i + 1) = tp_fac i * qn (i + 1) := by
  unfold tp_fac; rw [Finset.prod_range_succ]

theorem tp_fac_ne (i : ℕ) : tp_fac i ≠ 0 := by
  unfold tp_fac; rw [Finset.prod_ne_zero_iff]; intro h _; exact tp_qn_ne h

theorem tp_gauss_fac (j i : ℕ) : gauss j i * tp_fac i = ∏ h ∈ Finset.range i, qn (j - h) := by
  induction j generalizing i with
  | zero =>
    cases i with
    | zero => simp [gauss, tp_fac]
    | succ i => simp [gauss, tp_qn_zero]
  | succ j ih =>
    cases i with
    | zero => simp [gauss, tp_fac]
    | succ i =>
      have h1 := ih i
      have h2 := ih (i + 1)
      rw [Finset.prod_range_succ, ← h1] at h2
      have h3 : ∏ h ∈ Finset.range (i + 1), qn (j + 1 - h) = gauss j i * tp_fac i * qn (j + 1) := by
        rw [Finset.prod_range_succ', h1]
        simp
      rw [h3]
      simp only [gauss]
      rw [add_mul, mul_assoc (Polynomial.X ^ (i + 1)), h2, tp_fac_succ]
      by_cases hij : i ≤ j
      · have h4 : j + 1 = (i + 1) + (j - i) := by omega
        have h5 := tp_qn_add (i + 1) (j - i)
        rw [← h4] at h5
        rw [h5]; ring
      · rw [tp_gauss_zero j i (by omega)]; ring

theorem tp_abs1 (j i : ℕ) : gauss (j + 1) (i + 1) * qn (i + 1) = qn (j + 1) * gauss j i := by
  apply mul_right_cancel₀ (tp_fac_ne i)
  have h := tp_gauss_fac (j + 1) (i + 1)
  rw [Finset.prod_range_succ', tp_fac_succ] at h
  simp only [Nat.add_sub_add_right, Nat.sub_zero] at h
  rw [← tp_gauss_fac j i] at h
  linear_combination h

theorem tp_abs2 (j i : ℕ) : gauss j (i + 1) * qn (i + 1) = qn (j - i) * gauss j i := by
  apply mul_right_cancel₀ (tp_fac_ne i)
  have h := tp_gauss_fac j (i + 1)
  rw [Finset.prod_range_succ, tp_fac_succ, ← tp_gauss_fac j i] at h
  linear_combination h

theorem tp_gauss_sym (A B i : ℕ) :
    gauss A i * ∏ h ∈ Finset.range i, qn (B + 1 + h) = gauss (B + i) i * ∏ h ∈ Finset.range i, qn (A - h) := by
  have h1 := tp_gauss_fac A i
  have h2 := tp_gauss_fac (B + i) i
  have h3 : ∏ h ∈ Finset.range i, qn (B + i - h) = ∏ h ∈ Finset.range i, qn (B + 1 + h) := by
    rw [← Finset.prod_range_reflect]
    apply Finset.prod_congr rfl
    intro h hh
    rw [Finset.mem_range] at hh
    congr 1; omega
  rw [h3] at h2
  rw [← h1, ← h2]; ring

theorem tp_coeff (k j i s : ℕ) (h : i + s = j) :
    (Et k j).coeff s = gauss j i * (∏ h ∈ Finset.range i, qn (k + 1 - j + h)) * Polynomial.X ^ (s * (k - j)) := by
  unfold Et
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
  · rw [Polynomial.coeff_C_mul_X_pow, if_pos (by omega)]
    congr 3; omega
  · intro b hb hbi
    rw [Finset.mem_range] at hb
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]
  · intro hi; rw [Finset.mem_range] at hi; omega

theorem tp_coeff_zero (k j s : ℕ) (h : j < s) : (Et k j).coeff s = 0 := by
  unfold Et
  rw [Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro b hb
  rw [Polynomial.coeff_C_mul_X_pow, if_neg (by omega)]

theorem tp_coeffX (k j i s : ℕ) (h : i + s = j + 1) :
    Polynomial.X ^ (k - j) * (Polynomial.X * Et k j).coeff s =
      gauss j i * (∏ h ∈ Finset.range i, qn (k + 1 - j + h)) * Polynomial.X ^ (s * (k - j)) := by
  cases s with
  | zero => rw [tp_gauss_zero j i (by omega)]; simp
  | succ s =>
    rw [Polynomial.coeff_X_mul, tp_coeff k j i s (by omega)]
    ring

theorem tp_coeffL (J B i s : ℕ) (h : i + s = J + 1) :
    qn (J + 1) * qn (B + 2) * (Et (J + B + 2) J).coeff s =
      gauss (J + 1) i * qn i * (∏ h ∈ Finset.range i, qn (B + 2 + h)) * Polynomial.X ^ (s * (B + 2)) := by
  cases i with
  | zero => rw [tp_coeff_zero _ _ _ (by omega), tp_qn_zero]; simp
  | succ i =>
    rw [tp_coeff _ J i s (by omega), tp_abs1, Finset.prod_range_succ']
    have e1 : J + B + 2 + 1 - J = B + 3 := by omega
    have e2 : J + B + 2 - J = B + 2 := by omega
    have e3 : ∏ h ∈ Finset.range i, qn (B + 3 + h) = ∏ h ∈ Finset.range i, qn (B + 2 + (h + 1)) :=
      Finset.prod_congr rfl fun h _ => by congr 1; omega
    rw [e1, e2, e3, add_zero]; ring

theorem tp_key (i s B : ℕ) :
    Polynomial.X ^ (i + 1) * (qn (i + s + 1) * qn (B + 1)) = qn s * qn (B + 2 + i)
      + qn (i + 1) * (Polynomial.X * qn (i + s + 1) * qn (B + 1) - qn (i + s) * qn (B + 2))
      + qn (i + 1) * (Polynomial.X ^ s * qn i) := by
  have e1 : B + 2 + i = B + i + 1 + 1 := by omega
  rw [e1]
  simp only [tp_qn_succ, tp_qn_add, pow_succ, pow_add]
  rw [tp_X_pow i, tp_X_pow s, tp_X_pow B]
  ring

theorem tp_rec (J B : ℕ) :
    Polynomial.C (Polynomial.X ^ (J + 2)) * Et (J + B + 2) (J + 2) =
      (Polynomial.C (Polynomial.X ^ (B + 1)) * Polynomial.X
        + Polynomial.C (Polynomial.X * qn (J + 2) * qn (B + 1) - qn (J + 1) * qn (B + 2))) * Et (J + B + 2) (J + 1)
      + Polynomial.C (qn (J + 1) * qn (B + 2)) * Et (J + B + 2) J := by
  ext1 s
  rw [add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  by_cases hs : J + 2 < s
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    rw [Nat.succ_eq_add_one, Polynomial.coeff_X_mul, tp_coeff_zero _ _ _ hs, tp_coeff_zero _ _ _ (by omega : J + 1 < s),
      tp_coeff_zero _ _ _ (by omega : J + 1 < s + 1), tp_coeff_zero _ _ _ (by omega : J < s + 1)]
    simp
  obtain ⟨i, hi⟩ : ∃ i, i + s = J + 2 := ⟨J + 2 - s, by omega⟩
  have hX := tp_coeffX (J + B + 2) (J + 1) i s (by omega)
  have a1 : J + B + 2 - (J + 2) = B := by omega
  have a2 : J + B + 2 - (J + 1) = B + 1 := by omega
  have a3 : J + B + 2 + 1 - (J + 2) = B + 1 := by omega
  have a4 : J + B + 2 + 1 - (J + 1) = B + 2 := by omega
  rw [a2, a4] at hX
  rw [hX, tp_coeff _ (J + 2) i s hi, a1, a3]
  cases i with
  | zero =>
    rw [tp_coeff_zero _ _ _ (by omega : J + 1 < s), tp_coeff_zero _ _ _ (by omega : J < s)]
    have : s = J + 2 := by omega
    subst this
    simp [gauss]; ring
  | succ i =>
    rw [tp_coeffL J B i s (by omega), tp_coeff _ (J + 1) i s (by omega), a2, a4]
    have hJ : J + 1 = i + s := by omega
    have hJ2 : J + 2 = i + s + 1 := by omega
    have g1 := tp_abs2 (J + 1) i
    have g2 := tp_abs1 (J + 1) i
    have hs' : J + 1 - i = s := by omega
    have e3 : ∏ h ∈ Finset.range i, qn (B + 1 + (h + 1)) = ∏ h ∈ Finset.range i, qn (B + 2 + h) :=
      Finset.prod_congr rfl fun h _ => by congr 1; omega
    rw [Finset.prod_range_succ', e3, Finset.prod_range_succ, add_zero]
    rw [hs'] at g1
    have key := tp_key i s B
    rw [← hJ2, ← hJ] at key
    have p1 : (Polynomial.X : Polynomial ℤ) ^ (J + 2) * Polynomial.X ^ (s * B) =
        Polynomial.X ^ (i + 1) * Polynomial.X ^ (s * (B + 1)) := by
      rw [← pow_add, ← pow_add]; congr 1; rw [mul_add]; omega
    have p2 : (Polynomial.X : Polynomial ℤ) ^ (s * (B + 2)) = Polynomial.X ^ s * Polynomial.X ^ (s * (B + 1)) := by
      rw [← pow_add]; congr 1; ring
    rw [p2]
    apply mul_right_cancel₀ (tp_qn_ne i)
    generalize ∏ h ∈ Finset.range i, qn (B + 2 + h) = R at *
    have g2' : gauss (J + 2) (i + 1) * qn (i + 1) = qn (J + 2) * gauss (J + 1) i := g2
    generalize gauss (J + 2) (i + 1) = G2 at *
    generalize gauss (J + 1) (i + 1) = G1 at *
    generalize gauss (J + 1) i = G at *
    generalize (Polynomial.X : Polynomial ℤ) ^ (s * (B + 1)) = Y at *
    linear_combination (G2 * R * qn (B + 1) * qn (i + 1)) * p1 + (R * qn (B + 1) * Polynomial.X ^ (i + 1) * Y) * g2'
      - (R * qn (B + 2 + i) * Y) * g1 + (G * R * Y) * key

theorem tp_wt_mono {R : Type} [CommRing R] {π : R} {m w w' : ℕ} (h : w ≤ w') {F : Polynomial R}
    (hF : Wt1 π m w' F) : Wt1 π m w F := fun i =>
  (pow_dvd_pow π (Nat.div_le_div_right (by omega))).trans (hF i)

theorem tp_wt_add {R : Type} [CommRing R] {π : R} {m w : ℕ} {F G : Polynomial R}
    (hF : Wt1 π m w F) (hG : Wt1 π m w G) : Wt1 π m w (F + G) := fun i => by
  rw [Polynomial.coeff_add]; exact dvd_add (hF i) (hG i)

theorem tp_wt_mul {R : Type} [CommRing R] {π : R} {m w : ℕ} (Q : Polynomial R) {F : Polynomial R}
    (hF : Wt1 π m w F) : Wt1 π m w (Q * F) := fun i => by
  rw [Polynomial.coeff_mul]
  apply Finset.dvd_sum
  intro x hx
  have hx := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  apply Dvd.dvd.mul_left
  exact (pow_dvd_pow π (Nat.div_le_div_right (by omega))).trans (hF x.2)

theorem tp_wt_scale {R : Type} [CommRing R] {π : R} {m w w' s : ℕ} (hm : 0 < m) {c : R} (hc : π ^ s ∣ c)
    (h : w ≤ w' + m * s) {F : Polynomial R} (hF : Wt1 π m w' F) : Wt1 π m w (Polynomial.C c * F) := fun i => by
  rw [Polynomial.coeff_C_mul]
  have h1 : (w - i + (m - 1)) / m ≤ s + (w' - i + (m - 1)) / m := by
    rw [add_comm s, ← Nat.add_mul_div_left _ _ hm]
    exact Nat.div_le_div_right (by omega)
  refine (pow_dvd_pow π h1).trans ?_
  rw [pow_add]
  exact mul_dvd_mul hc (hF i)

theorem tp_phi_dvd {m h : ℕ} (hm : 2 ≤ m) (hd : m ∣ h) : Polynomial.cyclotomic m ℤ ∣ qn h :=
  Polynomial.cyclotomic_dvd_geom_sum_of_dvd ℤ hd (by omega)

theorem tp_prod_dvd {R : Type} [CommRing R] (π : R) (m : ℕ) (hm : 0 < m) (f : ℕ → R) (i : ℕ)
    (hf : ∀ h < i, m ∣ h → π ∣ f h) : π ^ ((i + (m - 1)) / m) ∣ ∏ h ∈ Finset.range i, f h := by
  induction i with
  | zero => rw [Nat.zero_add, Nat.div_eq_of_lt (by omega)]; simp
  | succ i ih =>
    have ih' := ih fun h hh => hf h (by omega)
    rw [Finset.prod_range_succ]
    have e1 : i + 1 + (m - 1) = i + m := by omega
    rw [e1, Nat.add_div_right _ hm]
    by_cases hd : m ∣ i
    · obtain ⟨c, rfl⟩ := hd
      have e2 : (m * c + (m - 1)) / m = c := by
        rw [Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega), add_zero]
      rw [e2] at ih'
      rw [Nat.mul_div_cancel_left _ hm, pow_succ]
      exact mul_dvd_mul ih' (hf _ (by omega) (dvd_mul_right _ _))
    · have e2 : i / m + 1 ≤ (i + (m - 1)) / m := by
        rw [Nat.le_div_iff_mul_le hm]
        have h1 := Nat.div_add_mod i m
        have h2 : i % m ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have h3 : (i / m + 1) * m = m * (i / m) + m := by ring
        omega
      exact ((pow_dvd_pow π e2).trans ih').mul_right _

def tp_cut (k m A : ℕ) : Prop := m ∣ A ∨ m ∣ (k + 1 - A)

theorem tp_Et_wt (k m A : ℕ) (hm : 2 ≤ m) (hA : A ≤ k) (hc : tp_cut k m A) :
    Wt1 (Polynomial.cyclotomic m ℤ) m A (Et k A) := by
  intro s
  by_cases hs : A < s
  · rw [tp_coeff_zero _ _ _ hs]; exact dvd_zero _
  obtain ⟨i, hi⟩ : ∃ i, i + s = A := ⟨A - s, by omega⟩
  rw [tp_coeff k A i s hi]
  have e : A - s = i := by omega
  rw [e]
  apply Dvd.dvd.mul_right
  rcases hc with hc | hc
  · obtain ⟨B, hB⟩ : ∃ B, k + 1 - A = B + 1 := ⟨k - A, by omega⟩
    rw [hB, tp_gauss_sym]
    apply Dvd.dvd.mul_left
    apply tp_prod_dvd _ _ (by omega)
    intro h _ hd
    exact tp_phi_dvd hm (Nat.dvd_sub hc hd)
  · apply Dvd.dvd.mul_left
    apply tp_prod_dvd _ _ (by omega)
    intro h _ hd
    exact tp_phi_dvd hm (dvd_add hc hd)

open Classical in
noncomputable def tp_st (k m j : ℕ) : ℕ := Nat.findGreatest (tp_cut k m) j

theorem tp_ex (k m j : ℕ) (hm : 2 ≤ m) : ∃ c, j < c ∧ tp_cut k m c :=
  ⟨m * (j + 1), by nlinarith, Or.inl (dvd_mul_right _ _)⟩

open Classical in
noncomputable def tp_nx (k m j : ℕ) (hm : 2 ≤ m) : ℕ := Nat.find (tp_ex k m j hm)

theorem tp_cut_zero (k m : ℕ) : tp_cut k m 0 := Or.inl (dvd_zero _)

theorem tp_st_le (k m j : ℕ) : tp_st k m j ≤ j := by
  classical
  exact Nat.findGreatest_le _

theorem tp_st_cut (k m j : ℕ) : tp_cut k m (tp_st k m j) := by
  classical
  unfold tp_st
  exact Nat.findGreatest_spec (Nat.zero_le j) (tp_cut_zero k m)

theorem tp_le_st {k m j c : ℕ} (hc : tp_cut k m c) (h : c ≤ j) : c ≤ tp_st k m j := by
  classical
  exact Nat.le_findGreatest h hc

theorem tp_st_mono (k m : ℕ) : Monotone (tp_st k m) := fun a b h =>
  tp_le_st (tp_st_cut k m a) ((tp_st_le k m a).trans h)

theorem tp_lt_nx (k m j : ℕ) (hm : 2 ≤ m) : j < tp_nx k m j hm := by
  classical
  exact (Nat.find_spec (tp_ex k m j hm)).1

theorem tp_nx_cut (k m j : ℕ) (hm : 2 ≤ m) : tp_cut k m (tp_nx k m j hm) := by
  classical
  exact (Nat.find_spec (tp_ex k m j hm)).2

theorem tp_nx_le {k m j c : ℕ} (hm : 2 ≤ m) (hc : tp_cut k m c) (h : j < c) : tp_nx k m j hm ≤ c := by
  classical
  exact Nat.find_min' (tp_ex k m j hm) ⟨h, hc⟩

theorem tp_st_self {k m j : ℕ} (h : tp_cut k m j) : tp_st k m j = j :=
  le_antisymm (tp_st_le k m j) (tp_le_st h le_rfl)

theorem tp_st_succ {k m j : ℕ} (h : ¬ tp_cut k m (j + 1)) : tp_st k m (j + 1) = tp_st k m j := by
  apply le_antisymm
  · have h1 := tp_st_le k m (j + 1)
    have h2 : tp_st k m (j + 1) ≠ j + 1 := fun e => h (e ▸ tp_st_cut k m (j + 1))
    exact tp_le_st (tp_st_cut k m _) (by omega)
  · exact tp_st_mono k m (Nat.le_succ j)

theorem tp_nx_succ {k m j : ℕ} (hm : 2 ≤ m) (h : ¬ tp_cut k m (j + 1)) :
    tp_nx k m (j + 1) hm = tp_nx k m j hm := by
  apply le_antisymm
  · have h1 := tp_lt_nx k m j hm
    have h2 : tp_nx k m j hm ≠ j + 1 := fun e => h (e ▸ tp_nx_cut k m j hm)
    exact tp_nx_le hm (tp_nx_cut k m _ hm) (by omega)
  · exact tp_nx_le hm (tp_nx_cut k m _ hm) (by have := tp_lt_nx k m (j + 1) hm; omega)

/-- consecutive block sizes against the order of [A][n-A] -/
theorem tp_sizes (k m J : ℕ) (hm : 2 ≤ m) (hJ : J + 1 ≤ k) (hc : tp_cut k m (J + 1)) :
    ∃ s, Polynomial.cyclotomic m ℤ ^ s ∣ qn (J + 1) * qn (k - J) ∧
      tp_nx k m (J + 1) hm ≤ tp_st k m J + m * s := by
  have e : k + 1 - (J + 1) = k - J := by omega
  unfold tp_cut at hc
  rw [e] at hc
  by_cases h1 : m ∣ J + 1
  · have hle : m ≤ J + 1 := Nat.le_of_dvd (by omega) h1
    by_cases h2 : m ∣ k - J
    · refine ⟨2, ?_, ?_⟩
      · rw [pow_two]; exact mul_dvd_mul (tp_phi_dvd hm h1) (tp_phi_dvd hm h2)
      · have a1 : tp_nx k m (J + 1) hm ≤ J + 1 + m :=
          tp_nx_le hm (Or.inl (dvd_add h1 dvd_rfl)) (by omega)
        have a2 : J + 1 - m ≤ tp_st k m J :=
          tp_le_st (Or.inl (Nat.dvd_sub h1 dvd_rfl)) (by omega)
        omega
    · refine ⟨1, ?_, ?_⟩
      · rw [pow_one]; exact (tp_phi_dvd hm h1).mul_right _
      · have hr : (k - J) % m ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
        have hr2 : (k - J) % m < m := Nat.mod_lt _ (by omega)
        have hr3 : (k - J) % m ≤ k - J := Nat.mod_le _ _
        have hr4 : m ∣ (k - J) - (k - J) % m := Nat.dvd_sub_mod _
        generalize (k - J) % m = r at *
        have a1 : tp_nx k m (J + 1) hm ≤ J + 1 + r := by
          refine tp_nx_le hm (Or.inr ?_) (by omega)
          have : k + 1 - (J + 1 + r) = k - J - r := by omega
          rw [this]; exact hr4
        have a2 : J + 1 + r - m ≤ tp_st k m J := by
          refine tp_le_st (Or.inr ?_) (by omega)
          have : k + 1 - (J + 1 + r - m) = k - J - r + m := by omega
          rw [this]; exact dvd_add hr4 dvd_rfl
        omega
  · have h2 : m ∣ k - J := hc.resolve_left h1
    refine ⟨1, ?_, ?_⟩
    · rw [pow_one]; exact (tp_phi_dvd hm h2).mul_left _
    · have hr : (J + 1) % m ≠ 0 := fun h => h1 (Nat.dvd_of_mod_eq_zero h)
      have hr2 : (J + 1) % m < m := Nat.mod_lt _ (by omega)
      have hr3 : (J + 1) % m ≤ J + 1 := Nat.mod_le _ _
      have hr4 : m ∣ (J + 1) - (J + 1) % m := Nat.dvd_sub_mod _
      generalize (J + 1) % m = r at *
      have a1 : tp_nx k m (J + 1) hm ≤ J + 1 - r + m :=
        tp_nx_le hm (Or.inl (dvd_add hr4 dvd_rfl)) (by omega)
      have a2 : J + 1 - r ≤ tp_st k m J := tp_le_st (Or.inl hr4) (by omega)
      omega

/-- f is a multiple of P modulo weight w, up to a power of t -/
def tp_good (m w : ℕ) (P f : Polynomial (Polynomial ℤ)) : Prop :=
  ∃ (N : ℕ) (Q H : Polynomial (Polynomial ℤ)),
    Polynomial.C (Polynomial.X ^ N) * f = P * Q + H ∧ Wt1 (Polynomial.cyclotomic m ℤ) m w H

theorem tp_good_lift {m w : ℕ} {P f : Polynomial (Polynomial ℤ)} (h : tp_good m w P f) :
    ∃ N, ∀ M, N ≤ M → ∃ Q H : Polynomial (Polynomial ℤ),
      Polynomial.C (Polynomial.X ^ M) * f = P * Q + H ∧ Wt1 (Polynomial.cyclotomic m ℤ) m w H := by
  obtain ⟨N, Q, H, h1, h2⟩ := h
  refine ⟨N, fun M hM => ⟨Polynomial.C (Polynomial.X ^ (M - N)) * Q, Polynomial.C (Polynomial.X ^ (M - N)) * H,
    ?_, tp_wt_mul _ h2⟩⟩
  have e : M = (M - N) + N := by omega
  conv_lhs => rw [e, pow_add, Polynomial.C_mul, mul_assoc, h1]
  ring

theorem tp_good_add {m w : ℕ} {P f g : Polynomial (Polynomial ℤ)} (hf : tp_good m w P f) (hg : tp_good m w P g) :
    tp_good m w P (f + g) := by
  obtain ⟨N, h1⟩ := tp_good_lift hf
  obtain ⟨N', h2⟩ := tp_good_lift hg
  obtain ⟨Q, H, a1, a2⟩ := h1 (max N N') (le_max_left _ _)
  obtain ⟨Q', H', b1, b2⟩ := h2 (max N N') (le_max_right _ _)
  exact ⟨max N N', Q + Q', H + H', by rw [mul_add, a1, b1]; ring, tp_wt_add a2 b2⟩

theorem tp_good_mul {m w : ℕ} {P f : Polynomial (Polynomial ℤ)} (q : Polynomial (Polynomial ℤ))
    (hf : tp_good m w P f) : tp_good m w P (q * f) := by
  obtain ⟨N, Q, H, h1, h2⟩ := hf
  exact ⟨N, q * Q, q * H, by rw [mul_left_comm, h1]; ring, tp_wt_mul q h2⟩

theorem tp_good_div {m w : ℕ} {P f : Polynomial (Polynomial ℤ)} (N : ℕ)
    (hf : tp_good m w P (Polynomial.C (Polynomial.X ^ N) * f)) : tp_good m w P f := by
  obtain ⟨N', Q, H, h1, h2⟩ := hf
  exact ⟨N' + N, Q, H, by rw [pow_add, Polynomial.C_mul, mul_assoc, h1], h2⟩

theorem tp_wt_zero {R : Type} [CommRing R] (π : R) (m w : ℕ) : Wt1 π m w (0 : Polynomial R) := fun i => by simp

theorem tp_good_self (m w : ℕ) (P : Polynomial (Polynomial ℤ)) : tp_good m w P P :=
  ⟨0, 1, 0, by simp, tp_wt_zero _ _ _⟩

theorem tp_Et_zero (k : ℕ) : Et k 0 = 1 := by simp [Et, gauss]

theorem tp_main (k m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j ≤ k) :
    tp_good m (tp_nx k m j hm) (Et k (tp_st k m j)) (Et k j) := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    by_cases hc : tp_cut k m j
    · rw [tp_st_self hc]; exact tp_good_self _ _ _
    by_cases h0 : tp_st k m j = 0
    · rw [h0, tp_Et_zero]
      exact ⟨0, Et k j, 0, by simp, tp_wt_zero _ _ _⟩
    have hle := tp_st_le k m j
    have hne : tp_st k m j ≠ j := fun e => hc (e ▸ tp_st_cut k m j)
    obtain ⟨J, rfl⟩ : ∃ J, j = J + 2 := ⟨j - 2, by omega⟩
    obtain ⟨B, rfl⟩ : ∃ B, k = J + B + 2 := ⟨k - (J + 2), by omega⟩
    apply tp_good_div (J + 2)
    rw [tp_rec]
    have i1 := ih (J + 1) (by omega) (by omega)
    have i0 := ih J (by omega) (by omega)
    rw [tp_st_succ hc, tp_nx_succ hm hc]
    apply tp_good_add (tp_good_mul _ i1)
    by_cases hc1 : tp_cut (J + B + 2) m (J + 1)
    · obtain ⟨s, hs1, hs2⟩ := tp_sizes (J + B + 2) m J hm (by omega) hc1
      have e : J + B + 2 - J = B + 2 := by omega
      rw [e] at hs1
      obtain ⟨N, Q, H, h1, h2⟩ := i0
      refine ⟨N, 0, Polynomial.C (qn (J + 1) * qn (B + 2)) * (Et (J + B + 2) (tp_st (J + B + 2) m J) * Q + H), ?_, ?_⟩
      · rw [mul_left_comm, h1]; ring
      · apply tp_wt_scale (by omega) hs1 hs2
        apply tp_wt_add
        · rw [mul_comm]
          exact tp_wt_mul _ (tp_Et_wt _ m _ hm ((tp_st_le _ _ _).trans (by omega)) (tp_st_cut _ _ _))
        · exact tp_wt_mono ((tp_st_le _ _ _).trans (tp_lt_nx _ _ _ hm).le) h2
    · rw [tp_st_succ hc1, tp_nx_succ hm hc1]
      exact tp_good_mul _ i0

theorem tp_card_lt (k N : ℕ) (S : Finset (Fin (k + 1))) (h : ∀ c ∈ S, k - c.val < N) : S.card ≤ N := by
  rw [← Finset.card_range N]
  apply Finset.card_le_card_of_injOn (fun c : Fin (k + 1) => k - c.val)
  · intro c hc; simpa using h c hc
  · intro a _ b _ hab
    have ha := a.isLt
    have hb := b.isLt
    have hab' : k - a.val = k - b.val := hab
    exact Fin.ext (by omega)

noncomputable def tp_blk (k m : ℕ) (a : Fin (k + 1)) : ℕ := k - tp_st k m (k - a.val)

theorem tp_st_lek (k m : ℕ) (a : Fin (k + 1)) : tp_st k m (k - a.val) ≤ k :=
  (tp_st_le _ _ _).trans (Nat.sub_le _ _)

theorem tp_aft_le (k m : ℕ) (a : Fin (k + 1)) : aft (tp_blk k m) a ≤ tp_st k m (k - a.val) := by
  apply tp_card_lt
  intro c hc
  have hc := (Finset.mem_filter.mp hc).2
  unfold tp_blk at hc
  have h1 := tp_st_lek k m a
  have h2 := tp_st_lek k m c
  by_contra h3
  have := tp_le_st (tp_st_cut k m (k - a.val)) (not_lt.mp h3)
  omega

theorem tp_aft_bsz_le (k m : ℕ) (hm : 2 ≤ m) (a : Fin (k + 1)) :
    aft (tp_blk k m) a + bsz (tp_blk k m) a ≤ tp_nx k m (k - a.val) hm := by
  classical
  unfold aft bsz
  rw [← Finset.card_union_of_disjoint]
  · apply tp_card_lt
    intro c hc
    have hc : tp_blk k m a ≤ tp_blk k m c := by
      rcases Finset.mem_union.mp hc with h | h
      · exact (Finset.mem_filter.mp h).2.le
      · exact (Finset.mem_filter.mp h).2.ge
    unfold tp_blk at hc
    have h1 := tp_st_lek k m a
    have h2 := tp_st_lek k m c
    by_contra h3
    have h4 := tp_le_st (tp_nx_cut k m (k - a.val) hm) (not_lt.mp h3)
    have h5 := tp_lt_nx k m (k - a.val) hm
    have h6 := tp_st_le k m (k - a.val)
    omega
  · rw [Finset.disjoint_left]
    intro c h1 h2
    have h1 := (Finset.mem_filter.mp h1).2
    have h2 := (Finset.mem_filter.mp h2).2
    omega

theorem tp_count (k m : ℕ) (hm : 2 ≤ m) :
    m * ∑ j ∈ Finset.range (k + 1), j / m ≤
      (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2 ∧ tp_blk k m p.1 ≠ tp_blk k m p.2).card := by
  have h1 : m * ∑ j ∈ Finset.range (k + 1), j / m =
      ((Finset.range (k + 1)).sigma fun j => Finset.range (m * (j / m))).card := by
    rw [Finset.card_sigma, Finset.mul_sum]; simp
  rw [h1]
  apply Finset.card_le_card_of_injOn
    (fun x : (_ : ℕ) × ℕ => ((⟨k - x.1, by omega⟩, ⟨k - x.2, by omega⟩) : Fin (k + 1) × Fin (k + 1)))
  · rintro ⟨j, i⟩ hx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hx
    obtain ⟨hj, hi⟩ := hx
    have h2 : m * (j / m) ≤ j := Nat.mul_div_le j m
    apply Finset.mem_coe.mpr
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    show k - j < k - i ∧ k - tp_st k m (k - (k - j)) ≠ k - tp_st k m (k - (k - i))
    have e1 : k - (k - j) = j := by omega
    have e2 : k - (k - i) = i := by omega
    rw [e1, e2]
    have h3 : m * (j / m) ≤ tp_st k m j := tp_le_st (Or.inl (dvd_mul_right _ _)) h2
    have h4 := tp_st_le k m i
    have h5 := tp_st_le k m j
    constructor <;> omega
  · rintro ⟨j, i⟩ hx ⟨j', i'⟩ hx' hxx
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_range, Set.mem_Iio] at hx hx'
    have h2 : m * (j / m) ≤ j := Nat.mul_div_le j m
    have h2' : m * (j' / m) ≤ j' := Nat.mul_div_le j' m
    simp only [Prod.mk.injEq, Fin.mk.injEq] at hxx
    obtain ⟨a, b⟩ := hxx
    have e1 : j = j' := by omega
    have e2 : i = i' := by omega
    subst e1; subst e2; rfl

/-- the t-polynomials satisfy the hypotheses of block_bound at the cyclotomic polynomial Φ_m -/
theorem tpoly (k m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k) :
    ∃ (M : ℕ) (blk : Fin (k + 1) → ℕ) (P : ℕ → Polynomial (Polynomial ℤ)) (Q H : Fin (k + 1) → Polynomial (Polynomial ℤ)),
      Monotone blk ∧
      (∀ a : Fin (k + 1), Polynomial.C (Polynomial.X ^ M) * Et k (k - a.val) = P (blk a) * Q a + H a) ∧
      (∀ a, Wt1 (Polynomial.cyclotomic m ℤ) m (aft blk a) (P (blk a))) ∧
      (∀ a, Wt1 (Polynomial.cyclotomic m ℤ) m (aft blk a + bsz blk a) (H a)) ∧
      m * ∑ j ∈ Finset.range (k + 1), j / m ≤
        (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2 ∧ blk p.1 ≠ blk p.2).card := by
  have hg : ∀ a : Fin (k + 1), ∃ N, ∀ M, N ≤ M → ∃ Q H : Polynomial (Polynomial ℤ),
      Polynomial.C (Polynomial.X ^ M) * Et k (k - a.val) = Et k (tp_st k m (k - a.val)) * Q + H ∧
        Wt1 (Polynomial.cyclotomic m ℤ) m (tp_nx k m (k - a.val) hm) H :=
    fun a => tp_good_lift (tp_main k m hm (k - a.val) (Nat.sub_le _ _))
  choose N hN using hg
  have hM : ∀ a, N a ≤ ∑ c, N c := fun a => Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  choose Q H hQ hH using fun a => hN a (∑ c, N c) (hM a)
  have hb : ∀ a : Fin (k + 1), k - tp_blk k m a = tp_st k m (k - a.val) := fun a => by
    have := tp_st_lek k m a
    unfold tp_blk; omega
  refine ⟨∑ c, N c, tp_blk k m, fun b => Et k (k - b), Q, H, ?_, ?_, ?_, ?_, tp_count k m hm⟩
  · intro a b hab
    have hab' : a.val ≤ b.val := hab
    have := tp_st_mono k m (by omega : k - b.val ≤ k - a.val)
    unfold tp_blk; omega
  · intro a
    simp only [hb]; exact hQ a
  · intro a
    simp only [hb]
    exact tp_wt_mono (tp_aft_le k m a) (tp_Et_wt k m _ hm (tp_st_lek k m a) (tp_st_cut _ _ _))
  · intro a
    exact tp_wt_mono (tp_aft_bsz_le k m hm a) (hH a)

/-! ### integrality -/

theorem ig_map_prod {k : ℕ} {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : Fin (k + 1) → Polynomial R) :
    MvPolynomial.map φ (∏ a, Polynomial.aeval (X a : PP k R) (p a)) =
      ∏ a, Polynomial.aeval (X a : PP k S) ((p a).map φ) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Polynomial.map_aeval_eq_aeval_map (φ := φ) (ψ := MvPolynomial.map φ)]
  · rw [MvPolynomial.map_X]
  · ext r
    simp [MvPolynomial.algebraMap_eq]

theorem ig_prod_C {k : ℕ} {R : Type} [CommRing R] (c : R) (p : Fin (k + 1) → Polynomial R) :
    (∏ a, Polynomial.aeval (X a : PP k R) (Polynomial.C c * p a)) =
      C (c ^ (k + 1)) * ∏ a, Polynomial.aeval (X a : PP k R) (p a) := by
  simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]

theorem ig_gauss_one : ∀ j i : ℕ, (gauss j i).eval 1 = (j.choose i : ℤ)
  | j, 0 => by cases j <;> simp [gauss]
  | 0, i + 1 => by simp [gauss]
  | j + 1, i + 1 => by
      simp [gauss, ig_gauss_one j i, ig_gauss_one j (i + 1), Nat.choose_succ_succ]

theorem ig_qn_one (h : ℕ) : (qn h).eval 1 = (h : ℤ) := by
  simp [qn, Polynomial.eval_finsetSum]

theorem ig_Et_map (k j : ℕ) : (Et k j).map (Polynomial.evalRingHom 1) = E k j ℤ := by
  unfold Et E
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  congr 2
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_prod,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, ig_gauss_one, ig_qn_one,
    Nat.ascFactorial_eq_prod_range]
  push_cast
  rfl

/-- t-deformation of D -/
noncomputable def ig_DT (k : ℕ) (v : Perm (Fin (k + 1))) : Polynomial ℤ :=
  constantCoeff (ddv v (∏ a : Fin (k + 1), Polynomial.aeval (X a : PP k (Polynomial ℤ)) (Et k (k - a.val))))

theorem ig_DT_one (k : ℕ) (v : Perm (Fin (k + 1))) :
    Polynomial.evalRingHom 1 (ig_DT k v) = D ℤ v := by
  unfold ig_DT D
  rw [← MvPolynomial.constantCoeff_map, ddv_map, ig_map_prod]
  simp only [ig_Et_map]
  rfl

theorem ig_NC {k : ℕ} (blk : Fin (k + 1) → ℕ) (v : Perm (Fin (k + 1))) :
    NC blk v + NC blk (Fin.revPerm * v) =
      (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2 ∧ blk p.1 ≠ blk p.2).card := by
  unfold NC
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨a, c⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply,
      Fin.revPerm_apply, Fin.rev_lt_rev]
    constructor
    · rintro (h | h) <;> exact ⟨h.1, h.2.1⟩
    · rintro ⟨h1, h2⟩
      have hne : v a ≠ v c := fun h => h1.ne (v.injective h)
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, h⟩
  · rw [Finset.disjoint_left]
    rintro ⟨a, c⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Perm.mul_apply,
      Fin.revPerm_apply, Fin.rev_lt_rev] at h1 h2
    exact lt_asymm h1.2.2 h2.2.2

theorem ig_ceil (m x y S : ℕ) (hm : 0 < m) (h : m * S ≤ x + y) :
    S ≤ (x + (m - 1)) / m + (y + (m - 1)) / m := by
  have h1 : x ≤ m * ((x + (m - 1)) / m) := by
    have := Nat.div_add_mod (x + (m - 1)) m
    have := Nat.mod_lt (x + (m - 1)) hm
    omega
  have h2 : y ≤ m * ((y + (m - 1)) / m) := by
    have := Nat.div_add_mod (y + (m - 1)) m
    have := Nat.mod_lt (y + (m - 1)) hm
    omega
  refine Nat.le_of_mul_le_mul_left ?_ hm
  rw [mul_add]
  omega

theorem ig_prime (m : ℕ) (hm : 2 ≤ m) : Prime (Polynomial.cyclotomic m ℤ) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.1 (Polynomial.cyclotomic.irreducible (by omega))

theorem ig_not_dvd (m n : ℕ) (hm : 2 ≤ m) : ¬ Polynomial.cyclotomic m ℤ ∣ Polynomial.X ^ n := by
  intro h
  have h1 := (ig_prime m hm).dvd_of_dvd_pow h
  have h2 : Associated (Polynomial.cyclotomic m ℤ) Polynomial.X :=
    (ig_prime m hm).irreducible.associated_of_dvd Polynomial.irreducible_X h1
  have h3 := Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic m ℤ)
    Polynomial.monic_X h2
  have h4 := Polynomial.cyclotomic_coeff_zero ℤ (n := m) (by omega)
  rw [h3] at h4
  simp at h4

theorem ig_single (k m : ℕ) (hm : 2 ≤ m) (M : ℕ) (blk : Fin (k + 1) → ℕ)
    (P : ℕ → Polynomial (Polynomial ℤ)) (Q H : Fin (k + 1) → Polynomial (Polynomial ℤ))
    (hblk : Monotone blk)
    (hp : ∀ a : Fin (k + 1), Polynomial.C (Polynomial.X ^ M) * Et k (k - a.val) = P (blk a) * Q a + H a)
    (hP : ∀ a, Wt1 (Polynomial.cyclotomic m ℤ) m (aft blk a) (P (blk a)))
    (hH : ∀ a, Wt1 (Polynomial.cyclotomic m ℤ) m (aft blk a + bsz blk a) (H a))
    (v : Perm (Fin (k + 1))) :
    Polynomial.cyclotomic m ℤ ^ ((NC blk v + (m - 1)) / m) ∣ ig_DT k v := by
  have h := block_bound (Polynomial.cyclotomic m ℤ) (Polynomial.cyclotomic_ne_zero m ℤ) m (by omega)
    blk hblk (fun a => Polynomial.C (Polynomial.X ^ M) * Et k (k - a.val)) P Q H hp hP hH v 0
  rw [ig_prod_C, ddv_C_mul, MvPolynomial.coeff_C_mul] at h
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finset.sum_const_zero, Nat.sub_zero] at h
  rw [← pow_mul] at h
  exact (ig_prime m hm).pow_dvd_of_dvd_mul_left _ (ig_not_dvd m _ hm) h

theorem ig_pair (k m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k) (v : Perm (Fin (k + 1))) :
    Polynomial.cyclotomic m ℤ ^ (∑ j ∈ Finset.range (k + 1), j / m) ∣
      ig_DT k v * ig_DT k (Fin.revPerm * v) := by
  obtain ⟨M, blk, P, Q, H, hblk, hp, hP, hH, hc⟩ := tpoly k m hm hmk
  have h1 := ig_single k m hm M blk P Q H hblk hp hP hH v
  have h2 := ig_single k m hm M blk P Q H hblk hp hP hH (Fin.revPerm * v)
  rw [← ig_NC blk v] at hc
  refine (pow_dvd_pow _ (ig_ceil m _ _ _ (by omega) hc)).trans ?_
  rw [pow_add]
  exact mul_dvd_mul h1 h2

theorem ig_qn (k h : ℕ) (h0 : 0 < h) (hk : h ≤ k) :
    qn h = ∏ m ∈ Finset.Icc 2 k, if m ∣ h then Polynomial.cyclotomic m ℤ else 1 := by
  unfold qn
  rw [← Polynomial.prod_cyclotomic_eq_geom_sum h0 ℤ, ← Finset.prod_filter]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := Nat.le_of_dvd h0 h2
    have := Nat.pos_of_dvd_of_pos h2 h0
    exact ⟨⟨by omega, by omega⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, h2, by omega⟩

theorem ig_fact (k : ℕ) :
    ∏ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.Ioc 0 j, qn h =
      ∏ m ∈ Finset.Icc 2 k, Polynomial.cyclotomic m ℤ ^ (∑ j ∈ Finset.range (k + 1), j / m) := by
  have h1 : ∀ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.Ioc 0 j, qn h =
      ∏ m ∈ Finset.Icc 2 k, Polynomial.cyclotomic m ℤ ^ (j / m) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h2 : ∀ h ∈ Finset.Ioc 0 j, qn h =
        ∏ m ∈ Finset.Icc 2 k, if m ∣ h then Polynomial.cyclotomic m ℤ else 1 := by
      intro h hh
      rw [Finset.mem_Ioc] at hh
      exact ig_qn k h hh.1 (by omega)
    rw [Finset.prod_congr rfl h2, Finset.prod_comm]
    refine Finset.prod_congr rfl fun m _ => ?_
    rw [← Finset.prod_filter, Finset.prod_const, Nat.Ioc_filter_dvd_card_eq_div]
  rw [Finset.prod_congr rfl h1, Finset.prod_comm]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Finset.prod_pow_eq_pow_sum]

theorem ig_rel (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : m ≠ n) :
    IsRelPrime (Polynomial.cyclotomic m ℤ) (Polynomial.cyclotomic n ℤ) := by
  rw [(ig_prime m hm).irreducible.isRelPrime_iff_not_dvd]
  intro h
  exact hne (Polynomial.cyclotomic_injective (R := ℤ)
    (Polynomial.eq_of_monic_of_associated (Polynomial.cyclotomic.monic m ℤ)
      (Polynomial.cyclotomic.monic n ℤ)
      ((ig_prime m hm).irreducible.associated_of_dvd (ig_prime n hn).irreducible h)))

theorem ig_total (k : ℕ) (v : Perm (Fin (k + 1))) :
    ∏ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.Ioc 0 j, qn h ∣
      ig_DT k v * ig_DT k (Fin.revPerm * v) := by
  rw [ig_fact]
  refine Finset.prod_dvd_of_isRelPrime ?_ ?_
  · intro m hm n hn hne
    rw [Finset.mem_coe, Finset.mem_Icc] at hm hn
    exact (ig_rel m n hm.1 hn.1 hne).pow
  · intro m hm
    rw [Finset.mem_Icc] at hm
    exact ig_pair k m hm.1 hm.2 v

theorem ig_eval_fact (j : ℕ) : ∏ h ∈ Finset.Ioc 0 j, (h : ℤ) = (j.factorial : ℤ) := by
  induction j with
  | zero => simp
  | succ n ih =>
    rw [← Finset.insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n), Finset.prod_insert (by simp), ih,
      Nat.factorial_succ]
    push_cast
    ring

/-- integrality -/
theorem integrality (k : ℕ) (v : Perm (Fin (k + 1))) :
    ((∏ i ∈ Finset.range (k + 1), i.factorial : ℕ) : ℤ) ∣ D ℤ v * D ℤ (Fin.revPerm * v) := by
  have h := map_dvd (Polynomial.evalRingHom (1 : ℤ)) (ig_total k v)
  rw [map_mul, ig_DT_one, ig_DT_one] at h
  have h2 : Polynomial.evalRingHom (1 : ℤ)
      (∏ j ∈ Finset.range (k + 1), ∏ h ∈ Finset.Ioc 0 j, qn h) =
      ((∏ i ∈ Finset.range (k + 1), i.factorial : ℕ) : ℤ) := by
    rw [map_prod, Nat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_prod, ← ig_eval_fact]
    exact Finset.prod_congr rfl fun h _ => ig_qn_one h
  rw [← h2]
  exact h

/-! ### harmonic part -/
/-- ideal generated by the symmetric polynomials without constant term -/
noncomputable def Ip (k : ℕ) : Ideal (PP k ℚ) :=
  Ideal.span {s | (∀ σ : Perm (Fin (k + 1)), rename σ s = s) ∧ constantCoeff s = 0}
/-- truncated exponential -/
noncomputable def Ex (k : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (k + 1), Polynomial.C ((i.factorial : ℚ)⁻¹) * Polynomial.X ^ i
/-- (k-a)!/a! -/
noncomputable def cc (k a : ℕ) : ℚ := ((k - a).factorial : ℚ) / (a.factorial : ℚ)
/-- U_a = d_0 d_1 ... d_{a-1} (d_{a-1} acts first) -/
noncomputable def Uop {k : ℕ} : ℕ → PP k ℚ → PP k ℚ
  | 0, f => f
  | t + 1, f => Uop t (if h : t < k then dd ⟨t, h⟩ f else 0)
/-- Top n t = d_{t+n-1} ... d_{t+1} d_t (d_t acts first) -/
noncomputable def Top {k : ℕ} : ℕ → ℕ → PP k ℚ → PP k ℚ
  | 0, _, f => f
  | n + 1, t, f => Top n (t + 1) (if h : t < k then dd ⟨t, h⟩ f else 0)

/-- (part HU) -/
theorem h_E_deg (k j : ℕ) : (E k j ℚ).natDegree ≤ j := by
  unfold E
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ ?_
  intro i _
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)
theorem hu_coeff (k j i : ℕ) (hj : j ≤ k) :
    (E k j ℚ).coeff i = (j.choose i : ℚ) * ((k - i).factorial : ℚ) / ((k - j).factorial : ℚ) := by
  unfold E
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ≤ j
  · rw [Finset.sum_eq_single (j - i)]
    · rw [if_pos (by omega), Nat.choose_symm hi]
      have h := Nat.factorial_mul_ascFactorial (k - j) (j - i)
      have e1 : k + 1 - j = k - j + 1 := by omega
      have e2 : k - j + (j - i) = k - i := by omega
      rw [e2] at h
      rw [e1, ← h]
      have : ((k - j).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
      push_cast
      field_simp
    · intro b hb hne
      rw [Finset.mem_range] at hb
      rw [if_neg (by omega)]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rw [Finset.sum_eq_zero]
    · simp
    · intro b hb
      rw [if_neg (by omega)]
theorem h_E_top (k j : ℕ) : (E k j ℚ).coeff j = 1 := by
  unfold E
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro b hb hne
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h
theorem hu_choose (k a i : ℕ) (ha : a ≤ k) :
    ∑ r ∈ Finset.range (i + 1), (-1 : ℚ) ^ r * (a.choose r : ℚ) * ((k - r).choose (i - r) : ℚ) =
      ((k - a).choose i : ℚ) := by
  have h : ∑ r ∈ Finset.range (a + 1), Polynomial.C ((-1 : ℚ) ^ r * (a.choose r : ℚ)) *
      (Polynomial.X ^ r * (1 + Polynomial.X) ^ (k - r)) = (1 + Polynomial.X : Polynomial ℚ) ^ (k - a) := by
    have h2 := add_pow (-Polynomial.X : Polynomial ℚ) (1 + Polynomial.X) a
    have h3 : (-Polynomial.X : Polynomial ℚ) + (1 + Polynomial.X) = 1 := by ring
    rw [h3, one_pow] at h2
    have h5 := congrArg (fun p => p * (1 + Polynomial.X : Polynomial ℚ) ^ (k - a)) h2
    simp only [one_mul, Finset.sum_mul] at h5
    rw [h5]
    refine Finset.sum_congr rfl ?_
    intro r hr
    rw [Finset.mem_range] at hr
    have e : k - r = (a - r) + (k - a) := by omega
    rw [e, pow_add, neg_pow (Polynomial.X : Polynomial ℚ) r]
    simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1, map_natCast]
    ring
  have h4 := congrArg (fun p => Polynomial.coeff p i) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
    Polynomial.coeff_one_add_X_pow] at h4
  rw [← h4]
  have l1 : ∑ r ∈ Finset.range (i + 1), (-1 : ℚ) ^ r * (a.choose r : ℚ) * ((k - r).choose (i - r) : ℚ) =
      ∑ r ∈ Finset.range (a + i + 1), (-1 : ℚ) ^ r * (a.choose r : ℚ) * (if r ≤ i then ((k - r).choose (i - r) : ℚ) else 0) := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : i + 1 ≤ a + i + 1))]
    · refine Finset.sum_congr rfl ?_
      intro r hr
      rw [Finset.mem_range] at hr
      rw [if_pos (by omega)]
    · intro r _ hr
      rw [Finset.mem_range] at hr
      rw [if_neg (by omega), mul_zero]
  rw [l1]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega : a + 1 ≤ a + i + 1)) ?_
  intro r _ hr
  rw [Finset.mem_range] at hr
  rw [Nat.choose_eq_zero_of_lt (by omega)]
  simp
theorem hu_Ex_coeff (k i : ℕ) (hi : i ≤ k) : (Ex k).coeff i = ((i.factorial : ℚ))⁻¹ := by
  unfold Ex
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hne
    rw [if_neg (by omega)]
  · intro h
    exact absurd (Finset.mem_range.mpr (by omega)) h
theorem hu_comp_neg (p : Polynomial ℚ) (r : ℕ) :
    (p.comp (-Polynomial.X)).coeff r = (-1) ^ r * p.coeff r := by
  have h : (-Polynomial.X : Polynomial ℚ) = Polynomial.C (-1) * Polynomial.X := by simp
  rw [h, Polynomial.comp_C_mul_X_coeff, mul_comm]
/-- (part HU) reversal identity -/
theorem h_rev (k a : ℕ) (ha : a ≤ k) :
    (Polynomial.X ^ (k + 1) : Polynomial ℚ) ∣ E k (k - a) ℚ - Polynomial.C (cc k a) * Ex k * (E k a ℚ).comp (-Polynomial.X) := by
  rw [Polynomial.X_pow_dvd_iff]
  intro i hi
  rw [Polynomial.coeff_sub, sub_eq_zero, mul_assoc, Polynomial.coeff_C_mul, mul_comm (Ex k),
    Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hu_coeff k (k - a) i (Nat.sub_le _ _),
    ← hu_choose k a i ha, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r hr
  rw [Finset.mem_range] at hr
  simp only
  rw [hu_comp_neg, hu_coeff k a r ha, hu_Ex_coeff k (i - r) (by omega)]
  have e1 : k - (k - a) = a := by omega
  have h := Nat.choose_mul_factorial_mul_factorial (by omega : i - r ≤ k - r)
  have e2 : k - r - (i - r) = k - i := by omega
  rw [e2] at h
  have h' : ((k - r).factorial : ℚ) = ((k - r).choose (i - r) : ℚ) * ((i - r).factorial : ℚ) * ((k - i).factorial : ℚ) := by
    exact_mod_cast h.symm
  rw [e1, h']
  unfold cc
  have n1 : ((k - a).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  have n2 : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  have n3 : ((i - r).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  field_simp

/-- (part HI) -/
theorem hi_dd_mul {k : ℕ} (i : Fin k) (s f : PP k ℚ) (hs : ∀ σ : Perm (Fin (k + 1)), rename σ s = s) :
    dd i (f * s) = dd i f * s := by
  apply dd_uniq
  rw [map_mul, hs, ← mul_assoc, dd_spec]
  ring

theorem h_dd_I {k : ℕ} (i : Fin k) (f : PP k ℚ) (hf : f ∈ Ip k) : dd i f ∈ Ip k := by
  have key : ∀ g : PP k ℚ, dd i (g * f) ∈ Ip k := by
    refine Submodule.span_induction (p := fun f _ => ∀ g : PP k ℚ, dd i (g * f) ∈ Ip k) ?_ ?_ ?_ ?_ hf
    · intro s hs g
      rw [hi_dd_mul i s g hs.1]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hs)
    · intro g
      rw [mul_zero, dd_zero]
      exact Ideal.zero_mem _
    · intro x y _ _ hx hy g
      rw [mul_add, dd_add]
      exact Ideal.add_mem _ (hx g) (hy g)
    · intro a x _ hx g
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using key 1

theorem h_ddv_I {k : ℕ} (v : Perm (Fin (k + 1))) (f : PP k ℚ) (hf : f ∈ Ip k) : ddv v f ∈ Ip k := by
  refine ddv_induct (fun v => ddv v f ∈ Ip k) ?_ ?_ v
  · show ddv 1 f ∈ Ip k
    rw [ddv_one]
    exact hf
  · intro i v h hv
    show ddv (swap i.castSucc i.succ * v) f ∈ Ip k
    rw [← ddv_asc i v h]
    exact h_dd_I i _ hv

theorem h_eps_I {k : ℕ} (f : PP k ℚ) (hf : f ∈ Ip k) : constantCoeff f = 0 := by
  have h : Ip k ≤ RingHom.ker (constantCoeff : PP k ℚ →+* ℚ) := by
    refine Ideal.span_le.2 ?_
    intro s hs
    exact hs.2
  exact h hf

theorem h_Xpow {k : ℕ} (j : Fin (k + 1)) : (X j : PP k ℚ) ^ (k + 1) ∈ Ip k := by
  set p : Polynomial (PP k ℚ) := ∏ j : Fin (k + 1), (Polynomial.X - Polynomial.C (X j)) with hp
  have hm : p.Monic := Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)
  have hd : p.natDegree = k + 1 := by
    rw [hp, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C _)]
    simp
  have he : p.eval (X j) = 0 := by
    rw [hp, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  have hsym : ∀ σ : Perm (Fin (k + 1)), p.map (rename σ : PP k ℚ →ₐ[ℚ] PP k ℚ).toRingHom = p := by
    intro σ
    rw [hp, Polynomial.map_prod]
    refine Fintype.prod_equiv σ _ _ ?_
    intro x
    simp
  have hcc : p.map (constantCoeff : PP k ℚ →+* ℚ) = Polynomial.X ^ (k + 1) := by
    rw [hp, Polynomial.map_prod]
    simp
  have hcI : ∀ i ∈ Finset.range (k + 1), p.coeff i ∈ Ip k := by
    intro i hi
    refine Ideal.subset_span ⟨?_, ?_⟩
    · intro σ
      have := congrArg (fun q => Polynomial.coeff q i) (hsym σ)
      simpa [Polynomial.coeff_map] using this
    · have := congrArg (fun q => Polynomial.coeff q i) hcc
      simp only [Polynomial.coeff_map, Polynomial.coeff_X_pow] at this
      rw [this, if_neg (Finset.mem_range.1 hi).ne]
  rw [Polynomial.eval_eq_sum_range, hd, Finset.sum_range_succ] at he
  have hl : p.coeff (k + 1) = 1 := by
    have h := hm.coeff_natDegree
    rwa [hd] at h
  rw [hl, one_mul] at he
  rw [eq_neg_of_add_eq_zero_right he]
  exact Ideal.neg_mem_iff _ |>.2 (Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (hcI i hi))

theorem h_aeval_I {k : ℕ} (j : Fin (k + 1)) (p : Polynomial ℚ) (h : Polynomial.X ^ (k + 1) ∣ p) :
    Polynomial.aeval (X j : PP k ℚ) p ∈ Ip k := by
  obtain ⟨q, rfl⟩ := h
  rw [map_mul, map_pow, Polynomial.aeval_X]
  exact Ideal.mul_mem_right _ _ (h_Xpow j)

theorem hi_eps_dd {k : ℕ} (i : Fin k) (f : PP k ℚ) : constantCoeff (dd i f) =
    constantCoeff (pderiv i.castSucc f) - constantCoeff (pderiv i.succ f) := by
  have hne : i.succ ≠ i.castSucc := (Fin.castSucc_lt_succ).ne'
  have h := congrArg (fun g => constantCoeff (pderiv i.castSucc g)) (dd_spec i f)
  have hr : pderiv i.castSucc (rename (swap i.castSucc i.succ) f) =
      rename (swap i.castSucc i.succ) (pderiv i.succ f) := by
    have := pderiv_rename (swap i.castSucc i.succ).injective i.succ f
    rwa [swap_apply_right] at this
  simp only [Derivation.leibniz, map_sub, map_add, pderiv_X_self, pderiv_X_of_ne hne, hr,
    smul_eq_mul, map_mul, constantCoeff_X, constantCoeff_rename, map_one, map_zero] at h
  linarith

theorem h_L {k : ℕ} (f : PP k ℚ) : ∑ i : Fin k, constantCoeff (dd i f) =
    constantCoeff (pderiv 0 f) - constantCoeff (pderiv (Fin.last k) f) := by
  simp only [hi_eps_dd, Finset.sum_sub_distrib]
  have h1 := Fin.sum_univ_castSucc (fun j : Fin (k + 1) => constantCoeff (pderiv j f))
  have h2 := Fin.sum_univ_succ (fun j : Fin (k + 1) => constantCoeff (pderiv j f))
  linarith

/-! ### HM helpers -/
noncomputable def hm_low {k : ℕ} (S : Subalgebra ℚ (PP k ℚ)) (x : PP k ℚ) (r : ℕ) : Submodule S (PP k ℚ) :=
  Submodule.span S {z | ∃ i < r, z = x ^ i}

theorem hm_low_mem {k : ℕ} {S : Subalgebra ℚ (PP k ℚ)} {x c : PP k ℚ} {r i : ℕ} (hc : c ∈ S) (hi : i < r) :
    c * x ^ i ∈ hm_low S x r := by
  have h1 : x ^ i ∈ hm_low S x r := Submodule.subset_span ⟨i, hi, rfl⟩
  exact (hm_low S x r).smul_mem ⟨c, hc⟩ h1

theorem hm_low_mul {k : ℕ} {S : Subalgebra ℚ (PP k ℚ)} {x c z : PP k ℚ} {r : ℕ} (hc : c ∈ S)
    (hz : z ∈ hm_low S x r) : c * z ∈ hm_low S x r :=
  (hm_low S x r).smul_mem ⟨c, hc⟩ hz

theorem hm_low_zero {k : ℕ} {S : Subalgebra ℚ (PP k ℚ)} {x z : PP k ℚ}
    (hz : z ∈ hm_low S x 0) : z = 0 := by
  have h : {z : PP k ℚ | ∃ i < 0, z = x ^ i} = ∅ := by
    ext z; simp
  rw [hm_low, h, Submodule.span_empty] at hz
  exact hz

theorem hm_low_one {k : ℕ} {S : Subalgebra ℚ (PP k ℚ)} {x z : PP k ℚ}
    (hz : z ∈ hm_low S x 1) : z ∈ S := by
  have h : {z : PP k ℚ | ∃ i < 1, z = x ^ i} = {1} := by
    ext z; simp
  rw [hm_low, h, Submodule.mem_span_singleton] at hz
  obtain ⟨c, rfl⟩ := hz
  have : c • (1 : PP k ℚ) = (c : PP k ℚ) := by
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  rw [this]
  exact c.2

theorem hm_dd_sym {k : ℕ} (i : Fin k) (c f : PP k ℚ) (hc : rename (swap i.castSucc i.succ) c = c) :
    dd i (c * f) = c * dd i f := by
  apply dd_uniq
  rw [map_mul, hc]
  linear_combination c * dd_spec i f

theorem hm_dd_pow1 {k : ℕ} (i : Fin k) (x y : PP k ℚ) (hx : rename (swap i.castSucc i.succ) x = y)
    (hy : rename (swap i.castSucc i.succ) y = x) (hxy : x - y = X i.castSucc - X i.succ) (b m : ℕ) :
    dd i (x ^ (b + m) * y ^ b) = ∑ l ∈ Finset.range m, x ^ (b + l) * y ^ (b + (m - 1 - l)) := by
  apply dd_uniq
  rw [map_mul, map_pow, map_pow, hx, hy, ← hxy]
  have h := geom_sum₂_mul x y m
  have e : ∑ l ∈ Finset.range m, x ^ (b + l) * y ^ (b + (m - 1 - l)) =
      (x * y) ^ b * ∑ l ∈ Finset.range m, x ^ l * y ^ (m - 1 - l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e]
  linear_combination (x * y) ^ b * h

theorem hm_dd_pow2 {k : ℕ} (i : Fin k) (x y : PP k ℚ) (hx : rename (swap i.castSucc i.succ) x = y)
    (hy : rename (swap i.castSucc i.succ) y = x) (hxy : x - y = X i.castSucc - X i.succ) (b m : ℕ) :
    dd i (x ^ b * y ^ (b + m)) = ∑ l ∈ Finset.range m, (-x ^ (b + l)) * y ^ (b + (m - 1 - l)) := by
  apply dd_uniq
  rw [map_mul, map_pow, map_pow, hx, hy, ← hxy]
  have h := geom_sum₂_mul x y m
  have e : ∑ l ∈ Finset.range m, (-x ^ (b + l)) * y ^ (b + (m - 1 - l)) =
      -(x * y) ^ b * ∑ l ∈ Finset.range m, x ^ l * y ^ (m - 1 - l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [e]
  linear_combination -(x * y) ^ b * h

theorem hm_mono {k : ℕ} (i : Fin k) (x y : PP k ℚ) (hx : rename (swap i.castSucc i.succ) x = y)
    (hy : rename (swap i.castSucc i.succ) y = x) (hxy : x - y = X i.castSucc - X i.succ)
    (S' : Subalgebra ℚ (PP k ℚ)) (hxS : x ∈ S') (r a b : ℕ) (ha : a ≤ r) (hb : b ≤ r) :
    dd i (x ^ a * y ^ b) ∈ hm_low S' y r := by
  rcases le_total a b with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hm_dd_pow2 i x y hx hy hxy]
    refine Submodule.sum_mem _ fun l hl => ?_
    rw [Finset.mem_range] at hl
    exact hm_low_mem (S'.neg_mem (S'.pow_mem hxS _)) (by omega)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [hm_dd_pow1 i x y hx hy hxy]
    refine Submodule.sum_mem _ fun l hl => ?_
    rw [Finset.mem_range] at hl
    exact hm_low_mem (S'.pow_mem hxS _) (by omega)

theorem hm_mono_top {k : ℕ} (i : Fin k) (x y : PP k ℚ) (hx : rename (swap i.castSucc i.succ) x = y)
    (hy : rename (swap i.castSucc i.succ) y = x) (hxy : x - y = X i.castSucc - X i.succ)
    (S' : Subalgebra ℚ (PP k ℚ)) (hxS : x ∈ S') (r b : ℕ) (hb : b ≤ r) :
    dd i (x ^ (r + 1) * y ^ b) - x ^ b * y ^ r ∈ hm_low S' y r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [add_assoc, hm_dd_pow1 i x y hx hy hxy, Finset.sum_range_succ']
  have e : x ^ (b + 0) * y ^ (b + (m + 1 - 1 - 0)) = x ^ b * y ^ (b + m) := by simp
  rw [e, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun l hl => ?_
  rw [Finset.mem_range] at hl
  exact hm_low_mem (S'.pow_mem hxS _) (by omega)

theorem hm_step {k : ℕ} (i : Fin k) (x y : PP k ℚ) (hx : rename (swap i.castSucc i.succ) x = y)
    (hy : rename (swap i.castSucc i.succ) y = x) (hxy : x - y = X i.castSucc - X i.succ)
    (S S' : Subalgebra ℚ (PP k ℚ)) (hSS : S ≤ S') (hS : ∀ c ∈ S, rename (swap i.castSucc i.succ) c = c)
    (hxS : x ∈ S') (r : ℕ) (H h0 : PP k ℚ) (hh0 : h0 ∈ S) (hH : H - h0 * x ^ (r + 1) ∈ hm_low S x (r + 1))
    (g : Polynomial ℚ) (hg : g.natDegree ≤ r) :
    dd i (H * Polynomial.aeval y g) - h0 * Polynomial.aeval x g * y ^ r ∈ hm_low S' y r := by
  have key : ∀ z ∈ hm_low S x (r + 1), ∀ b ≤ r, dd i (z * y ^ b) ∈ hm_low S' y r := by
    intro z hz b hb
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, ha, rfl⟩ := hz
      exact hm_mono i x y hx hy hxy S' hxS r a b (by omega) hb
    | zero => rw [zero_mul, dd_zero]; exact Submodule.zero_mem _
    | add u v _ _ hu hv => rw [add_mul, dd_add]; exact Submodule.add_mem _ hu hv
    | smul c u _ hu =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, hm_dd_sym i _ _ (hS _ c.2)]
      exact hm_low_mul (hSS c.2) hu
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hg), Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hg),
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, dd_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun b hb => ?_
  rw [Finset.mem_range] at hb
  have e : dd i (H * g.coeff b • y ^ b) - h0 * g.coeff b • x ^ b * y ^ r =
      C (g.coeff b) * (dd i ((H - h0 * x ^ (r + 1)) * y ^ b) + h0 * (dd i (x ^ (r + 1) * y ^ b) - x ^ b * y ^ r)) := by
    have e1 : H * g.coeff b • y ^ b = C (g.coeff b) * ((H - h0 * x ^ (r + 1)) * y ^ b + h0 * (x ^ (r + 1) * y ^ b)) := by
      rw [MvPolynomial.smul_eq_C_mul]; ring
    rw [e1, dd_C_mul, dd_add, hm_dd_sym i h0 _ (hS _ hh0), MvPolynomial.smul_eq_C_mul]
    ring
  rw [e]
  refine hm_low_mul (S'.algebraMap_mem _) (Submodule.add_mem _ (key _ hH b (by omega)) ?_)
  exact hm_low_mul (hSS hh0) (hm_mono_top i x y hx hy hxy S' hxS r b (by omega))

theorem hm_fix {k : ℕ} (σ : Perm (Fin (k + 1))) (s : Set (Fin (k + 1))) (hs : ∀ j ∈ s, σ j = j)
    (c : PP k ℚ) (hc : c ∈ supported ℚ s) : rename σ c = c := by
  have h : supported ℚ s ≤ AlgHom.equalizer (rename σ : PP k ℚ →ₐ[ℚ] PP k ℚ) (AlgHom.id ℚ _) := by
    rw [supported_eq_adjoin_X, Algebra.adjoin_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    change rename σ (X j) = X j
    rw [rename_X, hs j hj]
  exact h hc

theorem hm_aeval_mem {k : ℕ} (S : Subalgebra ℚ (PP k ℚ)) (x : PP k ℚ) (hx : x ∈ S) (g : Polynomial ℚ) :
    Polynomial.aeval x g ∈ S := by
  rw [Polynomial.aeval_eq_sum_range]
  exact S.sum_mem fun b _ => S.smul_mem (S.pow_mem hx _) _

theorem hm_start {k : ℕ} (S : Subalgebra ℚ (PP k ℚ)) (x h0 : PP k ℚ) (hh : h0 ∈ S) (r : ℕ) (g : Polynomial ℚ)
    (hg : g.natDegree ≤ r) (h1 : g.coeff r = 1) :
    h0 * Polynomial.aeval x g - h0 * x ^ r ∈ hm_low S x r := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hg), Finset.sum_range_succ, h1, one_smul, mul_add,
    add_sub_cancel_right]
  refine hm_low_mul hh (Submodule.sum_mem _ fun b hb => ?_)
  rw [Finset.mem_range] at hb
  rw [MvPolynomial.smul_eq_C_mul]
  exact hm_low_mem (S.algebraMap_mem _) hb

noncomputable def hm_Y (k j : ℕ) : PP k ℚ := X (Fin.ofNat (k + 1) j)

theorem hm_Y_eq {k : ℕ} (j : Fin (k + 1)) : hm_Y k j.val = X j := by
  rw [hm_Y]; congr 1; ext; simp

theorem hm_Y_lt {k j : ℕ} (hj : j < k + 1) : hm_Y k j = X ⟨j, hj⟩ := hm_Y_eq ⟨j, hj⟩

theorem hm_Y_mem {k j : ℕ} (hj : j < k + 1) (p : ℕ → Prop) (hp : p j) :
    hm_Y k j ∈ supported ℚ {i : Fin (k + 1) | p i.val} := by
  rw [hm_Y_lt hj, X_mem_supported]; exact hp

theorem hm_fix_Y {k t j : ℕ} (ht : t < k) (hj : j < k + 1) (h1 : j ≠ t) (h2 : j ≠ t + 1) :
    rename (swap (⟨t, ht⟩ : Fin k).castSucc (⟨t, ht⟩ : Fin k).succ) (hm_Y k j) = hm_Y k j := by
  rw [hm_Y_lt hj, rename_X, swap_apply_of_ne_of_ne]
  · intro h; exact h1 (congrArg Fin.val h)
  · intro h; exact h2 (congrArg Fin.val h)

theorem hm_fix_aeval {k : ℕ} (σ : Perm (Fin (k + 1))) (x : PP k ℚ) (hx : rename σ x = x) (g : Polynomial ℚ) :
    rename σ (Polynomial.aeval x g) = Polynomial.aeval x g := by
  rw [← Polynomial.aeval_algHom_apply, hx]

theorem hm_swap1 {k t : ℕ} (ht : t < k) :
    rename (swap (⟨t, ht⟩ : Fin k).castSucc (⟨t, ht⟩ : Fin k).succ) (hm_Y k t) = hm_Y k (t + 1) := by
  rw [hm_Y_lt (by omega : t < k + 1), hm_Y_lt (by omega : t + 1 < k + 1), rename_X]
  congr 1
  exact swap_apply_left _ _

theorem hm_swap2 {k t : ℕ} (ht : t < k) :
    rename (swap (⟨t, ht⟩ : Fin k).castSucc (⟨t, ht⟩ : Fin k).succ) (hm_Y k (t + 1)) = hm_Y k t := by
  rw [hm_Y_lt (by omega : t < k + 1), hm_Y_lt (by omega : t + 1 < k + 1), rename_X]
  congr 1
  exact swap_apply_right _ _

theorem hm_left {k : ℕ} (t : ℕ) (ht : t ≤ k) : ∀ H h0 : PP k ℚ,
    h0 ∈ supported ℚ {j : Fin (k + 1) | t < j.val} →
    H - h0 * (-hm_Y k t) ^ t ∈ hm_low (supported ℚ {j : Fin (k + 1) | t < j.val}) (-hm_Y k t) t →
    Uop t ((∏ j ∈ Finset.range t, Polynomial.aeval (-hm_Y k j) (E k j ℚ)) * H) =
      h0 * ∏ j ∈ Finset.range t, Polynomial.aeval (-hm_Y k (j + 1)) (E k j ℚ) := by
  induction t with
  | zero =>
    intro H h0 _ hH
    have := hm_low_zero hH
    simp only [Uop, Finset.range_zero, Finset.prod_empty, one_mul, mul_one]
    linear_combination this
  | succ t ih =>
    intro H h0 hh0 hH
    have htk : t < k := by omega
    rw [Uop, dif_pos htk, Finset.prod_range_succ, mul_assoc, hm_dd_sym, mul_comm _ H]
    · rw [ih (by omega) _ (h0 * Polynomial.aeval (-hm_Y k (t + 1)) (E k t ℚ))]
      · rw [Finset.prod_range_succ]; ring
      · refine Subalgebra.mul_mem _ (supported_mono ?_ hh0) (hm_aeval_mem _ _ (Subalgebra.neg_mem _ ?_) _)
        · intro j hj; exact lt_trans (Nat.lt_succ_self t) hj
        · exact hm_Y_mem (by omega) (fun i => t < i) (Nat.lt_succ_self t)
      · refine hm_step ⟨t, htk⟩ (-hm_Y k (t + 1)) (-hm_Y k t) ?_ ?_ ?_ _ _ (supported_mono ?_) ?_ ?_ t H h0 hh0 hH _
          (h_E_deg k t)
        · rw [map_neg, hm_swap2]
        · rw [map_neg, hm_swap1]
        · rw [hm_Y_lt (by omega : t < k + 1), hm_Y_lt (by omega : t + 1 < k + 1)]
          change _ = (X ⟨t, by omega⟩ - X ⟨t + 1, by omega⟩ : PP k ℚ)
          ring
        · intro j hj; exact lt_trans (Nat.lt_succ_self t) hj
        · intro c hc
          refine hm_fix _ _ ?_ c hc
          intro j hj
          change t + 1 < j.val at hj
          refine swap_apply_of_ne_of_ne ?_ ?_
          · intro h; rw [h] at hj; simp at hj
          · intro h; rw [h] at hj; simp at hj
        · exact Subalgebra.neg_mem _ (hm_Y_mem (by omega) (fun i => t < i) (Nat.lt_succ_self t))
    · rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      refine hm_fix_aeval _ _ ?_ _
      rw [map_neg, hm_fix_Y htk (by omega) (by omega) (by omega)]

theorem hm_right {k : ℕ} (r : ℕ) (g : ℕ → Polynomial ℚ) (n : ℕ) : ∀ t : ℕ, t + n = k →
    (∀ j, t < j → j ≤ k → (g j).natDegree ≤ r + (k - j)) → ∀ H h0 : PP k ℚ,
    h0 ∈ supported ℚ {j : Fin (k + 1) | 0 < j.val ∧ j.val < t} → 0 < t →
    H - h0 * (hm_Y k t) ^ (r + n) ∈ hm_low (supported ℚ {j : Fin (k + 1) | 0 < j.val ∧ j.val < t}) (hm_Y k t) (r + n) →
    Top n t (H * ∏ j ∈ Finset.Ico (t + 1) (k + 1), Polynomial.aeval (hm_Y k j) (g j)) -
      h0 * (∏ j ∈ Finset.Ico t k, Polynomial.aeval (hm_Y k j) (g (j + 1))) * (hm_Y k k) ^ r ∈
      hm_low (supported ℚ {j : Fin (k + 1) | 0 < j.val ∧ j.val < k}) (hm_Y k k) r := by
  induction n with
  | zero =>
    intro t htk _ H h0 _ _ hH
    obtain rfl : t = k := by omega
    simpa [Top] using hH
  | succ n ih =>
    intro t htn hg H h0 hh0 ht0 hH
    have htk : t < k := by omega
    have hmono : ({j : Fin (k + 1) | 0 < j.val ∧ j.val < t} : Set _) ⊆ {j : Fin (k + 1) | 0 < j.val ∧ j.val < t + 1} :=
      fun j hj => ⟨hj.1, lt_trans hj.2 (Nat.lt_succ_self t)⟩
    have hYt : hm_Y k t ∈ supported ℚ {j : Fin (k + 1) | 0 < j.val ∧ j.val < t + 1} :=
      hm_Y_mem (by omega) (fun i => 0 < i ∧ i < t + 1) ⟨ht0, Nat.lt_succ_self t⟩
    have hrest : rename (swap (⟨t, htk⟩ : Fin k).castSucc (⟨t, htk⟩ : Fin k).succ)
        (∏ j ∈ Finset.Ico (t + 1 + 1) (k + 1), Polynomial.aeval (hm_Y k j) (g j)) =
        ∏ j ∈ Finset.Ico (t + 1 + 1) (k + 1), Polynomial.aeval (hm_Y k j) (g j) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      exact hm_fix_aeval _ _ (hm_fix_Y htk (by omega) (by omega) (by omega)) _
    have e : H * ∏ j ∈ Finset.Ico (t + 1) (k + 1), Polynomial.aeval (hm_Y k j) (g j) =
        (∏ j ∈ Finset.Ico (t + 1 + 1) (k + 1), Polynomial.aeval (hm_Y k j) (g j)) *
          (H * Polynomial.aeval (hm_Y k (t + 1)) (g (t + 1))) := by
      rw [Finset.prod_eq_prod_Ico_succ_bot (by omega : t + 1 < k + 1)]; ring
    rw [Top, dif_pos htk, e, hm_dd_sym _ _ _ hrest, mul_comm _ (dd _ _)]
    have := ih (t + 1) (by omega) (fun j hj => hg j (by omega))
      (dd ⟨t, htk⟩ (H * Polynomial.aeval (hm_Y k (t + 1)) (g (t + 1))))
      (h0 * Polynomial.aeval (hm_Y k t) (g (t + 1)))
      (Subalgebra.mul_mem _ (supported_mono hmono hh0) (hm_aeval_mem _ _ hYt _)) (Nat.succ_pos t) ?_
    · rw [Finset.prod_eq_prod_Ico_succ_bot htk]
      rw [← mul_assoc h0]
      exact this
    · refine hm_step ⟨t, htk⟩ (hm_Y k t) (hm_Y k (t + 1)) (hm_swap1 htk) (hm_swap2 htk) ?_ _ _ (supported_mono hmono) ?_ hYt
        (r + n) H h0 hh0 hH _ ?_
      · rw [hm_Y_lt (by omega : t < k + 1), hm_Y_lt (by omega : t + 1 < k + 1)]
        rfl
      · intro c hc
        refine hm_fix _ _ ?_ c hc
        intro j hj
        have hj2 : j.val < t := hj.2
        refine swap_apply_of_ne_of_ne ?_ ?_
        · intro h; rw [h] at hj2; simp at hj2
        · intro h; rw [h] at hj2; simp at hj2
      · have := hg (t + 1) (by omega) (by omega)
        omega

theorem hm_split {k : ℕ} (F : ℕ → PP k ℚ) (a : ℕ) (ha : a ≤ k) :
    ∏ j : Fin (k + 1), F j.val =
      (∏ j ∈ Finset.range a, F j) * (F a * ∏ j ∈ Finset.Ico (a + 1) (k + 1), F j) := by
  rw [Fin.prod_univ_eq_prod_range F (k + 1), ← Finset.prod_range_mul_prod_Ico F (by omega : a ≤ k + 1),
    Finset.prod_eq_prod_Ico_succ_bot (by omega : a < k + 1)]

theorem hm_T {k : ℕ} (r s : ℕ) (hs : 0 < s) (hsk : s ≤ k) (g : ℕ → Polynomial ℚ)
    (h1 : (g s).coeff (r + (k - s)) = 1) (h2 : ∀ j, s ≤ j → j ≤ k → (g j).natDegree ≤ r + (k - j)) :
    Top (k - s) s (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ) (g j.val)) -
      (∏ j : Fin (k + 1), if j = 0 ∨ j = Fin.last k then 1 else Polynomial.aeval (X j : PP k ℚ) (g (if j.val < s then j.val else j.val + 1)))
        * X (Fin.last k) ^ r ∈ hm_low (supported ℚ {j : Fin (k + 1) | 0 < j.val ∧ j.val < k}) (X (Fin.last k)) r := by
  have hlast : (X (Fin.last k) : PP k ℚ) = hm_Y k k := (hm_Y_eq (Fin.last k)).symm
  have hL : (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ) (g j.val)) =
      ((∏ j ∈ Finset.range s, if j = 0 then 1 else Polynomial.aeval (hm_Y k j) (g j)) * Polynomial.aeval (hm_Y k s) (g s)) *
        ∏ j ∈ Finset.Ico (s + 1) (k + 1), Polynomial.aeval (hm_Y k j) (g j) := by
    have h := hm_split (k := k) (fun j => if j = 0 then 1 else Polynomial.aeval (hm_Y k j) (g j)) s hsk
    rw [← mul_assoc] at h
    simp only [hm_Y_eq, Fin.val_eq_zero_iff] at h
    rw [h, if_neg (by omega : ¬ s = 0)]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [if_neg (by omega)]
  have hR : (∏ j : Fin (k + 1), if j = 0 ∨ j = Fin.last k then 1 else Polynomial.aeval (X j : PP k ℚ) (g (if j.val < s then j.val else j.val + 1))) =
      (∏ j ∈ Finset.range s, if j = 0 then 1 else Polynomial.aeval (hm_Y k j) (g j)) *
        ∏ j ∈ Finset.Ico s k, Polynomial.aeval (hm_Y k j) (g (j + 1)) := by
    have h := Fin.prod_univ_eq_prod_range (fun j => if j = 0 ∨ j = k then 1 else Polynomial.aeval (hm_Y k j) (g (if j < s then j else j + 1))) (k + 1)
    have e : ∀ j : Fin (k + 1), (j = Fin.last k) = (j.val = k) := fun j => by
      rw [Fin.ext_iff]; rfl
    simp only [e]
    simp only [hm_Y_eq, Fin.val_eq_zero_iff] at h
    rw [h, ← Finset.prod_range_mul_prod_Ico _ (by omega : s ≤ k + 1), Finset.prod_Ico_succ_top hsk, if_pos (Or.inr rfl), mul_one]
    congr 1
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [if_pos hj]
      by_cases h0 : j = 0
      · rw [if_pos h0, if_pos (Or.inl h0)]
      · rw [if_neg h0, if_neg (by omega)]
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      rw [if_neg (by omega), if_neg (by omega)]
  have hmem : (∏ j ∈ Finset.range s, if j = 0 then 1 else Polynomial.aeval (hm_Y k j) (g j)) ∈
      supported ℚ {j : Fin (k + 1) | 0 < j.val ∧ j.val < s} := by
    refine Subalgebra.prod_mem _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    split_ifs with h0
    · exact Subalgebra.one_mem _
    · exact hm_aeval_mem _ _ (hm_Y_mem (by omega) (fun i => 0 < i ∧ i < s) ⟨by omega, hj⟩) _
  rw [hL, hR, hlast]
  exact hm_right r g (k - s) s (by omega) (fun j hj hjk => h2 j hj.le hjk) _ _ hmem hs
    (hm_start _ _ _ hmem _ _ (h2 s le_rfl hsk) h1)

/-- (part HM) moving to the left -/
theorem h_U {k : ℕ} (a : Fin (k + 1)) (p : Fin (k + 1) → Polynomial ℚ) :
    Uop a.val (∏ j : Fin (k + 1), if j ≤ a then Polynomial.aeval (-X j : PP k ℚ) (E k j.val ℚ) else Polynomial.aeval (X j) (p j)) =
      ∏ j : Fin (k + 1), if j = 0 then 1 else if j ≤ a then Polynomial.aeval (-X j : PP k ℚ) (E k (j.val - 1) ℚ) else Polynomial.aeval (X j) (p j) := by
  have hL := hm_split (k := k) (fun j => if j ≤ a.val then Polynomial.aeval (-hm_Y k j) (E k j ℚ)
    else Polynomial.aeval (hm_Y k j) (p (Fin.ofNat (k + 1) j))) a.val (by omega)
  have hR := Fin.prod_univ_eq_prod_range (fun j => if j = 0 then 1 else if j ≤ a.val then
    Polynomial.aeval (-hm_Y k j) (E k (j - 1) ℚ) else Polynomial.aeval (hm_Y k j) (p (Fin.ofNat (k + 1) j))) (k + 1)
  have e : ∀ j : Fin (k + 1), Fin.ofNat (k + 1) j.val = j := fun j => by ext; simp
  simp only [hm_Y_eq, e, Fin.val_eq_zero_iff, Fin.val_fin_le] at hL hR
  rw [hL, hR, ← Finset.prod_range_mul_prod_Ico _ (by omega : a.val + 1 ≤ k + 1), Finset.prod_range_succ', if_pos le_rfl,
    if_pos rfl, mul_one]
  have h1 : ∏ j ∈ Finset.range a.val, (if j ≤ a.val then Polynomial.aeval (-hm_Y k j) (E k j ℚ)
      else Polynomial.aeval (hm_Y k j) (p (Fin.ofNat (k + 1) j))) =
      ∏ j ∈ Finset.range a.val, Polynomial.aeval (-hm_Y k j) (E k j ℚ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_pos hj.le]
  have h2 : ∏ j ∈ Finset.Ico (a.val + 1) (k + 1), (if j ≤ a.val then Polynomial.aeval (-hm_Y k j) (E k j ℚ)
      else Polynomial.aeval (hm_Y k j) (p (Fin.ofNat (k + 1) j))) =
      ∏ j ∈ Finset.Ico (a.val + 1) (k + 1), Polynomial.aeval (hm_Y k j) (p (Fin.ofNat (k + 1) j)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [if_neg (by omega)]
  have h3 : ∏ j ∈ Finset.Ico (a.val + 1) (k + 1), (if j = 0 then 1 else if j ≤ a.val then
      Polynomial.aeval (-hm_Y k j) (E k (j - 1) ℚ) else Polynomial.aeval (hm_Y k j) (p (Fin.ofNat (k + 1) j))) =
      ∏ j ∈ Finset.Ico (a.val + 1) (k + 1), Polynomial.aeval (hm_Y k j) (p (Fin.ofNat (k + 1) j)) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    rw [if_neg (by omega), if_neg (by omega)]
  have h4 : ∏ j ∈ Finset.range a.val, (if j + 1 = 0 then 1 else if j + 1 ≤ a.val then
      Polynomial.aeval (-hm_Y k (j + 1)) (E k (j + 1 - 1) ℚ) else Polynomial.aeval (hm_Y k (j + 1)) (p (Fin.ofNat (k + 1) (j + 1)))) =
      ∏ j ∈ Finset.range a.val, Polynomial.aeval (-hm_Y k (j + 1)) (E k j ℚ) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
  have hmem : ∏ j ∈ Finset.Ico (a.val + 1) (k + 1), Polynomial.aeval (hm_Y k j) (p (Fin.ofNat (k + 1) j)) ∈
      supported ℚ {j : Fin (k + 1) | a.val < j.val} := by
    refine Subalgebra.prod_mem _ fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    exact hm_aeval_mem _ _ (hm_Y_mem (by omega) (fun i => a.val < i) (by omega)) _
  rw [h1, h2, h3, h4, ← hm_Y_eq a, mul_comm (Polynomial.aeval (-hm_Y k a.val) (E k a.val ℚ)), mul_comm (∏ j ∈ Finset.range a.val, _) (∏ j ∈ Finset.Ico _ _, _)]
  exact hm_left a.val (by omega) _ _ hmem (hm_start _ _ _ hmem _ _ (h_E_deg k a.val) (h_E_top k a.val))
theorem h_U_sym {k : ℕ} (a : ℕ) (c f : PP k ℚ) (hc : ∀ i : Fin k, i.val < a → rename (swap i.castSucc i.succ) c = c) :
    Uop a (c * f) = c * Uop a f := by
  induction a generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Uop, Uop]
    by_cases h : t < k
    · rw [dif_pos h, dif_pos h, hm_dd_sym _ _ _ (hc ⟨t, h⟩ (Nat.lt_succ_self t))]
      exact ih _ (fun i hi => hc i (by omega))
    · rw [dif_neg h, dif_neg h]
      have := ih 0 (fun i hi => hc i (by omega))
      rwa [mul_zero] at this
/-- (part HM) moving to the right, final degree 0 -/
theorem h_T0 {k : ℕ} (s : ℕ) (hs : 0 < s) (hsk : s ≤ k) (g : ℕ → Polynomial ℚ)
    (h1 : (g s).coeff (k - s) = 1) (h2 : ∀ j, s ≤ j → j ≤ k → (g j).natDegree ≤ k - j) :
    Top (k - s) s (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ) (g j.val)) =
      ∏ j : Fin (k + 1), if j = 0 ∨ j = Fin.last k then 1 else Polynomial.aeval (X j : PP k ℚ) (g (if j.val < s then j.val else j.val + 1)) := by
  have h := hm_low_zero (hm_T 0 s hs hsk g (by rwa [Nat.zero_add]) (fun j hj hjk => by rw [Nat.zero_add]; exact h2 j hj hjk))
  rw [pow_zero, mul_one] at h
  exact sub_eq_zero.mp h
/-- (part HM) moving to the right, final degree 1 -/
theorem h_T1 {k : ℕ} (s : ℕ) (hs : 0 < s) (hsk : s ≤ k) (g : ℕ → Polynomial ℚ)
    (h1 : (g s).coeff (1 + (k - s)) = 1) (h2 : ∀ j, s ≤ j → j ≤ k → (g j).natDegree ≤ 1 + (k - j)) :
    ∃ R ∈ supported ℚ {j : Fin (k + 1) | 0 < j ∧ j < Fin.last k},
    Top (k - s) s (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ) (g j.val)) =
      (∏ j : Fin (k + 1), if j = 0 ∨ j = Fin.last k then 1 else Polynomial.aeval (X j : PP k ℚ) (g (if j.val < s then j.val else j.val + 1)))
        * X (Fin.last k) + R := by
  have h := hm_low_one (hm_T 1 s hs hsk g h1 h2)
  rw [pow_one] at h
  exact ⟨_, h, (add_sub_cancel _ _).symm⟩
theorem h_T_sym {k : ℕ} (n s : ℕ) (c f : PP k ℚ) (hc : ∀ i : Fin k, s ≤ i.val → rename (swap i.castSucc i.succ) c = c) :
    Top n s (c * f) = c * Top n s f := by
  induction n generalizing s f with
  | zero => rfl
  | succ n ih =>
    rw [Top, Top]
    by_cases h : s < k
    · rw [dif_pos h, dif_pos h, hm_dd_sym _ _ _ (hc ⟨s, h⟩ le_rfl)]
      exact ih (s + 1) _ (fun i hi => hc i (by omega))
    · rw [dif_neg h, dif_neg h]
      have := ih (s + 1) 0 (fun i hi => hc i (by omega))
      rwa [mul_zero] at this

/-! ### part HP -/
theorem hp_swap_val {n : ℕ} (a c x : Fin n) :
    (x.val = a.val ∧ (swap a c x).val = c.val) ∨ (x.val = c.val ∧ (swap a c x).val = a.val) ∨
      (x.val ≠ a.val ∧ x.val ≠ c.val ∧ (swap a c x).val = x.val) := by
  rw [swap_apply_def]
  split_ifs with h1 h2
  · left; exact ⟨congrArg Fin.val h1, rfl⟩
  · right; left; exact ⟨congrArg Fin.val h2, rfl⟩
  · right; right; exact ⟨fun h => h1 (Fin.ext h), fun h => h2 (Fin.ext h), rfl⟩

theorem hp_inv_self {k : ℕ} (v : Perm (Fin (k + 1))) (x : Fin (k + 1)) : v⁻¹ (v x) = x := by simp

theorem hp_self_inv {k : ℕ} (v : Perm (Fin (k + 1))) (x : Fin (k + 1)) : v (v⁻¹ x) = x := by simp

/-- (part HP) right rule -/
theorem h_right {k : ℕ} {R : Type} [CommRing R] [IsDomain R] (i : Fin k) (v : Perm (Fin (k + 1)))
    (h : v i.castSucc < v i.succ) (f : PP k R) : ddv (v * swap i.castSucc i.succ) f = ddv v (dd i f) := by
  induction v using ddv_induct with
  | h1 =>
    have h1 := ddv_asc i 1 (by simp) f
    rw [ddv_one] at h1 ⊢
    rw [one_mul, h1, mul_one]
  | hs j u hj ih =>
    have n1 : (i.castSucc : Fin (k + 1)).val = i.val := rfl
    have n2 : (i.succ : Fin (k + 1)).val = i.val + 1 := rfl
    have n3 : (j.castSucc : Fin (k + 1)).val = j.val := rfl
    have n4 : (j.succ : Fin (k + 1)).val = j.val + 1 := rfl
    have s1 := hp_swap_val j.castSucc j.succ (u i.castSucc)
    have s2 := hp_swap_val j.castSucc j.succ (u i.succ)
    rw [Perm.mul_apply, Perm.mul_apply, Fin.lt_def] at h
    have hu : u i.castSucc < u i.succ := by
      by_contra hc
      rw [Fin.lt_def] at hc
      have e1 : u i.castSucc = j.succ := Fin.ext (by omega)
      have e2 : u i.succ = j.castSucc := by
        have : (u i.succ).val ≠ (u i.castSucc).val := fun h' => by
          have := congrArg Fin.val (u.injective (Fin.ext h'))
          omega
        exact Fin.ext (by omega)
      rw [← e1, ← e2, hp_inv_self, hp_inv_self, Fin.lt_def] at hj
      omega
    rw [← ddv_asc j u hj, ← ih hu, ddv_asc j _ _ f, mul_assoc]
    rw [mul_inv_rev, swap_inv, Perm.mul_apply, Perm.mul_apply, Fin.lt_def]
    have t1 := hp_swap_val i.castSucc i.succ (u⁻¹ j.castSucc)
    have t2 := hp_swap_val i.castSucc i.succ (u⁻¹ j.succ)
    rw [Fin.lt_def] at hj
    by_contra hc
    have e1 : u⁻¹ j.castSucc = i.castSucc := Fin.ext (by omega)
    have e2 : u⁻¹ j.succ = i.succ := Fin.ext (by omega)
    have e3 : u i.castSucc = j.castSucc := by rw [← e1, hp_self_inv]
    have e4 : u i.succ = j.succ := by rw [← e2, hp_self_inv]
    rw [e3, e4, swap_apply_left, swap_apply_right] at h
    omega

theorem hp_cyc_val {k : ℕ} (a j : Fin (k + 1)) :
    (j.val < a.val ∧ (Fin.cycleRange a j).val = j.val + 1) ∨
      (j.val = a.val ∧ (Fin.cycleRange a j).val = 0) ∨
      (a.val < j.val ∧ (Fin.cycleRange a j).val = j.val) := by
  rcases lt_trichotomy j a with h | h | h
  · left; exact ⟨h, Fin.coe_cycleRange_of_lt h⟩
  · right; left; exact ⟨congrArg Fin.val h, by rw [Fin.cycleRange_of_eq h]; rfl⟩
  · right; right; exact ⟨h, by rw [Fin.cycleRange_of_gt h]⟩

/-- moves position s to the last place -/
def hp_tau {k : ℕ} (s : Fin (k + 1)) : Perm (Fin (k + 1)) := (finRotate (k + 1))⁻¹ * Fin.cycleRange s

theorem hp_tau_val {k : ℕ} (s j : Fin (k + 1)) :
    (j.val < s.val ∧ (hp_tau s j).val = j.val) ∨
      (j.val = s.val ∧ (hp_tau s j).val = k) ∨
      (s.val < j.val ∧ (hp_tau s j).val + 1 = j.val) := by
  have h1 : finRotate (k + 1) (hp_tau s j) = Fin.cycleRange s j := by
    unfold hp_tau
    rw [Perm.mul_apply, hp_self_inv]
  have h2 := congrArg Fin.val h1
  rw [coe_finRotate] at h2
  have h3 := hp_cyc_val s j
  have h4 := j.isLt
  have h5 := s.isLt
  split_ifs at h2 with h6
  · have h7 : (hp_tau s j).val = k := by rw [h6]; rfl
    omega
  · omega

theorem hp_cyc_ddv {k : ℕ} (t : ℕ) : ∀ (ht : t < k + 1) (w : Perm (Fin (k + 1))), w 0 = 0 →
    ∀ f : PP k ℚ, ddv w (Uop t f) = ddv (w * Fin.cycleRange ⟨t, ht⟩) f := by
  induction t with
  | zero =>
    intro ht w h0 f
    have : Fin.cycleRange (⟨0, ht⟩ : Fin (k + 1)) = 1 := by
      ext j
      have := hp_cyc_val ⟨0, ht⟩ j
      simp only [Perm.coe_one, id] at this ⊢
      omega
    rw [Uop, this, mul_one]
  | succ t ih =>
    intro ht w h0 f
    have h : t < k := by omega
    have n1 : ((⟨t, h⟩ : Fin k).castSucc : Fin (k + 1)).val = t := rfl
    have n2 : ((⟨t, h⟩ : Fin k).succ : Fin (k + 1)).val = t + 1 := rfl
    rw [Uop, dif_pos h, ih (by omega) w h0, ← h_right]
    · rw [mul_assoc]
      congr 2
      ext j
      rw [Perm.mul_apply]
      have a1 := hp_swap_val (⟨t, h⟩ : Fin k).castSucc (⟨t, h⟩ : Fin k).succ j
      have a2 := hp_cyc_val ⟨t, by omega⟩ (swap (⟨t, h⟩ : Fin k).castSucc (⟨t, h⟩ : Fin k).succ j)
      have a3 := hp_cyc_val ⟨t + 1, ht⟩ j
      simp only at a2 a3
      omega
    · rw [Perm.mul_apply, Perm.mul_apply]
      have a1 := hp_cyc_val ⟨t, by omega⟩ (⟨t, h⟩ : Fin k).castSucc
      have a2 := hp_cyc_val ⟨t, by omega⟩ (⟨t, h⟩ : Fin k).succ
      simp only at a1 a2
      have e1 : Fin.cycleRange (⟨t, by omega⟩ : Fin (k + 1)) (⟨t, h⟩ : Fin k).castSucc = 0 :=
        Fin.ext (by rw [Fin.val_zero]; omega)
      rw [e1, h0]
      refine Fin.pos_of_ne_zero fun h' => ?_
      have h3 := congrArg Fin.val (w.injective (h'.trans h0.symm))
      rw [Fin.val_zero] at h3
      omega

theorem hp_tau_ddv {k : ℕ} (w : Perm (Fin (k + 1))) (hl : w (Fin.last k) = Fin.last k) (n : ℕ) :
    ∀ (s : ℕ) (hs : s < k + 1), s + n = k →
    ∀ f : PP k ℚ, ddv w (Top n s f) = ddv (w * hp_tau ⟨s, hs⟩) f := by
  induction n with
  | zero =>
    intro s hs hk f
    have : hp_tau (⟨s, hs⟩ : Fin (k + 1)) = 1 := by
      ext j
      have h1 := hp_tau_val ⟨s, hs⟩ j
      have h2 := j.isLt
      simp only [Perm.coe_one, id] at h1 ⊢
      omega
    rw [Top, this, mul_one]
  | succ n ih =>
    intro s hs hk f
    have h : s < k := by omega
    have n1 : ((⟨s, h⟩ : Fin k).castSucc : Fin (k + 1)).val = s := rfl
    have n2 : ((⟨s, h⟩ : Fin k).succ : Fin (k + 1)).val = s + 1 := rfl
    rw [Top, dif_pos h, ih (s + 1) (by omega) (by omega), ← h_right]
    · rw [mul_assoc]
      congr 2
      ext j
      rw [Perm.mul_apply]
      have a1 := hp_swap_val (⟨s, h⟩ : Fin k).castSucc (⟨s, h⟩ : Fin k).succ j
      have a2 := hp_tau_val ⟨s + 1, by omega⟩ (swap (⟨s, h⟩ : Fin k).castSucc (⟨s, h⟩ : Fin k).succ j)
      have a3 := hp_tau_val ⟨s, hs⟩ j
      simp only at a2 a3
      omega
    · rw [Perm.mul_apply, Perm.mul_apply]
      have a1 := hp_tau_val ⟨s + 1, by omega⟩ (⟨s, h⟩ : Fin k).castSucc
      have a2 := hp_tau_val ⟨s + 1, by omega⟩ (⟨s, h⟩ : Fin k).succ
      simp only at a1 a2
      have e1 : hp_tau (⟨s + 1, by omega⟩ : Fin (k + 1)) (⟨s, h⟩ : Fin k).succ = Fin.last k :=
        Fin.ext (by rw [Fin.val_last]; omega)
      rw [e1, hl]
      refine Fin.lt_last_iff_ne_last.2 fun h' => ?_
      have h3 := congrArg Fin.val (w.injective (h'.trans hl.symm))
      rw [Fin.val_last] at h3
      omega

/-- the two moves together -/
theorem hp_both {k : ℕ} (w : Perm (Fin (k + 1))) (h0 : w 0 = 0) (hl : w (Fin.last k) = Fin.last k)
    (s : Fin (k + 1)) (hs : 0 < s.val) (a : Fin (k + 1)) (f : PP k ℚ) :
    ddv w (Top (k - s.val) s.val (Uop a.val f)) = ddv (w * hp_tau s * Fin.cycleRange a) f := by
  have h1 := s.isLt
  rw [hp_tau_ddv w hl (k - s.val) s.val s.isLt (by omega), hp_cyc_ddv a.val a.isLt]
  have h2 := hp_tau_val s 0
  rw [Fin.val_zero] at h2
  have h3 : hp_tau s 0 = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
  rw [Perm.mul_apply]
  exact (congrArg w h3).trans h0

theorem hp_w {k : ℕ} (v : Perm (Fin (k + 1))) (a b s : Fin (k + 1)) (ha : v a = 0) (hb : v b = Fin.last k)
    (hs : 0 < s.val) (hab : Fin.cycleRange a b = s) :
    ∃ w : Perm (Fin (k + 1)), w 0 = 0 ∧ w (Fin.last k) = Fin.last k ∧
      v = w * hp_tau s * Fin.cycleRange a := by
  refine ⟨v * (Fin.cycleRange a)⁻¹ * (hp_tau s)⁻¹, ?_, ?_, by group⟩
  · have h1 : (hp_tau s)⁻¹ 0 = 0 := by
      rw [Perm.inv_eq_iff_eq]
      have h2 := hp_tau_val s 0
      rw [Fin.val_zero] at h2
      exact Fin.ext (by rw [Fin.val_zero]; omega)
    have h2 : (Fin.cycleRange a)⁻¹ 0 = a := by
      rw [Perm.inv_eq_iff_eq, Fin.cycleRange_self]
    rw [Perm.mul_apply, Perm.mul_apply, h1, h2, ha]
  · have h1 : (hp_tau s)⁻¹ (Fin.last k) = s := by
      rw [Perm.inv_eq_iff_eq]
      have h2 := hp_tau_val s s
      exact Fin.ext (by rw [Fin.val_last]; omega)
    have h2 : (Fin.cycleRange a)⁻¹ s = b := by
      rw [Perm.inv_eq_iff_eq, hab]
    rw [Perm.mul_apply, Perm.mul_apply, h1, h2, hb]

/-- (part HP) factorisation, 0 before last -/
theorem h_fact0 {k : ℕ} (v : Perm (Fin (k + 1))) (a b : Fin (k + 1)) (ha : v a = 0) (hb : v b = Fin.last k) (hab : a < b) :
    ∃ w : Perm (Fin (k + 1)), w 0 = 0 ∧ w (Fin.last k) = Fin.last k ∧
      ∀ f : PP k ℚ, ddv v f = ddv w (Top (k - b.val) b.val (Uop a.val f)) := by
  have hs : 0 < b.val := by rw [Fin.lt_def] at hab; omega
  obtain ⟨w, h0, hl, hw⟩ := hp_w v a b b ha hb hs (Fin.cycleRange_of_gt hab)
  refine ⟨w, h0, hl, fun f => ?_⟩
  rw [hp_both w h0 hl b hs a f, ← hw]

/-- (part HP) factorisation, last before 0, with the same w for v * swap a b -/
theorem h_fact1 {k : ℕ} (v : Perm (Fin (k + 1))) (a b : Fin (k + 1)) (ha : v a = 0) (hb : v b = Fin.last k) (hab : b < a) :
    ∃ w : Perm (Fin (k + 1)), w 0 = 0 ∧ w (Fin.last k) = Fin.last k ∧
      (∀ f : PP k ℚ, ddv v f = ddv w (Top (k - (b.val + 1)) (b.val + 1) (Uop a.val f))) ∧
      (∀ f : PP k ℚ, ddv (v * swap a b) f = ddv w (Top (k - a.val) a.val (Uop b.val f))) := by
  rw [Fin.lt_def] at hab
  have h1 := a.isLt
  have hs : b.val + 1 < k + 1 := by omega
  have h2 := hp_cyc_val a b
  obtain ⟨w, h0, hl, hw⟩ := hp_w v a b ⟨b.val + 1, hs⟩ ha hb (Nat.succ_pos _)
    (Fin.ext (by simp only; omega))
  refine ⟨w, h0, hl, fun f => ?_, fun f => ?_⟩
  · have := hp_both w h0 hl ⟨b.val + 1, hs⟩ (Nat.succ_pos _) a f
    rw [← hw] at this
    exact this.symm
  · rw [hp_both w h0 hl a (by omega) b f, hw]
    have : hp_tau (⟨b.val + 1, hs⟩ : Fin (k + 1)) * Fin.cycleRange a * swap a b =
        hp_tau a * Fin.cycleRange b := by
      ext j
      rw [Perm.mul_apply, Perm.mul_apply, Perm.mul_apply]
      have a1 := hp_swap_val a b j
      have a2 := hp_cyc_val a (swap a b j)
      have a3 := hp_tau_val ⟨b.val + 1, hs⟩ (Fin.cycleRange a (swap a b j))
      have a4 := hp_cyc_val b j
      have a5 := hp_tau_val a (Fin.cycleRange b j)
      simp only at a3
      omega
    rw [mul_assoc w, mul_assoc w, mul_assoc w, this]

/-- induction over the permutations fixing both ends -/
theorem hp_ind {k : ℕ} (P : Perm (Fin (k + 1)) → Prop) (h1 : P 1)
    (hs : ∀ (i : Fin k) (v : Perm (Fin (k + 1))), 0 < i.val → i.val + 1 < k →
      v⁻¹ i.castSucc < v⁻¹ i.succ → P v → P (swap i.castSucc i.succ * v))
    (w : Perm (Fin (k + 1))) (h0 : w 0 = 0) (hl : w (Fin.last k) = Fin.last k) : P w := by
  induction w using ddv_induct with
  | h1 => exact h1
  | hs i u hi ih =>
    have n1 : (i.castSucc : Fin (k + 1)).val = i.val := rfl
    have n2 : (i.succ : Fin (k + 1)).val = i.val + 1 := rfl
    have n3 := i.isLt
    rw [Perm.mul_apply] at h0 hl
    have s1 := hp_swap_val i.castSucc i.succ (u 0)
    have s2 := hp_swap_val i.castSucc i.succ (u (Fin.last k))
    rw [h0, Fin.val_zero] at s1
    rw [hl, Fin.val_last] at s2
    have hi' := hi
    rw [Fin.lt_def] at hi'
    have i0 : 0 < i.val := by
      by_contra hc
      have e : u 0 = i.succ := Fin.ext (by omega)
      rw [← e, hp_inv_self, Fin.val_zero] at hi'
      omega
    have il : i.val + 1 < k := by
      by_contra hc
      have e : u (Fin.last k) = i.castSucc := Fin.ext (by omega)
      rw [← e, hp_inv_self, Fin.val_last] at hi'
      have := (u⁻¹ i.succ).isLt
      omega
    exact hs i u i0 il hi (ih (Fin.ext (by rw [Fin.val_zero]; omega)) (Fin.ext (by rw [Fin.val_last]; omega)))

theorem h_w_mul {k : ℕ} (w : Perm (Fin (k + 1))) (h0 : w 0 = 0) (hl : w (Fin.last k) = Fin.last k) (c g : PP k ℚ)
    (hc : ∀ i : Fin k, 0 < i.val → i.val + 1 < k → rename (swap i.castSucc i.succ) c = c) :
    ddv w (c * g) = c * ddv w g := by
  refine hp_ind (fun w => ddv w (c * g) = c * ddv w g) ?_ ?_ w h0 hl
  · simp only [ddv_one]
  · intro i v i0 il hi ih
    rw [← ddv_asc i v hi, ← ddv_asc i v hi, ih]
    apply dd_uniq
    rw [map_mul, hc i i0 il]
    linear_combination c * dd_spec i (ddv v g)

theorem hp_pderiv {k : ℕ} (i : Fin k) (j : Fin (k + 1)) (h1 : j ≠ i.castSucc) (h2 : j ≠ i.succ) (g : PP k ℚ) :
    pderiv j (dd i g) = dd i (pderiv j g) := by
  symm
  apply dd_uniq
  have h3 := congrArg (pderiv j) (dd_spec i g)
  have h4 := pderiv_rename (R := ℚ) (swap i.castSucc i.succ).injective j g
  rw [swap_apply_of_ne_of_ne h1 h2] at h4
  rw [Derivation.leibniz, map_sub, map_sub, h4, pderiv_X_of_ne h1.symm, pderiv_X_of_ne h2.symm, sub_zero,
    smul_zero, add_zero, smul_eq_mul] at h3
  exact h3

theorem h_w_d0 {k : ℕ} (w : Perm (Fin (k + 1))) (h0 : w 0 = 0) (hl : w (Fin.last k) = Fin.last k) (g : PP k ℚ) :
    pderiv 0 (ddv w g) = ddv w (pderiv 0 g) := by
  refine hp_ind (fun w => pderiv 0 (ddv w g) = ddv w (pderiv 0 g)) ?_ ?_ w h0 hl
  · simp only [ddv_one]
  · intro i v i0 il hi ih
    rw [← ddv_asc i v hi, ← ddv_asc i v hi, ← ih]
    apply hp_pderiv
    · intro h; have := congrArg Fin.val h; rw [Fin.val_zero, Fin.val_castSucc] at this; omega
    · intro h; have := congrArg Fin.val h; rw [Fin.val_zero, Fin.val_succ] at this; omega

theorem h_w_dl {k : ℕ} (w : Perm (Fin (k + 1))) (h0 : w 0 = 0) (hl : w (Fin.last k) = Fin.last k) (g : PP k ℚ) :
    pderiv (Fin.last k) (ddv w g) = ddv w (pderiv (Fin.last k) g) := by
  refine hp_ind (fun w => pderiv (Fin.last k) (ddv w g) = ddv w (pderiv (Fin.last k) g)) ?_ ?_ w h0 hl
  · simp only [ddv_one]
  · intro i v i0 il hi ih
    rw [← ddv_asc i v hi, ← ddv_asc i v hi, ← ih]
    apply hp_pderiv
    · intro h; have := congrArg Fin.val h; rw [Fin.val_last, Fin.val_castSucc] at this; omega
    · intro h; have := congrArg Fin.val h; rw [Fin.val_last, Fin.val_succ] at this; omega

theorem hu_Uop_sub {k : ℕ} (t : ℕ) : ∀ f g : PP k ℚ, Uop t (f - g) = Uop t f - Uop t g := by
  induction t with
  | zero => intro f g; rfl
  | succ t ih =>
    intro f g
    simp only [Uop]
    rw [← ih]
    congr 1
    split_ifs
    · exact dd_sub _ _ _
    · simp
theorem hu_Uop_I {k : ℕ} (t : ℕ) : ∀ f : PP k ℚ, f ∈ Ip k → Uop t f ∈ Ip k := by
  induction t with
  | zero => intro f hf; exact hf
  | succ t ih =>
    intro f hf
    simp only [Uop]
    apply ih
    split_ifs
    · exact h_dd_I _ _ hf
    · exact Ideal.zero_mem _
theorem hu_rev {k : ℕ} (j : Fin (k + 1)) (b : ℕ) (hb : b ≤ k) :
    Ideal.Quotient.mk (Ip k) (Polynomial.aeval (X j : PP k ℚ) (E k (k - b) ℚ)) =
      Ideal.Quotient.mk (Ip k) (C (cc k b) * Polynomial.aeval (X j : PP k ℚ) (Ex k) *
        Polynomial.aeval (-X j : PP k ℚ) (E k b ℚ)) := by
  rw [Ideal.Quotient.eq]
  have h := h_aeval_I j _ (h_rev k b hb)
  rw [map_sub, map_mul, map_mul, Polynomial.aeval_C, Polynomial.aeval_comp, map_neg, Polynomial.aeval_X] at h
  exact h
theorem hu_prod_lt {M : Type} [CommMonoid M] (c : ℕ → M) (n m : ℕ) (h : m ≤ n) :
    ∏ j : Fin n, (if j.val < m then c j.val else 1) = ∏ j ∈ Finset.range m, c j := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if j < m then c j else 1) n, ← Finset.prod_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
theorem hu_const {k : ℕ} (a : Fin (k + 1)) (c : ℕ → ℚ) :
    ∏ j : Fin (k + 1), (if j ≤ a then c j.val else 1) =
      c a.val * ∏ j : Fin (k + 1), (if j = 0 then 1 else if j ≤ a then c (j.val - 1) else 1) := by
  have ha := a.isLt
  have h1 : ∏ j : Fin (k + 1), (if j ≤ a then c j.val else 1) = ∏ j ∈ Finset.range (a.val + 1), c j := by
    rw [← hu_prod_lt c (k + 1) (a.val + 1) (by omega)]
    refine Finset.prod_congr rfl ?_
    intro j _
    simp only [Fin.le_def, Nat.lt_succ_iff]
  have h2 : ∏ j : Fin (k + 1), (if j = 0 then 1 else if j ≤ a then c (j.val - 1) else 1) =
      ∏ j ∈ Finset.range a.val, c j := by
    rw [← hu_prod_lt c k a.val (by omega), Fin.prod_univ_succ]
    simp only [if_true, one_mul]
    refine Finset.prod_congr rfl ?_
    intro j _
    rw [if_neg (Fin.succ_ne_zero j)]
    simp only [Fin.le_def, Fin.val_succ, Nat.succ_le_iff, Nat.add_sub_cancel]
  rw [h1, h2, Finset.prod_range_succ, mul_comm]
theorem hu_exp {k : ℕ} (a : Fin (k + 1)) (e : Fin (k + 1) → PP k ℚ) :
    ∏ j : Fin (k + 1), (if j ≤ a then e j else 1) =
      e 0 * ∏ j : Fin (k + 1), (if j = 0 then 1 else if j ≤ a then e j else 1) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ (fun j : Fin (k + 1) => if j = 0 then 1 else if j ≤ a then e j else 1)]
  simp [Fin.succ_ne_zero]
theorem hu_exp_sym {k : ℕ} (a : Fin (k + 1)) (p : Polynomial ℚ) (i : Fin k) (hi : i.val < a.val) :
    rename (swap i.castSucc i.succ) (∏ j : Fin (k + 1), (if j ≤ a then Polynomial.aeval (X j : PP k ℚ) p else 1)) =
      ∏ j : Fin (k + 1), (if j ≤ a then Polynomial.aeval (X j : PP k ℚ) p else 1) := by
  rw [map_prod, ← Equiv.prod_comp (swap i.castSucc i.succ)
    (fun j : Fin (k + 1) => if j ≤ a then Polynomial.aeval (X j : PP k ℚ) p else 1)]
  refine Finset.prod_congr rfl ?_
  intro j _
  have hiff : swap i.castSucc i.succ j ≤ a ↔ j ≤ a := by
    have h1 : i.castSucc ≤ a := by rw [Fin.le_def, Fin.val_castSucc]; omega
    have h2 : i.succ ≤ a := by rw [Fin.le_def, Fin.val_succ]; omega
    by_cases e1 : j = i.castSucc
    · rw [e1, swap_apply_left]; exact iff_of_true h2 h1
    · by_cases e2 : j = i.succ
      · rw [e2, swap_apply_right]; exact iff_of_true h1 h2
      · rw [swap_apply_of_ne_of_ne e1 e2]
  simp only [hiff]
  split_ifs
  · rw [← Polynomial.aeval_algHom_apply, rename_X]
  · exact map_one _
/-- (part HU) first-position formula -/
theorem h_first {k : ℕ} (a : Fin (k + 1)) :
    Uop a.val (XX k ℚ) - Polynomial.aeval (X 0 : PP k ℚ) (Polynomial.C (cc k a.val) * Ex k) *
      (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ) (E k (k - (if j ≤ a then j.val - 1 else j.val)) ℚ)) ∈ Ip k := by
  set e : Fin (k + 1) → PP k ℚ := fun j => Polynomial.aeval (X j : PP k ℚ) (Ex k) with he
  set K : PP k ℚ := C (∏ j : Fin (k + 1), (if j ≤ a then cc k j.val else 1)) with hK
  set S : PP k ℚ := ∏ j : Fin (k + 1), (if j ≤ a then e j else 1) with hS
  set B : PP k ℚ := ∏ j : Fin (k + 1), if j ≤ a then Polynomial.aeval (-X j : PP k ℚ) (E k j.val ℚ)
    else Polynomial.aeval (X j) (E k (k - j.val) ℚ) with hB
  have s1 : XX k ℚ - K * S * B ∈ Ip k := by
    rw [← Ideal.Quotient.eq, hK, hS, hB, map_prod C, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    unfold XX
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl ?_
    intro j _
    split_ifs
    · exact hu_rev j j.val (by omega)
    · simp
  have s2 := hu_Uop_I a.val _ s1
  rw [hu_Uop_sub, h_U_sym a.val (K * S) B, hB, h_U a (fun j => E k (k - j.val) ℚ)] at s2
  · have s3 : K * S * (∏ j : Fin (k + 1), if j = 0 then 1 else if j ≤ a then
        Polynomial.aeval (-X j : PP k ℚ) (E k (j.val - 1) ℚ) else Polynomial.aeval (X j) (E k (k - j.val) ℚ)) -
        Polynomial.aeval (X 0 : PP k ℚ) (Polynomial.C (cc k a.val) * Ex k) *
      (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ)
        (E k (k - (if j ≤ a then j.val - 1 else j.val)) ℚ)) ∈ Ip k := by
      have hc := hu_const a (cc k)
      have hx := hu_exp a e
      rw [hK, hS, hc, hx, map_mul C, map_prod C, map_mul (Polynomial.aeval (X 0 : PP k ℚ)), Polynomial.aeval_C]
      rw [show (C (cc k a.val) * ∏ j : Fin (k + 1), C (if j = 0 then 1 else if j ≤ a then cc k (j.val - 1) else 1)) *
        (e 0 * ∏ j : Fin (k + 1), (if j = 0 then 1 else if j ≤ a then e j else 1)) *
        (∏ j : Fin (k + 1), if j = 0 then 1 else if j ≤ a then
        Polynomial.aeval (-X j : PP k ℚ) (E k (j.val - 1) ℚ) else Polynomial.aeval (X j) (E k (k - j.val) ℚ)) =
        (C (cc k a.val) * e 0) * ((∏ j : Fin (k + 1), C (if j = 0 then 1 else if j ≤ a then cc k (j.val - 1) else 1)) *
        (∏ j : Fin (k + 1), (if j = 0 then 1 else if j ≤ a then e j else 1)) *
        (∏ j : Fin (k + 1), if j = 0 then 1 else if j ≤ a then
        Polynomial.aeval (-X j : PP k ℚ) (E k (j.val - 1) ℚ) else Polynomial.aeval (X j) (E k (k - j.val) ℚ))) by ring]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Ideal.Quotient.eq]
      refine (map_mul _ _ _).trans (Eq.trans ?_ (map_mul _ _ _).symm)
      congr 1
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl ?_
      intro j _
      by_cases h0 : j = 0
      · simp [h0]
      · by_cases h1 : j ≤ a
        · simp only [if_neg h0, if_pos h1]
          exact (hu_rev j (j.val - 1) (by omega)).symm
        · simp [if_neg h0, if_neg h1]
    have s4 := Ideal.add_mem _ s2 s3
    rwa [sub_add_sub_cancel] at s4
  · intro i hi
    rw [map_mul, hK, rename_C, hS, he, hu_exp_sym a (Ex k) i hi]

/-! ### assembly of the harmonic equation -/
theorem hf_Top_add {k : ℕ} (n s : ℕ) (f g : PP k ℚ) : Top n s (f + g) = Top n s f + Top n s g := by
  induction n generalizing s f g with
  | zero => rfl
  | succ n ih =>
    simp only [Top]
    split_ifs
    · rw [dd_add, ih]
    · have := ih (s + 1) 0 0
      rw [add_zero] at this
      exact this

theorem hf_Top_I {k : ℕ} (n s : ℕ) (f : PP k ℚ) (hf : f ∈ Ip k) : Top n s f ∈ Ip k := by
  induction n generalizing s f with
  | zero => exact hf
  | succ n ih =>
    simp only [Top]
    split_ifs
    · exact ih _ _ (h_dd_I _ _ hf)
    · exact ih _ _ (Ideal.zero_mem _)

theorem hf_ddv_zero {k : ℕ} (w : Perm (Fin (k + 1))) : ddv w (0 : PP k ℚ) = 0 := by
  have := ddv_C_mul w (0 : ℚ) (0 : PP k ℚ)
  simpa using this

/-- univariate class of the first position -/
noncomputable def hf_e (k a : ℕ) : Polynomial ℚ := Polynomial.C (cc k a) * Ex k

theorem hf_e0 (k a : ℕ) : (hf_e k a).coeff 0 = cc k a := by
  simp [hf_e, Ex, Polynomial.coeff_X_pow]

theorem hf_e1 (k a : ℕ) (hk : 1 ≤ k) : (hf_e k a).coeff 1 = cc k a := by
  simp [hf_e, Ex, Polynomial.coeff_X_pow]
  intro h; omega

theorem hf_eps_aeval {k : ℕ} (j : Fin (k + 1)) (p : Polynomial ℚ) :
    constantCoeff (Polynomial.aeval (X j : PP k ℚ) p) = p.coeff 0 := by
  rw [Polynomial.aeval_def, Polynomial.hom_eval₂]
  simp [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval₂_eq_eval_map, Polynomial.eval_map]

theorem hf_rename_aeval {k : ℕ} (σ : Perm (Fin (k + 1))) (j : Fin (k + 1)) (p : Polynomial ℚ) :
    rename σ (Polynomial.aeval (X j : PP k ℚ) p) = Polynomial.aeval (X (σ j) : PP k ℚ) p := by
  rw [← Polynomial.aeval_algHom_apply, rename_X]

theorem hf_swap0 {k : ℕ} (i : Fin k) (hi : 0 < i.val) : swap i.castSucc i.succ (0 : Fin (k + 1)) = 0 := by
  refine swap_apply_of_ne_of_ne ?_ ?_
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; have := congrArg Fin.val h; simp at this

/-- linear functional of the left-hand side of (H) -/
noncomputable def hf_L {k : ℕ} (f : PP k ℚ) : ℚ := ∑ i : Fin k, constantCoeff (dd i f)

theorem hf_L_I {k : ℕ} (f : PP k ℚ) (hf : f ∈ Ip k) : hf_L f = 0 :=
  Finset.sum_eq_zero fun i _ => h_eps_I _ (h_dd_I i f hf)

theorem hf_L_add {k : ℕ} (f g : PP k ℚ) : hf_L (f + g) = hf_L f + hf_L g := by
  simp only [hf_L, dd_add, map_add, Finset.sum_add_distrib]

theorem hf_eval {k : ℕ} (hk : 1 ≤ k) (a : ℕ) (f G : PP k ℚ)
    (h : f - Polynomial.aeval (X 0 : PP k ℚ) (hf_e k a) * G ∈ Ip k) :
    constantCoeff f = cc k a * constantCoeff G ∧
    hf_L f = cc k a * (constantCoeff G + constantCoeff (pderiv 0 G) - constantCoeff (pderiv (Fin.last k) G)) := by
  have hf : f = (f - Polynomial.aeval (X 0 : PP k ℚ) (hf_e k a) * G) + Polynomial.aeval (X 0 : PP k ℚ) (hf_e k a) * G := by ring
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  constructor
  · rw [hf, map_add, h_eps_I _ h, zero_add, map_mul, hf_eps_aeval, hf_e0]
  · rw [hf, hf_L_add, hf_L_I _ h, zero_add]
    unfold hf_L
    rw [h_L, Derivation.leibniz, Derivation.leibniz, Derivation.map_aeval, Derivation.map_aeval,
      pderiv_X_self, pderiv_X_of_ne hne]
    simp only [smul_eq_mul, map_add, map_mul, hf_eps_aeval, Polynomial.coeff_derivative, hf_e0,
      hf_e1 k a hk, mul_one, mul_zero, map_zero, map_one, zero_add]
    norm_num
    ring

/-- index of the class at position j after the position a is removed -/
noncomputable def hf_g (k a j : ℕ) : Polynomial ℚ := E k (k - (if j ≤ a then j - 1 else j)) ℚ

theorem hf_red {k : ℕ} (v w : Perm (Fin (k + 1))) (h0 : w 0 = 0) (hl : w (Fin.last k) = Fin.last k)
    (a : Fin (k + 1)) (s : ℕ) (hs : 0 < s)
    (hv : ∀ f : PP k ℚ, ddv v f = ddv w (Top (k - s) s (Uop a.val f))) :
    ddv v (XX k ℚ) - Polynomial.aeval (X 0 : PP k ℚ) (hf_e k a.val) *
      ddv w (Top (k - s) s (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ) (hf_g k a.val j.val))) ∈ Ip k := by
  have h1 := h_first a
  have h2 : ∀ i : Fin k, 0 < i.val → rename (swap i.castSucc i.succ) (Polynomial.aeval (X 0 : PP k ℚ) (hf_e k a.val)) =
      Polynomial.aeval (X 0 : PP k ℚ) (hf_e k a.val) := fun i hi => by rw [hf_rename_aeval, hf_swap0 i hi]
  have h3 := h_ddv_I w _ (hf_Top_I (k - s) s _ h1)
  rw [← h_w_mul w h0 hl _ _ (fun i hi _ => h2 i hi), ← h_T_sym _ _ _ _ (fun i hi => h2 i (by omega)), hv]
  have h4 := hf_Top_add (k - s) s (Uop a.val (XX k ℚ) - Polynomial.aeval (X 0 : PP k ℚ) (hf_e k a.val) *
    (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ) (hf_g k a.val j.val)))
    (Polynomial.aeval (X 0 : PP k ℚ) (hf_e k a.val) *
    (∏ j : Fin (k + 1), if j = 0 then 1 else Polynomial.aeval (X j : PP k ℚ) (hf_g k a.val j.val)))
  rw [sub_add_cancel] at h4
  rw [h4, ddv_add, add_sub_cancel_right]
  exact h3

theorem hf_supp {k : ℕ} (R : PP k ℚ) (hR : R ∈ supported ℚ {j : Fin (k + 1) | 0 < j ∧ j < Fin.last k}) :
    pderiv 0 R = 0 ∧ pderiv (Fin.last k) R = 0 := by
  rw [mem_supported] at hR
  constructor
  · apply pderiv_eq_zero_of_notMem_vars
    intro h; exact absurd (hR h).1 (lt_irrefl _)
  · apply pderiv_eq_zero_of_notMem_vars
    intro h; exact absurd (hR h).2 (lt_irrefl _)

/-- class of the middle positions -/
noncomputable def hf_Z (k : ℕ) (g : ℕ → Polynomial ℚ) (s : ℕ) : PP k ℚ :=
  ∏ j : Fin (k + 1), if j = 0 ∨ j = Fin.last k then 1 else Polynomial.aeval (X j : PP k ℚ) (g (if j.val < s then j.val else j.val + 1))

theorem hf_Z_d {k : ℕ} (g : ℕ → Polynomial ℚ) (s : ℕ) (i : Fin (k + 1)) (hi : i = 0 ∨ i = Fin.last k) :
    pderiv i (hf_Z k g s) = 0 := by
  unfold hf_Z
  refine Finset.prod_induction _ (fun f => pderiv i f = 0) (fun f g hf hg => ?_) ?_ (fun j _ => ?_)
  · rw [Derivation.leibniz, hf, hg]; simp
  · simp
  · by_cases h : j = 0 ∨ j = Fin.last k
    · rw [if_pos h]; simp
    · rw [if_neg h, Derivation.map_aeval, pderiv_X_of_ne, smul_zero]
      rintro rfl; exact h hi

theorem hf_case0 {k : ℕ} (hk : 1 ≤ k) (v w : Perm (Fin (k + 1))) (h0 : w 0 = 0) (hl : w (Fin.last k) = Fin.last k)
    (a b : Fin (k + 1)) (hab : a < b)
    (hv : ∀ f : PP k ℚ, ddv v f = ddv w (Top (k - b.val) b.val (Uop a.val f))) :
    D ℚ v = cc k a.val * constantCoeff (ddv w (hf_Z k (hf_g k a.val) b.val)) ∧
    hf_L (ddv v (XX k ℚ)) = cc k a.val * constantCoeff (ddv w (hf_Z k (hf_g k a.val) b.val)) := by
  have hab' : a.val < b.val := hab
  have hb := b.is_le
  have h := hf_red v w h0 hl a b.val (by omega) hv
  have hg : ∀ j, b.val ≤ j → hf_g k a.val j = E k (k - j) ℚ := fun j hj => by
    unfold hf_g; rw [if_neg (by omega)]
  rw [h_T0 b.val (by omega) hb (hf_g k a.val) (by rw [hg _ le_rfl]; exact h_E_top _ _)
    (fun j hj _ => by rw [hg j hj]; exact h_E_deg _ _)] at h
  change _ - _ * ddv w (hf_Z k (hf_g k a.val) b.val) ∈ _ at h
  obtain ⟨h1, h2⟩ := hf_eval hk a.val _ _ h
  refine ⟨h1, h2.trans ?_⟩
  rw [h_w_d0 w h0 hl, h_w_dl w h0 hl, hf_Z_d _ _ _ (Or.inl rfl), hf_Z_d _ _ _ (Or.inr rfl), hf_ddv_zero]
  simp

theorem hf_case1 {k : ℕ} (hk : 1 ≤ k) (v w : Perm (Fin (k + 1))) (h0 : w 0 = 0) (hl : w (Fin.last k) = Fin.last k)
    (a b : Fin (k + 1)) (hab : b < a)
    (hv : ∀ f : PP k ℚ, ddv v f = ddv w (Top (k - (b.val + 1)) (b.val + 1) (Uop a.val f))) :
    D ℚ v = hf_L (ddv v (XX k ℚ)) +
      cc k a.val * constantCoeff (ddv w (hf_Z k (hf_g k a.val) (b.val + 1))) := by
  have hab' : b.val < a.val := hab
  have ha := a.is_le
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h := hf_red v w h0 hl a (b.val + 1) (by omega) hv
  have hd : ∀ j, b.val + 1 ≤ j → j ≤ k → (hf_g k a.val j).natDegree ≤ 1 + (k - j) := fun j hj hjk => by
    unfold hf_g
    refine (h_E_deg _ _).trans ?_
    split_ifs <;> omega
  have hc : (hf_g k a.val (b.val + 1)).coeff (1 + (k - (b.val + 1))) = 1 := by
    unfold hf_g
    rw [if_pos (by omega)]
    have : 1 + (k - (b.val + 1)) = k - (b.val + 1 - 1) := by omega
    rw [this]; exact h_E_top _ _
  obtain ⟨R, hR, hT⟩ := h_T1 (b.val + 1) (by omega) (by omega) (hf_g k a.val) hc hd
  rw [hT] at h
  change _ - _ * ddv w (hf_Z k (hf_g k a.val) (b.val + 1) * X (Fin.last k) + R) ∈ _ at h
  obtain ⟨hR0, hRl⟩ := hf_supp R hR
  have hswap : ∀ i : Fin k, 0 < i.val → i.val + 1 < k →
      rename (swap i.castSucc i.succ) (X (Fin.last k) : PP k ℚ) = X (Fin.last k) := fun i _ hi => by
    rw [rename_X, swap_apply_of_ne_of_ne]
    · intro h; have := congrArg Fin.val h; simp at this; omega
    · intro h; have := congrArg Fin.val h; simp at this; omega
  rw [ddv_add, mul_comm (hf_Z k (hf_g k a.val) (b.val + 1)), h_w_mul w h0 hl _ _ hswap] at h
  obtain ⟨h1, h2⟩ := hf_eval hk a.val _ _ h
  have e0 : pderiv 0 (X (Fin.last k) * ddv w (hf_Z k (hf_g k a.val) (b.val + 1)) + ddv w R) = 0 := by
    rw [map_add, Derivation.leibniz, h_w_d0 w h0 hl, h_w_d0 w h0 hl, hR0, hf_Z_d _ _ _ (Or.inl rfl), hf_ddv_zero,
      pderiv_X_of_ne hne.symm]
    simp
  have el : pderiv (Fin.last k) (X (Fin.last k) * ddv w (hf_Z k (hf_g k a.val) (b.val + 1)) + ddv w R) =
      ddv w (hf_Z k (hf_g k a.val) (b.val + 1)) := by
    rw [map_add, Derivation.leibniz, h_w_dl w h0 hl, h_w_dl w h0 hl, hRl, hf_Z_d _ _ _ (Or.inr rfl), hf_ddv_zero,
      pderiv_X_self]
    simp
  rw [e0, el] at h2
  rw [h2]
  unfold D
  rw [h1]
  simp
  ring

theorem hf_qq (k b n : ℕ) (h : b + n ≤ k) : (qq k b (b + n) : ℚ) * cc k (b + n) = cc k b := by
  induction n with
  | zero => simp [qq]
  | succ n ih =>
    rw [← ih (by omega)]
    unfold qq cc
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega)]
    have h1 : k - (b + n) = (k - (b + n + 1)) + 1 := by omega
    rw [h1, Nat.factorial_succ (b + n), Nat.factorial_succ (k - (b + n + 1))]
    have h2 : ((b + n).factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp

theorem hf_Zeq (k a b : ℕ) (hab : b < a) : hf_Z k (hf_g k b) a = hf_Z k (hf_g k a) (b + 1) := by
  unfold hf_Z
  refine Finset.prod_congr rfl fun j _ => ?_
  have e : hf_g k b (if j.val < a then j.val else j.val + 1) = hf_g k a (if j.val < b + 1 then j.val else j.val + 1) := by
    unfold hf_g
    rcases lt_or_ge j.val (b + 1) with h1 | h1
    · rw [if_pos h1, if_pos (show j.val < a by omega), if_pos (show j.val ≤ b by omega), if_pos (show j.val ≤ a by omega)]
    · rw [if_neg (not_lt.2 h1)]
      rcases lt_or_ge j.val a with h2 | h2
      · rw [if_pos h2, if_neg (show ¬ j.val ≤ b by omega), if_pos (show j.val + 1 ≤ a by omega), Nat.add_sub_cancel]
      · rw [if_neg (not_lt.2 h2), if_neg (show ¬ j.val + 1 ≤ b by omega), if_neg (show ¬ j.val + 1 ≤ a by omega)]
  rw [e]

theorem harmonic (k : ℕ) (hk : 1 ≤ k) (v : Perm (Fin (k + 1))) :
    (D ℚ v : ℚ) = (∑ i : Fin k, if v⁻¹ i.castSucc < v⁻¹ i.succ then D ℚ (swap i.castSucc i.succ * v) else 0)
      + if v⁻¹ (Fin.last k) < v⁻¹ 0 then
          (qq k (v⁻¹ (Fin.last k)).val (v⁻¹ 0).val : ℚ)⁻¹ * D ℚ (swap 0 (Fin.last k) * v) else 0 := by
  have hsum : (∑ i : Fin k, if v⁻¹ i.castSucc < v⁻¹ i.succ then D ℚ (swap i.castSucc i.succ * v) else 0) =
      hf_L (ddv v (XX k ℚ)) := by
    unfold hf_L
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [ddv_asc i v h]; rfl
    · have : v⁻¹ i.succ < v⁻¹ i.castSucc := lt_of_le_of_ne (not_lt.1 h) (fun h' => by
        have := (v⁻¹).injective h'
        exact absurd this (Fin.castSucc_lt_succ).ne')
      rw [ddv_desc i v this, map_zero]
  have hne : (0 : Fin (k + 1)) ≠ Fin.last k := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  rw [hsum, Equiv.swap_mul_eq_mul_swap]
  have ha : v (v⁻¹ 0) = 0 := by simp
  have hb : v (v⁻¹ (Fin.last k)) = Fin.last k := by simp
  have hab : v⁻¹ 0 ≠ v⁻¹ (Fin.last k) := fun h => hne ((v⁻¹).injective h)
  generalize v⁻¹ 0 = a at *
  generalize v⁻¹ (Fin.last k) = b at *
  rcases lt_or_gt_of_ne hab with h | h
  · rw [if_neg (not_lt.2 h.le), add_zero]
    obtain ⟨w, h0, hl, hf⟩ := h_fact0 v a b ha hb h
    obtain ⟨h1, h2⟩ := hf_case0 hk v w h0 hl a b h hf
    rw [h1, h2]
  · rw [if_pos h]
    obtain ⟨w, h0, hl, hf, hf'⟩ := h_fact1 v a b ha hb h
    have h1 := hf_case1 hk v w h0 hl a b h hf
    obtain ⟨h2, -⟩ := hf_case0 hk (v * swap a b) w h0 hl b a h hf'
    rw [h1, h2, hf_Zeq k a.val b.val h]
    have hq := hf_qq k b.val (a.val - b.val) (by have := a.is_le; have : b.val < a.val := h; omega)
    have e : b.val + (a.val - b.val) = a.val := by have : b.val < a.val := h; omega
    rw [e] at hq
    have hq0 : (qq k b.val a.val : ℚ) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hq
      have : cc k b.val ≠ 0 := by unfold cc; positivity
      exact this hq.symm
    rw [← hq]
    field_simp

section PFpart
open OMA.S_arxiv_2512_24346_c2
section chain
variable {V : Type} [Fintype V]

/-- with a positive stationary measure, a set closed under steps is closed under backward steps -/
theorem pf_closed (P : V → V → ℚ) (hP0 : ∀ w v, 0 ≤ P w v) (hP1 : ∀ w, ∑ v, P w v = 1)
    (ρ : V → ℚ) (hρ : ∀ v, 0 < ρ v) (hst : ∀ v, ρ v = ∑ w, ρ w * P w v)
    (T : V → Prop) (hT : ∀ w v, T w → 0 < P w v → T v) :
    ∀ w v, 0 < P w v → T v → T w := by
  classical
  intro w0 v0 hpos hv0
  by_contra hw0
  have h1 : ∑ v, (if T v then ρ v else 0) = ∑ w, ∑ v, (if T v then ρ w * P w v else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : T v
    · simp only [h, if_true]; exact hst v
    · simp [h]
  have h2 : ∀ w, (if T w then ρ w else 0) ≤ ∑ v, (if T v then ρ w * P w v else 0) := by
    intro w
    by_cases h : T w
    · simp only [h, if_true]
      have : ρ w = ∑ v, ρ w * P w v := by rw [← Finset.mul_sum, hP1, mul_one]
      refine le_of_eq (this.trans (Finset.sum_congr rfl fun v _ => ?_))
      by_cases hv : T v
      · simp [hv]
      · have : P w v = 0 := by
          by_contra hne
          exact hv (hT w v h (lt_of_le_of_ne (hP0 w v) (Ne.symm hne)))
        simp [hv, this]
    · simp only [h, if_false]
      refine Finset.sum_nonneg fun v _ => ?_
      split_ifs
      · exact mul_nonneg (hρ w).le (hP0 w v)
      · exact le_rfl
  have h3 : (if T w0 then ρ w0 else 0) < ∑ v, (if T v then ρ w0 * P w0 v else 0) := by
    simp only [hw0, if_false]
    refine Finset.sum_pos' (fun v _ => ?_) ⟨v0, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact mul_nonneg (hρ w0).le (hP0 w0 v)
      · exact le_rfl
    · simp only [hv0, if_true]; exact mul_pos (hρ w0) hpos
  have := Finset.sum_lt_sum (fun w (_ : w ∈ Finset.univ) => h2 w) ⟨w0, Finset.mem_univ _, h3⟩
  exact absurd h1 (ne_of_lt this)

/-- harmonic functions of an irreducible chain with a positive stationary measure are constant -/
theorem pf_const [Nonempty V] (P : V → V → ℚ) (hP0 : ∀ w v, 0 ≤ P w v) (hP1 : ∀ w, ∑ v, P w v = 1)
    (ρ : V → ℚ) (hρ : ∀ v, 0 < ρ v) (hst : ∀ v, ρ v = ∑ w, ρ w * P w v)
    (hirr : ∀ T : V → Prop, (∃ v, T v) → (∀ w v, 0 < P w v → (T w ↔ T v)) → ∀ v, T v)
    (h : V → ℚ) (hh : ∀ w, h w = ∑ v, P w v * h v) : ∃ c, ∀ v, h v = c := by
  obtain ⟨v0, hv0⟩ := Finite.exists_max h
  refine ⟨h v0, ?_⟩
  have hT : ∀ w v, h w = h v0 → 0 < P w v → h v = h v0 := by
    intro w v hw hp
    by_contra hne
    have hlt : h v < h v0 := lt_of_le_of_ne (hv0 v) hne
    have : ∑ u, P w u * h u < ∑ u, P w u * h v0 :=
      Finset.sum_lt_sum (fun u _ => mul_le_mul_of_nonneg_left (hv0 u) (hP0 w u))
        ⟨v, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hp⟩
    rw [← hh w, ← Finset.sum_mul, hP1, one_mul, hw] at this
    exact lt_irrefl _ this
  have hT' := pf_closed P hP0 hP1 ρ hρ hst (fun v => h v = h v0) (fun w v hw hp => hT w v hw hp)
  exact hirr (fun v => h v = h v0) ⟨v0, rfl⟩ (fun w v hp => ⟨fun hw => hT w v hw hp, fun hv => hT' w v hp hv⟩)

/-- stationary functions are proportional -/
theorem pf_stat [Nonempty V] (P : V → V → ℚ) (hP0 : ∀ w v, 0 ≤ P w v) (hP1 : ∀ w, ∑ v, P w v = 1)
    (ρ : V → ℚ) (hρ : ∀ v, 0 < ρ v) (hst : ∀ v, ρ v = ∑ w, ρ w * P w v)
    (hirr : ∀ T : V → Prop, (∃ v, T v) → (∀ w v, 0 < P w v → (T w ↔ T v)) → ∀ v, T v)
    (π : V → ℚ) (hπ : ∀ v, π v = ∑ w, π w * P w v) : ∃ c, ∀ v, π v = c * ρ v := by
  have hne : ∀ v, ρ v ≠ 0 := fun v => (hρ v).ne'
  obtain ⟨c, hc⟩ := pf_const (fun v w => ρ w * P w v / ρ v)
    (fun v w => div_nonneg (mul_nonneg (hρ w).le (hP0 w v)) (hρ v).le)
    (fun v => by rw [← Finset.sum_div, ← hst v, div_self (hne v)]) ρ hρ
    (fun w => by
      have : ∀ v, ρ v * (ρ w * P w v / ρ v) = ρ w * P w v := fun v => by field_simp [hne v]
      simp only [this]
      rw [← Finset.mul_sum, hP1, mul_one])
    (fun T hT h => hirr T hT (fun w v hp => (h v w (div_pos (mul_pos (hρ w) hp) (hρ v))).symm))
    (fun v => π v / ρ v)
    (fun v => by
      have : ∀ w, ρ w * P w v / ρ v * (π w / ρ w) = π w * P w v / ρ v := fun w => by
        field_simp [hne v, hne w]
      simp only [this]
      rw [← Finset.sum_div, ← hπ v])
  exact ⟨c, fun v => by rw [← hc v, div_mul_cancel₀ _ (hne v)]⟩
end chain

variable {k : ℕ}

theorem hooks_pos (k i : ℕ) : 0 < hooks k i :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem factor_pos (w : Arr k) (p : Fin (k + 1)) : 0 < factor w p := by
  unfold factor
  split_ifs
  · have := hooks_pos k (w p).val
    positivity
  · exact one_pos

theorem jump_jump (w : Arr k) (p : Fin (k + 1)) : jump (jump w p) p = w := by
  ext x; simp [jump]

theorem jump_p (w : Arr k) (p : Fin (k + 1)) : jump w p p = w (p - 1) := by simp [jump]
theorem jump_p1 (w : Arr k) (p : Fin (k + 1)) : jump w p (p - 1) = w p := by simp [jump]

/-- transition matrix -/
def tr (φ : Arr k → ℚ) (w v : Arr k) : ℚ := ∑ p, if jump w p = v then rate φ w p else 0

theorem rate_nonneg (φ : Arr k → ℚ) (hφ : ∀ w, 0 < φ w) (w : Arr k) (p : Fin (k + 1)) : 0 ≤ rate φ w p := by
  unfold rate
  split_ifs
  · exact div_nonneg (mul_nonneg (factor_pos w p).le (hφ _).le) (hφ _).le
  · exact le_rfl

theorem tr_nonneg (φ : Arr k → ℚ) (hφ : ∀ w, 0 < φ w) (w v : Arr k) : 0 ≤ tr φ w v :=
  Finset.sum_nonneg fun p _ => by
    split_ifs
    · exact rate_nonneg φ hφ w p
    · exact le_rfl

theorem tr_sum (φ : Arr k → ℚ) (g : Arr k → ℚ) (w : Arr k) :
    ∑ v, tr φ w v * g v = ∑ p, rate φ w p * g (jump w p) := by
  unfold tr
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp

theorem tr_pos (φ : Arr k → ℚ) (hφ : ∀ w, 0 < φ w) (w : Arr k) (p : Fin (k + 1)) (h : w p < w (p - 1)) :
    0 < tr φ w (jump w p) := by
  unfold tr
  refine Finset.sum_pos' (fun q _ => ?_) ⟨p, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact rate_nonneg φ hφ w q
    · exact le_rfl
  · simp only [if_true]
    unfold rate
    rw [if_pos h]
    exact div_pos (mul_pos (factor_pos w p) (hφ _)) (hφ _)

theorem harm_ratio (φ : Arr k → ℚ) (hφ : ∀ w, 0 < φ w) (ψ : Arr k → ℚ)
    (hψ : ∀ w, ψ w = ∑ p, if w p < w (p - 1) then factor w p * ψ (jump w p) else 0) (w : Arr k) :
    ψ w / φ w = ∑ v, tr φ w v * (ψ v / φ v) := by
  rw [tr_sum φ (fun v => ψ v / φ v), hψ w, Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold rate
  have h1 := (hφ w).ne'
  have h2 := (hφ (jump w p)).ne'
  split_ifs
  · field_simp
  · simp

/-- reversal of an arrangement -/
def rv (w : Arr k) : Arr k := (Fin.revPerm).trans w

theorem rv_apply (w : Arr k) (p : Fin (k + 1)) : rv w p = w (Fin.rev p) := rfl

theorem rev_sub (p : Fin (k + 1)) : Fin.rev (p - 1) = Fin.rev p + 1 := by
  rw [← Fin.last_sub, ← Fin.last_sub]; abel

theorem irr (hk : 1 ≤ k) (φ : Arr k → ℚ) (hφ : ∀ w, 0 < φ w) (T : Arr k → Prop) (hT : ∃ v, T v)
    (h : ∀ w v, 0 < tr φ w v → (T w ↔ T v)) : ∀ v, T v := by
  have hne : ∀ p : Fin (k + 1), p - 1 ≠ p := by
    intro p hp
    have h1 : (1 : Fin (k + 1)) = 0 := by
      have := congrArg (fun x => p - x) hp
      simpa using this
    have := congrArg Fin.val h1
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp at this
  have hj : ∀ w p, T w ↔ T (jump w p) := by
    intro w p
    rcases lt_trichotomy (w p) (w (p - 1)) with hlt | heq | hgt
    · exact h _ _ (tr_pos φ hφ w p hlt)
    · exact absurd (w.injective heq).symm (hne p)
    · have := h _ _ (tr_pos φ hφ (jump w p) p (by rw [jump_p, jump_p1]; exact hgt))
      rw [jump_jump] at this
      exact this.symm
  obtain ⟨v0, hv0⟩ := hT
  have key : ∀ g : Equiv.Perm (Fin (k + 1)), ∀ w, T w → T (w * g) := by
    intro g
    have hg : g ∈ Submonoid.closure (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hg using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro w hw
      have := (hj w i.succ).1 hw
      have he : i.succ - 1 = i.castSucc := by
        rw [← Fin.coeSucc_eq_succ]; exact add_sub_cancel_right _ _
      unfold jump at this
      rw [he] at this
      exact this
    | one => intro w hw; simpa using hw
    | mul x y _ _ hx hy => intro w hw; rw [← mul_assoc]; exact hy _ (hx _ hw)
  intro v
  have := key (v0⁻¹ * v) v0 hv0
  simpa using this

theorem jump_rv (v : Arr k) (p : Fin (k + 1)) : jump (rv v) (Fin.rev p + 1) = rv (jump v p) := by
  have h := rev_sub p
  ext x
  have hx : swap (Fin.rev p) (Fin.rev p + 1) x = Fin.rev (swap p (p - 1) (Fin.rev x)) := by
    rw [← h]
    rcases eq_or_ne x (Fin.rev p) with rfl | h1
    · simp
    · rcases eq_or_ne x (Fin.rev (p - 1)) with rfl | h2
      · simp
      · rw [swap_apply_of_ne_of_ne h1 h2, swap_apply_of_ne_of_ne, Fin.rev_rev]
        · intro h3; exact h1 (by rw [← h3, Fin.rev_rev])
        · intro h3; exact h2 (by rw [← h3, Fin.rev_rev])
  simp only [jump, rv, Equiv.trans_apply, Fin.revPerm_apply, add_sub_cancel_right]
  rw [hx, Fin.rev_rev, swap_comm]

/-- ρ(w) = φ(w) φ(rev w) is stationary -/
theorem rho_stat (φ : Arr k → ℚ) (hd : IsDimension φ) (v : Arr k) :
    φ v * φ (rv v) = ∑ w, φ w * φ (rv w) * tr φ w v := by
  obtain ⟨hφ, -, hh⟩ := hd
  have h1 : ∑ w, φ w * φ (rv w) * tr φ w v =
      ∑ p, φ (jump v p) * φ (rv (jump v p)) * rate φ (jump v p) p := by
    unfold tr
    simp only [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    have : ∀ w : Arr k, (jump w p = v) ↔ (w = jump v p) := fun w =>
      ⟨fun h => by rw [← h, jump_jump], fun h => by rw [h, jump_jump]⟩
    simp [this]
  rw [h1, hh (rv v), Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Fin.revPerm.trans (Equiv.addRight 1)) _ _ fun p => ?_
  have hq : (Fin.revPerm.trans (Equiv.addRight 1)) p = Fin.rev p + 1 := by simp
  have e1 : rv v (Fin.rev p + 1) = v (p - 1) := by
    rw [rv_apply, ← rev_sub, Fin.rev_rev]
  have e2 : rv v (Fin.rev p + 1 - 1) = v p := by
    rw [rv_apply, add_sub_cancel_right, Fin.rev_rev]
  rw [hq]
  unfold rate factor
  rw [e1, e2, jump_rv, jump_p, jump_p1, jump_jump]
  have hne := (hφ (jump v p)).ne'
  by_cases h : v (p - 1) < v p
  · rw [if_pos h, if_pos h]
    field_simp
  · rw [if_neg h, if_neg h]; simp

theorem tr_one (φ : Arr k → ℚ) (hd : IsDimension φ) (w : Arr k) : ∑ v, tr φ w v = 1 := by
  have h := harm_ratio φ hd.1 φ hd.2.2 w
  have e : ∀ v, φ v / φ v = 1 := fun v => div_self (hd.1 v).ne'
  simp only [e, mul_one] at h
  exact h.symm

/-- main structural result: π is determined by any nonzero harmonic function -/
theorem pf_main (hk : 1 ≤ k) (φ π : Arr k → ℚ) (hd : IsDimension φ) (hs : IsStationary φ π)
    (ψ : Arr k → ℚ)
    (hψ : ∀ w, ψ w = ∑ p, if w p < w (p - 1) then factor w p * ψ (jump w p) else 0) :
    ∀ w, π w * ∑ v, ψ v * ψ (rv v) = ((k : ℚ) + 1) * (ψ w * ψ (rv w)) := by
  have hφ := hd.1
  have hρ : ∀ v, 0 < φ v * φ (rv v) := fun v => mul_pos (hφ v) (hφ _)
  have hir := irr hk φ hφ
  obtain ⟨c, hc⟩ := pf_const (tr φ) (tr_nonneg φ hφ) (tr_one φ hd) (fun v => φ v * φ (rv v)) hρ
    (rho_stat φ hd) hir (fun v => ψ v / φ v) (harm_ratio φ hφ ψ hψ)
  obtain ⟨C, hC⟩ := pf_stat (tr φ) (tr_nonneg φ hφ) (tr_one φ hd) (fun v => φ v * φ (rv v)) hρ
    (rho_stat φ hd) hir π (fun v => by
      rw [hs.2.2.2 v]
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold tr
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_ite, mul_zero])
  have hψ' : ∀ v, ψ v = c * φ v := fun v => by
    rw [← hc v, div_mul_cancel₀ _ (hφ v).ne']
  have hsum := hs.2.2.1
  simp only [hC] at hsum
  rw [← Finset.mul_sum] at hsum
  intro w
  have e : ∀ v, ψ v * ψ (rv v) = c ^ 2 * (φ v * φ (rv v)) := fun v => by
    rw [hψ' v, hψ' (rv v)]; ring
  simp only [e]
  rw [← Finset.mul_sum, hC w, ← hsum]
  ring

end PFpart

/-! ### from the harmonic equation to the stationary distribution -/
open OMA.S_arxiv_2512_24346_c2

/-- hook products in closed form -/
theorem mn_hooks (k j : ℕ) :
    (∏ a ∈ Finset.range (j + 1), a.factorial) * hooks k j = ∏ a ∈ Finset.range (j + 1), (a + (k - j)).factorial := by
  unfold hooks
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [← Nat.factorial_mul_ascFactorial, Nat.ascFactorial_eq_prod_range]
  congr 1
  exact Finset.prod_congr rfl fun b _ => by ring

/-- shifted hook product -/
noncomputable def mn_H (k m : ℕ) : ℚ := if m = 0 then 1 else (hooks k (m - 1) : ℚ)

theorem mn_H_succ (k j : ℕ) (hj : j ≤ k) : mn_H k (j + 1) = mn_H k j * cc k j := by
  have hP : ∀ n : ℕ, ((∏ a ∈ Finset.range n, a.factorial : ℕ) : ℚ) ≠ 0 := fun n => by
    have : 0 < ∏ a ∈ Finset.range n, a.factorial := Finset.prod_pos fun _ _ => Nat.factorial_pos _
    exact_mod_cast this.ne'
  have hf : (j.factorial : ℚ) ≠ 0 := by positivity
  have h1 := mn_hooks k j
  rw [Finset.prod_range_succ' (fun a => (a + (k - j)).factorial)] at h1
  simp only [zero_add] at h1
  rw [Finset.prod_range_succ] at h1
  have h2 : ((∏ a ∈ Finset.range j, a.factorial : ℕ) : ℚ) * mn_H k j = ((∏ a ∈ Finset.range j, (a + 1 + (k - j)).factorial : ℕ) : ℚ) := by
    unfold mn_H
    split_ifs with h0
    · subst h0; simp
    · have h3 := mn_hooks k (j - 1)
      have e1 : j - 1 + 1 = j := by omega
      rw [e1] at h3
      have e2 : ∀ a, a + (k - (j - 1)) = a + 1 + (k - j) := fun a => by omega
      simp only [e2] at h3
      exact_mod_cast h3
  have h1' : ((∏ a ∈ Finset.range j, a.factorial : ℕ) : ℚ) * (j.factorial : ℚ) * (hooks k j : ℚ) =
      ((∏ a ∈ Finset.range j, (a + 1 + (k - j)).factorial : ℕ) : ℚ) * ((k - j).factorial : ℚ) := by exact_mod_cast h1
  rw [← h2] at h1'
  have h4 : (j.factorial : ℚ) * (hooks k j : ℚ) = mn_H k j * ((k - j).factorial : ℚ) := by
    apply mul_left_cancel₀ (hP j); linear_combination h1'
  have h5 : mn_H k (j + 1) = (hooks k j : ℚ) := by simp [mn_H]
  rw [h5]
  unfold cc
  field_simp
  linear_combination h4

theorem mn_H_qq (k x y : ℕ) (hxy : x < y) (hy : y ≤ k) :
    mn_H k (x + 1) * mn_H k y = (qq k x y : ℚ) * (mn_H k x * mn_H k (y + 1)) := by
  rw [mn_H_succ k x (by omega), mn_H_succ k y hy]
  have hq := hf_qq k x (y - x) (by omega)
  rw [show x + (y - x) = y by omega] at hq
  rw [← hq]; ring

theorem mn_qq_symm (k x y : ℕ) (hxy : x ≤ y) (hy : y ≤ k) : qq k (k - y) (k - x) = qq k x y := by
  unfold qq
  refine Finset.prod_bij' (fun i _ => k - 1 - i) (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
  · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
  · intro i hi; rw [Finset.mem_Ico] at hi; omega
  · intro i hi; rw [Finset.mem_Ico] at hi; omega
  · intro i hi
    rw [Finset.mem_Ico] at hi
    have e1 : k - 1 - i + 1 = k - i := by omega
    have e2 : k - (k - 1 - i) = i + 1 := by omega
    rw [e1, e2]; ring

variable {k : ℕ}

/-- product of the hook products over the descents -/
noncomputable def mn_N (w : Arr k) : ℚ :=
  ∏ i : Fin k, if w⁻¹ i.succ < w⁻¹ i.castSucc then (hooks k i.val : ℚ) else 1

/-- the harmonic function -/
noncomputable def mn_psi (w : Arr k) : ℚ := D ℚ (w⁻¹ * Fin.revPerm) / mn_N w

theorem mn_hooks_pos (k i : ℕ) : (0 : ℚ) < hooks k i := by exact_mod_cast hooks_pos k i

theorem mn_N_pos (w : Arr k) : 0 < mn_N w :=
  Finset.prod_pos fun i _ => by
    split_ifs
    · exact mn_hooks_pos _ _
    · exact one_pos

theorem mn_single (f : ℕ → ℚ) (m : ℕ) : (∏ i : Fin k, if i.val = m then f i.val else 1) = if m < k then f m else 1 := by
  split_ifs with h
  · rw [Finset.prod_eq_single (⟨m, h⟩ : Fin k)]
    · simp
    · intro b _ hb; rw [if_neg]; intro h'; exact hb (Fin.ext h')
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [if_neg]; intro h'; omega

theorem mn_jump_inv (w : Arr k) (p : Fin (k + 1)) (x : Fin (k + 1)) : (jump w p)⁻¹ x = swap (p - 1) p (w⁻¹ x) := by
  have : jump w p = w * swap (p - 1) p := rfl
  rw [this, mul_inv_rev, Perm.mul_apply, swap_inv]

theorem mn_single' (f : ℕ → ℚ) (m : ℕ) (hm : m ≤ k) :
    (∏ i : Fin k, if i.val + 1 = m then f i.val else 1) = if m = 0 then 1 else f (m - 1) := by
  split_ifs with h
  · refine Finset.prod_eq_one fun i _ => ?_
    rw [if_neg]; omega
  · have h1 := mn_single (k := k) f (m - 1)
    rw [if_pos (by omega)] at h1
    rw [← h1]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : i.val + 1 = m ↔ i.val = m - 1 := by omega
    simp only [this]

theorem mn_aux1 (h : ℚ) (i X Y q c s : ℕ) (hXY : X < Y) (e1 : c = q + 1 ↔ i = X) (e2 : s = q + 1 ↔ i + 1 = X)
    (e3 : c = q ↔ i = Y) (e4 : s = q ↔ i + 1 = Y) (hcs : c ≠ s) :
    (if s < c then h else 1) =
      (if (if s = q then q + 1 else if s = q + 1 then q else s) < (if c = q then q + 1 else if c = q + 1 then q else c)
        then h else 1) * (if i = X then (if Y = X + 1 then h else 1) else 1) := by
  by_cases h1 : i = X ∧ Y = X + 1
  · obtain ⟨rfl, rfl⟩ := h1
    have hc := e1.2 rfl
    have hs := e4.2 rfl
    subst hc hs
    simp
  · have h2 : (if i = X then (if Y = X + 1 then h else 1) else 1) = 1 := by
      by_cases h3 : i = X
      · rw [if_pos h3, if_neg fun h4 => h1 ⟨h3, h4⟩]
      · rw [if_neg h3]
    have h3 : (if s = q then q + 1 else if s = q + 1 then q else s) < (if c = q then q + 1 else if c = q + 1 then q else c)
        ↔ s < c := by
      rcases eq_or_ne s q with s1 | s1
      · rw [if_pos s1, if_neg (by omega), if_neg (by omega)]; omega
      · rw [if_neg s1]
        rcases eq_or_ne s (q + 1) with s2 | s2
        · rw [if_pos s2, if_neg (by omega), if_neg (by omega)]; omega
        · rw [if_neg s2]
          rcases eq_or_ne c q with c1 | c1
          · rw [if_pos c1]; omega
          · rw [if_neg c1]
            rcases eq_or_ne c (q + 1) with c2 | c2
            · rw [if_pos c2]; omega
            · rw [if_neg c2]
    rw [h2, mul_one]
    simp only [h3]

theorem mn_aux2 (h : ℚ) (k i X Y c s : ℕ) (hk : 1 ≤ k) (hXY : X < Y) (e1 : c = 0 ↔ i = X) (e2 : s = 0 ↔ i + 1 = X)
    (e3 : c = k ↔ i = Y) (e4 : s = k ↔ i + 1 = Y) (hcs : c ≠ s) (hc : c ≤ k) (hs : s ≤ k) :
    (if (if s = k then 0 else if s = 0 then k else s) < (if c = k then 0 else if c = 0 then k else c)
        then h else 1) * (if i + 1 = X then h else 1) * (if i = Y then h else 1) *
        (if i = X then (if Y = X + 1 then h else 1) else 1) =
      (if s < c then h else 1) * (if i = X then h else 1) * (if i + 1 = Y then h else 1) := by
  rcases eq_or_ne c 0 with c0 | c0
  · have a1 := e1.1 c0
    rw [if_neg (show ¬ i + 1 = X by omega), if_neg (show ¬ i = Y by omega), if_neg (show ¬ c = k by omega), if_pos c0,
      if_pos a1, if_pos a1, if_neg (show ¬ s < c by omega)]
    rcases eq_or_ne s k with sk | sk
    · have a2 := e4.1 sk
      rw [if_pos sk, if_pos (show Y = X + 1 by omega), if_pos a2, if_pos (show 0 < k by omega)]; ring
    · have a2 := mt e4.2 sk
      rw [if_neg sk, if_neg (show ¬ Y = X + 1 by omega), if_neg a2, if_neg (show ¬ s = 0 by omega),
        if_pos (show s < k by omega)]; ring
  · have a1 := mt e1.2 c0
    rw [if_neg a1, if_neg a1]
    rcases eq_or_ne c k with ck | ck
    · have a2 := e3.1 ck
      rw [if_neg (show ¬ i + 1 = X by omega), if_pos a2, if_pos ck, if_neg (Nat.not_lt_zero _),
        if_neg (show ¬ i + 1 = Y by omega), if_pos (show s < c by omega)]; ring
    · have a2 := mt e3.2 ck
      rw [if_neg a2, if_neg ck, if_neg c0]
      rcases eq_or_ne s 0 with s0 | s0
      · have a3 := e2.1 s0
        rw [if_pos a3, if_neg (show ¬ s = k by omega), if_pos s0, if_neg (show ¬ k < c by omega),
          if_pos (show s < c by omega), if_neg (show ¬ i + 1 = Y by omega)]; ring
      · have a3 := mt e2.2 s0
        rw [if_neg a3, if_neg s0]
        rcases eq_or_ne s k with sk | sk
        · rw [if_pos sk, if_pos (e4.1 sk), if_pos (show 0 < c by omega), if_neg (show ¬ s < c by omega)]; ring
        · rw [if_neg sk, if_neg (mt e4.2 sk)]; ring

theorem mn_swap_val (a b z : Fin (k + 1)) :
    (swap a b z).val = if z.val = a.val then b.val else if z.val = b.val then a.val else z.val := by
  simp only [swap_apply_def, Fin.ext_iff]
  split_ifs <;> rfl

theorem mn_pos (w : Arr k) (x p : Fin (k + 1)) : (w⁻¹ x).val = p.val ↔ x.val = (w p).val := by
  rw [← Fin.ext_iff, ← Fin.ext_iff, Perm.inv_eq_iff_eq]

theorem mn_ne (w : Arr k) (i : Fin k) : (w⁻¹ i.castSucc).val ≠ (w⁻¹ i.succ).val := fun h =>
  (Fin.castSucc_lt_succ).ne ((w⁻¹).injective (Fin.ext h))

theorem mn_N_int (w : Arr k) (q : Fin k) (h : w q.succ < w q.castSucc) :
    factor w q.succ * mn_N w = mn_N (jump w q.succ) := by
  have hq : q.succ - 1 = q.castSucc := by
    rw [← Fin.coeSucc_eq_succ]; exact add_sub_cancel_right _ _
  have hX : (w q.succ).val < k := lt_of_lt_of_le (Fin.lt_def.1 h) (w q.castSucc).is_le
  have key : mn_N w = mn_N (jump w q.succ) *
      ∏ i : Fin k, if i.val = (w q.succ).val then (if (w q.castSucc).val = (w q.succ).val + 1 then (hooks k i.val : ℚ) else 1) else 1 := by
    unfold mn_N
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [mn_jump_inv, hq, Fin.lt_def, mn_swap_val]
    have e1 := mn_pos w i.castSucc q.succ
    have e2 := mn_pos w i.succ q.succ
    have e3 := mn_pos w i.castSucc q.castSucc
    have e4 := mn_pos w i.succ q.castSucc
    simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2 e3 e4 ⊢
    exact mn_aux1 _ i.val _ _ q.val _ _ h e1 e2 e3 e4 (mn_ne w i)
  rw [mn_single (fun n => if (w q.castSucc).val = (w q.succ).val + 1 then (hooks k n : ℚ) else 1), if_pos hX] at key
  rw [key]
  unfold factor
  rw [hq]
  split_ifs
  · have := (mn_hooks_pos k (w q.succ).val).ne'
    field_simp
  · ring

theorem mn_N_rot (hk : 1 ≤ k) (w : Arr k) (h : w 0 < w (Fin.last k)) :
    factor w 0 * mn_N w = (qq k (w 0).val (w (Fin.last k)).val : ℚ)⁻¹ * mn_N (jump w 0) := by
  have hl : (0 : Fin (k + 1)) - 1 = Fin.last k := by
    rw [sub_eq_iff_eq_add, Fin.last_add_one]
  have hY := (w (Fin.last k)).is_le
  have hXY : (w 0).val < (w (Fin.last k)).val := h
  have key : mn_N (jump w 0) * mn_H k (w 0).val * mn_H k ((w (Fin.last k)).val + 1) *
      (if (w (Fin.last k)).val = (w 0).val + 1 then (hooks k (w 0).val : ℚ) else 1) =
      mn_N w * mn_H k ((w 0).val + 1) * mn_H k (w (Fin.last k)).val := by
    have hA := mn_single' (k := k) (fun n => (hooks k n : ℚ)) (w 0).val (by omega)
    have hA' := mn_single' (k := k) (fun n => (hooks k n : ℚ)) (w (Fin.last k)).val hY
    have hB := mn_single (k := k) (fun n => (hooks k n : ℚ)) (w (Fin.last k)).val
    have hB' := mn_single (k := k) (fun n => (hooks k n : ℚ)) (w 0).val
    have hC := mn_single (k := k) (fun n => if (w (Fin.last k)).val = (w 0).val + 1 then (hooks k n : ℚ) else 1) (w 0).val
    have hkk : hooks k k = 1 := by simp [hooks]
    have hB2 : mn_H k ((w (Fin.last k)).val + 1) = if (w (Fin.last k)).val < k then (hooks k (w (Fin.last k)).val : ℚ) else 1 := by
      unfold mn_H
      rw [if_neg (by omega), Nat.add_sub_cancel]
      split_ifs with h1
      · rfl
      · have : (w (Fin.last k)).val = k := by omega
        rw [this, hkk, Nat.cast_one]
    have hB3 : mn_H k ((w 0).val + 1) = if (w 0).val < k then (hooks k (w 0).val : ℚ) else 1 := by
      unfold mn_H
      rw [if_neg (by omega), Nat.add_sub_cancel, if_pos (by omega)]
    rw [if_pos (by omega)] at hC
    rw [hB2, hB3, ← hB, ← hB', ← hC]
    unfold mn_H
    rw [← hA, ← hA']
    unfold mn_N
    simp only [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [mn_jump_inv, hl, Fin.lt_def, mn_swap_val]
    have e1 := mn_pos w i.castSucc 0
    have e2 := mn_pos w i.succ 0
    have e3 := mn_pos w i.castSucc (Fin.last k)
    have e4 := mn_pos w i.succ (Fin.last k)
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last] at e1 e2 e3 e4 ⊢
    exact mn_aux2 _ k i.val _ _ _ _ hk h e1 e2 e3 e4 (mn_ne w i) (Fin.is_le _) (Fin.is_le _)
  have hpos : ∀ m, 0 < mn_H k m := fun m => by
    unfold mn_H; split_ifs
    · exact one_pos
    · exact mn_hooks_pos _ _
  have hH := mn_H_qq k _ _ hXY hY
  have hq0 : (qq k (w 0).val (w (Fin.last k)).val : ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hH
    exact (mul_pos (hpos _) (hpos _)).ne' hH
  have k2 : mn_N (jump w 0) * (if (w (Fin.last k)).val = (w 0).val + 1 then (hooks k (w 0).val : ℚ) else 1) =
      mn_N w * (qq k (w 0).val (w (Fin.last k)).val : ℚ) := by
    apply mul_left_cancel₀ (mul_pos (hpos (w 0).val) (hpos ((w (Fin.last k)).val + 1))).ne'
    linear_combination key + mn_N w * hH
  have k3 : factor w 0 * (if (w (Fin.last k)).val = (w 0).val + 1 then (hooks k (w 0).val : ℚ) else 1) = 1 := by
    unfold factor
    rw [hl]
    split_ifs
    · exact one_div_mul_cancel (mn_hooks_pos k (w 0).val).ne'
    · ring
  rw [eq_inv_mul_iff_mul_eq₀ hq0]
  linear_combination (- factor w 0) * k2 + mn_N (jump w 0) * k3

theorem mn_harm (hk : 1 ≤ k) (w : Arr k) :
    mn_psi w = ∑ p, if w p < w (p - 1) then factor w p * mn_psi (jump w p) else 0 := by
  have hv : ∀ x, (w⁻¹ * Fin.revPerm : Perm (Fin (k + 1)))⁻¹ x = Fin.rev (w x) := fun x => by
    rw [mul_inv_rev, inv_inv, Perm.mul_apply]; rfl
  have hj : ∀ p, (jump w p)⁻¹ * Fin.revPerm = swap (p - 1) p * (w⁻¹ * Fin.revPerm) := fun p => by
    have : jump w p = w * swap (p - 1) p := rfl
    rw [this, mul_inv_rev, swap_inv, mul_assoc]
  have hl : (0 : Fin (k + 1)) - 1 = Fin.last k := by
    rw [sub_eq_iff_eq_add, Fin.last_add_one]
  have hN := (mn_N_pos w).ne'
  have H := harmonic k hk (w⁻¹ * Fin.revPerm)
  simp only [hv, Fin.rev_lt_rev] at H
  rw [Fin.sum_univ_succ, hl]
  unfold mn_psi
  rw [H, add_div, add_comm, Finset.sum_div]
  congr 1
  · split_ifs with h
    · rw [hj, hl, swap_comm (Fin.last k) 0]
      have h1 := mn_N_rot hk w h
      have h2 := (mn_N_pos (jump w 0)).ne'
      have e : qq k (Fin.rev (w (Fin.last k))).val (Fin.rev (w 0)).val = qq k (w 0).val (w (Fin.last k)).val := by
        rw [Fin.val_rev, Fin.val_rev, ← mn_qq_symm k _ _ (Fin.le_def.1 h.le) (w (Fin.last k)).is_le]
        congr 1 <;> omega
      rw [e, mul_div_assoc', div_eq_div_iff hN h2]
      linear_combination (- D ℚ (swap 0 (Fin.last k) * (w⁻¹ * Fin.revPerm))) * h1
    · simp
  · refine Finset.sum_congr rfl fun q _ => ?_
    have hq : q.succ - 1 = q.castSucc := by
      rw [← Fin.coeSucc_eq_succ]; exact add_sub_cancel_right _ _
    rw [hq]
    split_ifs with h
    · rw [hj, hq]
      have h1 := mn_N_int w q h
      have h2 := (mn_N_pos (jump w q.succ)).ne'
      rw [mul_div_assoc', div_eq_div_iff hN h2]
      linear_combination (- D ℚ (swap q.castSucc q.succ * (w⁻¹ * Fin.revPerm))) * h1
    · simp

theorem mn_rv_inv (w : Arr k) (x : Fin (k + 1)) : (rv w)⁻¹ x = Fin.rev (w⁻¹ x) := by
  have : rv w = w * Fin.revPerm := rfl
  rw [this, mul_inv_rev, Perm.mul_apply]; rfl

theorem mn_N_rv (w : Arr k) : mn_N w * mn_N (rv w) = ∏ i : Fin k, (hooks k i.val : ℚ) := by
  unfold mn_N
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [mn_rv_inv, Fin.rev_lt_rev]
  have hne : w⁻¹ i.succ ≠ w⁻¹ i.castSucc := fun h => (Fin.castSucc_lt_succ).ne' ((w⁻¹).injective h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [if_pos h, if_neg (not_lt.2 h.le), mul_one]
  · rw [if_neg (not_lt.2 h.le), if_pos h, one_mul]

theorem mn_D_cast (v : Perm (Fin (k + 1))) : D ℚ v = ((D ℤ v : ℤ) : ℚ) := by
  have hE : ∀ j, (E k j ℤ).map (Int.castRingHom ℚ) = E k j ℚ := fun j => by
    unfold E
    rw [Polynomial.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
    congr 2
  have hX : map (Int.castRingHom ℚ) (XX k ℤ) = XX k ℚ := by
    unfold XX
    rw [map_prod]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← hE, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map, map_X]
    congr 1
    ext; simp
  unfold D
  rw [← hX, ← ddv_map, constantCoeff_map]
  rfl

theorem mn_psi_mul (w : Arr k) : mn_psi w * mn_psi (rv w) =
    ((D ℤ (w⁻¹ * Fin.revPerm) * D ℤ (Fin.revPerm * (w⁻¹ * Fin.revPerm)) : ℤ) : ℚ) / ∏ i : Fin k, (hooks k i.val : ℚ) := by
  have e : (rv w)⁻¹ * Fin.revPerm = Fin.revPerm * (w⁻¹ * Fin.revPerm) := by
    ext x
    rw [Perm.mul_apply, mn_rv_inv]; rfl
  unfold mn_psi
  rw [e, div_mul_div_comm, mn_N_rv, mn_D_cast, mn_D_cast, Int.cast_mul]
end KP

open OMA.S_arxiv_2512_24346_c2
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24346_c2.main := by
  intro k hk φ π hd hs w
  have h := KP.pf_main hk φ π hd hs KP.mn_psi (KP.mn_harm hk) w
  simp only [KP.mn_psi_mul] at h
  have hH : (∏ i : Fin k, (hooks k i.val : ℚ)) ≠ 0 := (Finset.prod_pos fun i _ => KP.mn_hooks_pos _ _).ne'
  have hsum : ∑ v : Arr k, ((KP.D ℤ (v⁻¹ * Fin.revPerm) * KP.D ℤ (Fin.revPerm * (v⁻¹ * Fin.revPerm)) : ℤ) : ℚ) =
      (((∏ i ∈ Finset.range (k + 1), i.factorial) * ∏ j ∈ Finset.Icc 1 k, j.centralBinom : ℕ) : ℚ) := by
    have h1 := KP.norm_sum k
    rw [← ((Equiv.inv (Equiv.Perm (Fin (k + 1)))).trans (Equiv.mulRight Fin.revPerm)).sum_comp] at h1
    have h2 := congrArg (fun z : ℤ => (z : ℚ)) h1
    simp only [Int.cast_sum, Int.cast_natCast] at h2
    exact h2
  obtain ⟨A, hA⟩ := KP.integrality k (w⁻¹ * Fin.revPerm)
  rw [← Finset.sum_div, hsum, hA] at h
  have hF : ((∏ i ∈ Finset.range (k + 1), i.factorial : ℕ) : ℚ) ≠ 0 := by
    have : 0 < ∏ i ∈ Finset.range (k + 1), i.factorial := Finset.prod_pos fun _ _ => Nat.factorial_pos _
    exact_mod_cast this.ne'
  have hC : ((∏ j ∈ Finset.Icc 1 k, j.centralBinom : ℕ) : ℚ) ≠ 0 := by
    have : 0 < ∏ j ∈ Finset.Icc 1 k, j.centralBinom := Finset.prod_pos fun _ _ => Nat.centralBinom_pos _
    exact_mod_cast this.ne'
  refine ⟨((k : ℤ) + 1) * A, ?_⟩
  rw [eq_div_iff hC]
  rw [mul_div_assoc', mul_div_assoc', div_left_inj' hH] at h
  rw [Nat.cast_mul, Int.cast_mul, Int.cast_natCast] at h
  apply mul_left_cancel₀ hF
  push_cast at h ⊢
  linear_combination h
