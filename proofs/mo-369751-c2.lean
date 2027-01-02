import OMAStatements.S_mo_369751_c2

open OMA.S_mo_369751_c2

namespace OMA.P_mo_369751_c2

lemma divisor_ne_zero {a n : ℕ} (hn : n ≠ 0) (h : a ∣ n) : a ≠ 0 := by
  rintro rfl
  exact hn (zero_dvd_iff.mp h)

lemma gcd_ne_zero_left {a b : ℕ} (ha : a ≠ 0) : a.gcd b ≠ 0 :=
  (Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)).ne'

lemma unitary_iff {n a : ℕ} (hn : n ≠ 0) (ha : a ≠ 0) :
    IsUnitaryDiv n a ↔ ∀ p, a.factorization p = 0 ∨ a.factorization p = n.factorization p := by
  have quotient (hd : a ∣ n) : n / a ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero ha)).ne'
  constructor
  · intro h p
    have hg := congrArg (fun x : ℕ => x.factorization p) h.2.gcd_eq_one
    have hl := (Nat.factorization_le_iff_dvd ha hn).mpr h.1 p
    simp only [Nat.factorization_gcd ha (quotient h.1), Nat.factorization_div h.1,
      Finsupp.inf_apply, Finsupp.tsub_apply, Nat.factorization_one, Finsupp.zero_apply] at hg
    omega
  · intro h
    have hd : a ∣ n := (Nat.factorization_le_iff_dvd ha hn).mp (fun p => by
      rcases h p with hp | hp <;> simp [hp])
    refine ⟨hd, ?_⟩
    change a.gcd (n / a) = 1
    apply Nat.eq_of_factorization_eq (gcd_ne_zero_left ha) one_ne_zero
    intro p
    simp only [Nat.factorization_gcd ha (quotient hd), Nat.factorization_div hd,
      Finsupp.inf_apply, Finsupp.tsub_apply, Nat.factorization_one, Finsupp.zero_apply]
    rcases h p with hp | hp <;> simp [hp]

lemma add_eq {a b : ℕ} (ha : a ≠ 0) : uAdd a b = a.lcm b / a.gcd b := by
  unfold uAdd
  rw [← Nat.gcd_mul_lcm a b, pow_two]
  exact Nat.mul_div_mul_left _ _ (Nat.pos_of_ne_zero (gcd_ne_zero_left ha))

lemma gcd_dvd_lcm (a b : ℕ) : a.gcd b ∣ a.lcm b :=
  (Nat.gcd_dvd_left a b).trans (Nat.dvd_lcm_left a b)

lemma add_ne_zero {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : uAdd a b ≠ 0 := by
  rw [add_eq ha]
  exact (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha hb))
    (gcd_dvd_lcm a b)) (Nat.pos_of_ne_zero (gcd_ne_zero_left ha))).ne'

lemma add_factor {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (uAdd a b).factorization p =
      max (a.factorization p) (b.factorization p) -
      min (a.factorization p) (b.factorization p) := by
  rw [add_eq ha, Nat.factorization_div (gcd_dvd_lcm a b),
    Nat.factorization_lcm ha hb, Nat.factorization_gcd ha hb]
  rfl

lemma mul_factor {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a.gcd b).factorization p = min (a.factorization p) (b.factorization p) := by
  rw [Nat.factorization_gcd ha hb]
  rfl

end OMA.P_mo_369751_c2

open OMA.P_mo_369751_c2

theorem OMA.solution : type_of% @OMA.S_mo_369751_c2.main := by
  intro n hn
  have hn0 := hn.ne'
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b ha hb
    have ha0 := divisor_ne_zero hn0 ha.1
    have hb0 := divisor_ne_zero hn0 hb.1
    have hpa := (unitary_iff hn0 ha0).mp ha
    have hpb := (unitary_iff hn0 hb0).mp hb
    refine ⟨(unitary_iff hn0 (add_ne_zero ha0 hb0)).mpr ?_,
      (unitary_iff hn0 (gcd_ne_zero_left ha0)).mpr ?_, add_eq ha0⟩
    · intro p
      rw [add_factor ha0 hb0]
      rcases hpa p with hx | hx <;> rcases hpb p with hy | hy <;> simp [hx, hy]
    · intro p
      rw [mul_factor ha0 hb0]
      rcases hpa p with hx | hx <;> rcases hpb p with hy | hy <;> simp [hx, hy]
  · simp [IsUnitaryDiv]
  · simp [IsUnitaryDiv, Nat.div_self hn]
  · intro a b c ha hb hc
    have ha0 := divisor_ne_zero hn0 ha.1
    have hb0 := divisor_ne_zero hn0 hb.1
    have hc0 := divisor_ne_zero hn0 hc.1
    have hpa := (unitary_iff hn0 ha0).mp ha
    have hpb := (unitary_iff hn0 hb0).mp hb
    have hpc := (unitary_iff hn0 hc0).mp hc
    refine ⟨by simp only [uAdd, Nat.mul_comm a b, Nat.gcd_comm a b], ?_,
      by simp [uAdd], ?_, Nat.gcd_comm a b, Nat.gcd_assoc a b c,
      Nat.gcd_eq_left ha.1, Nat.gcd_self a, ?_⟩
    · apply Nat.eq_of_factorization_eq (add_ne_zero (add_ne_zero ha0 hb0) hc0)
        (add_ne_zero ha0 (add_ne_zero hb0 hc0))
      intro p
      rw [add_factor (add_ne_zero ha0 hb0) hc0, add_factor ha0 (add_ne_zero hb0 hc0),
        add_factor ha0 hb0, add_factor hb0 hc0]
      rcases hpa p with hx | hx <;> rcases hpb p with hy | hy <;>
        rcases hpc p with hz | hz <;> simp [hx, hy, hz]
    · unfold uAdd
      rw [Nat.gcd_self, ← pow_two, Nat.div_self (pow_pos (Nat.pos_of_ne_zero ha0) 2)]
    · apply Nat.eq_of_factorization_eq (gcd_ne_zero_left ha0)
        (add_ne_zero (gcd_ne_zero_left ha0) (gcd_ne_zero_left ha0))
      intro p
      rw [mul_factor ha0 (add_ne_zero hb0 hc0),
        add_factor (gcd_ne_zero_left ha0) (gcd_ne_zero_left ha0),
        add_factor hb0 hc0, mul_factor ha0 hb0, mul_factor ha0 hc0]
      rcases hpa p with hx | hx <;> rcases hpb p with hy | hy <;>
        rcases hpc p with hz | hz <;> simp [hx, hy, hz]
  · intro a b ha hb
    exact ⟨(Nat.primeFactors_prod_primeFactors _).trans (Nat.primeFactors_mul ha.ne' hb.ne'),
      Nat.primeFactors_gcd ha.ne' hb.ne'⟩
