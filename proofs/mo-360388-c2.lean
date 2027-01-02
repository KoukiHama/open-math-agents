import OMAStatements.S_mo_360388_c2
import Mathlib

/-!
Proof of the formal power series partial answer to MathOverflow 360388
(https://mathoverflow.net/questions/360388), formalizing the partial result
of @pankajarm (with the weight `(p-1)/2` eta-quotient example from Jeremy Rouse's answer).
Credit: @pankajarm, Jeremy Rouse, @asieke
-/

namespace Mo360388c2Proof

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-- A formal power series agrees with `1` up to degree `k`. -/
private def AgreeOneUpto {R : Type*} [CommRing R] (k : ℕ) (f : R⟦X⟧) : Prop :=
  coeff 0 f = 1 ∧ ∀ j, 0 < j → j ≤ k → coeff j f = 0

private lemma agreeOneUpto_one {R : Type*} [CommRing R] (k : ℕ) :
    AgreeOneUpto k (1 : R⟦X⟧) :=
  ⟨by simp [coeff_one], fun j hj _ => by simp [coeff_one, hj.ne']⟩

private lemma coeff_mul_agreeOneUpto {R : Type*} [CommRing R] {k : ℕ} {h : R⟦X⟧}
    (hh : AgreeOneUpto k h) (g : R⟦X⟧) {j : ℕ} (hj : j ≤ k) :
    coeff j (g * h) = coeff j g := by
  rw [coeff_mul]
  rw [Finset.sum_eq_single (j, 0)]
  · rw [hh.1, mul_one]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hp2 : p.2 ≠ 0 := by
      intro h0
      apply hne
      ext <;> omega
    have hzero : coeff p.2 h = 0 := hh.2 p.2 (Nat.pos_of_ne_zero hp2) (by omega)
    rw [hzero, mul_zero]
  · intro hmem
    exact False.elim (hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero j)))

private lemma agreeOneUpto_mul {R : Type*} [CommRing R] {k : ℕ} {f g : R⟦X⟧}
    (hf : AgreeOneUpto k f) (hg : AgreeOneUpto k g) :
    AgreeOneUpto k (f * g) :=
  ⟨by rw [coeff_mul_agreeOneUpto hg f (Nat.zero_le k), hf.1],
   fun j hj hjk => by rw [coeff_mul_agreeOneUpto hg f hjk, hf.2 j hj hjk]⟩

private lemma agreeOneUpto_pow {R : Type*} [CommRing R] {k : ℕ} {f : R⟦X⟧}
    (hf : AgreeOneUpto k f) (m : ℕ) :
    AgreeOneUpto k (f ^ m) := by
  induction m with
  | zero => simpa using agreeOneUpto_one (R := R) k
  | succ m ih => rw [pow_succ]; exact agreeOneUpto_mul ih hf

private lemma agreeOneUpto_prod {R : Type*} [CommRing R] {ι : Type*} {k : ℕ}
    (s : Finset ι) (F : ι → R⟦X⟧) (hF : ∀ x ∈ s, AgreeOneUpto k (F x)) :
    AgreeOneUpto k (∏ x ∈ s, F x) :=
  Finset.prod_induction F (AgreeOneUpto k) (fun _ _ ha hb => agreeOneUpto_mul ha hb)
    (agreeOneUpto_one k) hF

private lemma coeff_zero_pow {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    coeff 0 (f ^ m) = (coeff 0 f) ^ m := by
  simp [coeff_zero_eq_constantCoeff]

private lemma coeff_pow_of_agreeOneUpto {R : Type*} [CommRing R] {d : ℕ} (hd : 0 < d)
    {f : R⟦X⟧} (hf0 : coeff 0 f = 1) (hf : ∀ j, 0 < j → j < d → coeff j f = 0) (m : ℕ) :
    coeff d (f ^ m) = (m : R) * coeff d f := by
  induction m with
  | zero => simp [coeff_one, hd.ne']
  | succ m ih =>
    rw [pow_succ, coeff_mul]
    rw [Finset.sum_eq_add_of_mem (d, 0) (0, d)]
    · rw [ih, hf0, coeff_zero_pow, hf0, one_pow, mul_one, one_mul]
      push_cast
      ring
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero d)
    · exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add d)
    · intro heq
      have : d = 0 := congrArg Prod.fst heq
      omega
    · intro c hc hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc
      have hc2_pos : 0 < c.2 := by
        by_contra h0
        apply hne.1
        ext <;> omega
      have hc2_lt : c.2 < d := by
        by_contra hge
        apply hne.2
        ext <;> omega
      rw [hf c.2 hc2_pos hc2_lt, mul_zero]

private lemma agreeOneUpto_one_sub_X_pow {R : Type*} [CommRing R] {k m : ℕ} (hkm : k < m) :
    AgreeOneUpto k (1 - X ^ m : R⟦X⟧) := by
  refine ⟨?_, ?_⟩
  · have hm : (0 : ℕ) ≠ m := by omega
    simp [map_sub, coeff_one, coeff_X_pow, hm]
  · intro j hj hjk
    have hjm : j ≠ m := by omega
    simp [map_sub, coeff_one, coeff_X_pow, hj.ne', hjm]

private lemma euler_eq_mk :
    OMA.S_mo_360388_c2.euler =
      PowerSeries.mk fun k => coeff k (∏ n ∈ Finset.range k, (1 - X ^ (n + 1) : ℤ⟦X⟧)) := by
  apply HasProd.tprod_eq
  unfold HasProd
  rw [PowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
  intro k
  rw [coeff_mk]
  refine tendsto_const_nhds.congr' ?_
  rw [SummationFilter.unconditional_filter, Filter.EventuallyEq, Filter.eventually_atTop]
  refine ⟨Finset.range k, fun s hs => ?_⟩
  symm
  rw [← Finset.prod_sdiff hs, mul_comm]
  apply coeff_mul_agreeOneUpto _ _ (le_refl k)
  apply agreeOneUpto_prod
  intro n hn
  rw [Finset.mem_sdiff, Finset.mem_range] at hn
  exact agreeOneUpto_one_sub_X_pow (by omega)

private lemma coeff_zero_euler : coeff 0 OMA.S_mo_360388_c2.euler = 1 := by
  rw [euler_eq_mk, coeff_mk]
  simp [coeff_one]

private lemma coeff_one_euler : coeff 1 OMA.S_mo_360388_c2.euler = -1 := by
  rw [euler_eq_mk, coeff_mk]
  simp [map_sub, coeff_one, coeff_X]

private lemma coeff_zero_theta : coeff 0 OMA.S_mo_360388_c2.theta = 1 := by
  simp [OMA.S_mo_360388_c2.theta]

private lemma coeff_one_theta : coeff 1 OMA.S_mo_360388_c2.theta = 2 := by
  have hsq : IsSquare (1 : ℕ) := ⟨1, rfl⟩
  simp [OMA.S_mo_360388_c2.theta, hsq]

private lemma coeff_subst_X_pow {R : Type*} [CommRing R] (f : R⟦X⟧) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    coeff n (f.subst (X ^ d : R⟦X⟧)) = if d ∣ n then coeff (n / d) f else 0 := by
  rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.X_pow hd.ne') f n]
  split_ifs with hdiv
  · rw [finsum_eq_single _ (n / d)]
    · rw [← pow_mul, Nat.mul_div_cancel' hdiv, coeff_X_pow, if_pos rfl, smul_eq_mul, mul_one]
    · intro k hk
      rw [← pow_mul, coeff_X_pow]
      have hne : n ≠ d * k := by
        intro heq
        apply hk
        rw [heq, Nat.mul_div_cancel_left _ hd]
      rw [if_neg hne, smul_zero]
  · apply finsum_eq_zero_of_forall_eq_zero
    intro k
    rw [← pow_mul, coeff_X_pow]
    have hne : n ≠ d * k := fun heq => hdiv ⟨k, heq⟩
    rw [if_neg hne, smul_zero]

private lemma coeff_zero_subst_X_pow {R : Type*} [CommRing R] (f : R⟦X⟧) {d : ℕ} (hd : 0 < d) :
    coeff 0 (f.subst (X ^ d : R⟦X⟧)) = coeff 0 f := by
  simp [coeff_subst_X_pow f hd]

private lemma coeff_self_subst_X_pow {R : Type*} [CommRing R] (f : R⟦X⟧) {d : ℕ} (hd : 0 < d) :
    coeff d (f.subst (X ^ d : R⟦X⟧)) = coeff 1 f := by
  simp [coeff_subst_X_pow f hd, Nat.div_self hd]

private lemma agreeOneUpto_subst_X_pow {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf0 : coeff 0 f = 1) {k d : ℕ} (hkd : k < d) :
    AgreeOneUpto k (f.subst (X ^ d : R⟦X⟧)) := by
  have hd : 0 < d := by omega
  refine ⟨by rw [coeff_zero_subst_X_pow f hd, hf0], fun j hj hjk => ?_⟩
  rw [coeff_subst_X_pow f hd]
  have hndiv : ¬ d ∣ j := Nat.not_dvd_of_pos_of_lt hj (by omega)
  rw [if_neg hndiv]

private lemma charP_powerSeries_zmod (p : ℕ) : CharP ((ZMod p)⟦X⟧) p := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff (ZMod p) p n]
  constructor
  · intro h
    have h0 := congrArg (coeff 0) h
    simpa [coeff_zero_eq_constantCoeff] using h0
  · intro h
    rw [← map_natCast PowerSeries.C, h, map_zero]

private lemma frobenius_powerSeries {p : ℕ} (hp : p.Prime) (f : (ZMod p)⟦X⟧) :
    f ^ p = f.subst (X ^ p : (ZMod p)⟦X⟧) := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP ((ZMod p)⟦X⟧) p := charP_powerSeries_zmod p
  have hsub : HasSubst (X ^ p : (ZMod p)⟦X⟧) := PowerSeries.HasSubst.X_pow hp.ne_zero
  have hpoly : ∀ P : Polynomial (ZMod p),
      (P : (ZMod p)⟦X⟧) ^ p = (P : (ZMod p)⟦X⟧).subst (X ^ p : (ZMod p)⟦X⟧) := by
    intro P
    refine Polynomial.induction_on' P ?_ ?_
    · intro P₁ P₂ h₁ h₂
      rw [Polynomial.coe_add, add_pow_char, PowerSeries.subst_add hsub, h₁, h₂]
    · intro m a
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_pow, Polynomial.coe_X]
      rw [mul_pow, ← map_pow, ZMod.pow_card, ← pow_mul, mul_comm m p, pow_mul]
      rw [PowerSeries.subst_mul hsub, PowerSeries.subst_C, PowerSeries.subst_pow hsub,
        PowerSeries.subst_X hsub]
      rfl
  ext n
  set P : Polynomial (ZMod p) := PowerSeries.trunc (n + 1) f
  set g : (ZMod p)⟦X⟧ := f - (P : (ZMod p)⟦X⟧)
  have hfg : f = (P : (ZMod p)⟦X⟧) + g := by simp [g]
  have hg_dvd : X ^ (n + 1) ∣ g := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    simp [g, P, map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc, hm]
  obtain ⟨h, hh⟩ := hg_dvd
  have hlt : n < (n + 1) * p := by
    have hp1 : 1 ≤ p := hp.one_le
    nlinarith
  have hgp_coeff : coeff n (g ^ p) = 0 := by
    have hdvd : X ^ ((n + 1) * p) ∣ g ^ p := by
      refine ⟨h ^ p, ?_⟩
      rw [hh, mul_pow, ← pow_mul]
    exact (PowerSeries.X_pow_dvd_iff.mp hdvd) n hlt
  have hgsub_coeff : coeff n (g.subst (X ^ p : (ZMod p)⟦X⟧)) = 0 := by
    have hdvd : X ^ ((n + 1) * p) ∣ g.subst (X ^ p : (ZMod p)⟦X⟧) := by
      refine ⟨h.subst (X ^ p : (ZMod p)⟦X⟧), ?_⟩
      rw [hh, PowerSeries.subst_mul hsub, PowerSeries.subst_pow hsub,
        PowerSeries.subst_X hsub, ← pow_mul, mul_comm p (n + 1)]
    exact (PowerSeries.X_pow_dvd_iff.mp hdvd) n hlt
  rw [hfg, add_pow_char, map_add, hgp_coeff, add_zero]
  rw [PowerSeries.subst_add hsub, map_add, hgsub_coeff, add_zero, hpoly P]

private noncomputable def unitSubst {R : Type*} [CommRing R] (ψ : R⟦X⟧)
    (hψ0 : coeff 0 ψ = 1) (d : ℕ) : (R⟦X⟧)ˣ :=
  if hd : 0 < d then
    (PowerSeries.isUnit_iff_constantCoeff.mpr (by
      rw [← coeff_zero_eq_constantCoeff, coeff_zero_subst_X_pow ψ hd, hψ0]
      exact isUnit_one)).unit
  else 1

private lemma unitSubst_coe {R : Type*} [CommRing R] (ψ : R⟦X⟧) (hψ0 : coeff 0 ψ = 1)
    {d : ℕ} (hd : 0 < d) :
    ((unitSubst ψ hψ0 d : (R⟦X⟧)ˣ) : R⟦X⟧) = ψ.subst (X ^ d : R⟦X⟧) := by
  simp [unitSubst, hd]

private lemma unitSubst_zpow_p {p : ℕ} (hp : p.Prime) (ψ : (ZMod p)⟦X⟧) (hψ0 : coeff 0 ψ = 1)
    {d : ℕ} (hd : 0 < d) :
    (unitSubst ψ hψ0 d) ^ (p : ℤ) = unitSubst ψ hψ0 (p * d) := by
  have hpd : 0 < p * d := Nat.mul_pos hp.pos hd
  apply Units.ext
  rw [zpow_natCast, Units.val_pow_eq_pow_val, unitSubst_coe ψ hψ0 hd, unitSubst_coe ψ hψ0 hpd]
  rw [frobenius_powerSeries hp]
  have hd_sub : HasSubst (X ^ d : (ZMod p)⟦X⟧) := PowerSeries.HasSubst.X_pow hd.ne'
  have hp_sub : HasSubst (X ^ p : (ZMod p)⟦X⟧) := PowerSeries.HasSubst.X_pow hp.ne_zero
  rw [PowerSeries.subst_comp_subst_apply hd_sub hp_sub ψ]
  rw [PowerSeries.subst_pow hp_sub, PowerSeries.subst_X hp_sub, ← pow_mul]

private lemma key_finsupp {p : ℕ} (hp : p.Prime) (ψ : (ZMod p)⟦X⟧)
    (hψ0 : coeff 0 ψ = 1) (hψ1 : coeff 1 ψ ≠ 0) :
    ∀ N : ℕ, ∀ r : ℕ →₀ ℤ,
      (∑ d ∈ r.support, (r d).natAbs) = N →
      (∀ d ∈ r.support, 0 < d) →
      r.prod (fun d z => (unitSubst ψ hψ0 d) ^ z) = 1 →
      ((p : ℤ) - 1) ∣ r.sum (fun _ z => z) := by
  have : Fact p.Prime := ⟨hp⟩
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro r hN hpos hprod
    by_cases hne : r.support.Nonempty
    · set d₀ : ℕ := r.support.min' hne
      have hd₀_mem : d₀ ∈ r.support := Finset.min'_mem r.support hne
      have hd₀_pos : 0 < d₀ := hpos d₀ hd₀_mem
      have hrd₀_ne : r d₀ ≠ 0 := Finsupp.mem_support_iff.mp hd₀_mem
      have hd₀_lt : ∀ d ∈ r.support.erase d₀, d₀ < d := by
        intro d hd
        have hd_mem := Finset.mem_of_mem_erase hd
        have hd_ne := Finset.ne_of_mem_erase hd
        have hd_le := Finset.min'_le r.support d hd_mem
        omega
      -- Convert the unit-group identity to an identity of nonnegative-power products in (ZMod p)⟦X⟧.
      have hpow_eq :
          ∏ d ∈ r.support, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ (-r d).toNat =
          ∏ d ∈ r.support, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ (r d).toNat := by
        have hunit_eq :
            ∏ d ∈ r.support, (unitSubst ψ hψ0 d) ^ (-r d).toNat =
            ∏ d ∈ r.support, (unitSubst ψ hψ0 d) ^ (r d).toNat := by
          calc ∏ d ∈ r.support, (unitSubst ψ hψ0 d) ^ (-r d).toNat
              = 1 * ∏ d ∈ r.support, (unitSubst ψ hψ0 d) ^ (-r d).toNat := (one_mul _).symm
            _ = (∏ d ∈ r.support, (unitSubst ψ hψ0 d) ^ (r d)) *
                ∏ d ∈ r.support, (unitSubst ψ hψ0 d) ^ (-r d).toNat := by
                  rw [← hprod]; rfl
            _ = ∏ d ∈ r.support, ((unitSubst ψ hψ0 d) ^ (r d) *
                (unitSubst ψ hψ0 d) ^ (-r d).toNat) := by
                  rw [← Finset.prod_mul_distrib]
            _ = ∏ d ∈ r.support, (unitSubst ψ hψ0 d) ^ (r d).toNat := by
                  refine Finset.prod_congr rfl fun d _ => ?_
                  rw [← zpow_natCast, ← zpow_add, ← zpow_natCast]
                  congr 1
                  omega
        have hcoe := congrArg (Units.coeHom (ZMod p)⟦X⟧) hunit_eq
        simp only [map_prod, map_pow, Units.coeHom_apply] at hcoe
        convert hcoe using 1 <;> exact Finset.prod_congr rfl fun d hd => by
          rw [unitSubst_coe ψ hψ0 (hpos d hd)]
      -- Extract coeff d₀ from both sides to show p ∣ r d₀.
      have hcoeff_side : ∀ e : ℕ → ℕ,
          coeff d₀ (∏ d ∈ r.support, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ (e d)) =
          (e d₀ : ZMod p) * coeff 1 ψ := by
        intro e
        rw [← Finset.mul_prod_erase r.support _ hd₀_mem]
        have hrest : AgreeOneUpto d₀
            (∏ d ∈ r.support.erase d₀, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ (e d)) := by
          apply agreeOneUpto_prod
          intro d hd
          exact agreeOneUpto_pow (agreeOneUpto_subst_X_pow hψ0 (hd₀_lt d hd)) (e d)
        rw [coeff_mul_agreeOneUpto hrest _ (le_refl d₀)]
        rw [coeff_pow_of_agreeOneUpto hd₀_pos
          (by rw [coeff_zero_subst_X_pow ψ hd₀_pos, hψ0])
          (fun j hj hjd => by
            rw [coeff_subst_X_pow ψ hd₀_pos, if_neg (Nat.not_dvd_of_pos_of_lt hj hjd)])
          (e d₀)]
        rw [coeff_self_subst_X_pow ψ hd₀_pos]
      have hcd₀ := congrArg (coeff d₀) hpow_eq
      rw [hcoeff_side, hcoeff_side] at hcd₀
      have htoNat_eq : ((-r d₀).toNat : ZMod p) = ((r d₀).toNat : ZMod p) :=
        mul_right_cancel₀ hψ1 hcd₀
      have hp_dvd : (p : ℤ) ∣ r d₀ := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        have hsplit : r d₀ = ((r d₀).toNat : ℤ) - ((-r d₀).toNat : ℤ) := by omega
        rw [hsplit]
        push_cast
        rw [htoNat_eq, sub_self]
      obtain ⟨q, hq⟩ := hp_dvd
      have hq_ne : q ≠ 0 := by
        intro h0
        apply hrd₀_ne
        rw [hq, h0, mul_zero]
      -- Push the exponent at d₀ up to p * d₀ via Frobenius.
      set r' : ℕ →₀ ℤ := r + Finsupp.single d₀ (-r d₀) + Finsupp.single (p * d₀) q
      have hr'_pos : ∀ d ∈ r'.support, 0 < d := by
        intro d hd
        have hmem := Finsupp.support_add hd
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_union.mp (Finsupp.support_add h1) with hr | hsing
          · exact hpos d hr
          · have : d = d₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
            exact this ▸ hd₀_pos
        · have : d = p * d₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
          exact this ▸ Nat.mul_pos hp.pos hd₀_pos
      have hr'_prod : r'.prod (fun d z => (unitSubst ψ hψ0 d) ^ z) = 1 := by
        have hzero : ∀ d, (unitSubst ψ hψ0 d) ^ (0 : ℤ) = 1 := fun _ => zpow_zero _
        have hadd : ∀ d (a b : ℤ),
            (unitSubst ψ hψ0 d) ^ (a + b) = (unitSubst ψ hψ0 d) ^ a * (unitSubst ψ hψ0 d) ^ b :=
          fun _ _ _ => zpow_add _ _ _
        simp only [r']
        rw [Finsupp.prod_add_index (fun d _ => hzero d) (fun d _ a b => hadd d a b)]
        rw [Finsupp.prod_add_index (fun d _ => hzero d) (fun d _ a b => hadd d a b)]
        rw [Finsupp.prod_single_index (h := fun d z => (unitSubst ψ hψ0 d) ^ z) (hzero d₀)]
        rw [Finsupp.prod_single_index (h := fun d z => (unitSubst ψ hψ0 d) ^ z) (hzero (p * d₀))]
        rw [hprod, one_mul, hq]
        have hneg : -((p : ℤ) * q) = (p : ℤ) * (-q) := by ring
        rw [hneg, zpow_mul, unitSubst_zpow_p hp ψ hψ0 hd₀_pos, zpow_neg, inv_mul_cancel]
      -- Show the L1 norm strictly decreases.
      set T : Finset ℕ := insert (p * d₀) r.support
      have hr_sub : r.support ⊆ T := Finset.subset_insert _ _
      have hr'_sub : r'.support ⊆ T := by
        intro d hd
        rcases Finset.mem_union.mp (Finsupp.support_add hd) with h1 | h2
        · rcases Finset.mem_union.mp (Finsupp.support_add h1) with hr | hsing
          · exact Finset.mem_insert_of_mem hr
          · have : d = d₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset hsing)
            exact this ▸ Finset.mem_insert_of_mem hd₀_mem
        · have : d = p * d₀ := Finset.mem_singleton.mp (Finsupp.support_single_subset h2)
          exact this ▸ Finset.mem_insert_self _ _
      have hne_pd₀ : p * d₀ ≠ d₀ := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hL1_lt : (∑ d ∈ r'.support, (r' d).natAbs) < N := by
        rw [← hN]
        have hsum_eq : ∀ f : ℕ →₀ ℤ, f.support ⊆ T →
            ∑ d ∈ f.support, (f d).natAbs = ∑ d ∈ T, (f d).natAbs := by
          intro f hf
          exact Finset.sum_subset hf (fun d _ hd => by
            rw [Finsupp.notMem_support_iff.mp hd, Int.natAbs_zero])
        rw [hsum_eq r hr_sub, hsum_eq r' hr'_sub]
        have hd₀_T : d₀ ∈ T := Finset.mem_insert_of_mem hd₀_mem
        have hpd₀_T : p * d₀ ∈ T.erase d₀ :=
          Finset.mem_erase.mpr ⟨hne_pd₀, Finset.mem_insert_self _ _⟩
        rw [← Finset.add_sum_erase T (fun d => (r' d).natAbs) hd₀_T]
        rw [← Finset.add_sum_erase (T.erase d₀) (fun d => (r' d).natAbs) hpd₀_T]
        rw [← Finset.add_sum_erase T (fun d => (r d).natAbs) hd₀_T]
        rw [← Finset.add_sum_erase (T.erase d₀) (fun d => (r d).natAbs) hpd₀_T]
        have hrest_eq :
            ∑ d ∈ (T.erase d₀).erase (p * d₀), (r' d).natAbs =
            ∑ d ∈ (T.erase d₀).erase (p * d₀), (r d).natAbs := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have h1 : d ≠ p * d₀ := Finset.ne_of_mem_erase hd
          have h2 : d ≠ d₀ := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hd)
          simp [r', h1.symm, h2.symm]
        rw [hrest_eq]
        have hr'_d₀ : r' d₀ = 0 := by
          simp [r', hne_pd₀]
        have hr'_pd₀ : r' (p * d₀) = r (p * d₀) + q := by
          simp [r', hne_pd₀.symm]
        rw [hr'_d₀, Int.natAbs_zero, hr'_pd₀]
        have htri : (r (p * d₀) + q).natAbs ≤ (r (p * d₀)).natAbs + q.natAbs :=
          Int.natAbs_add_le _ _
        have hrd₀_abs : (r d₀).natAbs = p * q.natAbs := by
          rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
        have hq_pos : 0 < q.natAbs := Int.natAbs_pos.mpr hq_ne
        have hp2 : 2 ≤ p := hp.two_le
        have hlt_q : q.natAbs < p * q.natAbs := by nlinarith
        omega
      -- Apply the induction hypothesis to r' and relate the exponent sums.
      have hih := ih _ hL1_lt r' rfl hr'_pos hr'_prod
      have hsum_rel : r'.sum (fun _ z => z) = r.sum (fun _ z => z) - ((p : ℤ) - 1) * q := by
        simp only [r']
        rw [Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)]
        rw [Finsupp.sum_add_index (fun _ _ => rfl) (fun _ _ _ _ => rfl)]
        rw [Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl, hq]
        ring
      obtain ⟨k, hk⟩ := hih
      refine ⟨k + q, ?_⟩
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [Finsupp.sum, hne]

private lemma part1 :
    ∀ p : ℕ, p.Prime → 2 < p → ∀ phi : ℤ⟦X⟧,
      phi = OMA.S_mo_360388_c2.euler ∨ phi = OMA.S_mo_360388_c2.theta →
      ∀ (S : Finset ℕ) (r : ℕ → ℤ) (F : ℤ⟦X⟧), (∀ d ∈ S, 0 < d) →
        OMA.S_mo_360388_c2.IsQuotient phi S r F →
        OMA.S_mo_360388_c2.ConstantMod p F →
        ((p : ℤ) - 1) ∣ ∑ d ∈ S, r d ∧ ∃ k : ℤ, OMA.S_mo_360388_c2.weight S r = k := by
  intro p hp hp2 phi hphi S r F hS hQ hC
  have hphi0 : coeff 0 phi = 1 := by
    rcases hphi with rfl | rfl
    · exact coeff_zero_euler
    · exact coeff_zero_theta
  have hphi1_ndvd : ¬ (p : ℤ) ∣ coeff 1 phi := by
    rcases hphi with rfl | rfl
    · rw [coeff_one_euler, dvd_neg]
      intro hdvd
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp hdvd
      exact hp.not_dvd_one this
    · rw [coeff_one_theta]
      intro hdvd
      have : p ∣ 2 := Int.natCast_dvd_natCast.mp hdvd
      have := Nat.le_of_dvd (by norm_num) this
      omega
  -- Constant term of F is 1.
  have hF0 : coeff 0 F = 1 := by
    have h0 := congrArg (coeff 0) hQ
    simp only [coeff_zero_eq_constantCoeff, map_mul, map_prod, map_pow] at h0
    have h1 : ∀ d ∈ S, constantCoeff (phi.subst (X ^ d : ℤ⟦X⟧)) = 1 := by
      intro d hd
      rw [← coeff_zero_eq_constantCoeff, coeff_zero_subst_X_pow phi (hS d hd), hphi0]
    have hprod1 : ∀ e : ℕ → ℕ,
        ∏ d ∈ S, constantCoeff (phi.subst (X ^ d : ℤ⟦X⟧)) ^ e d = 1 := by
      intro e
      rw [Finset.prod_congr rfl (fun d hd => by rw [h1 d hd, one_pow]), Finset.prod_const_one]
    rw [hprod1, hprod1, mul_one] at h0
    rwa [coeff_zero_eq_constantCoeff]
  -- Reduce modulo p into (ZMod p)⟦X⟧.
  set f_mod : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
  set ψ : (ZMod p)⟦X⟧ := PowerSeries.map f_mod phi
  have hψ0 : coeff 0 ψ = 1 := by
    simp [ψ, PowerSeries.coeff_map, hphi0]
  have hψ1 : coeff 1 ψ ≠ 0 := by
    simp only [ψ, PowerSeries.coeff_map, f_mod, Int.coe_castRingHom]
    rwa [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hF_mod : PowerSeries.map f_mod F = 1 := by
    ext n
    rw [PowerSeries.coeff_map, coeff_one]
    cases n with
    | zero => simp [f_mod, hF0]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, f_mod, Int.coe_castRingHom]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hC.2 (n + 1) (Nat.succ_pos n))
  have hmap_subst : ∀ d ∈ S,
      PowerSeries.map f_mod (phi.subst (X ^ d : ℤ⟦X⟧)) = ψ.subst (X ^ d : (ZMod p)⟦X⟧) := by
    intro d hd
    have hsub := PowerSeries.map_subst (PowerSeries.HasSubst.X_pow (hS d hd).ne') (h := f_mod) phi
    change PowerSeries.map f_mod (phi.subst (X ^ d : ℤ⟦X⟧)) =
      (PowerSeries.map f_mod phi).subst (PowerSeries.map f_mod (X ^ d : ℤ⟦X⟧)) at hsub
    simpa [ψ, map_pow, PowerSeries.map_X] using hsub
  have hQ_mod :
      ∏ d ∈ S, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ (-r d).toNat =
      ∏ d ∈ S, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ (r d).toNat := by
    have hm := congrArg (PowerSeries.map f_mod) hQ
    simp only [map_mul, map_prod, map_pow, hF_mod, one_mul] at hm
    have hprod_mod : ∀ e : ℕ → ℕ,
        ∏ d ∈ S, PowerSeries.map f_mod (phi.subst (X ^ d : ℤ⟦X⟧)) ^ e d =
        ∏ d ∈ S, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ e d :=
      fun e => Finset.prod_congr rfl (fun d hd => by rw [hmap_subst d hd])
    rw [hprod_mod, hprod_mod] at hm
    exact hm
  -- Package r restricted to S as a Finsupp and apply key_finsupp.
  set r_fs : ℕ →₀ ℤ := ∑ d ∈ S, Finsupp.single d (r d)
  have hr_fs_apply : ∀ d, r_fs d = if d ∈ S then r d else 0 := by
    intro d
    simp only [r_fs, Finsupp.finsetSum_apply, Finsupp.single_apply]
    simp [Finset.sum_ite_eq']
  have hr_fs_sub : r_fs.support ⊆ S := by
    intro d hd
    rw [Finsupp.mem_support_iff, hr_fs_apply] at hd
    by_contra hnot
    exact hd (if_neg hnot)
  have hr_fs_pos : ∀ d ∈ r_fs.support, 0 < d := fun d hd => hS d (hr_fs_sub hd)
  have hr_fs_sum : r_fs.sum (fun _ z => z) = ∑ d ∈ S, r d := by
    unfold Finsupp.sum
    rw [Finset.sum_subset hr_fs_sub (fun d _ hd => Finsupp.notMem_support_iff.mp hd)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hr_fs_apply, if_pos hd]
  have hr_fs_prod : r_fs.prod (fun d z => (unitSubst ψ hψ0 d) ^ z) = 1 := by
    have hprod_S : r_fs.prod (fun d z => (unitSubst ψ hψ0 d) ^ z) =
        ∏ d ∈ S, (unitSubst ψ hψ0 d) ^ (r d) := by
      unfold Finsupp.prod
      rw [Finset.prod_subset hr_fs_sub (fun d _ hd => by
        dsimp only
        rw [Finsupp.notMem_support_iff.mp hd, zpow_zero])]
      refine Finset.prod_congr rfl fun d hd => ?_
      rw [hr_fs_apply, if_pos hd]
    rw [hprod_S]
    apply mul_right_cancel (b := ∏ d ∈ S, (unitSubst ψ hψ0 d) ^ (-r d).toNat)
    rw [one_mul, ← Finset.prod_mul_distrib]
    apply Units.ext
    change (Units.coeHom (ZMod p)⟦X⟧) _ = (Units.coeHom (ZMod p)⟦X⟧) _
    simp only [map_prod, Units.coeHom_apply]
    have hlhs :
        ∏ d ∈ S, (((unitSubst ψ hψ0 d) ^ (r d) * (unitSubst ψ hψ0 d) ^ (-r d).toNat :
          ((ZMod p)⟦X⟧)ˣ) : (ZMod p)⟦X⟧) =
        ∏ d ∈ S, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ (r d).toNat := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hz : (unitSubst ψ hψ0 d) ^ (r d) * (unitSubst ψ hψ0 d) ^ (-r d).toNat =
          (unitSubst ψ hψ0 d) ^ (r d).toNat := by
        rw [← zpow_natCast, ← zpow_add, ← zpow_natCast]
        congr 1
        omega
      rw [hz, Units.val_pow_eq_pow_val, unitSubst_coe ψ hψ0 (hS d hd)]
    have hrhs :
        ∏ d ∈ S, (((unitSubst ψ hψ0 d) ^ (-r d).toNat : ((ZMod p)⟦X⟧)ˣ) : (ZMod p)⟦X⟧) =
        ∏ d ∈ S, (ψ.subst (X ^ d : (ZMod p)⟦X⟧)) ^ (-r d).toNat := by
      refine Finset.prod_congr rfl fun d hd => ?_
      rw [Units.val_pow_eq_pow_val, unitSubst_coe ψ hψ0 (hS d hd)]
    rw [hlhs, hrhs, hQ_mod]
  have hdvd : ((p : ℤ) - 1) ∣ ∑ d ∈ S, r d := by
    rw [← hr_fs_sum]
    exact key_finsupp hp ψ hψ0 hψ1 _ r_fs rfl hr_fs_pos hr_fs_prod
  refine ⟨hdvd, ?_⟩
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨m, hm⟩ := hp_odd
  have h2dvd : (2 : ℤ) ∣ ((p : ℤ) - 1) := ⟨m, by omega⟩
  obtain ⟨k, hk⟩ := dvd_trans h2dvd hdvd
  refine ⟨k, ?_⟩
  unfold OMA.S_mo_360388_c2.weight
  rw [hk]
  push_cast
  ring

private lemma part2 :
    ∀ p : ℕ, p.Prime → ∃ F : ℤ⟦X⟧,
      OMA.S_mo_360388_c2.IsQuotient OMA.S_mo_360388_c2.euler {1, p}
        (fun d => if d = 1 then (p : ℤ) else -1) F ∧
      OMA.S_mo_360388_c2.ConstantMod p F ∧
      coeff 0 F = 1 ∧
      OMA.S_mo_360388_c2.weight {1, p} (fun d => if d = 1 then (p : ℤ) else -1) =
        ((p : ℚ) - 1) / 2 := by
  intro p hp
  have hp1 : p ≠ 1 := hp.ne_one
  set e : ℤ⟦X⟧ := OMA.S_mo_360388_c2.euler
  set ep : ℤ⟦X⟧ := e.subst (X ^ p : ℤ⟦X⟧)
  have hep_unit : IsUnit ep := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff,
      coeff_zero_subst_X_pow e hp.pos, coeff_zero_euler]
    exact isUnit_one
  have hunit_ep : IsUnit ep := hep_unit
  obtain ⟨u, hu⟩ := hep_unit
  set F : ℤ⟦X⟧ := e ^ p * ((u⁻¹ : (ℤ⟦X⟧)ˣ) : ℤ⟦X⟧)
  have hFe : F * ep = e ^ p := by
    simp only [F, ← hu, mul_assoc]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
  have hF0 : coeff 0 F = 1 := by
    have h0 := congrArg (coeff 0) hFe
    simp only [coeff_zero_eq_constantCoeff, map_mul, map_pow] at h0
    simp only [← coeff_zero_eq_constantCoeff] at h0
    rw [coeff_zero_subst_X_pow e hp.pos, coeff_zero_euler, one_pow, mul_one] at h0
    exact h0
  refine ⟨F, ?_, ?_, hF0, ?_⟩
  · unfold OMA.S_mo_360388_c2.IsQuotient
    rw [Finset.prod_pair hp1.symm, Finset.prod_pair hp1.symm]
    simp only [↓reduceIte, if_neg hp1, pow_one, PowerSeries.X_subst]
    have h1 : (-(p : ℤ)).toNat = 0 := by omega
    have h2 : (-(-1 : ℤ)).toNat = 1 := rfl
    have h3 : ((p : ℤ)).toNat = p := Int.toNat_natCast p
    have h4 : (-1 : ℤ).toNat = 0 := rfl
    rw [h1, h2, h3, h4, pow_zero, pow_one, one_mul, pow_zero, mul_one]
    exact hFe
  · refine ⟨?_, ?_⟩
    · rw [hF0]
      intro hdvd
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd)
    · intro n hn
      set f_mod : ℤ →+* ZMod p := Int.castRingHom (ZMod p)
      have hFe_mod := congrArg (PowerSeries.map f_mod) hFe
      rw [map_mul, map_pow] at hFe_mod
      have hsub := PowerSeries.map_subst (PowerSeries.HasSubst.X_pow hp.ne_zero) (h := f_mod) e
      change PowerSeries.map f_mod ep =
        (PowerSeries.map f_mod e).subst (PowerSeries.map f_mod (X ^ p : ℤ⟦X⟧)) at hsub
      rw [map_pow, PowerSeries.map_X] at hsub
      have hfrob := frobenius_powerSeries hp (PowerSeries.map f_mod e)
      have hF_mod : PowerSeries.map f_mod F = 1 := by
        have hmul : PowerSeries.map f_mod F * PowerSeries.map f_mod ep =
            1 * PowerSeries.map f_mod ep := by
          rw [one_mul, hFe_mod, hsub, ← hfrob]
        have hunit_mod : IsUnit (PowerSeries.map f_mod ep) :=
          IsUnit.map (PowerSeries.map f_mod) hunit_ep
        exact hunit_mod.mul_right_cancel hmul
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hcn := congrArg (coeff n) hF_mod
      rw [PowerSeries.coeff_map, coeff_one, if_neg (by omega)] at hcn
      exact hcn
  · unfold OMA.S_mo_360388_c2.weight
    rw [Finset.sum_pair hp1.symm]
    simp only [↓reduceIte, if_neg hp1]
    push_cast
    ring

private lemma part3 :
    OMA.S_mo_360388_c2.IsQuotient OMA.S_mo_360388_c2.theta {1} (fun _ => 1)
      OMA.S_mo_360388_c2.theta ∧
    OMA.S_mo_360388_c2.ConstantMod 2 OMA.S_mo_360388_c2.theta ∧
    OMA.S_mo_360388_c2.weight {1} (fun _ => 1) = 1 / 2 := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · simp [OMA.S_mo_360388_c2.IsQuotient, PowerSeries.X_subst]
  · rw [coeff_zero_theta]
    norm_num
  · intro n hn
    simp only [OMA.S_mo_360388_c2.theta, coeff_mk, if_neg (show n ≠ 0 by omega)]
    split_ifs
    · exact dvd_refl 2
    · exact dvd_zero 2
  · simp [OMA.S_mo_360388_c2.weight]

end Mo360388c2Proof

theorem OMA.solution : type_of% @OMA.S_mo_360388_c2.main :=
  ⟨Mo360388c2Proof.part1, Mo360388c2Proof.part2, Mo360388c2Proof.part3⟩
