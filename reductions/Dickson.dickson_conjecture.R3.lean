import FormalConjectures.Wikipedia.Dickson
import Mathlib.Data.ZMod.Basic

-- Reduction: Dickson.dickson_conjecture.R3
-- Unconditional empty-set closure, Dirichlet's theorem for card = 1 (H1),
-- Primorial CRT admissibility elimination for card >= 2 (H2),
-- and exact zero-overstrengthening reduction to the admissibility-free
-- pure-Nat single-witness Dickson core (H3), with machine-checked backward equivalence.
-- Credit: @para1lel

open Polynomial

namespace OMA.R_Dickson_dickson_conjecture_R3

private lemma linear_decomp {f : ℤ[X]} (hdeg : f.degree = 1) (hbun : BunyakovskyCondition f) :
    f = C (f.coeff 1) * X + C (f.coeff 0) ∧
    0 < f.coeff 1 ∧
    Nat.Coprime (f.coeff 1).natAbs (f.coeff 0).natAbs := by
  have heq : f = C (f.coeff 1) * X + C (f.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hdeg.le
  have hnd : f.natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some hdeg
  have hlead : 0 < f.coeff 1 := by
    have hlc : f.leadingCoeff = f.coeff 1 := by
      rw [Polynomial.leadingCoeff, hnd]
    linarith [hbun.2.2]
  have hcop : Nat.Coprime (f.coeff 1).natAbs (f.coeff 0).natAbs := by
    set d : ℕ := Nat.gcd (f.coeff 1).natAbs (f.coeff 0).natAbs
    have hd1 : (d : ℤ) ∣ f.coeff 1 := by
      exact Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hd0 : (d : ℤ) ∣ f.coeff 0 := by
      exact Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    rcases hd1 with ⟨a', ha'⟩
    rcases hd0 with ⟨b', hb'⟩
    have hfac : f = C (d : ℤ) * (C a' * X + C b') := by
      rw [heq, ha', hb']
      simp only [map_mul]
      ring
    rcases hbun.2.1.isUnit_or_isUnit hfac with hu | hv
    · have huZ : IsUnit (d : ℤ) := Polynomial.isUnit_C.mp hu
      have hd1_abs : (d : ℤ).natAbs = 1 := Int.isUnit_iff_natAbs_eq.mp huZ
      simpa [Nat.Coprime, d] using hd1_abs
    · exfalso
      have hnd0 : (C a' * X + C b').natDegree = 0 :=
        Polynomial.natDegree_eq_zero_of_isUnit hv
      have hc1 : (C a' * X + C b').coeff 1 = 0 := by
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have ha0 : a' = 0 := by
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
          Polynomial.coeff_C_succ, add_zero] at hc1
        exact hc1
      rw [ha0, mul_zero] at ha'
      linarith
  exact ⟨heq, hlead, hcop⟩

private lemma linear_natDegree {a b : ℕ} (ha : 1 ≤ a) :
    (C (a : ℤ) * X + C (b : ℤ)).natDegree = 1 := by
  have ha0 : (a : ℤ) ≠ 0 := by positivity
  have h1 : (C (a : ℤ) * X).natDegree = 1 := by
    rw [Polynomial.natDegree_C_mul_X _ ha0]
  have h2 : (C (b : ℤ)).natDegree = 0 := Polynomial.natDegree_C _
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), h1]

private lemma linear_degree {a b : ℕ} (ha : 1 ≤ a) :
    (C (a : ℤ) * X + C (b : ℤ)).degree = 1 := by
  have hnd : (C (a : ℤ) * X + C (b : ℤ)).natDegree = 1 := linear_natDegree ha
  have hne : C (a : ℤ) * X + C (b : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hnd
    omega
  rw [Polynomial.degree_eq_natDegree hne, hnd]
  rfl

private lemma linear_bunyakovsky {a b : ℕ} (ha : 1 ≤ a) (hcop : Nat.Coprime a b) :
    BunyakovskyCondition (C (a : ℤ) * X + C (b : ℤ)) := by
  set f : ℤ[X] := C (a : ℤ) * X + C (b : ℤ)
  have hnd : f.natDegree = 1 := linear_natDegree ha
  have hdeg : f.degree = 1 := linear_degree ha
  have hne : f ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hnd
    omega
  have hc1 : f.coeff 1 = (a : ℤ) := by
    simp [f]
  have hc0 : f.coeff 0 = (b : ℤ) := by
    simp [f]
  have hlc : 0 < f.leadingCoeff := by
    rw [Polynomial.leadingCoeff, hnd, hc1]
    positivity
  have hirr : Irreducible f := by
    refine ⟨?_, ?_⟩
    · intro hu
      have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
      omega
    · intro u v huv
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at huv
        exact hne huv
      have hv0 : v ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at huv
        exact hne huv
      have hsum : u.natDegree + v.natDegree = 1 := by
        have := congrArg Polynomial.natDegree huv
        rw [hnd, Polynomial.natDegree_mul hu0 hv0] at this
        exact this.symm
      have hconst_unit : ∀ (c w : ℤ[X]), c.natDegree = 0 → f = c * w → IsUnit c := by
        intro c w hcdeg hcw
        have hcC : c = C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hcdeg
        rw [hcC] at hcw
        have hdvd1 : c.coeff 0 ∣ (a : ℤ) := by
          refine ⟨w.coeff 1, ?_⟩
          have h1 := congrArg (fun p : ℤ[X] => p.coeff 1) hcw
          simpa [hc1, Polynomial.coeff_C_mul] using h1
        have hdvd0 : c.coeff 0 ∣ (b : ℤ) := by
          refine ⟨w.coeff 0, ?_⟩
          have h0 := congrArg (fun p : ℤ[X] => p.coeff 0) hcw
          simpa [hc0, Polynomial.coeff_C_mul] using h0
        have hda : (c.coeff 0).natAbs ∣ a := Int.natAbs_dvd_natAbs.mpr hdvd1
        have hdb : (c.coeff 0).natAbs ∣ b := Int.natAbs_dvd_natAbs.mpr hdvd0
        have hd1 : (c.coeff 0).natAbs ∣ 1 := by
          have hg := Nat.dvd_gcd hda hdb
          rwa [hcop.gcd_eq_one] at hg
        have habs1 : (c.coeff 0).natAbs = 1 := Nat.dvd_one.mp hd1
        have huZ : IsUnit (c.coeff 0) := Int.isUnit_iff_natAbs_eq.mpr habs1
        rw [hcC]
        exact Polynomial.isUnit_C.mpr huZ
      by_cases hu_deg : u.natDegree = 0
      · exact Or.inl (hconst_unit u v hu_deg huv)
      · have hv_deg : v.natDegree = 0 := by omega
        rw [mul_comm] at huv
        exact Or.inr (hconst_unit v u hv_deg huv)
  exact ⟨hdeg.ge, hirr, hlc⟩

private lemma pigeonhole_admissible (S : Finset (ℕ × ℕ))
    (hSpos : ∀ ab ∈ S, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ Nat.Coprime ab.1 ab.2)
    (hSsmall : ∀ p : ℕ, p.Prime → p ≤ S.card → ∀ ab ∈ S, p ∣ ab.1 ∧ ¬ p ∣ ab.2) :
    ∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ ab ∈ S, ¬ p ∣ ab.1 * n + ab.2 := by
  intro p hp
  by_cases hle : p ≤ S.card
  · refine ⟨0, fun ab hab => ?_⟩
    simpa using (hSsmall p hp hle ab hab).2
  · have hlt : S.card < p := Nat.lt_of_not_ge hle
    have : Fact p.Prime := ⟨hp⟩
    let bad : ℕ × ℕ → ZMod p := fun ab => -((ab.2 : ZMod p) * (ab.1 : ZMod p)⁻¹)
    have hcard_lt : (S.image bad).card < (Finset.univ : Finset (ZMod p)).card := by
      calc (S.image bad).card
          ≤ S.card := Finset.card_image_le
        _ < p := hlt
        _ = (Finset.univ : Finset (ZMod p)).card := by
            rw [Finset.card_univ, ZMod.card]
    have hnot_sub : ¬ (Finset.univ : Finset (ZMod p)) ⊆ S.image bad := by
      intro hsub
      exact Nat.not_le.mpr hcard_lt (Finset.card_le_card hsub)
    obtain ⟨x, _, hx_not⟩ := Finset.not_subset.mp hnot_sub
    refine ⟨x.val, fun ab hab hdvd => ?_⟩
    have hzero : ((ab.1 * x.val + ab.2 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hzero
    rw [ZMod.natCast_zmod_val] at hzero
    by_cases ha0 : (ab.1 : ZMod p) = 0
    · rw [ha0, zero_mul, zero_add] at hzero
      have hpa : p ∣ ab.1 := (ZMod.natCast_eq_zero_iff _ _).mp ha0
      have hpb : p ∣ ab.2 := (ZMod.natCast_eq_zero_iff _ _).mp hzero
      have hp1 : p ∣ 1 := by
        have hg := Nat.dvd_gcd hpa hpb
        rwa [(hSpos ab hab).2.2.gcd_eq_one] at hg
      exact hp.not_dvd_one hp1
    · have hx_eq : x = bad ab := by
        have h1 : (ab.1 : ZMod p) * x = -(ab.2 : ZMod p) :=
          eq_neg_of_add_eq_zero_left hzero
        calc x = (ab.1 : ZMod p)⁻¹ * ((ab.1 : ZMod p) * x) := by
                rw [inv_mul_cancel_left₀ ha0]
          _ = (ab.1 : ZMod p)⁻¹ * -(ab.2 : ZMod p) := by rw [h1]
          _ = -((ab.2 : ZMod p) * (ab.1 : ZMod p)⁻¹) := by ring
      exact hx_not (hx_eq ▸ Finset.mem_image_of_mem bad hab)

/-- Machine-checked backward equivalence (zero over-strengthening):
    Dickson's conjecture implies the admissibility-free pure-Nat core H3. -/
private theorem backward_equivalence
    (hconj : ∀ (fs : Finset ℤ[X]),
      (∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f) →
      SchinzelCondition fs →
      Infinite {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime}) :
    ∀ S : Finset (ℕ × ℕ),
      2 ≤ S.card →
      (∀ ab ∈ S, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ Nat.Coprime ab.1 ab.2) →
      (∀ p : ℕ, p.Prime → p ≤ S.card → ∀ ab ∈ S, p ∣ ab.1 ∧ ¬ p ∣ ab.2) →
      ∃ m : ℕ, ∀ ab ∈ S, (ab.1 * m + ab.2).Prime := by
  intro S _ hSpos hSsmall
  let toPoly : ℕ × ℕ → ℤ[X] := fun ab => C (ab.1 : ℤ) * X + C (ab.2 : ℤ)
  let fs : Finset ℤ[X] := S.image toPoly
  have hfs : ∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f := by
    intro f hf
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hf
    have hp := hSpos ab hab
    exact ⟨linear_degree hp.1, linear_bunyakovsky hp.1 hp.2.2⟩
  have hfs' : SchinzelCondition fs := by
    intro p hp
    obtain ⟨n, hn⟩ := pigeonhole_admissible S hSpos hSsmall p hp
    refine ⟨n, fun f hf hdvd => ?_⟩
    obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hf
    have hev : (toPoly ab).eval (n : ℤ) = ((ab.1 * n + ab.2 : ℕ) : ℤ) := by
      simp [toPoly]
    rw [hev] at hdvd
    exact hn ab hab (Int.natCast_dvd_natCast.mp hdvd)
  have hinf := hconj fs hfs hfs'
  obtain ⟨⟨m, hm⟩⟩ := (inferInstance : Nonempty {n : ℕ | ∀ f ∈ fs, (f.eval (n : ℤ)).natAbs.Prime})
  refine ⟨m, fun ab hab => ?_⟩
  have hpm := hm (toPoly ab) (Finset.mem_image_of_mem toPoly hab)
  have hev : (toPoly ab).eval (m : ℤ) = ((ab.1 * m + ab.2 : ℕ) : ℤ) := by
    simp [toPoly]
  rw [hev, Int.natAbs_natCast] at hpm
  exact hpm

/-- Single-polynomial case (Dirichlet's theorem on primes in arithmetic progressions):
    every degree-1 Bunyakovsky polynomial takes infinitely many prime values. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]), f.degree = 1 → BunyakovskyCondition f →
    Infinite {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime}

/-- Primorial CRT admissibility elimination for two or more linear forms:
    given any admissible system of at least 2 degree-1 Bunyakovsky polynomials and any
    threshold K, there exist a primorial modulus P >= 1, a shift r >= K, and a pure-Nat
    linear system S of cardinality >= 2 with coprime positive coefficients where every
    prime p <= S.card divides every slope and avoids every constant term, such that any
    single simultaneous prime witness m for S lifts to n = P * m + r >= K for fs. -/
def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]),
    2 ≤ fs.card →
    (∀ f ∈ fs, f.degree = 1 ∧ BunyakovskyCondition f) →
    SchinzelCondition fs →
    ∀ K : ℕ, ∃ (P r : ℕ) (S : Finset (ℕ × ℕ)),
      1 ≤ P ∧ K ≤ r ∧ 2 ≤ S.card ∧
      (∀ ab ∈ S, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ Nat.Coprime ab.1 ab.2) ∧
      (∀ p : ℕ, p.Prime → p ≤ S.card → ∀ ab ∈ S, p ∣ ab.1 ∧ ¬ p ∣ ab.2) ∧
      (∀ m : ℕ, (∀ ab ∈ S, (ab.1 * m + ab.2).Prime) →
        ∀ f ∈ fs, (f.eval ((P * m + r : ℕ) : ℤ)).natAbs.Prime)

/-- Admissibility-free pure-Nat single-witness Dickson core for >= 2 forms:
    every finite set S of >= 2 coprime positive linear Nat forms whose small primes
    p <= S.card divide every slope and avoid every constant term attains simultaneous
    primality at some m : ℕ. -/
def H3 : Prop :=
  ∀ S : Finset (ℕ × ℕ),
    2 ≤ S.card →
    (∀ ab ∈ S, 1 ≤ ab.1 ∧ 1 ≤ ab.2 ∧ Nat.Coprime ab.1 ab.2) →
    (∀ p : ℕ, p.Prime → p ≤ S.card → ∀ ab ∈ S, p ∣ ab.1 ∧ ¬ p ∣ ab.2) →
    ∃ m : ℕ, ∀ ab ∈ S, (ab.1 * m + ab.2).Prime

theorem main : H1 → H2 → H3 → type_of% @Dickson.dickson_conjecture := by
  intro hH1 hH2 hH3 fs hfs hfs'
  by_cases h0 : fs = ∅
  · subst h0
    have hset : {n : ℕ | ∀ f ∈ (∅ : Finset ℤ[X]), (f.eval (n : ℤ)).natAbs.Prime} = Set.univ := by
      ext n
      simp
    rw [hset]
    exact Set.infinite_coe_iff.mpr Set.infinite_univ
  · by_cases h1 : fs.card = 1
    · obtain ⟨f, rfl⟩ := Finset.card_eq_one.mp h1
      have hf := hfs f (Finset.mem_singleton_self f)
      have hset : {n : ℕ | ∀ g ∈ ({f} : Finset ℤ[X]), (g.eval (n : ℤ)).natAbs.Prime} =
          {n : ℕ | (f.eval (n : ℤ)).natAbs.Prime} := by
        ext n
        simp
      rw [hset]
      exact hH1 f hf.1 hf.2
    · have hpos : 0 < fs.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr h0)
      have h2 : 2 ≤ fs.card := by omega
      apply Set.infinite_coe_iff.mpr
      apply Set.infinite_of_forall_exists_gt
      intro K
      obtain ⟨P, r, S, hP, hKr, hS2, hSpos, hSsmall, hSback⟩ := hH2 fs h2 hfs hfs' (K + 1)
      obtain ⟨m, hm⟩ := hH3 S hS2 hSpos hSsmall
      refine ⟨P * m + r, hSback m hm, by omega⟩

end OMA.R_Dickson_dickson_conjecture_R3
