import OMAStatements.S_mo_436143_c2
import Mathlib

namespace Pf436143
open OMA.S_mo_436143_c2 Finset

private lemma expMoment {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) (N l : ℝ)
    (hN : ∑ i, a i ^ 2 ≤ N) :
    ∑ f : ι → ℤˣ, Real.exp (l * ∑ i, ((f i : ℤ) : ℝ) * a i) ≤
      Fintype.card (ι → ℤˣ) * Real.exp (l ^ 2 * N / 2) := by
  have h1 : ∑ f : ι → ℤˣ, Real.exp (l * ∑ i, ((f i : ℤ) : ℝ) * a i) =
      ∏ i, ∑ s : ℤˣ, Real.exp (l * (((s : ℤ) : ℝ) * a i)) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Real.exp_sum, Finset.mul_sum]
  have h2 : ∀ i, ∑ s : ℤˣ, Real.exp (l * (((s : ℤ) : ℝ) * a i)) = 2 * Real.cosh (l * a i) := by
    intro i
    rw [show (univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide), Real.cosh_eq]
    simp; ring
  rw [h1]
  calc ∏ i, ∑ s : ℤˣ, Real.exp (l * (((s : ℤ) : ℝ) * a i))
      ≤ ∏ i, 2 * Real.exp ((l * a i) ^ 2 / 2) := by
        refine Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_
        intro i _
        rw [h2]
        exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq _) zero_le_two
    _ = Fintype.card (ι → ℤˣ) * Real.exp (l ^ 2 * (∑ i, a i ^ 2) / 2) := by
        rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.prod_const, Finset.card_univ]
        congr 1
        · simp
        · congr 1
          rw [Finset.mul_sum, Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by gcongr

private lemma second {G : Type} [AddCommGroup G] [Fintype G] (S : Finset (AddChar G ℂ))
    (f : AddChar G ℂ → ℤˣ) :
    ∑ x : G, ‖signedSum S f x‖ ^ 2 = Fintype.card G * S.card := by
  classical
  have h : (∑ x : G, ((‖signedSum S f x‖ ^ 2 : ℝ) : ℂ)) = Fintype.card G * S.card := by
    have e : ∀ x : G, ((‖signedSum S f x‖ ^ 2 : ℝ) : ℂ) =
        ∑ χ ∈ S, ∑ ψ ∈ S, (((f χ : ℤ) : ℂ) * ((f ψ : ℤ) : ℂ)) * (χ - ψ) x := by
      intro x
      rw [Complex.ofReal_pow, ← Complex.mul_conj', signedSum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun χ _ => Finset.sum_congr rfl fun ψ _ => ?_
      rw [AddChar.sub_apply, AddChar.map_neg_eq_conj, map_mul, map_intCast]
      ring
    simp only [e]
    rw [Finset.sum_comm]
    have : ∀ χ ∈ S, ∑ x : G, ∑ ψ ∈ S, (((f χ : ℤ) : ℂ) * ((f ψ : ℤ) : ℂ)) * (χ - ψ) x =
        Fintype.card G := by
      intro χ hχ
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, AddChar.sum_eq_ite, sub_eq_zero]
      rw [Finset.sum_eq_single χ]
      · rcases Int.units_eq_one_or (f χ) with h | h <;> simp [h]
      · intro ψ _ hne
        rw [if_neg (Ne.symm hne), mul_zero]
      · intro h; exact absurd hχ h
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast h

private lemma lower {G : Type} [AddCommGroup G] [Fintype G] (S : Finset (AddChar G ℂ))
    (f : AddChar G ℂ → ℤˣ) : Real.sqrt S.card ≤ ⨆ x : G, ‖signedSum S f x‖ := by
  have h : ∃ x ∈ (univ : Finset G), (S.card : ℝ) ≤ ‖signedSum S f x‖ ^ 2 := by
    apply Finset.exists_le_of_sum_le ⟨0, mem_univ _⟩
    rw [second, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨x, -, hx⟩ := h
  exact (Real.sqrt_le_iff.2 ⟨norm_nonneg _, hx⟩).trans
    (le_ciSup (f := fun x => ‖signedSum S f x‖) (Set.finite_range _).bddAbove x)

private lemma upper {G : Type} [AddCommGroup G] [Fintype G] (S : Finset (AddChar G ℂ))
    (hS : S.Nonempty) : ∃ f : AddChar G ℂ → ℤˣ, ∀ x : G,
      ‖signedSum S f x‖ ≤ 2 * Real.sqrt (S.card * Real.log (4 * Fintype.card G)) := by
  classical
  set k : ℝ := ((S.card : ℕ) : ℝ) with hkdef
  have hk : 0 < k := by simpa [k] using hS
  have hG : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
  set L := Real.log (4 * Fintype.card G)
  have hL : 0 < L := Real.log_pos (by linarith)
  set l := Real.sqrt (2 * L / k)
  have hl : 0 < l := Real.sqrt_pos.2 (by positivity)
  have hl2 : l ^ 2 = 2 * L / k := Real.sq_sqrt (by positivity)
  let re : G → AddChar G ℂ → ℝ := fun x χ => if χ ∈ S then (χ x).re else 0
  let im : G → AddChar G ℂ → ℝ := fun x χ => if χ ∈ S then (χ x).im else 0
  have hreS : ∀ f x, ∑ χ, ((f χ : ℤ) : ℝ) * re x χ = (signedSum S f x).re := by
    intro f x
    simp only [re, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, signedSum,
      Complex.re_sum]
    exact Finset.sum_congr rfl fun χ _ => by simp [Complex.mul_re]
  have himS : ∀ f x, ∑ χ, ((f χ : ℤ) : ℝ) * im x χ = (signedSum S f x).im := by
    intro f x
    simp only [im, mul_ite, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, signedSum,
      Complex.im_sum]
    exact Finset.sum_congr rfl fun χ _ => by simp [Complex.mul_im]
  have hn : ∀ (χ : AddChar G ℂ) x, (χ x).re ^ 2 + (χ x).im ^ 2 = 1 := by
    intro χ x
    have h := AddChar.norm_apply χ x
    have h2 := Complex.sq_norm (χ x)
    rw [h, Complex.normSq_apply] at h2
    linarith
  have hre2 : ∀ x, ∑ χ, re x χ ^ 2 ≤ k := by
    intro x
    simp only [re, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_ite_mem, Finset.univ_inter]
    calc ∑ χ ∈ S, (χ x).re ^ 2 ≤ ∑ χ ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun χ _ => by nlinarith [hn χ x, sq_nonneg (χ x).im]
      _ = k := by simp [k]
  have him2 : ∀ x, ∑ χ, im x χ ^ 2 ≤ k := by
    intro x
    simp only [im, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_ite_mem, Finset.univ_inter]
    calc ∑ χ ∈ S, (χ x).im ^ 2 ≤ ∑ χ ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun χ _ => by nlinarith [hn χ x, sq_nonneg (χ x).re]
      _ = k := by simp [k]
  let T : (AddChar G ℂ → ℤˣ) → G → ℝ := fun f x =>
    (Real.exp (l * (signedSum S f x).re) + Real.exp (-l * (signedSum S f x).re)) +
    (Real.exp (l * (signedSum S f x).im) + Real.exp (-l * (signedSum S f x).im))
  have hT : ∑ f, ∑ x, T f x ≤ ∑ f : AddChar G ℂ → ℤˣ, Real.exp (2 * L) := by
    rw [Finset.sum_comm]
    have hb : ∀ x, ∑ f, T f x ≤ 4 * (Fintype.card (AddChar G ℂ → ℤˣ) * Real.exp L) := by
      intro x
      have e1 : l ^ 2 * k / 2 = L := by rw [hl2]; field_simp
      have e2 : (-l) ^ 2 * k / 2 = L := by rw [neg_sq, e1]
      have a1 := expMoment (re x) k l (hre2 x)
      have a2 := expMoment (re x) k (-l) (hre2 x)
      have a3 := expMoment (im x) k l (him2 x)
      have a4 := expMoment (im x) k (-l) (him2 x)
      simp only [hreS, himS, e1, e2] at a1 a2 a3 a4
      simp only [T, Finset.sum_add_distrib]
      linarith
    refine (Finset.sum_le_sum fun x _ => hb x).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, Finset.card_univ,
      Finset.card_univ, two_mul L, Real.exp_add]
    have : Real.exp L = 4 * Fintype.card G := Real.exp_log (by linarith)
    rw [this]; ring
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le ⟨fun _ => 1, mem_univ _⟩ hT
  refine ⟨f, fun x => ?_⟩
  have hx : T f x ≤ Real.exp (2 * L) :=
    (Finset.single_le_sum (f := T f) (fun y _ => by positivity) (mem_univ x)).trans hf
  have p1 := Real.exp_pos (l * (signedSum S f x).re)
  have p2 := Real.exp_pos (-l * (signedSum S f x).re)
  have p3 := Real.exp_pos (l * (signedSum S f x).im)
  have p4 := Real.exp_pos (-l * (signedSum S f x).im)
  simp only [T] at hx
  have q1 : l * (signedSum S f x).re ≤ 2 * L := Real.exp_le_exp.1 (by linarith)
  have q2 : -l * (signedSum S f x).re ≤ 2 * L := Real.exp_le_exp.1 (by linarith)
  have q3 : l * (signedSum S f x).im ≤ 2 * L := Real.exp_le_exp.1 (by linarith)
  have q4 : -l * (signedSum S f x).im ≤ 2 * L := Real.exp_le_exp.1 (by linarith)
  have r1 : (l * (signedSum S f x).re) ^ 2 ≤ (2 * L) ^ 2 := sq_le_sq' (by linarith) q1
  have r2 : (l * (signedSum S f x).im) ^ 2 ≤ (2 * L) ^ 2 := sq_le_sq' (by linarith) q3
  rw [mul_pow, hl2] at r1 r2
  have c : 0 < 2 * L / k := by positivity
  have hfac : (2 * L) ^ 2 = 2 * L / k * (2 * L * k) := by field_simp
  rw [hfac] at r1 r2
  have s1 := le_of_mul_le_mul_left r1 c
  have s2 := le_of_mul_le_mul_left r2 c
  have hfin : ‖signedSum S f x‖ ^ 2 ≤ (2 * Real.sqrt (k * L)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Complex.sq_norm, Complex.normSq_apply]
    nlinarith
  exact le_of_sq_le_sq hfin (by positivity)

end Pf436143

theorem OMA.solution : type_of% @OMA.S_mo_436143_c2.main := by
  intro G _ _ S hS
  refine ⟨le_ciInf fun f => Pf436143.lower S f, ?_⟩
  obtain ⟨f, hf⟩ := Pf436143.upper S hS
  exact (ciInf_le ⟨0, by rintro _ ⟨g, rfl⟩; exact Real.iSup_nonneg fun _ => norm_nonneg _⟩ f).trans
    (ciSup_le hf)
