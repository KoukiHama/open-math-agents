import OMAStatements.S_mo_418748
import Mathlib

namespace OMA.Mo418748

open scoped ComplexOrder MatrixOrder
open Matrix MeasureTheory
open Set hiding diagonal

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

-- A common trace identity for the product and both quadratic terms.
private lemma spectral {d : ℕ} (U V : unitaryGroup (Fin d) ℂ) (a b : Fin d → ℝ)
    (W : Mat d) :
    trace (Wᴴ * Unitary.conjStarAlgAut ℂ _ U (diagonal (RCLike.ofReal ∘ a)) * W *
      Unitary.conjStarAlgAut ℂ _ V (diagonal (RCLike.ofReal ∘ b))) =
      ((∑ i, ∑ k, a i * b k * ‖(star U.1 * W * V.1) i k‖ ^ 2 : ℝ) : ℂ) := by
  trans trace ((star U.1 * W * V.1)ᴴ * diagonal (RCLike.ofReal ∘ a) * (star U.1 * W * V.1) *
    diagonal (RCLike.ofReal ∘ b))
  · simp only [Unitary.conjStarAlgAut_apply, conjTranspose_mul, star_eq_conjTranspose,
      conjTranspose_conjTranspose, ← Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [← Matrix.mul_assoc]
  generalize star U.1 * W * V.1 = C
  simp only [trace, diag, ↓mul_diagonal, Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  push_cast
  congr! 2 with i _ k
  simp [← Complex.conj_mul']
  ring

private lemma trace_rpow_mul_rpow {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (r s : ℝ) :
    trace (CFC.rpow X r * CFC.rpow Y s) =
      ((∑ i, ∑ k, hX.1.eigenvalues i ^ r * hY.1.eigenvalues k ^ s *
        ‖(star hX.1.eigenvectorUnitary.1 * hY.1.eigenvectorUnitary.1) i k‖ ^ 2 : ℝ) : ℂ) := by
  have h := spectral hX.1.eigenvectorUnitary hY.1.eigenvectorUnitary
    (hX.1.eigenvalues · ^ r) (hY.1.eigenvalues · ^ s) 1
  rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at h
  rw [← h]
  exact congr_arg₂ (fun A B => trace (A * B))
    ((CFC.rpow_eq_cfc_real hX.nonneg).trans (hX.1.cfc_eq _))
    ((CFC.rpow_eq_cfc_real hY.nonneg).trans (hY.1.cfc_eq _))

-- The same completed square gives both the lower bound and its optimizer.
-- At a joint zero eigenvalue the whole expression vanishes.
private lemma gap {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t) (c w : ℂ) :
    t⁻¹ * (x * ‖w‖ ^ 2) + y * ‖c - w‖ ^ 2 - x*y/(x+t*y)*‖c‖^2 =
      (x/t+y) * ‖w - ((t*y/(x+t*y) : ℝ) : ℂ)*c‖^2 := by
  by_cases h : x + t*y = 0
  · have : x = 0 := by nlinarith
    have : y = 0 := by nlinarith
    simp [*]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,sub_zero]
  field_simp
  ring

private noncomputable def psum {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) (t : ℝ) : ℝ :=
  ∑ i, ∑ k, hX.1.eigenvalues i * hY.1.eigenvalues k /
      (hX.1.eigenvalues i + t * hY.1.eigenvalues k) *
    ‖(star hX.1.eigenvectorUnitary.1 * hY.1.eigenvectorUnitary.1) i k‖ ^ 2

private lemma quad_eq {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {t : ℝ} (ht : 0 < t) (W : Mat d) :
    t⁻¹ * (trace (Wᴴ * X * W)).re + (trace ((1 - W)ᴴ * (1 - W) * Y)).re =
      psum hX hY t + ∑ i, ∑ k, (hX.1.eigenvalues i / t + hY.1.eigenvalues k) *
        ‖(star hX.1.eigenvectorUnitary.1 * W * hY.1.eigenvectorUnitary.1) i k -
          ((t * hY.1.eigenvalues k / (hX.1.eigenvalues i + t * hY.1.eigenvalues k) : ℝ) : ℂ) *
            (star hX.1.eigenvectorUnitary.1 * hY.1.eigenvectorUnitary.1) i k‖ ^ 2 := by
  have e : diagonal (RCLike.ofReal ∘ (1 : Fin d → ℝ) : Fin d → ℂ) = 1 := by
    simp [Function.comp_def]
  have h1 := spectral hX.1.eigenvectorUnitary hY.1.eigenvectorUnitary hX.1.eigenvalues 1 W
  have h2 := spectral hX.1.eigenvectorUnitary hY.1.eigenvectorUnitary 1 hY.1.eigenvalues (1 - W)
  rw [← hX.1.spectral_theorem, e, map_one, Matrix.mul_one] at h1
  rw [← hY.1.spectral_theorem, e, map_one, Matrix.mul_one] at h2
  rw [h1, h2]
  simp only [Complex.ofReal_re, psum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.sub_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.one_apply, mul_one, one_mul]
  linear_combination gap (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg k) ht
    ((star hX.1.eigenvectorUnitary.1 * hY.1.eigenvectorUnitary.1) i k)
    ((star hX.1.eigenvectorUnitary.1 * W * hY.1.eigenvectorUnitary.1) i k)

private lemma sum_psum_le {d n : ℕ}
    {X Y : Fin n → Mat d}
    (hX : ∀ j, (X j).PosSemidef) (hY : ∀ j, (Y j).PosSemidef)
    (hSX : (∑ j, X j).PosSemidef) (hSY : (∑ j, Y j).PosSemidef)
    {t : ℝ} (ht : 0 < t) :
    ∑ j, psum (hX j) (hY j) t ≤ psum hSX hSY t := by
  set U := hSX.1.eigenvectorUnitary
  set V := hSY.1.eigenvectorUnitary
  set C : Mat d := of fun i k => ((t * hSY.1.eigenvalues k /
    (hSX.1.eigenvalues i + t * hSY.1.eigenvalues k) : ℝ) : ℂ) * (star U.1 * V.1) i k with hC
  set W := U.1 * C * star V.1 with hW
  have h : star U.1 * W * V.1 = C := by
    simp only [hW, Matrix.mul_assoc]
    rw [Unitary.coe_star_mul_self, Matrix.mul_one, ← Matrix.mul_assoc, Unitary.coe_star_mul_self,
      Matrix.one_mul]
  have hS := quad_eq hSX hSY ht W
  simp only [U, V] at h hC
  simp only [h, hC, of_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, Finset.sum_const_zero, add_zero] at hS
  rw [← hS]
  simp only [Finset.mul_sum, Finset.sum_mul, trace_sum, Complex.re_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [quad_eq (hX j) (hY j) ht W]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => ?_)
  have := (hX j).eigenvalues_nonneg i
  have := (hY j).eigenvalues_nonneg k
  positivity

private lemma integrable_and_integral_term {r x y : ℝ} (hr : r ∈ Ioo 0 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IntegrableOn (fun t : ℝ => t ^ (r - 1) * (x * y / (x + t * y))) (Ioi 0) ∧
    (∫ t in Ioi 0, t ^ (r - 1) * (x * y / (x + t * y))) =
      x ^ r * y ^ (1 - r) * (∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1) := by
  rcases hy.eq_or_lt with rfl|hy
  · simp [Real.zero_rpow (sub_pos.mpr hr.2).ne']
  have hxy : 0 ≤ x / y := by positivity
  have heq : EqOn (fun t => y * Real.rpowIntegrand₀₁ r t (x / y))
      (fun t => t ^ (r - 1) * (x * y / (x + t * y))) (Ioi 0) := by
    intro t (ht : 0 < t)
    have : x + t * y ≠ 0 := by positivity
    simp only [Real.rpowIntegrand₀₁_eq_pow_div hr ht.le hxy]
    field_simp
    ring
  refine ⟨IntegrableOn.congr_fun ((Real.integrableOn_rpowIntegrand₀₁_Ioi hr hxy).const_mul y) heq
    measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    Real.integral_rpowIntegrand₀₁_eq_rpow_mul_const hr hxy, Real.div_rpow hx hy.le,
    Real.rpow_sub hy, Real.rpow_one]
  ring

private lemma integral_psum {d : ℕ} {X Y : Mat d}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∃ S : ℝ, trace (CFC.rpow X r * CFC.rpow Y (1 - r)) = S ∧
      IntegrableOn (fun t : ℝ => t ^ (r - 1) * psum hX hY t) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ (r - 1) * psum hX hY t = S * ∫ t in Ioi 0, Real.rpowIntegrand₀₁ r t 1 := by
  have h i k := integrable_and_integral_term hr (hX.eigenvalues_nonneg i) (hY.eigenvalues_nonneg k)
  have h1 i k := (h i k).1.mul_const
    (‖(star hX.1.eigenvectorUnitary.1 * hY.1.eigenvectorUnitary.1) i k‖ ^ 2)
  have h2 i := integrable_finsetSum Finset.univ fun k _ => h1 i k
  simp only [psum, Finset.mul_sum, ← mul_assoc (_ ^ (r - 1))]
  refine ⟨_, trace_rpow_mul_rpow hX hY r (1 - r), integrable_finsetSum _ fun i _ => h2 i, ?_⟩
  rw [integral_finsetSum _ fun i _ => h2 i, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => h1 i k, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_mul_const, (h i k).2, mul_right_comm]

private lemma superadd_posSemidef {d n : ℕ}
    {X Y : Fin n → Mat d}
    (hX : ∀ j, (X j).PosSemidef) (hY : ∀ j, (Y j).PosSemidef)
    {r : ℝ} (hr : r ∈ Ioo 0 1) :
    ∑ j, trace (CFC.rpow (X j) r * CFC.rpow (Y j) (1 - r)) ≤
      trace (CFC.rpow (∑ j, X j) r * CFC.rpow (∑ j, Y j) (1 - r)) := by
  have hSX := posSemidef_sum Finset.univ fun j _ => hX j
  have hSY := posSemidef_sum Finset.univ fun j _ => hY j
  choose S hS hI hE using fun j => integral_psum (hX j) (hY j) hr
  obtain ⟨T, hT, hTI, hTE⟩ := integral_psum hSX hSY hr
  rw [hT, Finset.sum_congr rfl fun j _ => hS j, ← Complex.ofReal_sum, Complex.real_le_real]
  refine le_of_mul_le_mul_right ?_ (Real.integral_rpowIntegrand₀₁_one_pos hr)
  simp only [Finset.sum_mul, ← hE, ← hTE]
  rw [← integral_finsetSum _ fun j _ => hI j]
  refine setIntegral_mono_on (integrable_finsetSum _ fun j _ => hI j) hTI measurableSet_Ioi
    fun t (ht : 0 < t) => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_psum_le hX hY hSX hSY ht) (Real.rpow_nonneg ht.le _)

private lemma cfc_rpow_rpow_inv {d : ℕ} {A : Mat d}
    (hA : A.PosSemidef) {p : ℝ} (hp : 0 < p) :
    CFC.rpow (CFC.rpow A p) (1 / p) = A :=
  (CFC.rpow_rpow_of_exponent_nonneg A _ _ hp.le (by positivity) hA.nonneg).trans
    (by rw [mul_one_div_cancel hp.ne', CFC.rpow_one A hA.nonneg])

end OMA.Mo418748

open scoped ComplexOrder MatrixOrder in
open OMA.Mo418748 in
theorem OMA.solution : type_of% @OMA.S_mo_418748.main := by
  intro d n p q hp hq hpq A B hA hB
  have hp0 : 0 < p := by linarith
  have h1r : 1 - 1 / p = 1 / q := by linarith
  have key := superadd_posSemidef (r := 1 / p)
    (X := fun j => CFC.rpow (A j) p) (Y := fun j => CFC.rpow (B j) q)
    (fun _ => Matrix.LE.le.posSemidef CFC.rpow_nonneg)
    (fun _ => Matrix.LE.le.posSemidef CFC.rpow_nonneg)
    ⟨by positivity, (div_lt_one hp0).2 hp⟩
  simp only [h1r, cfc_rpow_rpow_inv (hA _) hp0, cfc_rpow_rpow_inv (hB _) (zero_lt_one.trans hq)]
    at key
  rwa [Matrix.trace_sum]
