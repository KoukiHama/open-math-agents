import FormalConjectures.Arxiv.«2607.27197».MaxwellConjecture

/-!
Shortened version of the incumbent proof; the mathematical argument is the incumbent's:
gradient formula, explicit Hessian, radial classification of the stationary points, determinant
factorisation along each direction, and an injective parametrisation of the 21 critical points
(axial heights, angular directions, and radius and height pairs).
Changes: the second derivative is obtained by differentiating the gradient formula itself
(`fderiv_clm_apply`); nondegeneracy uses `Matrix.exists_mulVec_eq_zero_iff`; the planar radii
are shifted signed square roots; planar and off-plane points share one index; injectivity uses
`Function.Injective.sumElim`, and the set is counted as a preimage of the parametrisation's range.
-/

open Matrix
open Arxiv.«2607.27197»
open scoped Gradient

namespace MaxwellScratch

abbrev E := EuclideanSpace ℝ (Fin 3)

def radial (x y z : ℝ) : ℝ := 5 + 36 * (x ^ 2 + y ^ 2) - 144 * z ^ 2

def stationary (x y z : ℝ) : Prop :=
  x * radial x y z + 90 * (x ^ 2 - y ^ 2) = 0 ∧
  y * (radial x y z - 180 * x) = 0 ∧
  z * (-10 - 144 * (x ^ 2 + y ^ 2) + 96 * z ^ 2) = 0

theorem fderiv_coord (p : E) (i : Fin 3) : fderiv ℝ (fun q : E => q i) p = PiLp.proj 2 _ i :=
  (PiLp.hasFDerivAt_apply 2 p i).fderiv

theorem fderiv_phi (p v : E) :
    16 * fderiv ℝ phiZero p v =
      (p 0 * radial (p 0) (p 1) (p 2) + 90 * (p 0 ^ 2 - p 1 ^ 2)) * v 0 +
      p 1 * (radial (p 0) (p 1) (p 2) - 180 * p 0) * v 1 +
      p 2 * (-10 - 144 * (p 0 ^ 2 + p 1 ^ 2) + 96 * p 2 ^ 2) * v 2 := by
  unfold phiZero radial
  simp (disch := fun_prop) [fderiv_coord, fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul,
    fderiv_fun_pow]
  ring

theorem critical_iff (p : E) : ∇ phiZero p = 0 ↔ stationary (p 0) (p 1) (p 2) := by
  rw [gradient, LinearIsometryEquiv.map_eq_zero_iff]
  constructor
  · intro h
    have := fun i => (fderiv_phi p (EuclideanSpace.single i 1)).symm
    simpa [h, Fin.forall_fin_succ, stationary] using this
  · rintro ⟨hx, hy, hz⟩
    ext v
    simpa [hx, hy, hz] using fderiv_phi p v

def hess (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![radial x y z + 72 * x ^ 2 + 180 * x, 72 * x * y - 180 * y, -288 * x * z;
    72 * x * y - 180 * y, radial x y z + 72 * y ^ 2 - 180 * x, -288 * y * z;
    -288 * x * z, -288 * y * z, -10 - 144 * (x ^ 2 + y ^ 2) + 288 * z ^ 2]

theorem second_derivative (p v w : E) :
    16 * iteratedFDeriv ℝ 2 phiZero p ![v, w] =
      w.ofLp ⬝ᵥ (hess (p 0) (p 1) (p 2) *ᵥ v.ofLp) := by
  have hf : ContDiff ℝ 2 phiZero := by unfold phiZero; fun_prop
  have hd : Differentiable ℝ (fderiv ℝ phiZero) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have h := congrArg (fun g => fderiv ℝ g p v) (funext (fderiv_phi · w))
  simp (disch := fun_prop) [radial, fderiv_coord, fderiv_const_mul, fderiv_clm_apply,
    fderiv_fun_add, fderiv_fun_sub, fderiv_fun_mul, fderiv_fun_pow] at h
  simp [iteratedFDeriv_two_apply, hess, radial, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  linear_combination h

def direction (s x y : ℝ) : Prop :=
  (x = s ∧ y = 0) ∨ (x = -s / 2 ∧ y ^ 2 = 3 * s ^ 2 / 4)

def Q (s z : ℝ) : Prop :=
  (z = 0 ∧ 36 * s ^ 2 + 90 * s + 5 = 0) ∨
    (z ^ 2 = 5 / 48 + 3 / 2 * s ^ 2 ∧ (s = 1 / 6 ∨ s = 1 / 3))

theorem radial_classification {x y z : ℝ} (h : stationary x y z) :
    (x = 0 ∧ y = 0 ∧ (z = 0 ∨ z ^ 2 = 5 / 48)) ∨
    ∃ s ≠ 0, direction s x y ∧ radial x y z = -90 * s ∧ Q s z := by
  rcases h with ⟨hx, hy, hz⟩
  obtain ⟨rfl, rfl⟩ | ⟨s, hs, hdir, hr, hlin⟩ : (x = 0 ∧ y = 0) ∨
      ∃ s ≠ 0, direction s x y ∧ x ^ 2 + y ^ 2 = s ^ 2 ∧ radial x y z = -90 * s := by
    by_cases hy0 : y = 0
    · subst y
      exact (eq_or_ne x 0).imp (⟨·, rfl⟩) fun h => ⟨x, h, .inl ⟨rfl, rfl⟩, by ring,
        mul_left_cancel₀ h (by linear_combination hx)⟩
    · have hrad := (mul_eq_zero.1 hy).resolve_left hy0
      have hyx : y ^ 2 = 3 * x ^ 2 := by linear_combination -hx / 90 + x * hrad / 90
      refine .inr ⟨-2 * x, fun h => hy0 ?_, .inr ⟨by ring, by linear_combination hyx⟩,
        by linear_combination hyx, by linear_combination hrad⟩
      simpa [show x = 0 by linarith] using hyx
  · exact .inl ⟨rfl, rfl, (mul_eq_zero.1 hz).imp_right fun h => by linarith⟩
  · refine .inr ⟨s, hs, hdir, hlin, ?_⟩
    rw [radial, hr] at hlin
    rw [hr] at hz
    rcases mul_eq_zero.1 hz with rfl | hz
    · exact .inl ⟨rfl, by linarith⟩
    · have hz' : z ^ 2 = 5 / 48 + 3 / 2 * s ^ 2 := by linarith
      have : (s - 1 / 6) * (s - 1 / 3) = 0 := by
        linear_combination (hlin + 144 * hz') * (-1 / 180)
      exact .inr ⟨hz', by simpa [sub_eq_zero] using this⟩

theorem stationary_of_direction {s x y z : ℝ} (hdir : direction s x y) (hz : Q s z) :
    stationary x y z := by
  have hr : x ^ 2 + y ^ 2 = s ^ 2 := by
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, hy⟩
    · ring
    · linear_combination hy
  have hrad : radial x y z = -90 * s := by
    rw [radial, hr]
    rcases hz with ⟨rfl, hp⟩ | ⟨hz, rfl | rfl⟩
    · linear_combination hp
    all_goals rw [hz]; norm_num
  rw [stationary, hrad, hr]
  refine ⟨?_, ?_, ?_⟩
  · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, hy⟩
    · ring
    · linear_combination -90 * hy
  · rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> ring
  · rcases hz with ⟨rfl, -⟩ | ⟨hz, -⟩
    · ring
    · linear_combination 96 * z * hz

theorem hessianDet_ne_zero {x y z : ℝ} (h : stationary x y z) : (hess x y z).det ≠ 0 := by
  rcases radial_classification h with ⟨rfl, rfl, hz | hz⟩ | ⟨s, hs, hdir, hlin, hz⟩
  iterate 2 simp [hess, Matrix.det_fin_three, radial, hz] <;> norm_num
  rw [show (hess x y z).det = (-270 * s) * ((72 * s ^ 2 + 90 * s) *
      (-10 - 144 * s ^ 2 + 288 * z ^ 2) - (-288 * s * z) ^ 2) by
    simp [hess, Matrix.det_fin_three, hlin]
    rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, hy⟩
    · ring
    · linear_combination (29859840 * s * z ^ 2 -
        (25920 * s + 32400) * (288 * z ^ 2 - 10 - 144 * s ^ 2 - 144 * y ^ 2)) * hy]
  apply mul_ne_zero (mul_ne_zero (by norm_num) hs)
  rcases hz with ⟨rfl, hp⟩ | ⟨hz, rfl | rfl⟩
  · intro h
    rcases mul_eq_zero.1 (by linear_combination h :
      (72 * s ^ 2 + 90 * s) * (-10 - 144 * s ^ 2) = 0) with h | h <;> nlinarith [sq_nonneg s]
  all_goals norm_num [mul_pow, hz]

noncomputable def signedRoot (r : ℝ) (b : Bool) : ℝ := cond b (√r) (-√r)

theorem signedRoot_spec {r : ℝ} (hr : 0 ≤ r) (z : ℝ) : z ^ 2 = r ↔ ∃ b, z = signedRoot r b := by
  simp only [signedRoot, Bool.exists_bool, cond]
  rw [or_comm, ← sq_eq_sq_iff_eq_or_eq_neg, Real.sq_sqrt hr]

theorem signedRoot_inj {r : ℝ} (hr : 0 < r) : Function.Injective (signedRoot r) := by
  intro a b h
  have := Real.sqrt_pos.2 hr
  cases a <;> cases b <;> simp [signedRoot] at h ⊢ <;> linarith

theorem signedRoot_ne_zero {r : ℝ} (hr : 0 < r) (b : Bool) : signedRoot r b ≠ 0 := by
  cases b <;> simp [signedRoot, (Real.sqrt_pos.2 hr).ne']

noncomputable def angular (s : ℝ) : Fin 3 → ℝ × ℝ :=
  ![(s, 0), (-s / 2, √3 * s / 2), (-s / 2, -(√3 * s / 2))]

theorem angular_spec (s x y : ℝ) : direction s x y ↔ ∃ i, (x, y) = angular s i := by
  have h : 3 * s ^ 2 / 4 = (√3 * s / 2) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt] <;> norm_num
  simp [direction, angular, Fin.exists_fin_succ, h, sq_eq_sq_iff_eq_or_eq_neg, and_or_left]

theorem angular_inj {s t : ℝ} (hs : s ≠ 0) {i j : Fin 3} (h : angular s i = angular t j) :
    s = t ∧ i = j := by
  have cube (u : ℝ) (k) :
      (angular u k).1 ^ 3 - 3 * (angular u k).1 * (angular u k).2 ^ 2 = u ^ 3 := by
    fin_cases k <;> simp [angular] <;> ring_nf <;> norm_num <;> ring
  obtain rfl : s = t := (Odd.pow_inj (by decide : Odd 3)).1 (by rw [← cube s i, h, cube])
  refine ⟨rfl, ?_⟩
  have : √3 ≠ 0 := by positivity
  have h2 := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> simp [angular, hs] at h2 ⊢ <;> exact mul_ne_zero this hs (by linarith)

noncomputable def P : Bool ⊕ Bool × Bool → ℝ × ℝ :=
  Sum.elim (fun b => (signedRoot (205 / 144) b - 5 / 4, 0)) fun a =>
    (cond a.1 (1 / 3) (1 / 6), signedRoot (5 / 48 + 3 / 2 * cond a.1 (1 / 3) (1 / 6) ^ 2) a.2)

theorem P_spec (s z : ℝ) : Q s z ↔ ∃ j, (s, z) = P j := by
  constructor
  · rintro (⟨rfl, hp⟩ | ⟨hz, hs⟩)
    · obtain ⟨b, hb⟩ := (signedRoot_spec (by norm_num : (0 : ℝ) ≤ 205 / 144) (s + 5 / 4)).1
        (by linear_combination hp / 36)
      exact ⟨.inl b, by simp [P, ← hb]⟩
    · obtain ⟨b, rfl⟩ : ∃ b, s = cond b (1 / 3) (1 / 6) := Bool.exists_bool.2 hs
      obtain ⟨e, rfl⟩ := (signedRoot_spec (by positivity) z).1 hz
      exact ⟨.inr (b, e), rfl⟩
  · rintro ⟨b | ⟨b, e⟩, h⟩ <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    · have := (signedRoot_spec (by norm_num : (0 : ℝ) ≤ 205 / 144) _).2 ⟨b, rfl⟩
      exact .inl ⟨rfl, by simp only [P, Sum.elim_inl]; linear_combination 36 * this⟩
    · refine .inr ⟨(signedRoot_spec (by positivity) _).2 ⟨e, rfl⟩, ?_⟩
      cases b <;> simp [P]

theorem P_ne (j) : (P j).1 ≠ 0 := by
  intro h
  have := (P_spec (P j).1 _).2 ⟨j, rfl⟩
  rw [h] at this
  rcases this with ⟨-, hp⟩ | ⟨-, hs | hs⟩ <;> norm_num at *

theorem P_inj : Function.Injective P := by
  refine .sumElim (fun a b h => ?_) (fun ⟨a, e⟩ ⟨b, f⟩ h => ?_) fun a ⟨b, e⟩ h => ?_
  · exact signedRoot_inj (by norm_num : (0 : ℝ) < 205 / 144)
      (sub_left_inj.1 (congrArg Prod.fst h))
  · obtain rfl : a = b := by
      have := congrArg Prod.fst h
      revert this
      cases a <;> cases b <;> norm_num
    rw [show e = f from signedRoot_inj (by positivity) (congrArg Prod.snd h)]
  · exact signedRoot_ne_zero (by positivity) e (congrArg Prod.snd h).symm

noncomputable def coords : Option Bool ⊕ (Bool ⊕ Bool × Bool) × Fin 3 → Fin 3 → ℝ :=
  Sum.elim (fun a => ![0, 0, a.elim 0 (signedRoot (5 / 48))]) fun k =>
    ![(angular (P k.1).1 k.2).1, (angular (P k.1).1 k.2).2, (P k.1).2]

theorem coords_inj : Function.Injective coords := by
  refine .sumElim (fun a b h => ?_) (fun ⟨j, i⟩ ⟨k, l⟩ h => ?_) fun a ⟨j, i⟩ h => ?_
  · have hr : (0 : ℝ) < 5 / 48 := by norm_num
    exact (Option.injective_iff (f := (Option.elim · 0 (signedRoot (5 / 48))))).2
      ⟨signedRoot_inj hr, fun ⟨b, h⟩ => signedRoot_ne_zero hr b h⟩ (congrFun h 2)
  · obtain ⟨hs, rfl⟩ := angular_inj (P_ne j) (Prod.ext (congrFun h 0) (congrFun h 1))
    rw [P_inj (Prod.ext hs (congrFun h 2))]
  · exact P_ne j (angular_inj (t := 0) (j := 0) (P_ne j)
      (Prod.ext (congrFun h 0).symm (congrFun h 1).symm)).1

theorem stationary_iff (v : Fin 3 → ℝ) :
    stationary (v 0) (v 1) (v 2) ↔ v ∈ Set.range coords := by
  have axial (z : ℝ) :
      z = 0 ∨ z ^ 2 = 5 / 48 ↔ ∃ a : Option Bool, z = a.elim 0 (signedRoot (5 / 48)) := by
    rw [signedRoot_spec (by norm_num), Option.exists]; rfl
  constructor
  · intro h
    rw [← show ![v 0, v 1, v 2] = v from FinVec.etaExpand_eq v]
    rcases radial_classification h with ⟨hx, hy, hz⟩ | ⟨s, -, hdir, -, hz⟩
    · obtain ⟨a, ha⟩ := (axial _).1 hz
      exact ⟨.inl a, by rw [hx, hy, ha]; rfl⟩
    · obtain ⟨i, hi⟩ := (angular_spec _ _ _).1 hdir
      obtain ⟨j, hj⟩ := (P_spec _ _).1 hz
      exact ⟨.inr (j, i), by simp [coords, ← hj, ← hi]⟩
  · rintro ⟨a | ⟨j, i⟩, rfl⟩
    · rcases (axial _).2 ⟨a, rfl⟩ with h | h <;> norm_num [coords, stationary, radial, h, Matrix.cons_val_two]
    · exact stationary_of_direction ((angular_spec _ _ _).2 ⟨i, rfl⟩) ((P_spec _ _).2 ⟨j, rfl⟩)

end MaxwellScratch

open MaxwellScratch in
theorem OMA.solution : type_of% @Arxiv.«2607.27197».maxwell_conjecture.phiZero_critical_points := by
  refine ⟨?_, fun p hp v hv => ?_⟩
  · rw [show {p : E | ∇ phiZero p = 0} = WithLp.ofLp ⁻¹' Set.range coords from
        Set.ext fun p => (critical_iff p).trans (stationary_iff p.ofLp),
      Set.encard_preimage_of_bijective (WithLp.ofLp_bijective 2), ← Set.image_univ,
      coords_inj.encard_image, Set.encard_univ, ENat.card_eq_coe_fintype_card]
    rfl
  · by_contra! h
    exact hessianDet_ne_zero ((critical_iff p).1 hp) (Matrix.exists_mulVec_eq_zero_iff.1
      ⟨v.ofLp, by simpa, dotProduct_self_eq_zero.1
        ((second_derivative p v (.toLp 2 _)).symm.trans (by rw [h, mul_zero]))⟩)
