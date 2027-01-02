import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_counterexample_R1

/-! The coordinates, derivative and Hessian computations are adapted from
@luciusacarr’s merged proof of phiZero_critical_points (project PR #836).
The witness consists of three axial, six planar and twelve off-plane points. -/

open Matrix
open Arxiv.«2607.27197»
open scoped Gradient

namespace MaxwellWitness

abbrev E := EuclideanSpace ℝ (Fin 3)

def radial (x y z : ℝ) : ℝ := 5 + 36 * (x ^ 2 + y ^ 2) - 144 * z ^ 2

def stationary (x y z : ℝ) : Prop :=
  x * radial x y z + 90 * (x ^ 2 - y ^ 2) = 0 ∧
  y * (radial x y z - 180 * x) = 0 ∧
  z * (-10 - 144 * (x ^ 2 + y ^ 2) + 96 * z ^ 2) = 0

def hessianMatrix (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let H := radial x y z
  let b := 72 * x * y - 180 * y
  let c := -288 * x * z
  let e := -288 * y * z
  !![H + 72 * x ^ 2 + 180 * x, b, c; b, H + 72 * y ^ 2 - 180 * x, e;
    c, e, -10 - 144 * (x ^ 2 + y ^ 2) + 288 * z ^ 2]

private theorem contDiff_phi : ContDiff ℝ 2 phiZero := by
  unfold phiZero
  fun_prop

private theorem fderiv_phi (p v : E) :
    16 * fderiv ℝ phiZero p v =
      (p 0 * radial (p 0) (p 1) (p 2) + 90 * (p 0 ^ 2 - p 1 ^ 2)) * v 0 +
      (p 1 * (radial (p 0) (p 1) (p 2) - 180 * p 0)) * v 1 +
      (p 2 * (-10 - 144 * (p 0 ^ 2 + p 1 ^ 2) + 96 * p 2 ^ 2)) * v 2 := by
  rw [← (contDiff_phi.differentiable two_ne_zero p).lineDeriv_eq_fderiv]
  unfold lineDeriv phiZero radial
  simp (disch := fun_prop) [deriv_fun_add, deriv_fun_sub, deriv_fun_mul, deriv_fun_pow]
  ring

private theorem critical_of_coordinates (p : E) (hs : stationary (p 0) (p 1) (p 2)) :
    ∇ phiZero p = 0 := by
  have h : fderiv ℝ phiZero p = 0 := by
    ext v
    have := fderiv_phi p v
    rw [hs.1, hs.2.1, hs.2.2] at this
    simpa using this
  simp [gradient, h]

private theorem nondegenerate_of_det (p : E) (hd : (hessianMatrix (p 0) (p 1) (p 2)).det ≠ 0) :
    HasNondegenerateHessianAt phiZero p := by
  intro v hv
  let w : E := WithLp.toLp 2 (hessianMatrix (p 0) (p 1) (p 2) *ᵥ v.ofLp)
  refine ⟨w, fun h0 => hv <| WithLp.ofLp_injective _ <| eq_zero_of_mulVec_eq_zero hd <|
    dotProduct_self_eq_zero.mp (?_ : w.ofLp ⬝ᵥ w.ofLp = 0)⟩
  have h := ((contDiff_phi.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero p).hasFDerivAt
  have h2 := ((h.clm_apply (hasFDerivAt_const w p)).const_mul 16).hasLineDerivAt v
  simp only [HasLineDerivAt, fderiv_phi] at h2
  rw [iteratedFDeriv_two_apply] at h0
  have := h2.deriv
  simp (disch := fun_prop) [radial, deriv_fun_add, deriv_fun_sub, deriv_fun_mul, deriv_fun_pow] at this h0
  rw [h0, mul_zero] at this
  rw [← this]
  simp [w, hessianMatrix, radial, mulVec, dotProduct, Fin.sum_univ_three]
  ring

def direction (s x y : ℝ) : Prop :=
  (x = s ∧ y = 0) ∨ (x = -s / 2 ∧ y ^ 2 = 3 * s ^ 2 / 4)

private theorem direction_certificate {s x y z : ℝ} (hs : s ≠ 0) (hdir : direction s x y)
    (hz : (z = 0 ∧ 36 * s ^ 2 + 90 * s + 5 = 0) ∨
      (z ^ 2 = 5 / 48 + 3 / 2 * s ^ 2 ∧ (s = 1 / 6 ∨ s = 1 / 3))) :
    stationary x y z ∧ (hessianMatrix x y z).det ≠ 0 := by
  have hr : x ^ 2 + y ^ 2 = s ^ 2 := by
    obtain ⟨rfl, rfl⟩ | ⟨rfl, hy⟩ := hdir
    · ring
    · rw [hy]; ring
  have hrad : radial x y z = -90 * s := by
    rw [radial, hr]
    obtain ⟨rfl, hp⟩ | ⟨hz, rfl | rfl⟩ := hz
    · linarith
    all_goals rw [hz]; norm_num
  have hdet : (hessianMatrix x y z).det = -270 * s *
      ((72 * s ^ 2 + 90 * s) * (-10 - 144 * s ^ 2 + 288 * z ^ 2) - (-288 * s * z) ^ 2) := by
    simp [hessianMatrix, det_fin_three, hrad, hr]
    obtain ⟨rfl, rfl⟩ | ⟨rfl, hy⟩ := hdir
    · ring
    · ring_nf
      rw [hy]
      ring
  constructor
  · unfold stationary
    rw [hrad, hr]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, hy⟩ := hdir
      · ring
      · linear_combination -90 * hy
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, -⟩ := hdir <;> ring
    · obtain ⟨rfl, -⟩ | ⟨hz, -⟩ := hz
      · ring
      · rw [hz]; ring
  · rw [hdet]
    refine mul_ne_zero (mul_ne_zero (by norm_num) hs) ?_
    obtain ⟨rfl, hp⟩ | ⟨hz, rfl | rfl⟩ := hz
    · have h1 : 72 * s ^ 2 + 90 * s ≠ 0 := fun h => by
        obtain rfl : s = -1 / 9 := by linarith
        norm_num at hp
      simpa using mul_ne_zero h1 (show -10 - 144 * s ^ 2 < 0 by nlinarith).ne
    all_goals rw [mul_pow, hz]; norm_num

private noncomputable def signedRoot (r : ℝ) (b : Bool) : ℝ :=
  if b then Real.sqrt r else -Real.sqrt r

private theorem signedRoot_sq {r : ℝ} (hr : 0 ≤ r) (b : Bool) : signedRoot r b ^ 2 = r := by
  cases b <;> simp [signedRoot, Real.sq_sqrt hr]

private theorem signedRoot_inj {r : ℝ} (hr : 0 < r) : Function.Injective (signedRoot r) := by
  have hpos := Real.sqrt_pos.2 hr
  intro a b h
  cases a <;> cases b <;> simp [signedRoot] at h ⊢ <;> linarith only [h, hpos]

private theorem signedRoot_ne_zero {r : ℝ} (hr : 0 < r) (b : Bool) : signedRoot r b ≠ 0 := by
  have hpos := Real.sqrt_pos.2 hr
  cases b <;> simp [signedRoot, hpos.ne']

private noncomputable def planarRadii (b : Bool) : ℝ := (signedRoot 7380 b - 90) / 72

private theorem planarRadii_root (b : Bool) :
    36 * planarRadii b ^ 2 + 90 * planarRadii b + 5 = 0 := by
  unfold planarRadii
  linear_combination signedRoot_sq (by norm_num : (0 : ℝ) ≤ 7380) b / 144

private theorem planarRadii_neg (b : Bool) : planarRadii b < 0 := by
  have := signedRoot_sq (by norm_num : (0 : ℝ) ≤ 7380) b
  unfold planarRadii
  nlinarith

private noncomputable def angular (s : ℝ) : Option Bool → ℝ × ℝ
  | none => (s, 0)
  | some b => (-s / 2, signedRoot (3 * s ^ 2 / 4) b)

private theorem angular_direction (s : ℝ) : ∀ i, direction s (angular s i).1 (angular s i).2
  | none => .inl ⟨rfl, rfl⟩
  | some b => .inr ⟨rfl, signedRoot_sq (by positivity) b⟩

private theorem angular_inj {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0)
    {i j : Option Bool} (h : angular s i = angular t j) : s = t ∧ i = j := by
  obtain - | a := i <;> obtain - | b := j <;> simp only [angular, Prod.mk.injEq] at h
  · exact ⟨h.1, rfl⟩
  · exact (signedRoot_ne_zero (by positivity) b h.2.symm).elim
  · exact (signedRoot_ne_zero (by positivity) a h.2).elim
  · obtain rfl : s = t := by linarith
    exact ⟨rfl, congrArg _ (signedRoot_inj (by positivity) h.2)⟩

private theorem angular_ne_origin {s : ℝ} (hs : s ≠ 0) (i : Option Bool) : angular s i ≠ (0, 0) :=
  fun h => hs <| by cases i <;> simpa [angular] using congrArg Prod.fst h

private noncomputable def offRadius (b : Bool) : ℝ := if b then 1 / 3 else 1 / 6

private theorem offRadius_pos (b : Bool) : 0 < offRadius b := by
  cases b <;> norm_num [offRadius]

private abbrev CriticalIndex := Option Bool ⊕ Bool × Option Bool ⊕ Bool × Bool × Option Bool

private noncomputable def criticalCoordinates : CriticalIndex → (ℝ × ℝ) × ℝ
  | .inl i => (0, i.elim 0 (signedRoot (5 / 48)))
  | .inr (.inl (b, i)) => (angular (planarRadii b) i, 0)
  | .inr (.inr (b, e, i)) =>
      (angular (offRadius b) i, signedRoot (5 / 48 + 3 / 2 * offRadius b ^ 2) e)

private theorem criticalCoordinates_inj : Function.Injective criticalCoordinates := by
  intro a b h
  rcases a with a | ⟨a, i⟩ | ⟨a, e, i⟩ <;>
    rcases b with b | ⟨b, j⟩ | ⟨b, f, j⟩ <;>
    simp only [criticalCoordinates, Prod.mk.injEq] at h
  · obtain - | a := a <;> obtain - | b := b
    exacts [rfl, (signedRoot_ne_zero (by norm_num) b h.2.symm).elim,
      (signedRoot_ne_zero (by norm_num) a h.2).elim, by rw [signedRoot_inj (by norm_num) h.2]]
  · exact (angular_ne_origin (planarRadii_neg b).ne j h.1.symm).elim
  · exact (angular_ne_origin (offRadius_pos b).ne' j h.1.symm).elim
  · exact (angular_ne_origin (planarRadii_neg a).ne i h.1).elim
  · obtain ⟨hab, rfl⟩ := angular_inj (planarRadii_neg a).ne (planarRadii_neg b).ne h.1
    rw [signedRoot_inj (r := 7380) (by norm_num) (a₁ := a) (a₂ := b)
      (by unfold planarRadii at hab; linarith)]
  · exact (signedRoot_ne_zero (by positivity) f h.2.symm).elim
  · exact (angular_ne_origin (offRadius_pos a).ne' i h.1).elim
  · exact (signedRoot_ne_zero (by positivity) e h.2).elim
  · obtain ⟨hab, rfl⟩ := angular_inj (offRadius_pos a).ne' (offRadius_pos b).ne' h.1
    obtain rfl : a = b := by cases a <;> cases b <;> norm_num [offRadius] at hab <;> rfl
    rw [signedRoot_inj (by positivity) h.2]

private noncomputable def criticalPoint (i : CriticalIndex) : E :=
  let p := criticalCoordinates i
  WithLp.toLp 2 ![p.1.1, p.1.2, p.2]

private theorem criticalPoint_inj : Function.Injective criticalPoint := fun _ _ h =>
  criticalCoordinates_inj <| Prod.ext (Prod.ext (congrArg (fun p : E => p 0) h)
    (congrArg (fun p : E => p 1) h)) (congrArg (fun p : E => p 2) h)

private theorem coordinate_certificate : ∀ i, let p := criticalCoordinates i
    stationary p.1.1 p.1.2 p.2 ∧ (hessianMatrix p.1.1 p.1.2 p.2).det ≠ 0
  | .inl none => by
    norm_num [criticalCoordinates, stationary, radial, hessianMatrix, det_fin_three, cons_val_two]
  | .inl (some b) => by
    have := signedRoot_sq (by norm_num : (0 : ℝ) ≤ 5 / 48) b
    norm_num [criticalCoordinates, stationary, radial, hessianMatrix, det_fin_three, cons_val_two, this]
  | .inr (.inl (b, i)) => direction_certificate (planarRadii_neg b).ne (angular_direction _ i)
      (.inl ⟨rfl, planarRadii_root b⟩)
  | .inr (.inr (b, e, i)) => direction_certificate (offRadius_pos b).ne' (angular_direction _ i)
      (.inr ⟨signedRoot_sq (by positivity) e, by cases b <;> norm_num [offRadius]⟩)

end MaxwellWitness

open MaxwellWitness in
theorem OMA.solution : OMA.R_Arxiv_2607_27197_maxwell_conjecture_counterexample_R1.H1 := by
  refine ⟨Finset.univ.map ⟨criticalPoint, criticalPoint_inj⟩, by simp [CriticalIndex], fun p hp => ?_⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_map.mp hp
  exact ⟨critical_of_coordinates _ (coordinate_certificate i).1,
    nondegenerate_of_det _ (coordinate_certificate i).2⟩
