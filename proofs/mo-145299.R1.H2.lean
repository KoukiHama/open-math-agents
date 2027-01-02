import OMAReductions.R_mo_145299_R1

/- Real-part zero certificates for Vladimir Reshetnikov's question.
   Credit: @deetilya. Formal statement by @AkiRA-COM-FP, reduction by
   @MonMothma1ABY. The rational disks, estimates and their primitive
   recursion proofs below are adapted from H1 by @Qwert-ly.
   The rank condition in R1 is motivated by D. Richardson's method.
   Trace design by H4, quotient argument by Astra-Close, reviewed by 1c MAX. -/

namespace ZeroCert

open Filter Topology
open scoped Real

noncomputable section

/- Fractions need no normalization. The denominator field stores its predecessor. -/
abbrev Q := ℕ × ℕ × ℕ
abbrev G := Q × Q
abbrev Disk := G × Q
abbrev Entry := ℕ × Disk

def den (a : Q) := a.2.2 + 1
def v (a : Q) : ℝ := ((a.1 : ℝ) - a.2.1) / den a
def num (n : ℕ) : Q := (n,0,0)
def mesh (k : ℕ) : Q := (1,0,k)
def neg (a : Q) : Q := (a.2.1,a.1,a.2.2)
def plus (a b : Q) : Q :=
  (a.1 * den b + b.1 * den a, a.2.1 * den b + b.2.1 * den a, den a * den b - 1)
def times (a b : Q) : Q :=
  (a.1 * b.1 + a.2.1 * b.2.1, a.1 * b.2.1 + a.2.1 * b.1, den a * den b - 1)
def ltQ (a b : Q) : Bool :=
  decide ((plus b (neg a)).2.1 < (plus b (neg a)).1)
def mag (a : Q) := bif ltQ a (num 0) then neg a else a

lemma den_pos (a : Q) : 0 < den a := Nat.succ_pos _
lemma den_prod (a b : Q) : den a * den b - 1 + 1 = den a * den b :=
  Nat.sub_add_cancel (Nat.mul_pos (den_pos a) (den_pos b))

@[simp] lemma v_num (n : ℕ) : v (num n) = n := by simp [v, num, den]
@[simp] lemma v_mesh (k : ℕ) : v (mesh k) = 1 / ((k : ℝ) + 1) := by simp [v, mesh, den]
@[simp] lemma v_neg (a : Q) : v (neg a) = -v a := by
  simp only [v, neg, den, ← neg_div, neg_sub]
@[simp] lemma v_plus (a b : Q) : v (plus a b) = v a + v b := by
  have ha : (den a : ℝ) ≠ 0 := by exact_mod_cast (den_pos a).ne'
  have hb : (den b : ℝ) ≠ 0 := by exact_mod_cast (den_pos b).ne'
  unfold v
  rw [show den (plus a b) = den a * den b from den_prod a b]
  simp only [plus, Nat.cast_mul, Nat.cast_add]
  field_simp
  ring
@[simp] lemma v_times (a b : Q) : v (times a b) = v a * v b := by
  unfold v
  rw [show den (times a b) = den a * den b from den_prod a b, div_mul_div_comm]
  simp only [times, Nat.cast_mul, Nat.cast_add]
  ring

lemma sign (a : Q) : 0 < v a ↔ a.2.1 < a.1 := by
  have h : (0 : ℝ) < den a := by exact_mod_cast den_pos a
  rw [v, lt_div_iff₀ h, zero_mul, sub_pos, Nat.cast_lt]

@[simp] lemma ltQ_spec (a b : Q) : ltQ a b = true ↔ v a < v b := by
  rw [ltQ, decide_eq_true_eq, ← sign, v_plus, v_neg, ← sub_eq_add_neg, sub_pos]

@[simp] lemma v_mag (a : Q) : v (mag a) = |v a| := by
  by_cases h : v a < 0
  · have e : ltQ a (num 0) = true := by simpa using h
    simp [mag, e, abs_of_neg h]
  · have e : ltQ a (num 0) = false := Bool.eq_false_iff.mpr fun t =>
      h (by simpa only [v_num, Nat.cast_zero] using (ltQ_spec _ _).mp t)
    simp [mag, e, abs_of_nonneg (le_of_not_gt h)]

lemma between {a b : ℝ} (h : a < b) : ∃ q : Q, a < v q ∧ v q < b := by
  obtain ⟨r,hr,hs⟩ := exists_rat_btwn h
  refine ⟨(r.num.toNat,(-r.num).toNat,r.den - 1), ?_⟩
  have e (z : ℤ) : (z.toNat : ℝ) - (-z).toNat = z := by
    simpa only [Int.cast_sub, Int.cast_natCast] using
      congrArg (Int.cast : ℤ → ℝ) (Int.toNat_sub_toNat_neg z)
  change a < ((r.num.toNat : ℝ) - (-r.num).toNat) / (↑(r.den - 1 + 1 : ℕ) : ℝ) ∧
    ((r.num.toNat : ℝ) - (-r.num).toNat) / (↑(r.den - 1 + 1 : ℕ) : ℝ) < b
  rw [e, Nat.sub_add_cancel r.den_pos, ← Rat.cast_def]
  exact ⟨hr,hs⟩

def cv (a : G) : ℂ := ⟨v a.1, v a.2⟩
def size (z : ℂ) : ℝ := |z.re| + |z.im|
def mass (a : G) := plus (mag a.1) (mag a.2)
def diff (a b : G) : G := (plus a.1 (neg b.1), plus a.2 (neg b.2))
def prod (a b : G) : G :=
  (plus (times a.1 b.1) (neg (times a.2 b.2)), plus (times a.1 b.2) (times a.2 b.1))
def power (a : G) (n : ℕ) : G :=
  Nat.rec (motive := fun _ => G) (num 1,num 0) (fun _ x => prod x a) n

@[simp] lemma cv_re (a : G) : (cv a).re = v a.1 := rfl
@[simp] lemma cv_im (a : G) : (cv a).im = v a.2 := rfl
@[simp] lemma v_mass (a : G) : v (mass a) = size (cv a) := by simp [mass, size]
@[simp] lemma cv_diff (a b : G) : cv (diff a b) = cv a - cv b := by
  apply Complex.ext <;> simp [diff, sub_eq_add_neg]
@[simp] lemma cv_prod (a b : G) : cv (prod a b) = cv a * cv b := by
  apply Complex.ext
  · simp [prod, sub_eq_add_neg]
  · simp [prod]
@[simp] lemma cv_power (a : G) (n : ℕ) : cv (power a n) = cv a ^ n := by
  induction n with
  | zero =>
    change cv (num 1,num 0) = cv a ^ 0
    apply Complex.ext <;> simp
  | succ n ih =>
    change cv (prod (power a n) a) = _
    rw [cv_prod, ih, pow_succ]

lemma norm_size (z : ℂ) : ‖z‖ ≤ size z := Complex.norm_le_abs_re_add_abs_im _
lemma size_norm (z : ℂ) : size z ≤ 2 * ‖z‖ := by
  rw [two_mul]
  exact add_le_add (Complex.abs_re_le_norm _) (Complex.abs_im_le_norm _)
lemma size_nn (z : ℂ) : 0 ≤ size z := (norm_nonneg _).trans (norm_size z)
lemma size_cont : Continuous size :=
  Complex.continuous_re.abs.add Complex.continuous_im.abs

def center (d : Disk) := cv d.1
def rad (d : Disk) := v d.2
def Holds (d : Disk) (z : ℂ) := ‖z - center d‖ ≤ rad d
def point (a : G) : Disk := (a,num 0)
def unitI := point (num 0,num 1)
def mulD (d e : Disk) : Disk :=
  (prod d.1 e.1, plus (times (plus (mass d.1) d.2) e.2) (times (mass e.1) d.2))

@[simp] lemma center_point (a : G) : center (point a) = cv a := rfl
@[simp] lemma rad_point (a : G) : rad (point a) = 0 := by simp [rad, point]
@[simp] lemma center_I : center unitI = Complex.I := by
  rw [unitI, center_point]
  apply Complex.ext <;> simp
@[simp] lemma rad_I : rad unitI = 0 := rad_point _
@[simp] lemma center_mul (d e : Disk) : center (mulD d e) = center d * center e :=
  cv_prod _ _
@[simp] lemma rad_mul (d e : Disk) :
    rad (mulD d e) = (size (center d) + rad d) * rad e + size (center e) * rad d := by
  simp [rad, center, mulD]

variable {d e : Disk} {z w : ℂ}

lemma Holds.nn (h : Holds d z) : 0 ≤ rad d := (norm_nonneg _).trans h
lemma Holds.bound (h : Holds d z) : ‖z‖ ≤ size (center d) + rad d := by
  have t := norm_sub_norm_le z (center d)
  linarith only [t, norm_size (center d), show ‖z - center d‖ ≤ rad d from h]

lemma holds_point (a : G) : Holds (point a) (cv a) := by simp [Holds]

lemma Holds.mul (hz : Holds d z) (hw : Holds e w) : Holds (mulD d e) (z*w) := by
  rw [Holds, center_mul, rad_mul,
    show z*w - center d * center e = z*(w-center e) + center e*(z-center d) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hz.bound hw (norm_nonneg _) ((norm_nonneg _).trans hz.bound))
    (mul_le_mul (norm_size _) hz (norm_nonneg _) (size_nn _))

/- A rational Euler approximation with an explicit error bound. -/
def geom (x : Q) (n : ℕ) : Q :=
  Nat.rec (motive := fun _ => Q) (num 1) (fun _ y => times y x) n
@[simp] lemma v_geom (x : Q) (n : ℕ) : v (geom x n) = v x ^ n := by
  induction n with
  | zero => change v (num 1) = _; simp
  | succ n ih =>
    change v (times (geom x n) x) = _
    rw [v_times, ih, pow_succ]

def cap (d : Disk) := plus (mass d.1) d.2
def ready (d : Disk) (k : ℕ) := ltQ (times (cap d) (mesh k)) (num 1)
def base (a : G) (t : Q) : G := (plus (num 1) (times a.1 t), times a.2 t)
def width (c s t : Q) (n : ℕ) :=
  times (geom (plus (num 1) (times (num 2) (times c t))) n)
    (plus s (times (times c c) t))
def expo (d : Disk) (k : ℕ) : Disk :=
  (power (base d.1 (mesh k)) (k+1), width (cap d) d.2 (mesh k) (k+1))

lemma cap_eq (d : Disk) : v (cap d) = size (center d) + rad d := by
  simp [cap, center, rad]
lemma ready_iff (d : Disk) (k : ℕ) :
    ready d k = true ↔ v (cap d) * v (mesh k) < 1 := by
  simp only [ready, ltQ_spec, v_times, v_num, Nat.cast_one]
lemma mesh_pos (k : ℕ) : 0 < v (mesh k) := by rw [v_mesh]; positivity
lemma mesh_eq (k : ℕ) : (↑(k+1 : ℕ) : ℝ) * v (mesh k) = 1 := by
  rw [v_mesh, Nat.cast_add, Nat.cast_one, mul_one_div, div_self (by positivity)]
lemma center_expo (d : Disk) (k : ℕ) :
    center (expo d k) = (1 + center d * (v (mesh k) : ℂ)) ^ (k+1) := by
  have h (a : G) (t : Q) : cv (base a t) = 1 + cv a * (v t : ℂ) := by
    apply Complex.ext <;> simp [base]
  change cv (power (base d.1 (mesh k)) (k+1)) = (1 + cv d.1 * (v (mesh k) : ℂ)) ^ (k+1)
  rw [cv_power, h]
lemma rad_expo (d : Disk) (k : ℕ) :
    rad (expo d k) = (1 + 2 * (v (cap d) * v (mesh k))) ^ (k+1) *
      (rad d + v (cap d) * v (cap d) * v (mesh k)) := by
  simp only [rad, expo, width, v_times, v_geom, v_plus, v_num, Nat.cast_one, Nat.cast_ofNat]

lemma pow_error {x y : ℂ} {B E : ℝ} (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    (hy : ‖y‖ ≤ B) (he : ‖x-y‖ ≤ E) (n : ℕ) :
    ‖x^n - y^n‖ ≤ (n : ℝ) * B^n * E := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  have hp : 0 ≤ E := (norm_nonneg _).trans he
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1) - y^(n+1) = (x^n-y^n)*x + y^n*(x-y) by
      rw [pow_succ, pow_succ]; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow]
    calc
      _ ≤ ((n : ℝ)*B^n*E)*B + B^n*E :=
        add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
          (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hy _) he (norm_nonneg _) (by positivity))
      _ ≤ ((n : ℝ)*B^n*E)*B + B^n*E*B :=
        add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hB)
      _ = _ := by rw [Nat.cast_succ, pow_succ]; ring

lemma one_step {a z : ℂ} {C s t : ℝ} (ha : ‖a‖ ≤ C) (hz : ‖z‖ ≤ C)
    (hs : ‖z-a‖ ≤ s) (ht : 0 < t) (hc : C*t < 1) (n : ℕ) :
    ‖Complex.exp (z*t) ^ n - (1+a*t)^n‖ ≤
      (n : ℝ) * (1+2*(C*t))^n * ((s+C*C*t)*t) := by
  have hn : 0 ≤ C*t := mul_nonneg ((norm_nonneg _).trans hz) ht.le
  have hu : ‖z*t‖ ≤ C*t := by
    rw [norm_mul, Complex.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_right hz ht.le
  have h := hu.trans hc.le
  refine pow_error ?_ ?_ ?_ ?_ n
  · linarith only [hn]
  · have h₁ := Complex.norm_exp_sub_one_le h
    have h₂ := norm_sub_norm_le (Complex.exp (z*t)) (1 : ℂ)
    rw [norm_one] at h₂
    linarith only [h₁,h₂,hu]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, Complex.norm_of_nonneg ht.le]
    linarith only [mul_le_mul_of_nonneg_right ha ht.le,hn]
  · rw [show Complex.exp (z*t) - (1+a*t) =
        (Complex.exp (z*t) - 1 - z*t) + (z-a)*t by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg ht.le,
      show (s+C*C*t)*t = (C*t)^2 + s*t by ring]
    exact add_le_add ((Complex.norm_exp_sub_one_sub_id_le h).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu _)) (mul_le_mul_of_nonneg_right hs ht.le)

lemma Holds.expo_ok (h : Holds d z) {k : ℕ} (hk : ready d k = true) :
    Holds (expo d k) (Complex.exp z) := by
  have ha : ‖center d‖ ≤ v (cap d) := by
    rw [cap_eq]
    exact (norm_size _).trans (le_add_of_nonneg_right h.nn)
  have hz : ‖z‖ ≤ v (cap d) := by rw [cap_eq]; exact h.bound
  have t := one_step ha hz h (mesh_pos k) ((ready_iff d k).mp hk) (k+1)
  have he : (↑(k+1 : ℕ) : ℂ) * (v (mesh k) : ℂ) = 1 := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one] using
      congrArg Complex.ofReal (mesh_eq k)
  rw [← Complex.exp_nat_mul, mul_left_comm, he, mul_one] at t
  rw [Holds, center_expo, rad_expo]
  refine t.trans_eq ?_
  generalize (1 + 2 * (v (cap d) * v (mesh k))) ^ (k+1) = B
  generalize rad d + v (cap d) * v (cap d) * v (mesh k) = S
  calc
    _ = (↑(k+1 : ℕ) : ℝ) * v (mesh k) * (B*S) := by ring
    _ = B*S := by rw [mesh_eq, one_mul]

lemma expo_bound (d : Disk) (k : ℕ) (hs : 0 ≤ rad d) :
    rad (expo d k) ≤ Real.exp (2*v (cap d)) *
      (rad d + v (cap d)*v (cap d)*v (mesh k)) := by
  have hc : 0 ≤ v (cap d) := by rw [cap_eq]; exact add_nonneg (size_nn _) hs
  have ht := mesh_pos k
  rw [rad_expo]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc
    _ ≤ Real.exp (2 * (v (cap d) * v (mesh k))) ^ (k+1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      rw [← mul_assoc 2, mul_left_comm, mesh_eq, mul_one]

/- Strict tests. A positive disk around exp(iq/2) certifies q < π. -/
def positive (d : Disk) := ltQ d.2 d.1.1
lemma positive_iff (d : Disk) : positive d = true ↔ rad d < (center d).re :=
  ltQ_spec _ _
lemma Holds.pos (h : Holds d z) (p : positive d = true) : 0 < z.re := by
  have t := (Complex.abs_re_le_norm _).trans h
  rw [Complex.sub_re, abs_le] at t
  linarith only [t.1, (positive_iff d).mp p]

def angle (q : Q) : G := (num 0, times q (mesh 1))
def piTest (q : Q) (k : ℕ) :=
  ltQ (num 0) q && (ltQ q (num 4) && (ready (point (angle q)) k &&
    positive (expo (point (angle q)) k)))

lemma angle_re (q : Q) :
    (Complex.exp (cv (angle q))).re = Real.cos (v q / 2) := by
  rw [Complex.exp_re]
  norm_num [angle, div_eq_mul_inv]

lemma pi_sound {q : Q} {k : ℕ} (h : piTest q k = true) : v q < π := by
  simp only [piTest, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_ofNat] at h
  have p := ((holds_point _).expo_ok h.2.2.1).pos h.2.2.2
  rw [angle_re] at p
  by_contra! hn
  have t : 0 ≤ Real.cos (π - v q / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_gt_three], by linarith⟩
  rw [Real.cos_pi_sub] at t
  linarith

def lower (b : Bool) (q : ℝ) := bif b then (0 : ℝ) else -q
def upper (b : Bool) (q : ℝ) := bif b then 2*q else q
def Strip (b : Bool) (w : ℂ) := lower b π < w.im ∧ w.im < upper b π

lemma strip_unique {b : Bool} {x y : ℂ} (hx : Strip b x) (hy : Strip b y)
    (he : Complex.exp x = Complex.exp y) : x = y := by
  have aux {u v : ℂ} (hu : -π < u.im ∧ u.im < π) (hv : -π < v.im ∧ v.im < π)
      (h : Complex.exp u = Complex.exp v) : u = v := by
    rw [← Complex.log_exp hu.1 hu.2.le, h, Complex.log_exp hv.1 hv.2.le]
  cases b
  · exact aux hx hy he
  · let c : ℂ := ⟨0,π⟩
    have shift (u : ℂ) (h : Strip true u) : -π < (u-c).im ∧ (u-c).im < π := by
      change 0 < u.im ∧ u.im < 2*π at h
      rw [Complex.sub_im]
      change -π < u.im - π ∧ u.im - π < π
      constructor <;> linarith
    exact sub_left_inj.mp
      (aux (shift x hx) (shift y hy) (by rw [Complex.exp_sub, Complex.exp_sub, he]))

def margin (b : Bool) (q : Q) (f : Disk) :=
  ltQ (bif b then num 0 else neg q) (plus f.1.2 (neg f.2)) &&
    ltQ (plus f.1.2 f.2) (bif b then times (num 2) q else q)

lemma margin_iff (b : Bool) (q : Q) (f : Disk) : margin b q f = true ↔
    lower b (v q) < (center f).im - rad f ∧ (center f).im + rad f < upper b (v q) := by
  cases b <;> simp [margin, lower, upper, center, rad, sub_eq_add_neg]

lemma inside {b : Bool} {q : Q} {f : Disk} {u : ℂ} (hq : v q < π)
    (hm : margin b q f = true) (hu : Holds f u) : Strip b u := by
  have h := (margin_iff b q f).mp hm
  have t := (Complex.abs_im_le_norm _).trans hu
  rw [Complex.sub_im, abs_le] at t
  cases b <;> simp only [Strip, lower, upper, cond_true, cond_false] at h ⊢ <;>
    constructor <;> linarith

/- Moving the center by a logarithm of a number near one gives an exact
   preimage. The input disk provides a lower bound on the denominator. -/
lemma correction {a z : ℂ} {r : ℝ} (hz : z ≠ 0) (hr : 0 < r) (hs : r < 1)
    (he : 2 * ‖Complex.exp a - z‖ < ‖z‖ * r) :
    ∃ u : ℂ, Complex.exp u = z ∧ ‖u-a‖ ≤ r := by
  let x := (Complex.exp a - z) / z
  have hx : ‖x‖ < r/2 := by
    unfold x
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.mpr hz)]
    linarith only [he]
  have eq : 1 + x = Complex.exp a / z := by
    unfold x
    field_simp
    ring
  have hn : 1 + x ≠ 0 := eq.symm ▸ div_ne_zero (Complex.exp_ne_zero _) hz
  refine ⟨a - Complex.log (1+x), ?_, ?_⟩
  · rw [Complex.exp_sub, Complex.exp_log hn, eq, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  · rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    refine (Complex.norm_log_one_add_half_le_self (by linarith only [hx,hs])).trans ?_
    linarith only [hr,hx]

def gap (d e : Disk) := plus (plus (mass (diff e.1 d.1)) e.2) d.2
def floorQ (d : Disk) := plus (mass d.1) (neg (times (num 2) d.2))
def closeTest (d e : Disk) (r : Q) :=
  ltQ (times (num 4) (gap d e)) (times (floorQ d) r)

lemma close_iff (d e : Disk) (r : Q) : closeTest d e r = true ↔
    4 * (size (center e - center d) + rad e + rad d) <
      (size (center d) - 2 * rad d) * v r := by
  simp [closeTest, floorQ, gap, center, rad, sub_eq_add_neg]

lemma close_sound {r : Q} (hd : Holds d z) (he : Holds e w)
    (hr : 0 < v r) (hc : closeTest d e r = true) : 2 * ‖w-z‖ < ‖z‖ * v r := by
  have hw : ‖w-z‖ ≤ size (center e - center d) + rad e + rad d := by
    calc
      _ ≤ ‖w-center e‖ + ‖center e-center d‖ + ‖center d-z‖ :=
        (norm_sub_le_norm_sub_add_norm_sub w (center d) z).trans
          (add_le_add (norm_sub_le_norm_sub_add_norm_sub w (center e) (center d)) le_rfl)
      _ ≤ _ := by
        rw [norm_sub_rev (center d) z, add_comm (size _)]
        exact add_le_add (add_le_add he (norm_size _)) hd
  have hlow : size (center d) - 2 * rad d ≤ 2 * ‖z‖ := by
    have h := norm_sub_norm_le (center d) z
    rw [norm_sub_rev] at h
    linarith only [size_norm (center d), h, show ‖z-center d‖ ≤ rad d from hd]
  linarith only [hw, (close_iff d e r).mp hc, mul_le_mul_of_nonneg_right hlow hr.le]

def inverse (b : Bool) (d f : Disk) (q : Q) (j k : ℕ) :=
  piTest q j && (margin b q f && (ltQ (num 0) f.2 && (ltQ f.2 (num 1) &&
    (ready (point f.1) k && closeTest d (expo (point f.1) k) f.2))))

lemma inverse_sound {b : Bool} {f : Disk} {q : Q} {j k : ℕ}
    (hd : Holds d (Complex.exp w)) (hw : Strip b w) (h : inverse b d f q j k = true) :
    Holds f w := by
  simp only [inverse, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_zero, Nat.cast_one] at h
  obtain ⟨hp,hm,hr,hs,ht,hc⟩ := h
  have he := close_sound hd ((holds_point _).expo_ok ht) hr hc
  obtain ⟨u,hu,hu'⟩ := correction (Complex.exp_ne_zero _) hr hs he
  exact strip_unique (inside (pi_sound hp) hm hu') hw hu ▸ (show Holds f u from hu')

/- The two graphs share the same tags. Derivations only manipulate finite data. -/
def tag (b : Bool) (n : ℕ) := 4*n + (bif b then 4 else 3)

inductive Eval : ℕ → ℂ → Prop
  | leaf : Eval 0 Complex.I
  | exp {n z} : Eval n z → Eval (4*n+1) (Complex.exp z)
  | mul {n m z w} : Eval n z → Eval m w → Eval (4*Nat.pair n m+2) (z*w)
  | inv {n w} (b : Bool) : Eval n (Complex.exp w) → Strip b w → Eval (tag b n) w

inductive Deriv : Entry → Prop
  | leaf : Deriv (0,unitI)
  | exp {n d k} : Deriv (n,d) → ready d k = true → Deriv (4*n+1,expo d k)
  | mul {n m d e} : Deriv (n,d) → Deriv (m,e) → Deriv (4*Nat.pair n m+2,mulD d e)
  | inv {n d b f q j k} : Deriv (n,d) → inverse b d f q j k = true → Deriv (tag b n,f)

lemma tag_bounds (b : Bool) (n : ℕ) : 4*n+3 ≤ tag b n ∧ tag b n ≤ 4*n+4 := by
  cases b <;> simp only [tag, cond_true, cond_false] <;> omega

lemma tag_eq {b c : Bool} {n m : ℕ} (h : tag b n = tag c m) : b = c ∧ n = m := by
  cases b <;> cases c <;> simp [tag] at h ⊢ <;> omega

lemma sound {x : Entry} (hx : Deriv x) : ∀ m z, Eval m z → x.1 = m → Holds x.2 z := by
  induction hx with
  | leaf =>
    intro m z h he
    change 0 = m at he
    cases h with
    | leaf => simp [Holds]
    | exp => omega
    | mul => omega
    | @inv i _ b _ _ => have := tag_bounds b i; omega
  | @exp n d k _ hk ih =>
    intro m z h he
    change 4*n+1 = m at he
    cases h with
    | leaf => omega
    | @exp i _ h => exact (ih _ _ h (by change n = i; omega)).expo_ok hk
    | mul => omega
    | @inv i _ b _ _ => have := tag_bounds b i; omega
  | @mul n m d e _ _ ih jh =>
    intro l z h he
    change 4*Nat.pair n m+2 = l at he
    cases h with
    | leaf => omega
    | exp => omega
    | @mul i j _ _ hi hj =>
      obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp
        (show Nat.pair n m = Nat.pair i j by omega)
      exact (ih _ _ hi rfl).mul (jh _ _ hj rfl)
    | @inv i _ b _ _ => have := tag_bounds b i; omega
  | @inv n d b f q j k _ hk ih =>
    intro l z h he
    change tag b n = l at he
    have := tag_bounds b n
    cases h with
    | leaf => omega
    | exp => omega
    | mul => omega
    | inv c h hw =>
      obtain ⟨rfl,rfl⟩ := tag_eq he
      exact inverse_sound (ih _ _ h rfl) hw hk

/- Convergence is used only to choose finite witnesses. -/
abbrev Lim {α : Type} [TopologicalSpace α] (f : ℕ → α) (x : α) :=
  Tendsto f atTop (𝓝 x)

lemma mesh_lim : Lim (fun k => v (mesh k)) 0 := by
  simpa only [v_mesh] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

lemma from_below (a : ℝ) : ∃ q : ℕ → Q, (∀ k, v (q k) < a) ∧ Lim (fun k => v (q k)) a := by
  choose q hq using fun k => between (sub_lt_self a (mesh_pos k))
  refine ⟨q,fun k => (hq k).2,?_⟩
  have hl : Lim (fun k => a - v (mesh k)) a := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub mesh_lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun k => (hq k).1.le) (fun k => (hq k).2.le)

lemma gaussian (a : ℂ) : ∃ u : ℕ → G, Lim (fun k => cv (u k)) a := by
  obtain ⟨x,_,hx⟩ := from_below a.re
  obtain ⟨y,_,hy⟩ := from_below a.im
  refine ⟨fun k => (x k,y k),?_⟩
  have t := (Complex.continuous_ofReal.continuousAt.tendsto.comp hx).add
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hy).mul
      (tendsto_const_nhds (x := Complex.I)))
  have eq (u : G) : (v u.1 : ℂ) + (v u.2 : ℂ) * Complex.I = cv u :=
    Complex.re_add_im (cv u)
  rw [Complex.re_add_im] at t
  exact t.congr (fun k => eq (x k,y k))

lemma center_lim {D : ℕ → Disk} {x : ℕ → ℂ} (hx : Lim x z)
    (hd : ∀ᶠ k in atTop, Holds (D k) (x k)) (hr : Lim (fun k => rad (D k)) 0) :
    Lim (fun k => center (D k)) z := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hr.add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hd] with k hk
  refine (dist_triangle _ (x k) _).trans (add_le_add ?_ le_rfl)
  rw [dist_comm, dist_eq_norm]
  exact hk

lemma expo_lim {D : ℕ → Disk} {x : ℕ → ℂ} (hx : Lim x z)
    (hd : ∀ᶠ k in atTop, Holds (D k) (x k)) (hr : Lim (fun k => rad (D k)) 0) :
    (∀ᶠ k in atTop, ready (D k) k = true) ∧
    Lim (fun k => rad (expo (D k) k)) 0 ∧
    Lim (fun k => center (expo (D k) k)) (Complex.exp z) := by
  have ha := center_lim hx hd hr
  have hc : Lim (fun k => v (cap (D k))) (size z) := by
    simpa only [Lim, cap_eq, Function.comp_apply, add_zero] using
      (size_cont.continuousAt.tendsto.comp ha).add hr
  have ok : ∀ᶠ k in atTop, ready (D k) k = true := by
    simp only [ready_iff]
    exact (hc.mul mesh_lim).eventually (gt_mem_nhds (by simp))
  have bound := ((tendsto_const_nhds (x := (2 : ℝ))).mul hc).rexp.mul
    (hr.add ((hc.mul hc).mul mesh_lim))
  rw [mul_zero, add_zero, mul_zero] at bound
  have hs : Lim (fun k => rad (expo (D k) k)) 0 := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound ?_ ?_
    · filter_upwards [hd,ok] with k h ho using (h.expo_ok ho).nn
    · filter_upwards [hd] with k h using expo_bound _ _ h.nn
  refine ⟨ok,hs,center_lim (Complex.continuous_exp.continuousAt.tendsto.comp hx) ?_ hs⟩
  filter_upwards [hd,ok] with k h ho using h.expo_ok ho

lemma point_lim {u : ℕ → G} (hu : Lim (fun k => cv (u k)) z) :
    (∀ᶠ k in atTop, ready (point (u k)) k = true) ∧
    Lim (fun k => rad (expo (point (u k)) k)) 0 ∧
    Lim (fun k => center (expo (point (u k)) k)) (Complex.exp z) :=
  expo_lim (D := fun k => point (u k)) hu (Eventually.of_forall fun _ => holds_point _)
    (by simp only [rad_point]; exact tendsto_const_nhds)

lemma eventually_positive {D : ℕ → Disk} (hr : Lim (fun k => rad (D k)) 0)
    (ha : Lim (fun k => center (D k)) z) (hz : 0 < z.re) :
    ∀ᶠ k in atTop, positive (D k) = true := by
  simp only [positive_iff]
  exact hr.eventually_lt
    (Complex.continuous_re.continuousAt.tendsto.comp ha) hz

lemma pi_complete {q : Q} (h : 0 < v q) (hp : v q < π) : ∃ j, piTest q j = true := by
  have hz : 0 < (Complex.exp (cv (angle q))).re := by
    rw [angle_re]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  obtain ⟨ok,hr,ha⟩ := point_lim (u := fun _ => angle q) tendsto_const_nhds
  obtain ⟨j,hj,p⟩ := (ok.and (eventually_positive hr ha hz)).exists
  refine ⟨j,?_⟩
  simp only [piTest, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_zero, Nat.cast_ofNat]
  exact ⟨h,hp.trans Real.pi_lt_four,hj,p⟩

lemma margin_lim {b : Bool} {u : ℕ → G} {q : ℕ → Q} {r : Q}
    (hu : Lim (fun k => cv (u k)) w) (hq : Lim (fun k => v (q k)) π)
    (hl : lower b π < w.im - v r) (hh : w.im + v r < upper b π) :
    ∀ᶠ k in atTop, margin b (q k) (u k,r) = true := by
  have lo : Lim (fun k => lower b (v (q k))) (lower b π) := by
    cases b
    · exact hq.neg
    · exact tendsto_const_nhds
  have hi : Lim (fun k => upper b (v (q k))) (upper b π) := by
    cases b
    · exact hq
    · exact (tendsto_const_nhds (x := (2 : ℝ))).mul hq
  have t := Complex.continuous_im.continuousAt.tendsto.comp hu
  simp only [margin_iff]
  exact (lo.eventually_lt (t.sub tendsto_const_nhds) hl).and
    ((t.add tendsto_const_nhds).eventually_lt hi hh)

lemma close_lim {D E : ℕ → Disk} {r : Q} (hr : 0 < v r) (hz : z ≠ 0)
    (ha : Lim (fun k => center (D k)) z) (hs : Lim (fun k => rad (D k)) 0)
    (hb : Lim (fun k => center (E k)) z) (ht : Lim (fun k => rad (E k)) 0) :
    ∀ᶠ k in atTop, closeTest (D k) (E k) r = true := by
  have hp := (norm_pos_iff.mpr hz).trans_le (norm_size z)
  have left := (tendsto_const_nhds (x := (4 : ℝ))).mul
    (((size_cont.continuousAt.tendsto.comp (hb.sub ha)).add ht).add hs)
  have right := ((size_cont.continuousAt.tendsto.comp ha).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).mul hs)).mul (tendsto_const_nhds (x := v r))
  have zero : size 0 = 0 := by simp [size]
  simp only [close_iff]
  exact left.eventually_lt right (by simpa [zero] using mul_pos hp hr)

def Fine (n : ℕ) := ∀ ε : ℝ, 0 < ε → ∃ d : Disk, Deriv (n,d) ∧ rad d < ε

lemma sequence_of_fine {n : ℕ} (h : Eval n z) (f : Fine n) :
    ∃ D : ℕ → Disk, (∀ k, Deriv (n,D k)) ∧
      Lim (fun k => rad (D k)) 0 ∧ Lim (fun k => center (D k)) z := by
  choose D hd using fun k => f _ (mesh_pos k)
  have ok (k : ℕ) : Holds (D k) z := sound (hd k).1 n z h rfl
  have hr : Lim (fun k => rad (D k)) 0 :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds mesh_lim
      (fun k => (ok k).nn) (fun k => (hd k).2.le)
  exact ⟨D,fun k => (hd k).1,hr,
    center_lim tendsto_const_nhds (Eventually.of_forall ok) hr⟩

lemma fine_exp {n : ℕ} (h : Eval n z) (f : Fine n) : Fine (4*n+1) := by
  obtain ⟨D,hd,hr,_⟩ := sequence_of_fine h f
  have ok (k : ℕ) : Holds (D k) z := sound (hd k) n z h rfl
  obtain ⟨ho,hs,_⟩ := expo_lim (D := D) tendsto_const_nhds (Eventually.of_forall ok) hr
  intro ε hε
  obtain ⟨k,hk,ht⟩ := (ho.and (hs.eventually (gt_mem_nhds hε))).exists
  exact ⟨_,.exp (hd k) hk,ht⟩

lemma fine_mul {n m : ℕ} (h : Eval n z) (g : Eval m w) (f : Fine n) (p : Fine m) :
    Fine (4*Nat.pair n m+2) := by
  obtain ⟨D,hd,hs,ha⟩ := sequence_of_fine h f
  obtain ⟨E,he,ht,hb⟩ := sequence_of_fine g p
  have hr : Lim (fun k => rad (mulD (D k) (E k))) 0 := by
    simpa only [Lim, rad_mul, Function.comp_apply, mul_zero, add_zero] using
      (((size_cont.continuousAt.tendsto.comp ha).add hs).mul ht).add
        ((size_cont.continuousAt.tendsto.comp hb).mul hs)
  intro ε hε
  obtain ⟨k,hk⟩ := (hr.eventually (gt_mem_nhds hε)).exists
  exact ⟨_,.mul (hd k) (he k),hk⟩

lemma fine_inv {n : ℕ} {b : Bool} (h : Eval n (Complex.exp w)) (hw : Strip b w)
    (f : Fine n) : Fine (tag b n) := by
  intro ε hε
  have hmin : 0 < min (min ε 1) (min (w.im - lower b π) (upper b π - w.im)) :=
    lt_min (lt_min hε zero_lt_one) (lt_min (sub_pos.mpr hw.1) (sub_pos.mpr hw.2))
  obtain ⟨r,hr,hr'⟩ := between hmin
  simp only [lt_min_iff] at hr'
  obtain ⟨D,hd,hs,ha⟩ := sequence_of_fine h f
  obtain ⟨u,hu⟩ := gaussian w
  obtain ⟨q,hq,hπ⟩ := from_below π
  obtain ⟨ho,ht,hc⟩ := point_lim hu
  have hm := margin_lim (b := b) (r := r) hu hπ (by linarith [hr'.2.1]) (by linarith [hr'.2.2])
  have he := close_lim hr (Complex.exp_ne_zero w) ha hs hc ht
  obtain ⟨k,hk,hmk,hok,hek⟩ :=
    ((hπ.eventually (lt_mem_nhds Real.pi_pos)).and (hm.and (ho.and he))).exists
  obtain ⟨j,hj⟩ := pi_complete hk (hq k)
  refine ⟨(u k,r),Deriv.inv (b := b) (q := q k) (j := j) (k := k) (hd k) ?_,hr'.1.1⟩
  simp only [inverse, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_zero, Nat.cast_one]
  exact ⟨hj,hmk,hr,hr'.1.2,hok,hek⟩

lemma fine {n : ℕ} (h : Eval n z) : Fine n := by
  induction h with
  | leaf => exact fun _ hε => ⟨_,.leaf,rad_I.trans_lt hε⟩
  | exp h ih => exact fine_exp h ih
  | mul h g ih jh => exact fine_mul h g ih jh
  | inv b h hw ih => exact fine_inv h hw ih

abbrev Args := Bool × Disk × Q × ℕ × ℕ
def checkInv (a : Args) (d : Disk) :=
  inverse a.1 d a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
/- Primitive recursion on the raw codes. All powers are ordinary folds
   over a natural number. -/
section Computability

variable {α : Type} [Primcodable α]

lemma pr_den : Primrec den :=
  Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)

lemma pr_mesh : Primrec mesh :=
  (Primrec.const 1).pair ((Primrec.const 0).pair Primrec.id)

lemma pr_neg : Primrec neg :=
  (Primrec.fst.comp Primrec.snd).pair (Primrec.fst.pair (Primrec.snd.comp Primrec.snd))

lemma pr_den_prod : Primrec₂ (fun a b : Q => den a * den b - 1) :=
  (Primrec.nat_sub.comp (Primrec.nat_mul.comp (pr_den.comp Primrec.fst)
    (pr_den.comp Primrec.snd)) (Primrec.const 1)).to₂

lemma pr_plus : Primrec₂ plus := by
  have row (f : Q → ℕ) (hf : Primrec f) :
      Primrec (fun p : Q × Q => f p.1 * den p.2 + f p.2 * den p.1) :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (hf.comp Primrec.fst) (pr_den.comp Primrec.snd))
      (Primrec.nat_mul.comp (hf.comp Primrec.snd) (pr_den.comp Primrec.fst))
  change Primrec (fun p : Q × Q => plus p.1 p.2)
  exact (row _ Primrec.fst).pair ((row _ (Primrec.fst.comp Primrec.snd)).pair
    (pr_den_prod.comp Primrec.fst Primrec.snd))

lemma pr_times : Primrec₂ times := by
  have row (f g : Q → ℕ) (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun p : Q × Q => p.1.1 * f p.2 + p.1.2.1 * g p.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (hf.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (hg.comp Primrec.snd))
  change Primrec (fun p : Q × Q => times p.1 p.2)
  have m : Primrec (fun a : Q => a.2.1) := Primrec.fst.comp Primrec.snd
  exact (row _ _ Primrec.fst m).pair ((row _ _ m Primrec.fst).pair
    (pr_den_prod.comp Primrec.fst Primrec.snd))

lemma pr_ltQ : Primrec₂ ltQ := by
  have t : Primrec (fun p : Q × Q => plus p.2 (neg p.1)) :=
    pr_plus.comp Primrec.snd (pr_neg.comp Primrec.fst)
  exact (Primrec.nat_lt.decide.comp (Primrec.fst.comp (Primrec.snd.comp t))
    (Primrec.fst.comp t)).to₂

lemma pr_mag : Primrec mag :=
  Primrec.cond (pr_ltQ.comp Primrec.id (Primrec.const (num 0))) pr_neg Primrec.id

lemma pr_mass : Primrec mass :=
  pr_plus.comp (pr_mag.comp Primrec.fst) (pr_mag.comp Primrec.snd)

lemma pr_diff : Primrec₂ diff := by
  have row (f : G → Q) (hf : Primrec f) :
      Primrec (fun p : G × G => plus (f p.1) (neg (f p.2))) :=
    pr_plus.comp (hf.comp Primrec.fst) (pr_neg.comp (hf.comp Primrec.snd))
  exact ((row _ Primrec.fst).pair (row _ Primrec.snd)).to₂

lemma pr_prod : Primrec₂ prod := by
  have t (f g : G → Q) (hf : Primrec f) (hg : Primrec g) :
      Primrec (fun p : G × G => times (f p.1) (g p.2)) :=
    pr_times.comp (hf.comp Primrec.fst) (hg.comp Primrec.snd)
  exact ((pr_plus.comp (t _ _ Primrec.fst Primrec.fst)
      (pr_neg.comp (t _ _ Primrec.snd Primrec.snd))).pair
    (pr_plus.comp (t _ _ Primrec.fst Primrec.snd) (t _ _ Primrec.snd Primrec.fst))).to₂

lemma pr_power : Primrec₂ power := by
  change Primrec (fun p : G × ℕ => power p.1 p.2)
  exact Primrec.nat_rec' (h := fun (p : G × ℕ) (q : ℕ × G) => prod q.2 p.1)
    Primrec.snd (Primrec.const (num 1,num 0))
    (pr_prod.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂

lemma pr_geom : Primrec₂ geom := by
  change Primrec (fun p : Q × ℕ => geom p.1 p.2)
  exact Primrec.nat_rec' (h := fun (p : Q × ℕ) (q : ℕ × Q) => times q.2 p.1)
    Primrec.snd (Primrec.const (num 1))
    (pr_times.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂

lemma pr_point : Primrec point := Primrec.id.pair (Primrec.const (num 0))

lemma pr_cap : Primrec cap :=
  pr_plus.comp (pr_mass.comp Primrec.fst) Primrec.snd

lemma pr_mulD : Primrec₂ mulD :=
  ((pr_prod.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (pr_plus.comp
      (pr_times.comp (pr_cap.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (pr_times.comp (pr_mass.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.fst)))).to₂

lemma pr_ready : Primrec₂ ready :=
  (pr_ltQ.comp (pr_times.comp (pr_cap.comp Primrec.fst) (pr_mesh.comp Primrec.snd))
    (Primrec.const (num 1))).to₂

lemma pr_base : Primrec₂ base :=
  ((pr_plus.comp (Primrec.const (num 1))
    (pr_times.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).pair
      (pr_times.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂

lemma pr_width {c s t : α → Q} {n : α → ℕ} (hc : Primrec c) (hs : Primrec s)
    (ht : Primrec t) (hn : Primrec n) :
    Primrec (fun x => width (c x) (s x) (t x) (n x)) :=
  pr_times.comp (pr_geom.comp (pr_plus.comp (Primrec.const (num 1))
    (pr_times.comp (Primrec.const (num 2)) (pr_times.comp hc ht))) hn)
    (pr_plus.comp hs (pr_times.comp (pr_times.comp hc hc) ht))

lemma pr_expo : Primrec₂ expo := by
  have t : Primrec (fun p : Disk × ℕ => mesh p.2) := pr_mesh.comp Primrec.snd
  have n : Primrec (fun p : Disk × ℕ => p.2 + 1) :=
    Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  exact ((pr_power.comp (pr_base.comp (Primrec.fst.comp Primrec.fst) t) n).pair
    (pr_width (pr_cap.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) t n)).to₂

lemma pr_positive : Primrec positive :=
  pr_ltQ.comp Primrec.snd (Primrec.fst.comp Primrec.fst)

lemma pr_angle : Primrec angle :=
  (Primrec.const (num 0)).pair (pr_times.comp Primrec.id (Primrec.const (mesh 1)))

lemma pr_piTest : Primrec₂ piTest := by
  have t : Primrec (fun p : Q × ℕ => point (angle p.1)) :=
    pr_point.comp (pr_angle.comp Primrec.fst)
  exact (Primrec.and.comp (pr_ltQ.comp (Primrec.const (num 0)) Primrec.fst)
    (Primrec.and.comp (pr_ltQ.comp Primrec.fst (Primrec.const (num 4)))
      (Primrec.and.comp (pr_ready.comp t Primrec.snd)
        (pr_positive.comp (pr_expo.comp t Primrec.snd))))).to₂

lemma pr_margin {b : α → Bool} {q : α → Q} {f : α → Disk}
    (hb : Primrec b) (hq : Primrec q) (hf : Primrec f) :
    Primrec (fun x => margin (b x) (q x) (f x)) := by
  have y := Primrec.snd.comp (Primrec.fst.comp hf)
  have r := Primrec.snd.comp hf
  exact Primrec.and.comp
    (pr_ltQ.comp (Primrec.cond hb (Primrec.const (num 0)) (pr_neg.comp hq))
      (pr_plus.comp y (pr_neg.comp r)))
    (pr_ltQ.comp (pr_plus.comp y r)
      (Primrec.cond hb (pr_times.comp (Primrec.const (num 2)) hq) hq))

lemma pr_gap : Primrec₂ gap :=
  (pr_plus.comp (pr_plus.comp (pr_mass.comp (pr_diff.comp (Primrec.fst.comp Primrec.snd)
    (Primrec.fst.comp Primrec.fst))) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.fst)).to₂

lemma pr_floorQ : Primrec floorQ :=
  pr_plus.comp (pr_mass.comp Primrec.fst)
    (pr_neg.comp (pr_times.comp (Primrec.const (num 2)) Primrec.snd))

lemma pr_close {d e : α → Disk} {r : α → Q} (hd : Primrec d) (he : Primrec e)
    (hr : Primrec r) : Primrec (fun x => closeTest (d x) (e x) (r x)) :=
  pr_ltQ.comp (pr_times.comp (Primrec.const (num 4)) (pr_gap.comp hd he))
    (pr_times.comp (pr_floorQ.comp hd) hr)

lemma pr_checkInv : Primrec₂ checkInv := by
  have a : Primrec (fun p : Args × Disk => p.1.2) := Primrec.snd.comp Primrec.fst
  have b : Primrec (fun p : Args × Disk => p.1.1) := Primrec.fst.comp Primrec.fst
  have f := Primrec.fst.comp a
  have q := Primrec.fst.comp (Primrec.snd.comp a)
  have t := Primrec.snd.comp (Primrec.snd.comp a)
  have r := Primrec.snd.comp f
  have u := pr_point.comp (Primrec.fst.comp f)
  have k := Primrec.snd.comp t
  exact (Primrec.and.comp (pr_piTest.comp q (Primrec.fst.comp t))
    (Primrec.and.comp (pr_margin b q f)
      (Primrec.and.comp (pr_ltQ.comp (Primrec.const (num 0)) r)
        (Primrec.and.comp (pr_ltQ.comp r (Primrec.const (num 1)))
          (Primrec.and.comp (pr_ready.comp u k)
            (pr_close Primrec.snd (pr_expo.comp u k) r)))))).to₂

lemma pr_tag : Primrec₂ tag :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.snd)
    (Primrec.cond Primrec.fst (Primrec.const 4) (Primrec.const 3))).to₂

end Computability
end

end ZeroCert

namespace ZeroCert
open Encodable

/- A finite family of primitive recursive inference rules has an
   enumerable least closed set. The certificate lists rule instances. -/
section Horn
variable {F : Type} [Primcodable F] [Inhabited F]

abbrev Clause (F : Type) := List F × F

def Closed (D : F → Prop) (c : Clause F) : Prop :=
  (∀ x ∈ c.1, D x) → D c.2

def Presented (P : (F → Prop) → Prop) :=
  ∃ g : ℕ → Clause F, Primrec g ∧ ∀ D, P D ↔ ∀ i, Closed D (g i)

omit [Inhabited F] in
lemma Presented.both {P Q : (F → Prop) → Prop} (p : Presented P) (q : Presented Q) :
    Presented (fun D => P D ∧ Q D) := by
  obtain ⟨f,hf,u⟩ := p
  obtain ⟨g,hg,v⟩ := q
  let h := fun n : ℕ => bif n.bodd then f n.div2 else g n.div2
  refine ⟨h, Primrec.cond Primrec.nat_bodd (hf.comp Primrec.nat_div2)
    (hg.comp Primrec.nat_div2), ?_⟩
  intro D
  dsimp only
  rw [u,v]
  constructor
  · rintro ⟨a,b⟩ n
    unfold h
    cases n.bodd
    · exact b _
    · exact a _
  · intro a
    exact ⟨fun n => by simpa [h, Nat.bodd_bit, Nat.div2_bit] using a (Nat.bit true n),
      fun n => by simpa [h, Nat.bodd_bit, Nat.div2_bit] using a (Nat.bit false n)⟩

def fetch (A : Type) [Primcodable A] [Inhabited A] (n : ℕ) :=
  (decode (α := A) n).getD default

lemma pr_fetch (A : Type) [Primcodable A] [Inhabited A] :
    Primrec (fetch A) := Primrec.option_getD_default.comp Primrec.decode

@[simp] lemma fetch_encode {A : Type} [Primcodable A] [Inhabited A] (a : A) :
    fetch A (encode a) = a := by simp [fetch]

lemma present {A : Type} [Primcodable A] [Inhabited A] {P : (F → Prop) → Prop}
    (f : A → Clause F) (b : A → Bool) (hf : Primrec f) (hb : Primrec b)
    (spec : ∀ D, P D ↔ ∀ a, b a = true → Closed D (f a)) : Presented P := by
  let t : Clause F := ([default],default)
  let g := fun a => bif b a then f a else t
  have pg : Primrec g := Primrec.cond hb hf (Primrec.const t)
  refine ⟨_, pg.comp (pr_fetch A), ?_⟩
  intro D
  rw [spec]
  constructor
  · intro h i
    dsimp only [g]
    cases e : b (fetch A i)
    · exact fun hh => hh _ (by simp [t])
    · exact h _ e
  · intro h a ha
    simpa only [g,fetch_encode,ha,cond_true] using h (encode a)

variable [DecidableEq F]

def fire (c : Clause F) (s : List F) : List F :=
  if ∀ a ∈ c.1, a ∈ s then c.2 :: s else s

def play (g : ℕ → Clause F) (l : List ℕ) (s : List F) :=
  l.foldr (fun i t => fire (g i) t) s

omit [Primcodable F] [Inhabited F] in
lemma play_ext (g : ℕ → Clause F) (l : List ℕ) {s t : List F} (h : s ⊆ t) :
    play g l s ⊆ play g l t := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    change fire (g i) (play g l s) ⊆ fire (g i) (play g l t)
    unfold fire
    split
    · rename_i he
      rw [if_pos (fun a ha => ih (he a ha))]
      exact List.cons_subset_cons _ ih
    · split
      · exact fun _ hx => List.mem_cons_of_mem _ (ih hx)
      · exact ih

omit [Primcodable F] [Inhabited F] in
lemma play_in (g : ℕ → Clause F) (l : List ℕ) (s : List F) : s ⊆ play g l s := by
  induction l with
  | nil => exact fun _ hx => hx
  | cons i l ih =>
    change s ⊆ fire (g i) (play g l s)
    unfold fire
    split
    · exact fun _ hx => List.mem_cons_of_mem _ (ih hx)
    · exact ih

def Least (P : (F → Prop) → Prop) (x : F) := ∀ D, P D → D x

omit [Inhabited F] in
lemma Presented.build {P : (F → Prop) → Prop} (p : Presented P) :
    P (Least P) ∧ ∃ d : F × ℕ → Bool, Primrec d ∧
      ∀ x, Least P x ↔ ∃ j, d (x,j) = true := by
  obtain ⟨g,hg,h⟩ := p
  let R := fun x => ∃ l, x ∈ play g l []
  have collect (u : List F) (hu : ∀ x ∈ u, R x) : ∃ l, u ⊆ play g l [] := by
    induction u with
    | nil => exact ⟨[], List.nil_subset _⟩
    | cons x u ih =>
      obtain ⟨a,ha⟩ := hu x List.mem_cons_self
      obtain ⟨b,hb⟩ := ih (fun y hy => hu y (List.mem_cons_of_mem _ hy))
      refine ⟨a ++ b, ?_⟩
      rw [play, List.foldr_append]
      exact List.cons_subset.mpr ⟨play_ext g a (List.nil_subset (play g b [])) ha,
        fun _ hy => play_in g a (play g b []) (hb hy)⟩
  have hr : P R := by
    apply (h R).mpr
    intro i hi
    obtain ⟨l,hl⟩ := collect _ hi
    refine ⟨i :: l, ?_⟩
    change (g i).2 ∈ fire (g i) (play g l [])
    rw [fire, if_pos (fun _ ha => hl ha)]
    exact List.mem_cons_self
  have eq : Least P = R := by
    funext x
    apply propext
    refine ⟨fun hx => hx R hr, ?_⟩
    rintro ⟨l,hl⟩ D hd
    induction l generalizing x with
    | nil => exact False.elim (List.not_mem_nil hl)
    | cons i l ih =>
      change x ∈ fire (g i) (play g l []) at hl
      unfold fire at hl
      split at hl
      · rename_i hm
        rcases List.mem_cons.mp hl with rfl|hx
        · exact (h D).mp hd i (fun _ ha => ih _ (hm _ ha))
        · exact ih _ hx
      · exact ih _ hl
  rw [eq]
  have mem : PrimrecRel (fun x : F => fun s : List F => x ∈ s) :=
    Primrec.eq.exists_mem_list.swap.of_eq (by simp)
  have pf : Primrec₂ (@fire F _) :=
    (Primrec.ite (mem.forall_mem_list.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) Primrec.snd).to₂
  have pp : Primrec (fun l => play g l []) :=
    Primrec.list_foldr (h := fun _ p => fire (g p.1) p.2) Primrec.id (Primrec.const [])
      (pf.comp (hg.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  refine ⟨hr, _, (mem.comp Primrec.fst (pp.comp ((pr_fetch (List ℕ)).comp Primrec.snd))).decide, ?_⟩
  intro x
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨l,hl⟩ => ⟨encode l, by simpa using hl⟩, fun ⟨_,hj⟩ => ⟨_,hj⟩⟩

end Horn
end ZeroCert

namespace ZeroCert
open Filter Topology
open scoped Real ComplexConjugate
noncomputable section

/- The syntax of ring expressions uses pairing, with a tag on the outside.
   Its interpretation has no role in the computation. -/
def opp (x : ℕ) := Nat.pair 1 x + 1
def addT (x y : ℕ) := Nat.pair 2 (Nat.pair x y) + 1
def mulT (x y : ℕ) := Nat.pair 3 (Nat.pair x y) + 1
def atom (n : ℕ) := Nat.pair 4 n + 1
def bar (n : ℕ) := Nat.pair 5 n + 1
def ex (n : ℕ) := 4*n+1
def prd (n m : ℕ) := 4*Nat.pair n m+2

open Classical in
def value (n : ℕ) := if h : ∃ z, Eval n z then h.choose else 0

lemma Eval.val {n : ℕ} {z : ℂ} (h : Eval n z) : value n = z := by
  have he : ∃ w, Eval n w := ⟨z,h⟩
  rw [value, dif_pos he]
  obtain ⟨D,hd,hr,hc⟩ := sequence_of_fine h (fine h)
  exact tendsto_nhds_unique
    (center_lim (D := D) tendsto_const_nhds
      (Eventually.of_forall fun k => sound (hd k) n _ he.choose_spec rfl) hr) hc

def ev : ℕ → ℂ
  | 0 => 0
  | n+1 =>
    let p := n.unpair.2
    if n.unpair.1 = 0 then 1
    else if n.unpair.1 = 1 then -ev p
    else if n.unpair.1 = 2 then ev p.unpair.1 + ev p.unpair.2
    else if n.unpair.1 = 3 then ev p.unpair.1 * ev p.unpair.2
    else if n.unpair.1 = 4 then value p
    else conj (value p)
termination_by n => n
decreasing_by
  all_goals
    have h := Nat.unpair_right_le n
    have hl := Nat.unpair_left_le n.unpair.2
    have hr := Nat.unpair_right_le n.unpair.2
    omega

@[simp] lemma ev0 : ev 0 = 0 := by rw [ev]
@[simp] lemma ev1 : ev 1 = 1 := by rw [ev]; simp
@[simp] lemma ev_opp (x : ℕ) : ev (opp x) = -ev x := by
  rw [opp,ev]; simp
@[simp] lemma ev_add (x y : ℕ) : ev (addT x y) = ev x + ev y := by
  rw [addT,ev]; simp
@[simp] lemma ev_mul (x y : ℕ) : ev (mulT x y) = ev x * ev y := by
  rw [mulT,ev]; simp
@[simp] lemma ev_atom (n : ℕ) : ev (atom n) = value n := by
  rw [atom,ev]; simp
@[simp] lemma ev_bar (n : ℕ) : ev (bar n) = conj (value n) := by
  rw [bar,ev]; simp

def zD := point (num 0,num 0)
def oD := point (num 1,num 0)
def negD (d : Disk) : Disk := ((neg d.1.1,neg d.1.2),d.2)
def cjD (d : Disk) : Disk := ((d.1.1,neg d.1.2),d.2)
def plusD (d e : Disk) : Disk :=
  ((plus d.1.1 e.1.1,plus d.1.2 e.1.2),plus d.2 e.2)
def away (d : Disk) := ltQ (plus d.2 d.2) (mass d.1)
def small (d : Disk) := ltQ (cap d) (num 1)

@[simp] lemma zD_c : center zD = 0 := by apply Complex.ext <;> simp [zD]
@[simp] lemma oD_c : center oD = 1 := by apply Complex.ext <;> simp [oD]
@[simp] lemma zD_r : rad zD = 0 := rad_point _
@[simp] lemma oD_r : rad oD = 0 := rad_point _
@[simp] lemma negD_c (d : Disk) : center (negD d) = -center d := by
  apply Complex.ext <;> simp [center,negD]
@[simp] lemma cjD_c (d : Disk) : center (cjD d) = conj (center d) := by
  apply Complex.ext <;> simp [center,cjD]
@[simp] lemma plusD_c (d e : Disk) : center (plusD d e) = center d + center e := by
  apply Complex.ext <;> simp [center,plusD]
@[simp] lemma plusD_r (d e : Disk) : rad (plusD d e) = rad d + rad e := v_plus _ _
@[simp] lemma negD_r (d : Disk) : rad (negD d) = rad d := rfl
@[simp] lemma cjD_r (d : Disk) : rad (cjD d) = rad d := rfl

variable {d e : Disk} {z w : ℂ}
lemma Holds.plusD_ok (hz : Holds d z) (hw : Holds e w) : Holds (plusD d e) (z+w) := by
  rw [Holds,plusD_c,plusD_r, add_sub_add_comm]
  exact (norm_add_le _ _).trans (add_le_add hz hw)

lemma Holds.negD_ok (hz : Holds d z) : Holds (negD d) (-z) := by
  rw [Holds,negD_c,negD_r, ← neg_sub_neg, neg_neg, neg_neg]
  simpa [Holds, norm_sub_rev] using hz

lemma Holds.cjD_ok (hz : Holds d z) : Holds (cjD d) (conj z) := by
  simpa only [Holds,cjD_c,cjD_r, ← map_sub, Complex.norm_conj] using
    (show ‖conj z - conj (center d)‖ ≤ rad d by rw [← map_sub,Complex.norm_conj]; exact hz)

lemma away_spec : away d = true ↔ rad d + rad d < size (center d) := by
  simp only [away,ltQ_spec,v_plus,v_mass,rad,center]

lemma small_spec : small d = true ↔ size (center d) + rad d < 1 := by
  simp only [small,ltQ_spec,cap_eq,v_num,Nat.cast_one]

lemma Holds.nonzero (hz : Holds d z) (h : away d = true) : z ≠ 0 := by
  rintro rfl
  have h' := size_norm (center d)
  have : ‖center d‖ ≤ rad d := by simpa [Holds] using hz
  linarith [away_spec.mp h]

lemma Holds.branch (hz : Holds d (z - w)) (h : small d = true)
    (he : Complex.exp z = Complex.exp w) : z = w := by
  have a : |(z-w).im| < 1 :=
    (Complex.abs_im_le_norm _).trans_lt (hz.bound.trans_lt (small_spec.mp h))
  have b : Strip false (z-w) := by
    change -π < _ ∧ _ < π
    exact abs_lt.mp (a.trans (by linarith [Real.pi_gt_three]))
  have c : Strip false 0 := ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩
  apply sub_eq_zero.mp
  exact strip_unique b c (by rw [Complex.exp_sub,he,div_self (Complex.exp_ne_zero _),Complex.exp_zero])

lemma inverse_exists {b : Bool} {f : Disk} {q : Q} {j k : ℕ}
    (hd : Holds d z) (h : inverse b d f q j k = true) :
    ∃ w, Complex.exp w = z ∧ Strip b w ∧ Holds f w := by
  simp only [inverse, Bool.and_eq_true, ltQ_spec, v_num, Nat.cast_zero, Nat.cast_one] at h
  obtain ⟨hp,hm,hr,hs,ht,hc⟩ := h
  have he := close_sound hd ((holds_point _).expo_ok ht) hr hc
  have hn : z ≠ 0 := by
    rintro rfl
    simp only [norm_zero,zero_mul] at he
    exact (not_lt_of_ge (by positivity)) he
  obtain ⟨u,hu,hu'⟩ := correction hn hr hs he
  exact ⟨u,hu,inside (pi_sound hp) hm hu',hu'⟩

lemma inv_edge {n : ℕ} {b : Bool} (h : Eval (tag b n) z) : Eval n (Complex.exp z) := by
  generalize he : tag b n = m at h
  have := tag_bounds b n
  cases h with
  | leaf => omega
  | exp => omega
  | mul => omega
  | inv c h _ =>
    obtain ⟨rfl,rfl⟩ := tag_eq he
    exact h

abbrev Fact := ℕ × ℕ × ℕ × Disk
def nod (n : ℕ) (d : Disk) : Fact := (0,n,0,d)
def box (x : ℕ) (d : Disk) : Fact := (1,x,0,d)
def equ (x y : ℕ) : Fact := (2,x,y,zD)
def edge (x y : ℕ) : Fact := (3,x,y,zD)
def valid (f : Fact) : Prop :=
  if f.1 = 0 then ∃ z, Eval f.2.1 z ∧ Holds f.2.2.2 z
  else if f.1 = 1 then Holds f.2.2.2 (ev f.2.1)
  else if f.1 = 2 then ev f.2.1 = ev f.2.2.1
  else Complex.exp (ev f.2.1) = ev f.2.2.1

@[simp] lemma val_nod (n d) : valid (nod n d) ↔ ∃ z, Eval n z ∧ Holds d z := by
  simp [nod,valid]
@[simp] lemma val_box (x d) : valid (box x d) ↔ Holds d (ev x) := by simp [box,valid]
@[simp] lemma val_equ (x y) : valid (equ x y) ↔ ev x = ev y := by simp [equ,valid]
@[simp] lemma val_edge (x y) : valid (edge x y) ↔ Complex.exp (ev x) = ev y := by
  simp [edge,valid]

end
end ZeroCert

namespace ZeroCert
noncomputable section

lemma pr_key (k : ℕ) : Primrec (fun n => Nat.pair k n + 1) :=
  Primrec.nat_add.comp (Primrec₂.natPair.comp (Primrec.const k) Primrec.id) (Primrec.const 1)
lemma pr_opp : Primrec opp := pr_key 1
lemma pr_addT : Primrec₂ addT := (pr_key 2).comp₂ Primrec₂.natPair
lemma pr_mulT : Primrec₂ mulT := (pr_key 3).comp₂ Primrec₂.natPair
lemma pr_atom : Primrec atom := pr_key 4
lemma pr_bar : Primrec bar := pr_key 5
lemma pr_ex : Primrec ex :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 1)
lemma pr_prd : Primrec₂ prd :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd)) (Primrec.const 2)).to₂
lemma pr_negD : Primrec negD :=
  ((pr_neg.comp (Primrec.fst.comp Primrec.fst)).pair
    (pr_neg.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd
lemma pr_cjD : Primrec cjD :=
  ((Primrec.fst.comp Primrec.fst).pair
    (pr_neg.comp (Primrec.snd.comp Primrec.fst))).pair Primrec.snd
lemma pr_plusD : Primrec₂ plusD := by
  have x : Primrec (fun d : Disk => d.1.1) := Primrec.fst.comp Primrec.fst
  have y : Primrec (fun d : Disk => d.1.2) := Primrec.snd.comp Primrec.fst
  exact (((pr_plus.comp (x.comp Primrec.fst) (x.comp Primrec.snd)).pair
    (pr_plus.comp (y.comp Primrec.fst) (y.comp Primrec.snd))).pair
    (pr_plus.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))).to₂
lemma pr_away : Primrec away :=
  pr_ltQ.comp (pr_plus.comp Primrec.snd Primrec.snd) (pr_mass.comp Primrec.fst)
lemma pr_small : Primrec small := pr_ltQ.comp pr_cap (Primrec.const (num 1))
lemma pr_nod : Primrec₂ nod :=
  ((Primrec.const 0).pair (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd))).to₂
lemma pr_box : Primrec₂ box :=
  ((Primrec.const 1).pair (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd))).to₂
lemma pr_equ : Primrec₂ equ :=
  ((Primrec.const 2).pair (Primrec.fst.pair (Primrec.snd.pair (Primrec.const zD)))).to₂
lemma pr_edge : Primrec₂ edge :=
  ((Primrec.const 3).pair (Primrec.fst.pair (Primrec.snd.pair (Primrec.const zD)))).to₂
end
end ZeroCert

namespace ZeroCert
noncomputable section

/- Each line of a derivation records a node disk, a term disk, an equality
   or an exponential equation. A failed premise or guard adds nothing.
   Equality is generated by the ring laws and the verified identities,
   including cancellation only when a disk excludes zero. -/
structure Laws (D : Fact → Prop) : Prop where
  eqRefl : ∀ (a : ℕ), D (equ a a)
  eqSymm : ∀ (a : ℕ) (b : ℕ), D (equ a b) → D (equ b a)
  eqTrans : ∀ (a : ℕ) (b : ℕ) (c : ℕ), D (equ a b) → D (equ b c) → D (equ a c)
  addCong : ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ), D (equ a b) → D (equ c d) → D (equ (addT a c) (addT b d))
  mulCong : ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ), D (equ a b) → D (equ c d) → D (equ (mulT a c) (mulT b d))
  negCong : ∀ (a : ℕ) (b : ℕ), D (equ a b) → D (equ (opp a) (opp b))
  addComm : ∀ (a : ℕ) (b : ℕ), D (equ (addT a b) (addT b a))
  addAssoc : ∀ (a : ℕ) (b : ℕ) (c : ℕ), D (equ (addT (addT a b) c) (addT a (addT b c)))
  addZero : ∀ (a : ℕ), D (equ (addT a 0) a)
  negAdd : ∀ (a : ℕ), D (equ (addT (opp a) a) 0)
  mulComm : ∀ (a : ℕ) (b : ℕ), D (equ (mulT a b) (mulT b a))
  mulAssoc : ∀ (a : ℕ) (b : ℕ) (c : ℕ), D (equ (mulT (mulT a b) c) (mulT a (mulT b c)))
  mulOne : ∀ (a : ℕ), D (equ (mulT a 1) a)
  mulZero : ∀ (a : ℕ), D (equ (mulT a 0) 0)
  distrib : ∀ (a : ℕ) (b : ℕ) (c : ℕ), D (equ (mulT a (addT b c)) (addT (mulT a b) (mulT a c)))
  nilpotent : ∀ (a : ℕ), D (equ (mulT a a) 0) → D (equ a 0)
  cancel : ∀ (a : ℕ) (b : ℕ) (r : Disk), away r = true → D (box a r) → D (equ (mulT a b) 0) → D (equ b 0)
  base : D (edge 0 1)
  combine : ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ), D (edge a b) → D (edge c d) → D (edge (addT a c) (mulT b d))
  forward : ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ), D (edge a b) → D (edge c d) → D (equ a c) → D (equ b d)
  back : ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) (r : Disk), small r = true → D (edge a b) → D (edge c d) → D (equ b d) → D (box (addT a (opp c)) r) → D (equ a c)
  leaf : D (nod 0 unitI)
  evalExp : ∀ (n : ℕ) (r : Disk) (k : ℕ), ready r k = true → D (nod n r) → D (nod (ex n) (expo r k))
  evalMul : ∀ (n : ℕ) (m : ℕ) (r : Disk) (s : Disk), D (nod n r) → D (nod m s) → D (nod (prd n m) (mulD r s))
  evalInv : ∀ (n : ℕ) (r : Disk) (t : Args), checkInv t r = true → D (nod n r) → D (nod (tag t.1 n) t.2.1)
  iSq : D (equ (mulT (atom 0) (atom 0)) (opp 1))
  iBar : D (equ (bar 0) (opp (atom 0)))
  prodP : ∀ (n : ℕ) (m : ℕ) (r : Disk) (s : Disk), D (nod n r) → D (nod m s) → D (equ (atom (prd n m)) (mulT (atom n) (atom m)))
  prodN : ∀ (n : ℕ) (m : ℕ) (r : Disk) (s : Disk), D (nod n r) → D (nod m s) → D (equ (bar (prd n m)) (mulT (bar n) (bar m)))
  expP : ∀ (n : ℕ) (r : Disk), D (nod n r) → D (edge (atom n) (atom (ex n)))
  expN : ∀ (n : ℕ) (r : Disk), D (nod n r) → D (edge (bar n) (bar (ex n)))
  invP : ∀ (j : Bool) (n : ℕ) (r : Disk), D (nod (tag j n) r) → D (edge (atom (tag j n)) (atom n))
  invN : ∀ (j : Bool) (n : ℕ) (r : Disk), D (nod (tag j n) r) → D (edge (bar (tag j n)) (bar n))
  boxP : ∀ (n : ℕ) (r : Disk), D (nod n r) → D (box (atom n) r)
  boxN : ∀ (n : ℕ) (r : Disk), D (nod n r) → D (box (bar n) (cjD r))
  boxZero : D (box 0 zD)
  boxOne : D (box 1 oD)
  boxNeg : ∀ (a : ℕ) (r : Disk), D (box a r) → D (box (opp a) (negD r))
  boxPlus : ∀ (a : ℕ) (b : ℕ) (r : Disk) (s : Disk), D (box a r) → D (box b s) → D (box (addT a b) (plusD r s))
  boxMul : ∀ (a : ℕ) (b : ℕ) (r : Disk) (s : Disk), D (box a r) → D (box b s) → D (box (mulT a b) (mulD r s))

lemma schema_eqRefl : Presented (fun D : Fact → Prop => ∀ (a : ℕ), D (equ a a)) := by
  refine present (fun p : ℕ =>
      ([], equ p p)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp Primrec.id Primrec.id)
  · intro D
    simp [Closed]

lemma schema_eqSymm : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ), D (equ a b) → D (equ b a)) := by
  refine present (fun p : ℕ × ℕ =>
      ([equ p.1 p.2], equ p.2 p.1)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_equ.comp Primrec.fst Primrec.snd)
        (Primrec.const [])).pair
      (pr_equ.comp Primrec.snd Primrec.fst)
  · intro D
    simp [Closed]

lemma schema_eqTrans : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ), D (equ a b) → D (equ b c) → D (equ a c)) := by
  refine present (fun p : ℕ × ℕ × ℕ =>
      ([equ p.1 p.2.1, equ p.2.1 p.2.2], equ p.1 p.2.2)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_equ.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (pr_equ.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.const []))).pair
      (pr_equ.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
  · intro D
    simp [Closed, and_imp]

lemma schema_addCong : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ), D (equ a b) → D (equ c d) → D (equ (addT a c) (addT b d))) := by
  refine present (fun p : ℕ × ℕ × ℕ × ℕ =>
      ([equ p.1 p.2.1, equ p.2.2.1 p.2.2.2], equ (addT p.1 p.2.2.1) (addT p.2.1 p.2.2.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_equ.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (pr_equ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))).pair
      (pr_equ.comp (pr_addT.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (pr_addT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed, and_imp]

lemma schema_mulCong : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ), D (equ a b) → D (equ c d) → D (equ (mulT a c) (mulT b d))) := by
  refine present (fun p : ℕ × ℕ × ℕ × ℕ =>
      ([equ p.1 p.2.1, equ p.2.2.1 p.2.2.2], equ (mulT p.1 p.2.2.1) (mulT p.2.1 p.2.2.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_equ.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (pr_equ.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))).pair
      (pr_equ.comp (pr_mulT.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (pr_mulT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed, and_imp]

lemma schema_negCong : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ), D (equ a b) → D (equ (opp a) (opp b))) := by
  refine present (fun p : ℕ × ℕ =>
      ([equ p.1 p.2], equ (opp p.1) (opp p.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_equ.comp Primrec.fst Primrec.snd)
        (Primrec.const [])).pair
      (pr_equ.comp (pr_opp.comp Primrec.fst) (pr_opp.comp Primrec.snd))
  · intro D
    simp [Closed]

lemma schema_addComm : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ), D (equ (addT a b) (addT b a))) := by
  refine present (fun p : ℕ × ℕ =>
      ([], equ (addT p.1 p.2) (addT p.2 p.1))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_addT.comp Primrec.fst Primrec.snd) (pr_addT.comp Primrec.snd Primrec.fst))
  · intro D
    simp [Closed]

lemma schema_addAssoc : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ), D (equ (addT (addT a b) c) (addT a (addT b c)))) := by
  refine present (fun p : ℕ × ℕ × ℕ =>
      ([], equ (addT (addT p.1 p.2.1) p.2.2) (addT p.1 (addT p.2.1 p.2.2)))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_addT.comp (pr_addT.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)) (pr_addT.comp Primrec.fst (pr_addT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed]

lemma schema_addZero : Presented (fun D : Fact → Prop => ∀ (a : ℕ), D (equ (addT a 0) a)) := by
  refine present (fun p : ℕ =>
      ([], equ (addT p 0) p)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_addT.comp Primrec.id (Primrec.const (0))) Primrec.id)
  · intro D
    simp [Closed]

lemma schema_negAdd : Presented (fun D : Fact → Prop => ∀ (a : ℕ), D (equ (addT (opp a) a) 0)) := by
  refine present (fun p : ℕ =>
      ([], equ (addT (opp p) p) 0)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_addT.comp (pr_opp.comp Primrec.id) Primrec.id) (Primrec.const (0)))
  · intro D
    simp [Closed]

lemma schema_mulComm : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ), D (equ (mulT a b) (mulT b a))) := by
  refine present (fun p : ℕ × ℕ =>
      ([], equ (mulT p.1 p.2) (mulT p.2 p.1))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_mulT.comp Primrec.fst Primrec.snd) (pr_mulT.comp Primrec.snd Primrec.fst))
  · intro D
    simp [Closed]

lemma schema_mulAssoc : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ), D (equ (mulT (mulT a b) c) (mulT a (mulT b c)))) := by
  refine present (fun p : ℕ × ℕ × ℕ =>
      ([], equ (mulT (mulT p.1 p.2.1) p.2.2) (mulT p.1 (mulT p.2.1 p.2.2)))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_mulT.comp (pr_mulT.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)) (pr_mulT.comp Primrec.fst (pr_mulT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed]

lemma schema_mulOne : Presented (fun D : Fact → Prop => ∀ (a : ℕ), D (equ (mulT a 1) a)) := by
  refine present (fun p : ℕ =>
      ([], equ (mulT p 1) p)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_mulT.comp Primrec.id (Primrec.const (1))) Primrec.id)
  · intro D
    simp [Closed]

lemma schema_mulZero : Presented (fun D : Fact → Prop => ∀ (a : ℕ), D (equ (mulT a 0) 0)) := by
  refine present (fun p : ℕ =>
      ([], equ (mulT p 0) 0)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_mulT.comp Primrec.id (Primrec.const (0))) (Primrec.const (0)))
  · intro D
    simp [Closed]

lemma schema_distrib : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ), D (equ (mulT a (addT b c)) (addT (mulT a b) (mulT a c)))) := by
  refine present (fun p : ℕ × ℕ × ℕ =>
      ([], equ (mulT p.1 (addT p.2.1 p.2.2)) (addT (mulT p.1 p.2.1) (mulT p.1 p.2.2)))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (pr_equ.comp (pr_mulT.comp Primrec.fst (pr_addT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))) (pr_addT.comp (pr_mulT.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (pr_mulT.comp Primrec.fst (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed]

lemma schema_nilpotent : Presented (fun D : Fact → Prop => ∀ (a : ℕ), D (equ (mulT a a) 0) → D (equ a 0)) := by
  refine present (fun p : ℕ =>
      ([equ (mulT p p) 0], equ p 0)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_equ.comp (pr_mulT.comp Primrec.id Primrec.id) (Primrec.const (0)))
        (Primrec.const [])).pair
      (pr_equ.comp Primrec.id (Primrec.const (0)))
  · intro D
    simp [Closed]

lemma schema_cancel : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (r : Disk), away r = true → D (box a r) → D (equ (mulT a b) 0) → D (equ b 0)) := by
  refine present (fun p : ℕ × ℕ × Disk =>
      ([box p.1 p.2.2, equ (mulT p.1 p.2.1) 0], equ p.2.1 0)) (fun p : ℕ × ℕ × Disk => away p.2.2) ?_ (pr_away.comp (Primrec.snd.comp Primrec.snd)) ?_
  · exact (Primrec.list_cons.comp (pr_box.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (pr_equ.comp (pr_mulT.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const (0)))
        (Primrec.const []))).pair
      (pr_equ.comp (Primrec.fst.comp Primrec.snd) (Primrec.const (0)))
  · intro D
    simp [Closed, and_imp]

lemma schema_base : Presented (fun D : Fact → Prop => D (edge 0 1)) := by
  refine present (fun _ : ℕ =>
      ([], edge 0 1)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (Primrec.const (edge 0 1))
  · intro D
    simp [Closed]

lemma schema_combine : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ), D (edge a b) → D (edge c d) → D (edge (addT a c) (mulT b d))) := by
  refine present (fun p : ℕ × ℕ × ℕ × ℕ =>
      ([edge p.1 p.2.1, edge p.2.2.1 p.2.2.2], edge (addT p.1 p.2.2.1) (mulT p.2.1 p.2.2.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_edge.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (pr_edge.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))).pair
      (pr_edge.comp (pr_addT.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))) (pr_mulT.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed, and_imp]

lemma schema_forward : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ), D (edge a b) → D (edge c d) → D (equ a c) → D (equ b d)) := by
  refine present (fun p : ℕ × ℕ × ℕ × ℕ =>
      ([edge p.1 p.2.1, edge p.2.2.1 p.2.2.2, equ p.1 p.2.2.1], equ p.2.1 p.2.2.2)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_edge.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (pr_edge.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp (pr_equ.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const [])))).pair
      (pr_equ.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  · intro D
    simp [Closed, and_imp]

lemma schema_back : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (c : ℕ) (d : ℕ) (r : Disk), small r = true → D (edge a b) → D (edge c d) → D (equ b d) → D (box (addT a (opp c)) r) → D (equ a c)) := by
  refine present (fun p : ℕ × ℕ × ℕ × ℕ × Disk =>
      ([edge p.1 p.2.1, edge p.2.2.1 p.2.2.2.1, equ p.2.1 p.2.2.2.1, box (addT p.1 (opp p.2.2.1)) p.2.2.2.2], equ p.1 p.2.2.1)) (fun p : ℕ × ℕ × ℕ × ℕ × Disk => small p.2.2.2.2) ?_ (pr_small.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) ?_
  · exact (Primrec.list_cons.comp (pr_edge.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.list_cons.comp (pr_edge.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.list_cons.comp (pr_equ.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.list_cons.comp (pr_box.comp (pr_addT.comp Primrec.fst (pr_opp.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))) (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (Primrec.const []))))).pair
      (pr_equ.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  · intro D
    simp [Closed, and_imp]

lemma schema_leaf : Presented (fun D : Fact → Prop => D (nod 0 unitI)) := by
  refine present (fun _ : ℕ =>
      ([], nod 0 unitI)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (Primrec.const (nod 0 unitI))
  · intro D
    simp [Closed]

lemma schema_evalExp : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (r : Disk) (k : ℕ), ready r k = true → D (nod n r) → D (nod (ex n) (expo r k))) := by
  refine present (fun p : ℕ × Disk × ℕ =>
      ([nod p.1 p.2.1], nod (ex p.1) (expo p.2.1 p.2.2))) (fun p : ℕ × Disk × ℕ => ready p.2.1 p.2.2) ?_ (pr_ready.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.const [])).pair
      (pr_nod.comp (pr_ex.comp Primrec.fst) (pr_expo.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
  · intro D
    simp [Closed]

lemma schema_evalMul : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (m : ℕ) (r : Disk) (s : Disk), D (nod n r) → D (nod m s) → D (nod (prd n m) (mulD r s))) := by
  refine present (fun p : ℕ × ℕ × Disk × Disk =>
      ([nod p.1 p.2.2.1, nod p.2.1 p.2.2.2], nod (prd p.1 p.2.1) (mulD p.2.2.1 p.2.2.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp (pr_nod.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))).pair
      (pr_nod.comp (pr_prd.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (pr_mulD.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed, and_imp]

lemma schema_evalInv : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (r : Disk) (t : Args), checkInv t r = true → D (nod n r) → D (nod (tag t.1 n) t.2.1)) := by
  refine present (fun p : ℕ × Disk × Args =>
      ([nod p.1 p.2.1], nod (tag p.2.2.1 p.1) p.2.2.2.1)) (fun p : ℕ × Disk × Args => checkInv p.2.2 p.2.1) ?_ (pr_checkInv.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.const [])).pair
      (pr_nod.comp (pr_tag.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed]

lemma schema_iSq : Presented (fun D : Fact → Prop => D (equ (mulT (atom 0) (atom 0)) (opp 1))) := by
  refine present (fun _ : ℕ =>
      ([], equ (mulT (atom 0) (atom 0)) (opp 1))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (Primrec.const (equ (mulT (atom 0) (atom 0)) (opp 1)))
  · intro D
    simp [Closed]

lemma schema_iBar : Presented (fun D : Fact → Prop => D (equ (bar 0) (opp (atom 0)))) := by
  refine present (fun _ : ℕ =>
      ([], equ (bar 0) (opp (atom 0)))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (Primrec.const (equ (bar 0) (opp (atom 0))))
  · intro D
    simp [Closed]

lemma schema_prodP : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (m : ℕ) (r : Disk) (s : Disk), D (nod n r) → D (nod m s) → D (equ (atom (prd n m)) (mulT (atom n) (atom m)))) := by
  refine present (fun p : ℕ × ℕ × Disk × Disk =>
      ([nod p.1 p.2.2.1, nod p.2.1 p.2.2.2], equ (atom (prd p.1 p.2.1)) (mulT (atom p.1) (atom p.2.1)))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp (pr_nod.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))).pair
      (pr_equ.comp (pr_atom.comp (pr_prd.comp Primrec.fst (Primrec.fst.comp Primrec.snd))) (pr_mulT.comp (pr_atom.comp Primrec.fst) (pr_atom.comp (Primrec.fst.comp Primrec.snd))))
  · intro D
    simp [Closed, and_imp]

lemma schema_prodN : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (m : ℕ) (r : Disk) (s : Disk), D (nod n r) → D (nod m s) → D (equ (bar (prd n m)) (mulT (bar n) (bar m)))) := by
  refine present (fun p : ℕ × ℕ × Disk × Disk =>
      ([nod p.1 p.2.2.1, nod p.2.1 p.2.2.2], equ (bar (prd p.1 p.2.1)) (mulT (bar p.1) (bar p.2.1)))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp (pr_nod.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))).pair
      (pr_equ.comp (pr_bar.comp (pr_prd.comp Primrec.fst (Primrec.fst.comp Primrec.snd))) (pr_mulT.comp (pr_bar.comp Primrec.fst) (pr_bar.comp (Primrec.fst.comp Primrec.snd))))
  · intro D
    simp [Closed, and_imp]

lemma schema_expP : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (r : Disk), D (nod n r) → D (edge (atom n) (atom (ex n)))) := by
  refine present (fun p : ℕ × Disk =>
      ([nod p.1 p.2], edge (atom p.1) (atom (ex p.1)))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst Primrec.snd)
        (Primrec.const [])).pair
      (pr_edge.comp (pr_atom.comp Primrec.fst) (pr_atom.comp (pr_ex.comp Primrec.fst)))
  · intro D
    simp [Closed]

lemma schema_expN : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (r : Disk), D (nod n r) → D (edge (bar n) (bar (ex n)))) := by
  refine present (fun p : ℕ × Disk =>
      ([nod p.1 p.2], edge (bar p.1) (bar (ex p.1)))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst Primrec.snd)
        (Primrec.const [])).pair
      (pr_edge.comp (pr_bar.comp Primrec.fst) (pr_bar.comp (pr_ex.comp Primrec.fst)))
  · intro D
    simp [Closed]

lemma schema_invP : Presented (fun D : Fact → Prop => ∀ (j : Bool) (n : ℕ) (r : Disk), D (nod (tag j n) r) → D (edge (atom (tag j n)) (atom n))) := by
  refine present (fun p : Bool × ℕ × Disk =>
      ([nod (tag p.1 p.2.1) p.2.2], edge (atom (tag p.1 p.2.1)) (atom p.2.1))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp (pr_tag.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
        (Primrec.const [])).pair
      (pr_edge.comp (pr_atom.comp (pr_tag.comp Primrec.fst (Primrec.fst.comp Primrec.snd))) (pr_atom.comp (Primrec.fst.comp Primrec.snd)))
  · intro D
    simp [Closed]

lemma schema_invN : Presented (fun D : Fact → Prop => ∀ (j : Bool) (n : ℕ) (r : Disk), D (nod (tag j n) r) → D (edge (bar (tag j n)) (bar n))) := by
  refine present (fun p : Bool × ℕ × Disk =>
      ([nod (tag p.1 p.2.1) p.2.2], edge (bar (tag p.1 p.2.1)) (bar p.2.1))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp (pr_tag.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd))
        (Primrec.const [])).pair
      (pr_edge.comp (pr_bar.comp (pr_tag.comp Primrec.fst (Primrec.fst.comp Primrec.snd))) (pr_bar.comp (Primrec.fst.comp Primrec.snd)))
  · intro D
    simp [Closed]

lemma schema_boxP : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (r : Disk), D (nod n r) → D (box (atom n) r)) := by
  refine present (fun p : ℕ × Disk =>
      ([nod p.1 p.2], box (atom p.1) p.2)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst Primrec.snd)
        (Primrec.const [])).pair
      (pr_box.comp (pr_atom.comp Primrec.fst) Primrec.snd)
  · intro D
    simp [Closed]

lemma schema_boxN : Presented (fun D : Fact → Prop => ∀ (n : ℕ) (r : Disk), D (nod n r) → D (box (bar n) (cjD r))) := by
  refine present (fun p : ℕ × Disk =>
      ([nod p.1 p.2], box (bar p.1) (cjD p.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_nod.comp Primrec.fst Primrec.snd)
        (Primrec.const [])).pair
      (pr_box.comp (pr_bar.comp Primrec.fst) (pr_cjD.comp Primrec.snd))
  · intro D
    simp [Closed]

lemma schema_boxZero : Presented (fun D : Fact → Prop => D (box 0 zD)) := by
  refine present (fun _ : ℕ =>
      ([], box 0 zD)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (Primrec.const (box 0 zD))
  · intro D
    simp [Closed]

lemma schema_boxOne : Presented (fun D : Fact → Prop => D (box 1 oD)) := by
  refine present (fun _ : ℕ =>
      ([], box 1 oD)) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.const []).pair
      (Primrec.const (box 1 oD))
  · intro D
    simp [Closed]

lemma schema_boxNeg : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (r : Disk), D (box a r) → D (box (opp a) (negD r))) := by
  refine present (fun p : ℕ × Disk =>
      ([box p.1 p.2], box (opp p.1) (negD p.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_box.comp Primrec.fst Primrec.snd)
        (Primrec.const [])).pair
      (pr_box.comp (pr_opp.comp Primrec.fst) (pr_negD.comp Primrec.snd))
  · intro D
    simp [Closed]

lemma schema_boxPlus : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (r : Disk) (s : Disk), D (box a r) → D (box b s) → D (box (addT a b) (plusD r s))) := by
  refine present (fun p : ℕ × ℕ × Disk × Disk =>
      ([box p.1 p.2.2.1, box p.2.1 p.2.2.2], box (addT p.1 p.2.1) (plusD p.2.2.1 p.2.2.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_box.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp (pr_box.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))).pair
      (pr_box.comp (pr_addT.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (pr_plusD.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed, and_imp]

lemma schema_boxMul : Presented (fun D : Fact → Prop => ∀ (a : ℕ) (b : ℕ) (r : Disk) (s : Disk), D (box a r) → D (box b s) → D (box (mulT a b) (mulD r s))) := by
  refine present (fun p : ℕ × ℕ × Disk × Disk =>
      ([box p.1 p.2.2.1, box p.2.1 p.2.2.2], box (mulT p.1 p.2.1) (mulD p.2.2.1 p.2.2.2))) (fun _ => true) ?_ (Primrec.const true) ?_
  · exact (Primrec.list_cons.comp (pr_box.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.list_cons.comp (pr_box.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.const []))).pair
      (pr_box.comp (pr_mulT.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (pr_mulD.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  · intro D
    simp [Closed, and_imp]

set_option maxHeartbeats 2000000 in
lemma present_laws : Presented Laws := by
  obtain ⟨g,hg,hs⟩ := (((((schema_eqRefl.both
      schema_eqSymm).both
      (schema_eqTrans.both
      (schema_addCong.both
      schema_mulCong))).both
      ((schema_negCong.both
      schema_addComm).both
      (schema_addAssoc.both
      (schema_addZero.both
      schema_negAdd)))).both
      (((schema_mulComm.both
      schema_mulAssoc).both
      (schema_mulOne.both
      (schema_mulZero.both
      schema_distrib))).both
      ((schema_nilpotent.both
      schema_cancel).both
      (schema_base.both
      (schema_combine.both
      schema_forward))))).both
      ((((schema_back.both
      schema_leaf).both
      (schema_evalExp.both
      (schema_evalMul.both
      schema_evalInv))).both
      ((schema_iSq.both
      schema_iBar).both
      (schema_prodP.both
      (schema_prodN.both
      schema_expP)))).both
      (((schema_expN.both
      schema_invP).both
      (schema_invN.both
      (schema_boxP.both
      schema_boxN))).both
      ((schema_boxZero.both
      schema_boxOne).both
      (schema_boxNeg.both
      (schema_boxPlus.both
      schema_boxMul))))))
  refine ⟨g,hg,fun D => ?_⟩
  rw [← hs]
  constructor
  · intro h
    exact ⟨⟨⟨⟨⟨h.eqRefl, h.eqSymm⟩, ⟨h.eqTrans, ⟨h.addCong, h.mulCong⟩⟩⟩, ⟨⟨h.negCong, h.addComm⟩,
      ⟨h.addAssoc, ⟨h.addZero, h.negAdd⟩⟩⟩⟩, ⟨⟨⟨h.mulComm, h.mulAssoc⟩, ⟨h.mulOne, ⟨h.mulZero,
      h.distrib⟩⟩⟩, ⟨⟨h.nilpotent, h.cancel⟩, ⟨h.base, ⟨h.combine, h.forward⟩⟩⟩⟩⟩, ⟨⟨⟨⟨h.back, h.leaf⟩,
      ⟨h.evalExp, ⟨h.evalMul, h.evalInv⟩⟩⟩, ⟨⟨h.iSq, h.iBar⟩, ⟨h.prodP, ⟨h.prodN, h.expP⟩⟩⟩⟩, ⟨⟨⟨h.expN,
      h.invP⟩, ⟨h.invN, ⟨h.boxP, h.boxN⟩⟩⟩, ⟨⟨h.boxZero, h.boxOne⟩, ⟨h.boxNeg, ⟨h.boxPlus, h.boxMul⟩⟩⟩⟩⟩⟩
  · rintro ⟨⟨⟨⟨⟨u_eqRefl, u_eqSymm⟩, ⟨u_eqTrans, ⟨u_addCong, u_mulCong⟩⟩⟩, ⟨⟨u_negCong, u_addComm⟩,
      ⟨u_addAssoc, ⟨u_addZero, u_negAdd⟩⟩⟩⟩, ⟨⟨⟨u_mulComm, u_mulAssoc⟩, ⟨u_mulOne, ⟨u_mulZero,
      u_distrib⟩⟩⟩, ⟨⟨u_nilpotent, u_cancel⟩, ⟨u_base, ⟨u_combine, u_forward⟩⟩⟩⟩⟩, ⟨⟨⟨⟨u_back, u_leaf⟩,
      ⟨u_evalExp, ⟨u_evalMul, u_evalInv⟩⟩⟩, ⟨⟨u_iSq, u_iBar⟩, ⟨u_prodP, ⟨u_prodN, u_expP⟩⟩⟩⟩, ⟨⟨⟨u_expN,
      u_invP⟩, ⟨u_invN, ⟨u_boxP, u_boxN⟩⟩⟩, ⟨⟨u_boxZero, u_boxOne⟩, ⟨u_boxNeg, ⟨u_boxPlus, u_boxMul⟩⟩⟩⟩⟩⟩
    exact ⟨u_eqRefl, u_eqSymm, u_eqTrans, u_addCong, u_mulCong, u_negCong, u_addComm, u_addAssoc,
      u_addZero, u_negAdd, u_mulComm, u_mulAssoc, u_mulOne, u_mulZero, u_distrib, u_nilpotent, u_cancel,
      u_base, u_combine, u_forward, u_back, u_leaf, u_evalExp, u_evalMul, u_evalInv, u_iSq, u_iBar,
      u_prodP, u_prodN, u_expP, u_expN, u_invP, u_invN, u_boxP, u_boxN, u_boxZero, u_boxOne, u_boxNeg,
      u_boxPlus, u_boxMul⟩

def Prov := Least Laws

lemma laws : Laws Prov := by
  classical
  exact present_laws.build.1

end
end ZeroCert

namespace ZeroCert
open Filter Topology
open scoped ComplexConjugate
noncomputable section

set_option maxHeartbeats 1200000 in
lemma semantic : Laws valid := by
  constructor
  · simp
  · simp only [val_equ]; exact fun _ _ h => h.symm
  · simp only [val_equ]; exact fun _ _ _ h g => h.trans g
  · simp only [val_equ,ev_add]; exact fun _ _ _ _ => congrArg₂ (· + ·)
  · simp only [val_equ,ev_mul]; exact fun _ _ _ _ => congrArg₂ (· * ·)
  · simp only [val_equ,ev_opp]; exact fun _ _ => congrArg Neg.neg
  · simp [add_comm]
  · simp [add_assoc]
  · simp
  · simp
  · simp [mul_comm]
  · simp [mul_assoc]
  · simp
  · simp
  · simp [mul_add]
  · simp
  · simp only [val_box,val_equ,ev_mul,ev0]
    exact fun _ _ _ ha hb hc => (mul_eq_zero.mp hc).resolve_left (hb.nonzero ha)
  · simp
  · simp only [val_edge,ev_add,ev_mul,Complex.exp_add]
    exact fun _ _ _ _ => congrArg₂ (· * ·)
  · simp only [val_edge,val_equ]
    exact fun _ _ _ _ h g e => h.symm.trans ((congrArg Complex.exp e).trans g)
  · simp only [val_edge,val_box,val_equ,ev_add,ev_opp,← sub_eq_add_neg]
    exact fun _ _ _ _ _ hs h g he hb => hb.branch hs (h.trans (he.trans g.symm))
  · exact (val_nod ..).mpr ⟨_,.leaf,by simp [Holds]⟩
  · simp only [val_nod]
    rintro n r k hk ⟨z,h,hr⟩
    exact ⟨_,.exp h,hr.expo_ok hk⟩
  · simp only [val_nod]
    rintro n m r s ⟨z,h,hr⟩ ⟨w,g,hs⟩
    exact ⟨_,.mul h g,hr.mul hs⟩
  · simp only [val_nod]
    rintro n r t ht ⟨z,h,hr⟩
    obtain ⟨w,hw,hs,hf⟩ := inverse_exists hr
      (show inverse t.1 r t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2 = true from ht)
    exact ⟨w,.inv t.1 (hw.symm ▸ h) hs,hf⟩
  · simp [Eval.leaf.val]
  · simp [Eval.leaf.val]
  · simp only [val_nod,val_equ,ev_mul,ev_atom]
    rintro n m r s ⟨z,h,_⟩ ⟨w,g,_⟩
    rw [h.val,g.val]
    exact (h.mul g).val
  · simp only [val_nod,val_equ,ev_mul,ev_bar]
    rintro n m r s ⟨z,h,_⟩ ⟨w,g,_⟩
    rw [h.val,g.val,prd,(h.mul g).val,map_mul]
  · simp only [val_nod,val_edge,ev_atom]
    rintro n r ⟨z,h,_⟩
    rw [h.val,ex,h.exp.val]
  · simp only [val_nod,val_edge,ev_bar]
    rintro n r ⟨z,h,_⟩
    rw [h.val,ex,h.exp.val,Complex.exp_conj]
  · simp only [val_nod,val_edge,ev_atom]
    rintro j n r ⟨z,h,_⟩
    rw [h.val,(inv_edge h).val]
  · simp only [val_nod,val_edge,ev_bar]
    rintro j n r ⟨z,h,_⟩
    rw [h.val,(inv_edge h).val,Complex.exp_conj]
  · simp only [val_nod,val_box,ev_atom]
    rintro n r ⟨z,h,hr⟩
    rwa [h.val]
  · simp only [val_nod,val_box,ev_bar]
    rintro n r ⟨z,h,hr⟩
    rw [h.val]
    exact hr.cjD_ok
  · simp [Holds]
  · simp [Holds]
  · simp only [val_box,ev_opp]
    exact fun _ _ h => h.negD_ok
  · simp only [val_box,ev_add]
    exact fun _ _ _ _ h g => h.plusD_ok g
  · simp only [val_box,ev_mul]
    exact fun _ _ _ _ h g => h.mul g

lemma true_fact {x : Fact} (h : Prov x) : valid x := h valid semantic

lemma true_eq {x y : ℕ} (h : Prov (equ x y)) : ev x = ev y :=
  (val_equ ..).mp (true_fact h)

lemma proof_node {x : Entry} (h : Deriv x) : Prov (nod x.1 x.2) := by
  induction h with
  | leaf => exact laws.leaf
  | exp _ hk ih => exact laws.evalExp _ _ _ hk ih
  | mul _ _ ih jh => exact laws.evalMul _ _ _ _ ih jh
  | @inv n d b f q j k _ hk ih => exact laws.evalInv n d (b,f,q,j,k) hk ih

lemma node {n : ℕ} {z : ℂ} (h : Eval n z) : ∃ d, Prov (nod n d) := by
  obtain ⟨d,hd,_⟩ := fine h 1 one_pos
  exact ⟨d,proof_node hd⟩

end
end ZeroCert

namespace ZeroCert
noncomputable section
open Polynomial

/- Abstract interface to the ring of certified identities. -/
structure Model (R : Type) [CommRing R] where
  φ : R →+* ℂ
  L : R → R → Prop
  unit : L 0 1
  sound : ∀ {a b}, L a b → Complex.exp (φ a) = φ b
  combine : ∀ {a b c d}, L a b → L c d → L (a+c) (b*d)
  forward : ∀ {a b c d}, L a b → L c d → a = c → b = d
  back : ∀ {a b c d}, L a b → L c d → b = d → φ a = φ c → a = c
  cancel : ∀ {a b}, φ a ≠ 0 → a*b = 0 → b = 0
  root : ∀ a : R, a*a = 0 → a = 0

def baseRing (F : Finset ℂ) := Algebra.adjoin ℚ (F : Set ℂ)

namespace Model
variable {R : Type} [CommRing R] (M : Model R)
variable {S : Subring R} {u : R}

def Good (S : Subring R) := ∀ x ∈ S, M.φ x = 0 → x = 0

def extend (S : Subring R) (u : R) : Subring R :=
  (Algebra.adjoin S ({u} : Set R)).toSubring

lemma extend_old (S : Subring R) (u : R) : S ≤ extend S u :=
  fun x hx => (Algebra.adjoin S ({u} : Set R)).algebraMap_mem (⟨x,hx⟩ : S)

lemma extend_new (S : Subring R) (u : R) : u ∈ extend S u :=
  Algebra.subset_adjoin (Set.mem_singleton u)

lemma extend_actual {B : Subalgebra ℚ ℂ}
    (old : ∀ x ∈ S, IsAlgebraic B (M.φ x)) (hu : IsAlgebraic B (M.φ u)) :
    ∀ x ∈ extend S u, IsAlgebraic B (M.φ x) := by
  intro x hx
  refine Algebra.adjoin_induction (R := S) (s := {u})
    (p := fun y _ => IsAlgebraic B (M.φ y)) ?_ ?_ ?_ ?_ hx
  · rintro _ rfl
    exact hu
  · exact fun a => old a.val a.property
  · intro a b _ _ ha hb
    rw [map_add]
    exact ha.add hb
  · intro a b _ _ ha hb
    rw [map_mul]
    exact ha.mul hb

lemma reflect (hs : M.Good S) {a b : R} (ha : a ∈ S) (hb : b ∈ S)
    (h : M.φ a = M.φ b) : a = b :=
  sub_eq_zero.mp (hs _ (S.sub_mem ha hb) (by rw [map_sub,h,sub_self]))

lemma inj (hs : M.Good S) : Function.Injective (M.φ.comp S.subtype) :=
  fun a b h => Subtype.ext (M.reflect hs a.property b.property h)

include M in
lemma radical (x : R) (n : ℕ) (h : x ^ n = 0) : x = 0 := by
  induction n with
  | zero =>
    rw [pow_zero] at h
    exact (one_ne_zero (α := ℂ) (by simpa using congrArg M.φ h)).elim
  | succ n ih =>
    by_cases hn : n = 0
    · simpa [hn] using h
    apply ih
    apply M.root
    rw [← pow_add,show n+n = (n+1)+(n-1) by omega,pow_add,h,zero_mul]

/- Remove the power of X from an annihilator of a candidate zero.
   The remaining factor is nonzero under evaluation, so cancellation
   and radicality suffice even if the quotient has zero divisors. -/
lemma algebraic_step (hs : M.Good S) (h : IsAlgebraic S u) : M.Good (extend S u) := by
  let f := M.φ.comp S.subtype
  have hi : Function.Injective f := M.inj hs
  let : NoZeroDivisors S := hi.noZeroDivisors f (map_zero f) (map_mul f)
  intro x hx hz
  have ha : IsAlgebraic S x := (Algebra.isAlgebraic_adjoin_singleton_iff.mpr h) x hx
  obtain ⟨p,hp,hpx⟩ := ha
  obtain ⟨q,e,hq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero,sub_zero,X_dvd_iff] at e hq
  rw [e,map_mul,map_pow,aeval_X] at hpx
  have hne : M.φ (aeval x q) ≠ 0 := by
    have sq : (algebraMap ℂ ℂ).comp f = M.φ.comp (algebraMap S R) := by
      exact RingHom.ext fun _ => rfl
    rw [map_aeval_eq_aeval_map sq,hz,← coeff_zero_eq_aeval_zero,coeff_map]
    exact fun he => hq (hi (he.trans (map_zero f).symm))
  exact M.radical x (p.rootMultiplicity 0) (M.cancel hne (by rw [mul_comm]; exact hpx))

set_option maxHeartbeats 600000 in
lemma transcendental_step {B : Subalgebra ℚ ℂ}
    (hs : M.Good S) (old : ∀ x ∈ S, IsAlgebraic B (M.φ x))
    (hu : ¬ IsAlgebraic B (M.φ u)) : M.Good (extend S u) := by
  let A := Subalgebra.algebraicClosure B ℂ
  let f : S →+* A := (M.φ.comp S.subtype).codRestrict A.toSubring
    (fun a => old a.val a.property)
  have hi : Function.Injective f := fun _ _ he => M.inj hs (congrArg Subtype.val he)
  have sq : (algebraMap A ℂ).comp f = M.φ.comp (algebraMap S R) :=
    RingHom.ext fun _ => rfl
  intro x hx
  obtain ⟨p,rfl⟩ := Algebra.adjoin_mem_exists_aeval S u hx
  intro hz
  by_cases hp : p = 0
  · rw [hp,map_zero]
  rw [map_aeval_eq_aeval_map sq] at hz
  have ha : IsAlgebraic A (M.φ u) :=
    ⟨p.map f,(Polynomial.map_ne_zero_iff hi).mpr hp,hz⟩
  exact (hu (ha.restrictScalars B)).elim

lemma binomial {n : ℕ} (hn : 0 < n) {a b : R} (ha : a ∈ S) (hb : b ∈ S)
    (hne : a ≠ 0) (h : u ^ n * a = b) : IsAlgebraic S u := by
  let c : S := ⟨a,ha⟩
  let d : S := ⟨b,hb⟩
  refine ⟨C c * X ^ n - C d, ?_, ?_⟩
  · intro he
    have t := congrArg (fun p : Polynomial S => coeff p n) he
    have : c = 0 := by
      simpa [coeff_sub,coeff_C_mul_X_pow,coeff_C,hn.ne',hn.ne] using t
    exact hne (congrArg Subtype.val this)
  · rw [map_sub,map_mul,map_pow,aeval_X,aeval_C,aeval_C]
    change a * u ^ n - b = 0
    rw [mul_comm,h,sub_self]

end Model
end
end ZeroCert

namespace ZeroCert
noncomputable section
open Submodule

def dimQ (U : Set ℂ) := Module.finrank ℚ (span ℚ U)

namespace Model
variable {R : Type} [CommRing R] (M : Model R)
variable {S : Subring R} {U : Set ℂ} {F : Finset ℂ}

def Tr (S : Subring R) (x : ℂ) :=
  ∃ a ∈ S, ∃ b ∈ S, M.L a b ∧ M.φ a = x

lemma tr_zero (S : Subring R) : M.Tr S 0 :=
  ⟨0,S.zero_mem,1,S.one_mem,M.unit,map_zero _⟩

lemma tr_sum {x y : ℂ} (hx : M.Tr S x) (hy : M.Tr S y) : M.Tr S (x+y) := by
  obtain ⟨a,ha,b,hb,h,rfl⟩ := hx
  obtain ⟨c,hc,d,hd,g,rfl⟩ := hy
  exact ⟨_,S.add_mem ha hc,_,S.mul_mem hb hd,M.combine h g,map_add ..⟩

lemma tr_nat {x : ℂ} (hx : M.Tr S x) (n : ℕ) : M.Tr S ((n : ℂ)*x) := by
  induction n with
  | zero => simpa using M.tr_zero S
  | succ n ih => simpa only [Nat.cast_succ,add_mul,one_mul] using M.tr_sum ih hx

lemma repeated {x y : R} (h : M.L x y) (n : ℕ) : M.L ((n : R)*x) (y^n) := by
  induction n with
  | zero => simpa using M.unit
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact M.combine ih h

def Covered (S : Subring R) (z : ℂ) :=
  ∃ n : ℕ, 0 < n ∧ ∃ a b, M.Tr S a ∧ M.Tr S b ∧ (n : ℂ)*z = a-b

lemma cover (seen : ∀ x ∈ U, M.Tr S x) {x : ℂ} (hx : x ∈ span ℚ U) :
    M.Covered S x := by
  refine span_induction (p := fun z _ => M.Covered S z) ?_ ?_ ?_ ?_ hx
  · intro z hz
    exact ⟨1,one_pos,z,0,seen _ hz,M.tr_zero S,by simp⟩
  · exact ⟨1,one_pos,0,0,M.tr_zero S,M.tr_zero S,by simp⟩
  · rintro z w _ _ ⟨n,hn,a,b,ha,hb,e⟩ ⟨m,hm,c,d,hc,hd,f⟩
    refine ⟨n*m,Nat.mul_pos hn hm,_,_,M.tr_sum (M.tr_nat ha m) (M.tr_nat hc n),
      M.tr_sum (M.tr_nat hb m) (M.tr_nat hd n),?_⟩
    push_cast
    linear_combination (m : ℂ) * e + (n : ℂ) * f
  · rintro q z _ ⟨n,hn,a,b,ha,hb,e⟩
    have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
    have key : ((n*q.den : ℕ) : ℂ)*(q • z) = (q.num : ℂ)*(a-b) := by
      rw [Rat.smul_def,Rat.cast_def,Nat.cast_mul,← e]
      field_simp
    refine ⟨n*q.den,Nat.mul_pos hn q.den_pos,?_⟩
    obtain ⟨k,hk|hk⟩ := q.num.eq_nat_or_neg
    · refine ⟨_,_,M.tr_nat ha k,M.tr_nat hb k,?_⟩
      rw [key,hk,Int.cast_natCast,mul_sub]
    · refine ⟨_,_,M.tr_nat hb k,M.tr_nat ha k,?_⟩
      rw [key,hk,Int.cast_neg,Int.cast_natCast]
      ring

/- U stores the actual inputs already traversed. F counts the new
   transcendental outputs. A strict deficit in this count persists, so
   reflection of zero is needed only in the equality case. -/
structure State (U : Set ℂ) (F : Finset ℂ) (S : Subring R) : Prop where
  finite : U.Finite
  actual : ∀ x ∈ S, IsAlgebraic (baseRing F) (M.φ x)
  seen : ∀ x ∈ U, M.Tr S x
  bound : F.card ≤ dimQ U
  tight : F.card = dimQ U → M.Good S

lemma dim_grows {x : ℂ} (hf : U.Finite) (h : x ∉ span ℚ U) :
    dimQ U < dimQ (insert x U) := by
  have : FiniteDimensional ℚ (span ℚ (insert x U)) := Module.Finite.span_of_finite ℚ (hf.insert x)
  apply Submodule.finrank_lt_finrank_of_lt
  exact ⟨span_mono (Set.subset_insert _ _),fun e =>
    h (e (subset_span (Set.mem_insert _ _)))⟩

lemma dim_mono (x : ℂ) (hf : U.Finite) : dimQ U ≤ dimQ (insert x U) := by
  have : FiniteDimensional ℚ (span ℚ (insert x U)) := Module.Finite.span_of_finite ℚ (hf.insert x)
  exact Submodule.finrank_mono (span_mono (Set.subset_insert _ _))

end Model
end
end ZeroCert

namespace ZeroCert
open Filter Topology
open scoped ComplexConjugate
noncomputable section

/- Equality modulo provable zeros, presented directly by a congruence. -/
def rel : Setoid ℕ where
  r x y := Prov (equ x y)
  iseqv := ⟨laws.eqRefl,fun {_ _} => laws.eqSymm _ _,fun {_ _ _} => laws.eqTrans _ _ _⟩

def RingQ := Quotient rel
def cl (x : ℕ) : RingQ := Quotient.mk rel x

lemma eq_cl {x y : ℕ} : cl x = cl y ↔ Prov (equ x y) :=
  ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩

instance : Zero RingQ := ⟨cl 0⟩
instance : One RingQ := ⟨cl 1⟩
instance : Add RingQ := ⟨Quotient.map₂ (sa := rel) (sb := rel) (sc := rel) addT
  (fun {_ _} h {_ _} g => laws.addCong _ _ _ _ h g)⟩
instance : Mul RingQ := ⟨Quotient.map₂ (sa := rel) (sb := rel) (sc := rel) mulT
  (fun {_ _} h {_ _} g => laws.mulCong _ _ _ _ h g)⟩
instance : Neg RingQ := ⟨Quotient.lift (fun x => cl (opp x))
  (fun a b h => eq_cl.mpr (laws.negCong a b h) : ∀ a b, rel.r a b → _)⟩

instance : CommRing RingQ := by
  apply CommRing.ofMinimalAxioms
  · exact fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
      eq_cl.mpr (laws.addAssoc x y z)
  · exact fun a => Quotient.inductionOn a fun x =>
      eq_cl.mpr (laws.eqTrans _ _ _ (laws.addComm 0 x) (laws.addZero x))
  · exact fun a => Quotient.inductionOn a fun x => eq_cl.mpr (laws.negAdd x)
  · exact fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
      eq_cl.mpr (laws.mulAssoc x y z)
  · exact fun a b => Quotient.inductionOn₂ a b fun x y => eq_cl.mpr (laws.mulComm x y)
  · exact fun a => Quotient.inductionOn a fun x =>
      eq_cl.mpr (laws.eqTrans _ _ _ (laws.mulComm 1 x) (laws.mulOne x))
  · exact fun a b c => Quotient.inductionOn₃ a b c fun x y z =>
      eq_cl.mpr (laws.distrib x y z)

def interpret : RingQ →+* ℂ where
  toFun := Quotient.lift ev (fun _ _ h => true_eq h : ∀ a b, rel.r a b → ev a = ev b)
  map_one' := ev1
  map_zero' := ev0
  map_add' a b := Quotient.inductionOn₂ a b ev_add
  map_mul' a b := Quotient.inductionOn₂ a b ev_mul

lemma eval_cl (x : ℕ) : interpret (cl x) = ev x := rfl

/- Only expressions in validated atoms need arbitrarily accurate boxes.
   An arbitrary representative of the same class need not have them. -/
def FineT (x : ℕ) : Prop :=
  ∃ D : ℕ → Disk, (∀ k, Prov (box x (D k))) ∧
    Lim (fun k => rad (D k)) 0 ∧ Lim (fun k => center (D k)) (ev x)

lemma fine0 : FineT 0 :=
  ⟨fun _ => zD, fun _ => laws.boxZero, by simp only [zD_r]; exact tendsto_const_nhds, by simp only [zD_c,ev0]; exact tendsto_const_nhds⟩

lemma fine1 : FineT 1 :=
  ⟨fun _ => oD, fun _ => laws.boxOne, by simp only [oD_r]; exact tendsto_const_nhds, by simp only [oD_c,ev1]; exact tendsto_const_nhds⟩

lemma FineT.neg {x : ℕ} (h : FineT x) : FineT (opp x) := by
  obtain ⟨D,hd,hr,hc⟩ := h
  refine ⟨fun k => negD (D k),fun k => laws.boxNeg _ _ (hd k),hr,?_⟩
  simpa only [negD_c,ev_opp] using hc.neg

lemma FineT.add {x y : ℕ} (h : FineT x) (g : FineT y) : FineT (addT x y) := by
  obtain ⟨D,hd,hr,hc⟩ := h
  obtain ⟨E,he,hs,hb⟩ := g
  refine ⟨fun k => plusD (D k) (E k),fun k => laws.boxPlus _ _ _ _ (hd k) (he k),?_,?_⟩
  · simpa only [plusD_r,add_zero] using hr.add hs
  · simpa only [plusD_c,ev_add] using hc.add hb

lemma FineT.mul {x y : ℕ} (h : FineT x) (g : FineT y) : FineT (mulT x y) := by
  obtain ⟨D,hd,hs,ha⟩ := h
  obtain ⟨E,he,ht,hb⟩ := g
  refine ⟨fun k => mulD (D k) (E k),fun k => laws.boxMul _ _ _ _ (hd k) (he k),?_,?_⟩
  · simpa only [Lim,rad_mul,Function.comp_apply,mul_zero,add_zero] using
      (((size_cont.continuousAt.tendsto.comp ha).add hs).mul ht).add
        ((size_cont.continuousAt.tendsto.comp hb).mul hs)
  · simpa only [center_mul,ev_mul] using ha.mul hb

lemma fine_atoms {n : ℕ} {z : ℂ} (h : Eval n z) : FineT (atom n) ∧ FineT (bar n) := by
  obtain ⟨D,hd,hr,hc⟩ := sequence_of_fine h (fine h)
  refine ⟨⟨D,fun k => laws.boxP _ _ (proof_node (hd k)),hr,?_⟩,
    ⟨fun k => cjD (D k),fun k => laws.boxN _ _ (proof_node (hd k)),hr,?_⟩⟩
  · rwa [ev_atom,h.val]
  · simpa only [Lim,cjD_c,ev_bar,h.val,Function.comp_def] using
      (Complex.continuous_conj.continuousAt.tendsto.comp hc)

lemma FineT.excludes {x : ℕ} (h : FineT x) (hne : ev x ≠ 0) :
    ∃ d, Prov (box x d) ∧ away d = true := by
  obtain ⟨D,hd,hr,hc⟩ := h
  have ht := size_cont.continuousAt.tendsto.comp hc
  have hl : (0 : ℝ) + 0 < size (ev x) := by
    rw [add_zero]
    exact (norm_pos_iff.mpr hne).trans_le (norm_size _)
  obtain ⟨k,hk⟩ := (((hr.add hr).sub ht).eventually (gt_mem_nhds (sub_neg.mpr hl))).exists
  exact ⟨_,hd k,away_spec.mpr (sub_neg.mp hk)⟩

lemma FineT.near {x : ℕ} (h : FineT x) (hz : ev x = 0) :
    ∃ d, Prov (box x d) ∧ small d = true := by
  obtain ⟨D,hd,hr,hc⟩ := h
  have ht := (size_cont.continuousAt.tendsto.comp hc).add hr
  have hl : size (ev x) + 0 < 1 := by simp [hz,size]
  obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds hl)).exists
  exact ⟨_,hd k,small_spec.mpr hk⟩

end
end ZeroCert

namespace ZeroCert
noncomputable section

def H : Subring RingQ where
  carrier := {a | ∃ x, cl x = a ∧ FineT x}
  zero_mem' := ⟨_,rfl,fine0⟩
  one_mem' := ⟨_,rfl,fine1⟩
  neg_mem' := by
    rintro _ ⟨x,rfl,h⟩
    exact ⟨_,rfl,h.neg⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl,h⟩ ⟨y,rfl,g⟩
    exact ⟨_,rfl,h.add g⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl,h⟩ ⟨y,rfl,g⟩
    exact ⟨_,rfl,h.mul g⟩

def liftT {x : ℕ} (h : FineT x) : H := ⟨cl x,x,rfl,h⟩

lemma lift_surj (a : H) : ∃ x, ∃ h : FineT x, liftT h = a := by
  obtain ⟨x,hx,h⟩ := a.property
  exact ⟨x,h,Subtype.ext hx⟩

lemma lift_eq {x y : ℕ} {h : FineT x} {g : FineT y} :
    liftT h = liftT g ↔ Prov (equ x y) :=
  ⟨fun e => eq_cl.mp (congrArg Subtype.val e),fun e => Subtype.ext (eq_cl.mpr e)⟩

def Link (a b : H) : Prop :=
  ∃ x y, ∃ h : FineT x, ∃ g : FineT y, liftT h = a ∧ liftT g = b ∧ Prov (edge x y)

def interp := interpret.comp H.subtype

lemma interp_lift {x : ℕ} (h : FineT x) : interp (liftT h) = ev x := rfl

lemma linked {x y : ℕ} (h : FineT x) (g : FineT y) (p : Prov (edge x y)) :
    Link (liftT h) (liftT g) := ⟨x,y,h,g,rfl,rfl,p⟩

lemma link_back {a b c d : H} (h : Link a b) (g : Link c d)
    (e : b = d) (w : interp a = interp c) : a = c := by
  obtain ⟨x,y,hx,hy,rfl,rfl,p⟩ := h
  obtain ⟨u,v,hu,hv,rfl,rfl,q⟩ := g
  have hz : ev (addT x (opp u)) = 0 := by
    change ev x = ev u at w
    rw [ev_add,ev_opp,w,add_neg_cancel]
  obtain ⟨r,hr,hs⟩ := (hx.add hu.neg).near hz
  exact lift_eq.mpr (laws.back _ _ _ _ _ hs p q (lift_eq.mp e) hr)

def cert : Model H where
  φ := interp
  L := Link
  unit := linked fine0 fine1 laws.base
  sound := by
    rintro _ _ ⟨x,y,hx,hy,rfl,rfl,p⟩
    exact (val_edge ..).mp (true_fact p)
  combine := by
    rintro _ _ _ _ ⟨x,y,hx,hy,rfl,rfl,p⟩ ⟨u,v,hu,hv,rfl,rfl,q⟩
    exact linked (hx.add hu) (hy.mul hv) (laws.combine _ _ _ _ p q)
  forward := by
    rintro _ _ _ _ ⟨x,y,hx,hy,rfl,rfl,p⟩ ⟨u,v,hu,hv,rfl,rfl,q⟩ e
    exact lift_eq.mpr (laws.forward _ _ _ _ p q (lift_eq.mp e))
  back := link_back
  cancel := by
    intro a b
    obtain ⟨x,hx,rfl⟩ := lift_surj a
    obtain ⟨y,hy,rfl⟩ := lift_surj b
    intro hn he
    obtain ⟨r,hr,ha⟩ := hx.excludes hn
    have hz : liftT (hx.mul hy) = liftT fine0 := he
    exact (lift_eq (h := hy) (g := fine0)).mpr (laws.cancel _ _ _ ha hr (lift_eq.mp hz))
  root := by
    intro a
    obtain ⟨x,hx,rfl⟩ := lift_surj a
    intro he
    have hz : liftT (hx.mul hx) = liftT fine0 := he
    exact (lift_eq (h := hx) (g := fine0)).mpr (laws.nilpotent _ (lift_eq.mp hz))

end
end ZeroCert

namespace ZeroCert
noncomputable section
namespace Model

variable {R : Type} [CommRing R] (M : Model R)
variable {S : Subring R} {U : Set ℂ} {F : Finset ℂ}
variable {x y u : R}

lemma alg_quot {B : Subalgebra ℚ ℂ} {a b c : ℂ}
    (h : a*b = c) (hb : b ≠ 0) (ab : IsAlgebraic B b) (ac : IsAlgebraic B c) :
    IsAlgebraic B a := by
  rw [show a = c*b⁻¹ by rw [← h,mul_inv_cancel_right₀ hb]]
  exact ac.mul ab.inv

/- A dependent input yields a binomial relation. In the inverse case
   transfer across the edge uses the equality of the cleared inputs. -/
set_option maxHeartbeats 700000 in
lemma dependent_step (s : M.State U F S) (e : M.L x y)
    (dir : (x ∈ S ∧ u = y) ∨ (y ∈ S ∧ u = x))
    (hx : M.φ x ∈ Submodule.span ℚ U) :
    IsAlgebraic (baseRing F) (M.φ u) ∧ (M.Good S → IsAlgebraic S u) := by
  obtain ⟨n,hn,_,_,⟨a,ha,b,hb,hab,rfl⟩,⟨c,hc,d,hd,hcd,rfl⟩,h⟩ :=
    M.cover s.seen hx
  have hw := M.combine (M.repeated e n) hcd
  have he : M.φ ((n : R)*x+c) = M.φ a := by
    rw [map_add,map_mul,map_natCast,h,sub_add_cancel]
  have hf : M.φ (y^n*d) = M.φ b := by
    rw [← M.sound hw,he,M.sound hab]
  have hdn : M.φ d ≠ 0 := by rw [← M.sound hcd]; exact Complex.exp_ne_zero _
  have hnr : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rcases dir with ⟨hx,rfl⟩ | ⟨hy,rfl⟩
  · constructor
    · rw [map_mul,map_pow] at hf
      exact IsAlgebraic.of_pow hn (alg_quot hf hdn (s.actual _ hd) (s.actual _ hb))
    · intro hs
      have eq := M.reflect hs (S.add_mem (S.mul_mem (natCast_mem S n) hx) hc) ha he
      exact binomial hn hd hb (fun h0 => hdn (by rw [h0,map_zero])) (M.forward hw hab eq)
  · constructor
    · rw [mul_comm] at h
      exact alg_quot h hnr (isAlgebraic_natCast _) ((s.actual _ ha).sub (s.actual _ hc))
    · intro hs
      have eq := M.reflect hs (S.mul_mem (S.pow_mem hy n) hd) hb hf
      have eq' := M.back hw hab eq he
      have nz : (n : R) ≠ 0 := fun h0 => hnr (by rw [← map_natCast M.φ,h0,map_zero])
      refine binomial (n := 1) one_pos (natCast_mem S n) (S.sub_mem ha hc) nz ?_
      rw [pow_one,mul_comm,eq_sub_iff_add_eq]
      exact eq'

lemma tr_mono {S' : Subring R} (h : S ≤ S') {z : ℂ} (hz : M.Tr S z) : M.Tr S' z := by
  obtain ⟨a,ha,b,hb,l,he⟩ := hz
  exact ⟨_,h ha,_,h hb,l,he⟩

lemma extend_edge (s : M.State U F S) (e : M.L x y)
    (dir : (x ∈ S ∧ u = y) ∨ (y ∈ S ∧ u = x)) :
    ∃ G, M.State (insert (M.φ x) U) G (extend S u) := by
  classical
  have xy : x ∈ extend S u ∧ y ∈ extend S u := by
    rcases dir with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact ⟨extend_old _ _ h,extend_new _ _⟩
    · exact ⟨extend_new _ _,extend_old _ _ h⟩
  have seen : ∀ z ∈ insert (M.φ x) U, M.Tr (extend S u) z := by
    rintro z (rfl|hz)
    · exact ⟨_,xy.1,_,xy.2,e,rfl⟩
    · exact M.tr_mono (extend_old _ _) (s.seen _ hz)
  have fin := s.finite.insert (M.φ x)
  have hb := s.bound
  by_cases hx : M.φ x ∈ Submodule.span ℚ U
  · obtain ⟨ha,hg⟩ := M.dependent_step s e dir hx
    have hm := dim_mono (M.φ x) s.finite
    exact ⟨F,fin,M.extend_actual s.actual ha,seen,hb.trans hm,fun he =>
      M.algebraic_step (s.tight (by omega)) (hg (s.tight (by omega)))⟩
  have hm := dim_grows s.finite hx
  by_cases ha : IsAlgebraic (baseRing F) (M.φ u)
  · exact ⟨F,fin,M.extend_actual s.actual ha,seen,by omega,fun he => by omega⟩
  let G := insert (M.φ u) F
  have hG : G.card ≤ F.card+1 := Finset.card_insert_le _ _
  have le : baseRing F ≤ baseRing G := Algebra.adjoin_mono (by
    intro a h
    exact Finset.mem_insert_of_mem h)
  have mem : M.φ u ∈ baseRing G :=
    Algebra.subset_adjoin (show M.φ u ∈ (G : Set ℂ) from Finset.mem_insert_self _ _)
  have hu : IsAlgebraic (baseRing G) (M.φ u) := isAlgebraic_algebraMap
    (A := ℂ) (⟨_,mem⟩ : baseRing G)
  exact ⟨G,fin,M.extend_actual (fun a h =>
    IsAlgebraic.tower_top_of_subalgebra_le le (s.actual a h)) hu,seen,by omega,fun _ =>
      M.transcendental_step (s.tight (by omega)) s.actual ha⟩

end Model
end
end ZeroCert

namespace ZeroCert
noncomputable section
open Algebra

lemma base_rank (F : Finset ℂ) : trdeg ℚ (baseRing F) ≤ (F.card : Cardinal) := by
  unfold baseRing
  rw [Algebra.adjoin_eq_range]
  let f : MvPolynomial (↑F : Set ℂ) ℚ →ₐ[ℚ] ℂ :=
    MvPolynomial.aeval (fun x : (↑F : Set ℂ) => x.val)
  refine (trdeg_le_of_surjective f.rangeRestrict f.rangeRestrict_surjective).trans ?_
  rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id]
  change Cardinal.mk (↥F) ≤ _
  rw [Cardinal.mk_fintype,Fintype.card_coe]

set_option maxHeartbeats 800000 in
lemma closure_rank (B : Subalgebra ℚ ℂ) (K : IntermediateField ℚ ℂ)
    (hk : ∀ z ∈ K, IsAlgebraic B z) : trdeg ℚ K ≤ trdeg ℚ B := by
  let A := Subalgebra.algebraicClosure B ℂ
  have h : K.toSubalgebra ≤ A.restrictScalars ℚ := fun x hx => hk x hx
  have le : trdeg ℚ K ≤ trdeg ℚ A :=
    trdeg_le_of_injective (Subalgebra.inclusion h) (Subalgebra.inclusion_injective h)
  have hfaith : FaithfulSMul B A :=
    (faithfulSMul_iff_algebraMap_injective B A).mpr (fun x y hxy =>
      Subtype.ext (congrArg (fun z : A => z.val) hxy))
  have t : trdeg ℚ B + trdeg B A = trdeg ℚ A := trdeg_add_eq ℚ B
  rw [trdeg_eq_zero (R := B) (A := A),add_zero] at t
  exact le.trans t.ge

lemma rank_bound (F : Finset ℂ) (W : Set ℂ) (hw : ∀ z ∈ W, IsAlgebraic (baseRing F) z) :
    trdeg ℚ (IntermediateField.adjoin ℚ W) ≤ (F.card : Cardinal) := by
  refine le_trans (closure_rank _ _ ?_) (base_rank F)
  intro z hz
  refine IntermediateField.adjoin_induction ℚ (p := fun y _ => IsAlgebraic (baseRing F) y)
    hw ?_ (fun _ _ _ _ ha hb => ha.add hb) (fun _ _ ha => ha.inv)
    (fun _ _ _ _ ha hb => ha.mul hb) hz
  intro q
  exact isAlgebraic_algebraMap
    (A := ℂ) (⟨algebraMap ℚ ℂ q,(baseRing F).algebraMap_mem q⟩ : baseRing F)

namespace Model
variable {R : Type} [CommRing R] (M : Model R)
variable {S : Subring R} {U : Set ℂ} {F : Finset ℂ}

lemma finish (s : M.State U F S) {m : ℕ} {x : Fin m → ℂ}
    (hr : Set.range x ⊆ U) (hi : LinearIndependent ℚ x)
    (hs : Submodule.span ℚ (Set.range x) = Submodule.span ℚ U)
    (ht : (m : Cardinal) ≤ trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (Complex.exp ∘ x)))) :
    M.Good S := by
  have hd : dimQ U = m := by
    rw [dimQ,← hs,finrank_span_eq_card hi,Fintype.card_fin]
  have hm : (m : Cardinal) ≤ F.card := by
    refine ht.trans (rank_bound F _ ?_)
    rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
    · obtain ⟨a,ha,b,_,_,e⟩ := s.seen _ (hr ⟨i,rfl⟩)
      rw [← e]
      exact s.actual _ ha
    · obtain ⟨a,_,b,hb,l,e⟩ := s.seen _ (hr ⟨i,rfl⟩)
      rw [Function.comp_apply,← e,M.sound l]
      exact s.actual _ hb
  apply s.tight
  apply le_antisymm s.bound
  rw [hd]
  exact_mod_cast hm

lemma start (i : R) (h : i*i = -1) :
    M.State ∅ ∅ (extend ⊥ i) := by
  let S : Subring R := ⊥
  have good : M.Good S := by
    intro x hx he
    obtain ⟨n,rfl⟩ := Subring.mem_bot.mp hx
    rw [map_intCast] at he
    rw [show n = 0 by exact_mod_cast he,Int.cast_zero]
  have old : ∀ x ∈ S, IsAlgebraic (baseRing ∅) (M.φ x) := by
    intro x hx
    obtain ⟨n,rfl⟩ := Subring.mem_bot.mp hx
    rw [map_intCast]
    exact isAlgebraic_intCast _
  have hn : (1 : R) ≠ 0 := fun h0 => one_ne_zero (α := ℂ) (by simpa using congrArg M.φ h0)
  have hi : IsAlgebraic S i :=
    binomial (n := 2) (by decide) S.one_mem (S.neg_mem S.one_mem) hn (by rw [mul_one,pow_two,h])
  have hv : IsAlgebraic (baseRing ∅) (M.φ i) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [← map_pow,pow_two,h,map_neg,map_one]
    exact isAlgebraic_one.neg
  exact ⟨Set.finite_empty,M.extend_actual old hv,fun _ h0 => h0.elim,
    Nat.zero_le _,fun _ => M.algebraic_step good hi⟩

end Model
end
end ZeroCert

namespace ZeroCert
open Model
open scoped ComplexConjugate
noncomputable section

def posX {n z} (e : Eval n z) : H := liftT (fine_atoms e).1
def negX {n z} (e : Eval n z) : H := liftT (fine_atoms e).2

lemma pos_val {n z} (e : Eval n z) : cert.φ (posX e) = z := (ev_atom n).trans e.val
lemma neg_val {n z} (e : Eval n z) : cert.φ (negX e) = star z := by
  change ev (bar n) = conj z
  rw [ev_bar,e.val]

def both (A : Set ℂ) := A ∪ star '' A

lemma both_insert (z : ℂ) (A U : Set ℂ) :
    U ∪ both (insert z A) = insert (star z) (insert z (U ∪ both A)) := by
  unfold both
  rw [Set.image_insert_eq]
  apply Set.ext
  intro x
  simp only [Set.mem_insert_iff,Set.mem_union]
  tauto

lemma both_union (A B U : Set ℂ) :
    U ∪ both (A ∪ B) = (U ∪ both A) ∪ both B := by
  unfold both
  rw [Set.image_union]
  apply Set.ext
  intro x
  simp only [Set.mem_union]
  tauto

/- Carry the traversal property with each evaluation. This permits
   processing the right child in the enlarged ring from the left child. -/
def T (n : ℕ) (z : ℂ) (A : Set ℂ) : Prop :=
  ∃ e : Eval n z, ∀ (U : Set ℂ) (F : Finset ℂ) (S : Subring H),
    cert.State U F S → posX Eval.leaf ∈ S →
    ∃ G S', cert.State (U ∪ both A) G S' ∧ S ≤ S' ∧ posX e ∈ S' ∧ negX e ∈ S'

lemma leaf_sq : posX Eval.leaf * posX Eval.leaf = -1 :=
  Subtype.ext (eq_cl.mpr laws.iSq)

lemma leaf_ok : T 0 Complex.I ∅ := by
  refine ⟨.leaf,fun U F S hs hi => ⟨F,S,?_,le_rfl,hi,?_⟩⟩
  · simpa [both] using hs
  · have h : negX Eval.leaf = -posX Eval.leaf := Subtype.ext (eq_cl.mpr laws.iBar)
    rw [h]
    exact S.neg_mem hi

variable {n m : ℕ} {z w : ℂ} {A B : Set ℂ}

lemma mul_ok (h : T n z A) (g : T m w B) : T (prd n m) (z*w) (A ∪ B) := by
  obtain ⟨e,f⟩ := h
  obtain ⟨e',f'⟩ := g
  obtain ⟨r,hr⟩ := node e
  obtain ⟨s,hs⟩ := node e'
  refine ⟨e.mul e',?_⟩
  intro U F S t hi
  obtain ⟨G,P,u,l,a,b⟩ := f _ _ _ t hi
  obtain ⟨J,Q,v,k,c,d⟩ := f' _ _ _ u (l hi)
  rw [both_union]
  refine ⟨J,Q,v,l.trans k,?_,?_⟩
  · have hp : posX (e.mul e') = posX e * posX e' :=
      Subtype.ext (eq_cl.mpr (laws.prodP _ _ _ _ hr hs))
    change posX (e.mul e') ∈ Q
    rw [hp]
    exact Q.mul_mem (k a) c
  · have hn : negX (e.mul e') = negX e * negX e' :=
      Subtype.ext (eq_cl.mpr (laws.prodN _ _ _ _ hr hs))
    change negX (e.mul e') ∈ Q
    rw [hn]
    exact Q.mul_mem (k b) d

lemma exp_ok (h : T n z A) : T (ex n) (Complex.exp z) (insert z A) := by
  obtain ⟨e,f⟩ := h
  obtain ⟨r,hr⟩ := node e
  have lp : cert.L (posX e) (posX e.exp) :=
    linked (fine_atoms e).1 (fine_atoms e.exp).1 (laws.expP n r hr)
  have ln : cert.L (negX e) (negX e.exp) :=
    linked (fine_atoms e).2 (fine_atoms e.exp).2 (laws.expN n r hr)
  refine ⟨e.exp,?_⟩
  intro U F S t hi
  obtain ⟨G,P,u,l,a,b⟩ := f _ _ _ t hi
  obtain ⟨J,v⟩ := cert.extend_edge (u := posX e.exp) u lp (.inl ⟨a,rfl⟩)
  obtain ⟨K,w⟩ := cert.extend_edge (u := negX e.exp) v ln
    (.inl ⟨extend_old _ _ b,rfl⟩)
  rw [both_insert]
  rw [pos_val,neg_val] at w
  exact ⟨K,_,w,(l.trans (extend_old _ _)).trans (extend_old _ _),
    extend_old _ _ (extend_new _ _),extend_new _ _⟩

lemma inv_ok (j : Bool) (h : T n (Complex.exp w) A) (s : Strip j w) :
    T (tag j n) w (insert w A) := by
  obtain ⟨e,f⟩ := h
  have e' := Eval.inv j e s
  obtain ⟨r,hr⟩ := node e'
  have lp : cert.L (posX e') (posX e) :=
    linked (fine_atoms e').1 (fine_atoms e).1 (laws.invP j n r hr)
  have ln : cert.L (negX e') (negX e) :=
    linked (fine_atoms e').2 (fine_atoms e).2 (laws.invN j n r hr)
  refine ⟨e',?_⟩
  intro U F S t hi
  obtain ⟨G,P,u,l,a,b⟩ := f _ _ _ t hi
  obtain ⟨J,v⟩ := cert.extend_edge (u := posX e') u lp (.inr ⟨a,rfl⟩)
  obtain ⟨K,q⟩ := cert.extend_edge (u := negX e') v ln
    (.inr ⟨extend_old _ _ b,rfl⟩)
  rw [both_insert]
  rw [pos_val,neg_val] at q
  exact ⟨K,_,q,(l.trans (extend_old _ _)).trans (extend_old _ _),
    extend_old _ _ (extend_new _ _),extend_new _ _⟩

def goalFact (n : ℕ) := equ (addT (atom n) (bar n)) 0
lemma pr_goal : Primrec goalFact :=
  pr_equ.comp (pr_addT.comp pr_atom pr_bar) (Primrec.const 0)

lemma goal_sound (e : Eval n z) (h : Prov (goalFact n)) : z.re = 0 := by
  have t := true_eq (show Prov (equ (addT (atom n) (bar n)) 0) from h)
  rw [ev_add,ev_atom,ev_bar,e.val,ev0] at t
  have a := congrArg Complex.re t
  simp only [Complex.add_re,Complex.conj_re,Complex.zero_re] at a
  linarith

lemma goal_complete (h : T n z A) (hz : z.re = 0)
    (m : ℕ) (x : Fin m → ℂ) (hr : Set.range x ⊆ both A) (hi : LinearIndependent ℚ x)
    (hs : Submodule.span ℚ (Set.range x) = Submodule.span ℚ (both A))
    (ht : (m : Cardinal) ≤ Algebra.trdeg ℚ
      (IntermediateField.adjoin ℚ (Set.range x ∪ Set.range (Complex.exp ∘ x)))) :
    Prov (goalFact n) := by
  obtain ⟨e,f⟩ := h
  obtain ⟨G,S,s,_,hp,hn⟩ := f _ _ _ (cert.start _ leaf_sq) (extend_new _ _)
  rw [Set.empty_union] at s
  have good := cert.finish s hr hi hs ht
  have hv : cert.φ (posX e + negX e) = 0 := by
    rw [map_add,pos_val,neg_val,Complex.star_def]
    apply Complex.ext <;> simp [hz]
  have hg := good _ (S.add_mem hp hn) hv
  exact eq_cl.mp (show cl (addT (atom n) (bar n)) = cl 0 from congrArg Subtype.val hg)

end
end ZeroCert

open ZeroCert in
theorem OMA.solution : OMA.R_mo_145299_R1.H2 := by
  classical
  obtain ⟨d,pd,spec⟩ := present_laws.build.2
  refine ⟨T,fun p => d (goalFact p.1,p.2),leaf_ok,fun _ _ _ => exp_ok,
    fun _ _ _ _ _ _ => mul_ok,?_,?_,pd.comp ((pr_goal.comp Primrec.fst).pair Primrec.snd),?_⟩
  · rintro n _ w A h rfl a b
    exact inv_ok false h ⟨a,b⟩
  · rintro n _ w A h rfl a b
    exact inv_ok true h ⟨a,b⟩
  · intro n z A h
    constructor
    · intro j hj
      obtain ⟨e,_⟩ := h
      exact goal_sound e ((spec _).mpr ⟨j,hj⟩)
    · rintro hz ⟨m,x,hr,hi,hs,ht⟩
      exact (spec _).mp (goal_complete h hz m x hr hi hs ht)
