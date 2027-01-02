import OMAStatements.S_opg_a_conjecture_on_iterated_circumcentres
import Mathlib.Tactic

/- Luis Goddyn's iterated circumcentres conjecture.
   Roger Lidón Ardanuy, On Goddyn's iterated circumcenters conjecture, Theorem 1.
   An independent proof was given by Shuho Kanda and Junnosuke Koizumi. -/

section

open OMA.S_opg_a_conjecture_on_iterated_circumcentres
open scoped RealInnerProductSpace

variable {d : ℕ} {p : ℕ → EuclideanSpace ℝ (Fin d)}

-- Being equidistant from `x` and `y` is a linear condition on the centre.
theorem gKey {c : EuclideanSpace ℝ (Fin d)} {x y} :
    dist x c = dist y c ↔ ‖y-x‖^2 + 2 * ⟪y-x, c-y⟫ = 0 := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_norm', dist_eq_norm', ← sub_add_sub_cancel' y x c,
    norm_add_sq_real, add_eq_right]

theorem gNext (h : IsCircumcentreSequence d p) (hd : 0 < d) (i : ℕ) : p (i+1) ≠ p i := fun he =>
  one_ne_zero (congrArg Fin.val (@(h i).1 ⟨1, by omega⟩ 0 he))

-- `d` consecutive steps span the space.
theorem gTotal (h : IsCircumcentreSequence d p) (hd : 0 < d) (i : ℕ) (u)
    (hor : ∀ j < d, ⟪u, p (i+(j+1)) - p (i+j)⟫ = 0) : u = 0 := by
  obtain ⟨r, -, sph, uniq⟩ := (h i).2
  have equ : ∀ j ≤ d, dist (p (i+j)) (p (i+d+1)+u) = dist (p i) (p (i+d+1)+u) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have := (sph ⟨j, by omega⟩).trans (sph ⟨j+1, by omega⟩).symm
      rw [← ih (by omega), eq_comm]
      rw [gKey] at this ⊢
      rwa [add_sub_right_comm, inner_add_right, real_inner_comm u, hor j hj, add_zero]
  have hpos : 0 < dist (p i) (p (i+d+1)+u) := dist_pos.2 fun e => gNext h hd i (by
    have := equ 1 hd
    rwa [← e, dist_self, dist_eq_zero] at this)
  exact add_eq_left.1 (uniq _ _ hpos fun j => equ _ j.is_le).1

-- Periodicity lets the sphere rule be used around any index.
theorem gSees (h : IsCircumcentreSequence d p) {k : ℕ} (hk : 0 < k) (per : Function.Periodic p k)
    {i m : ℕ} (hlo : i+2 ≤ m) (hhi : m ≤ i+d+1) : dist (p i) (p m) = dist (p (i+1)) (p m) := by
  obtain ⟨t, ht, shift⟩ : ∃ t, d < t ∧ Function.Periodic p t :=
    ⟨_, Nat.le_mul_of_pos_right _ hk, per.nat_mul (d+1)⟩
  obtain ⟨b, hb⟩ : ∃ b, b+d+1 = m+t := ⟨m+t-d-1, by omega⟩
  obtain ⟨r, -, hr, -⟩ := (h b).2
  have aux (n) (h1 : b ≤ n+t) (h2 : n+t ≤ b+d) : dist (p n) (p m) = r := by
    have := hr ⟨n+t-b, by omega⟩
    rwa [Nat.add_sub_cancel' h1, hb, shift, shift] at this
  rw [aux i (by omega) (by omega), aux (i+1) (by omega) (by omega)]

theorem gLower (h : IsCircumcentreSequence d p) {k : ℕ} (hk : 0 < k) (per : Function.Periodic p k) : d+2 ≤ k := by
  by_contra! hs
  obtain ⟨r, hr, hb, -⟩ := (h 0).2
  obtain h1 | rfl : k ≤ d ∨ k = d+1 := by omega
  · exact hk.ne' (congrArg Fin.val (@(h 0).1 ⟨k, by omega⟩ 0 (per 0)))
  · exact hr.ne' ((hb 0).symm.trans (dist_eq_zero.2 (per 0).symm))

theorem OMA.solution : type_of% @OMA.S_opg_a_conjecture_on_iterated_circumcentres.main := by
  intro d hd p h ⟨K, hK, per⟩
  let v (i : ℕ) := p (i+1) - p i
  have nz (i) : v i ≠ 0 := sub_ne_zero.2 (gNext h hd i)
  have adj (i) : ‖v i‖^2 + 2 * ⟪v i, v (i+1)⟫ = 0 :=
    gKey.1 (gSees h hK per (m := i+2) le_rfl (by omega))
  have hn (i) : ⟪v i, v (i+1)⟫ ≠ 0 := fun e => by simpa [e, nz] using adj i
  have apart (i a) (ha : 2 ≤ a) (had : a ≤ d) : ⟪v i, v (i+a)⟫ = 0 := by
    have h1 := gKey.1 (gSees h hK per (i := i) (m := i+a) (by omega) (by omega))
    have h2 := gKey.1 (gSees h hK per (i := i) (m := i+a+1) (by omega) (by omega))
    simp only [v, inner_sub_right] at h1 h2 ⊢
    linarith
  let r (i : ℕ) := ⟪v (i+(d+2)), v (i+1)⟫ / ⟪v i, v (i+1)⟫
  have shift (i) : v (i+(d+2)) = r i • v i := by
    refine sub_eq_zero.1 (gTotal h hd (i+1) _ fun j hj => ?_)
    show ⟪_, v (i+1+j)⟫ = 0
    rw [inner_sub_left, real_inner_smul_left]
    rcases j.eq_zero_or_pos with rfl | hz
    · simp [r, div_mul_cancel₀ _ (hn i)]
    · have e1 := apart i (j+1) (by omega) (by omega)
      have e2 := apart (i+1+j) (d+1-j) (by omega) (by omega)
      rw [show i+1+j+(d+1-j) = i+(d+2) by omega, real_inner_comm] at e2
      rw [e2, show i+1+j = i+(j+1) by omega, e1, mul_zero, sub_zero]
  have inc (i) : r (i+1) = r i := by
    have h1 := adj (i+(d+2))
    rw [add_right_comm, shift, shift, real_inner_smul_left, real_inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs] at h1
    have rn : r i ≠ 0 := fun e => nz (i+(d+2)) (by rw [shift, e, zero_smul])
    exact mul_left_cancel₀ rn (mul_right_cancel₀ (hn i) (by linear_combination h1/2 - r i^2/2 * adj i))
  have const : ∀ i, r i = r 0 := Nat.rec rfl fun i ih => (inc i).trans ih
  have iter (m i) : v (i+(d+2)*m) = r 0^m • v i := by
    induction m with
    | zero => simp
    | succ m ih => rw [mul_add_one, ← add_assoc, shift, const, ih, smul_smul, pow_succ']
  have vper : Function.Periodic v K := fun i =>
    congrArg₂ (· - ·) (by rw [add_right_comm, per]) (per i)
  have one : r 0^K = 1 := smul_left_injective ℝ (nz 0) (by
    simpa using (iter K 0).symm.trans (vper.nat_mul (d+2) 0))
  let t := (d+2)*2
  have step (i) : v (i+t) = v i := (iter 2 i).trans (by
    rw [sq_eq_one_iff.2 (((pow_eq_one_iff_of_ne_zero hK.ne').1 one).imp_right And.left), one_smul])
  have drift (i) : p (i+t) - p i = p t - p 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [← ih, add_right_comm]; exact sub_eq_sub_iff_sub_eq_sub.1 (step i)
  have cyc := Finset.sum_range_sub (fun m => p (m*t)) K
  simp only [add_one_mul, drift, Finset.sum_const, Finset.card_range] at cyc
  rw [mul_comm K, show p (t*K) = p 0 from per.nat_mul_eq t, zero_mul, sub_self, ← Nat.cast_smul_eq_nsmul ℝ] at cyc
  have full : Function.Periodic p t := fun i =>
    sub_eq_zero.1 ((drift i).trans ((smul_eq_zero.1 cyc).resolve_left (by positivity)))
  rw [show 2*d+4 = t by omega]
  refine ⟨full, fun k hk hp => ?_⟩
  by_contra! hlt
  have := gLower h hk hp
  have := gLower h (k := t-k) (by omega) fun i => by
    rw [← hp, add_assoc, Nat.sub_add_cancel hlt.le, full]
  obtain rfl : k = d+2 := by omega
  -- Period d+2 would give d+2 points pairwise at the same distance.
  have radial (j) : ∃ s : ℝ, 0 < s ∧ ∀ m, j < m → m < j+d+2 → dist (p m) (p j) = s := by
    obtain ⟨-, s, hs, sph, -⟩ := h (j+1)
    refine ⟨s, hs, fun m h1 h2 => ?_⟩
    rw [← hp j]
    convert sph ⟨m-j-1, by omega⟩ using 3 <;> (try simp) <;> omega
  choose R hR hs using radial
  have sym (a b) (hab : a < b) (hb : b < d+2) : R a = R b := by
    rw [← hs a b hab (by omega), ← hs b (a+(d+2)) (by omega) (by omega), hp, dist_comm]
  have eqd (a b) (hab : a < b) (hb : b < d+2) : dist (p b) (p a) = R (d+1) := by
    rw [hs a b hab (by omega), sym a (d+1) (by omega) (by omega)]
  have nu (i) (hi : i < d+1) : ‖p i - p (d+1)‖ = R (d+1) := by
    rw [← dist_eq_norm', eqd i _ hi (by omega)]
  have gram (i) (hi : i < d+1) (j) (hj : j < d+1) : ⟪p i - p (d+1), p j - p (d+1)⟫ =
      R (d+1)^2/2 + if i = j then R (d+1)^2/2 else 0 := by
    rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two, nu i hi,
      nu j hj, sub_sub_sub_cancel_right, ← dist_eq_norm']
    rcases lt_trichotomy i j with h1 | rfl | h1
    · rw [eqd i j h1 (by omega), if_neg h1.ne]; ring
    · rw [dist_self, if_pos rfl]; ring
    · rw [dist_comm, eqd j i h1 (by omega), if_neg h1.ne']; ring
  have row (i) (hi : i < d+1) : ⟪p i - p (d+1), ∑ j ∈ Finset.range (d+1), (p j - p (d+1))⟫ =
      (d+2) * R (d+1)^2/2 := by
    rw [inner_sum, Finset.sum_congr rfl fun j hj => gram i hi j (Finset.mem_range.1 hj)]
    simp [Finset.sum_add_distrib, hi]
    ring
  have zero := gTotal h hd 0 (∑ j ∈ Finset.range (d+1), (p j - p (d+1))) fun j hj => by
    rw [zero_add, zero_add, real_inner_comm, ← sub_sub_sub_cancel_right (p (j+1)) (p j) (p (d+1)),
      inner_sub_left, row _ (by omega), row _ (by omega), sub_self]
  have pos : (0:ℝ) < (d+2) * R (d+1)^2/2 := by
    have := hR (d+1)
    positivity
  rw [← row 0 (by omega), zero, inner_zero_right] at pos
  exact lt_irrefl _ pos

end
