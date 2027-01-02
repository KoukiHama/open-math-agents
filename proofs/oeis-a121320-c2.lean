import OMAStatements.S_oeis_a121320_c2
import Mathlib

/-!
Proof of the g.f. and of Mathar's recurrence for A121320 (vertices at distance two from all the
leaves above them).

Plan. `forests n` is the finite set of lists of ordered trees with n edges in all, and `W g` the
series whose n-th coefficient is the sum of g over `forests n`. Removing the first tree of a list
gives C = 1 + x C^2 for the number of lists, Q = x (T C + C Q) for the totals over lists and
T = H + Q for the totals over trees, where H counts the trees whose root has the property, and
H (1 - x - x^2) = x^2. With S = 1 - 2xC this gives U S = x^2 for U = 2 (1 - x - x^2) T - x^2,
hence the entry's g.f.; differentiating U S = x^2 gives the recurrence.
-/

namespace OMA.P_oeis_a121320_c2
open OMA.S_oeis_a121320_c2 OMA.S_oeis_a121320_c2.OTree PowerSeries Finset
open Classical

noncomputable def forests : ℕ → Finset (List OTree)
  | 0 => {[]}
  | n + 1 => (antidiagonal n).attach.biUnion fun k =>
      (forests k.1.1 ×ˢ forests k.1.2).image fun p => node p.1 :: p.2
decreasing_by
  all_goals
    have := mem_antidiagonal.1 k.2
    omega

lemma mem_forests : ∀ (n : ℕ) (l : List OTree), l ∈ forests n ↔ fEdges l = n
  | 0, [] => by simp [forests, fEdges]
  | 0, _ :: _ => by simp [forests, fEdges]
  | n + 1, [] => by simp [forests, fEdges]
  | n + 1, node c :: l => by
    simp [forests, fEdges, edges]
    constructor
    · rintro ⟨a, hc, b, h, hl⟩
      rw [mem_forests a] at hc
      rw [mem_forests b] at hl
      omega
    · exact fun h => ⟨_, (mem_forests _ c).2 rfl, _, by omega, (mem_forests _ l).2 rfl⟩
termination_by n => n

noncomputable def W (g : List OTree → ℚ) : ℚ⟦X⟧ := mk fun n => ∑ c ∈ forests n, g c

lemma W_succ (g : List OTree → ℚ) (n : ℕ) : coeff (n + 1) (W g) =
    ∑ k ∈ antidiagonal n, ∑ c ∈ forests k.1, ∑ l ∈ forests k.2, g (node c :: l) := by
  rw [W, coeff_mk, forests, sum_biUnion]
  · rw [← sum_attach (antidiagonal n)]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_image (by simp [Set.InjOn, Prod.ext_iff]), sum_product]
  · intro k _ k' _ hne
    simp only [Function.onFun, disjoint_left, mem_image, mem_product, Prod.exists]
    rintro _ ⟨c, l, ⟨hc, hl⟩, rfl⟩ ⟨c', l', ⟨hc', hl'⟩, he⟩
    cases he
    rw [mem_forests] at hc hl hc' hl'
    exact hne (Subtype.ext (Prod.ext (hc.symm.trans hc') (hl.symm.trans hl')))

lemma W_mul (f g : List OTree → ℚ) (n : ℕ) : coeff n (W f * W g) =
    ∑ k ∈ antidiagonal n, ∑ c ∈ forests k.1, ∑ l ∈ forests k.2, f c * g l := by
  simp only [W, coeff_mul, coeff_mk, sum_mul_sum]

noncomputable def ind (b : Bool) : ℚ := if b then 1 else 0

lemma ind_and (a b : Bool) : ind (a && b) = ind a * ind b := by cases a <;> simp [ind]

lemma hA (p : OTree → Bool) : W (fun c => ind (c.all p)) =
    1 + X * (W (fun c => ind (p (node c))) * W fun c => ind (c.all p)) := by
  ext (_|n)
  · simp [W, forests, ind, -sum_boole]
  · simp [W_succ, W_mul, ind_and, coeff_one]

noncomputable def Cs := W fun _ => 1
noncomputable def Qs := W fun c => fDistTwo c
noncomputable def Ts := W fun c => distTwo (node c)

lemma hC : Cs = 1 + X * (Cs * Cs) := by simpa [Cs, ind] using hA fun _ => true

lemma hQ : Qs = X * (Ts * Cs + Cs * Qs) := by
  ext (_|n)
  · simp [Qs, W, forests, fDistTwo]
  · simp only [Qs, Ts, Cs, coeff_succ_X_mul, map_add, W_succ, W_mul, fDistTwo, Nat.cast_add,
      sum_add_distrib, mul_one, one_mul]

lemma hT : Ts = W (fun c => ind (leavesAt 2 (node c))) + Qs := by
  ext n
  simp [Ts, Qs, W, distTwo, ind, sum_add_distrib]

lemma h0 : W (fun c => ind (leavesAt 0 (node c))) = 1 := by
  ext n
  have : ∀ c, ind (leavesAt 0 (node c)) = if c = [] then 1 else 0 := fun c => by
    cases c <;> simp [ind, leavesAt]
  simp [W, this, mem_forests, fEdges, coeff_one, eq_comm]

lemma W_root (k : ℕ) : W (fun c => ind (leavesAt (k + 1) (node c))) =
    W (fun c => ind (c.all (leavesAt k))) - 1 := by
  rw [← h0, eq_sub_iff_add_eq]
  ext n
  simp only [W, map_add, coeff_mk, ← sum_add_distrib]
  exact sum_congr rfl fun c _ => by cases c <;> simp [ind, leavesAt]

lemma H_rel : W (fun c => ind (leavesAt 2 (node c))) * (1 - X - X ^ 2) = X ^ 2 := by
  have h1 := hA (leavesAt 0)
  have h2 := hA (leavesAt 1)
  rw [h0, one_mul] at h1
  rw [W_root 0] at h2
  rw [W_root 1]
  linear_combination (1 - X) * h2 + X * W (fun c => ind (c.all (leavesAt 1))) * h1

lemma a_eq (n : ℕ) : (a n : ℚ) = coeff n Ts := by
  have hs : {t : OTree | t.edges = n} = ↑((forests n).image node) := by
    ext ⟨c⟩
    simp [edges, mem_forests]
  rw [a, hs, finsum_mem_coe_finset, sum_image (by simp [Set.InjOn])]
  simp [Ts, W]

lemma hR1 : HasSubst (R - 1) := .of_constantCoeff_zero' (by simp [R])

lemma S_sq : S ^ 2 = 1 - 4 * X := by
  rw [S, ← subst_pow hR1, sq, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num,
    binomialSeries_nat, pow_one, subst_add hR1, subst_X hR1, ← coe_substAlgHom hR1, map_one, R]
  ring

lemma S_eq : S = 1 - 2 * X * Cs := by
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 ?_).resolve_right fun h => ?_
  · rw [S_sq]
    linear_combination 4 * X * hC
  · have := congrArg (coeff 0) h
    rw [S, coeff_subst' hR1, finsum_eq_single _ 0 fun d hd => by simp [R, hd]] at this
    norm_num at this

lemma rec_U (U : ℚ⟦X⟧) (h : U * S = X ^ 2) (k : ℕ) :
    coeff (k + 4) U * (k + 2) = coeff (k + 3) U * (4 * k + 6) := by
  have h1 := congrArg (d⁄dX ℚ) h
  have h2 := congrArg (d⁄dX ℚ) S_sq
  simp [sq S, ← map_ofNat C] at h1 h2
  simp only [map_ofNat] at h1 h2
  have q : X * d⁄dX ℚ U * C 2 - X ^ 2 * d⁄dX ℚ U * C 8 = U * C 4 - X * U * C 12 := by
    simp only [map_ofNat]
    linear_combination 2 * X * S * h1 - X * U * h2 - 4 * S * h + (4 * U - 2 * X * d⁄dX ℚ U) * S_sq
  have c := congrArg (coeff (k + 4)) q
  simp [coeff_X_pow_mul', coeff_derivative] at c
  linear_combination c / 2

end OMA.P_oeis_a121320_c2

open OMA.P_oeis_a121320_c2 OMA.S_oeis_a121320_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a121320_c2.main := by
  have hK : ((Ts - X * Ts - X ^ 2 * Ts) * 2 - X ^ 2) * S = X ^ 2 := by
    rw [S_eq]
    linear_combination 2 * (1 - X * Cs) * H_rel
      + 2 * (1 - X * Cs) * (1 - X - X ^ 2) * (hT + Cs * hQ - (Qs + Ts) * hC)
      + 2 * (1 - X - X ^ 2) * Ts * hC
  refine ⟨fun n => ?_, fun n hn => ?_⟩
  · rw [a_eq, show X ^ 2 - 4 * X ^ 3 + (X ^ 2) * S = Ts * (2 - 10 * X + 6 * X ^ 2 + 8 * X ^ 3) by
        linear_combination (2 * (1 - X - X ^ 2) * Ts - X ^ 2) * S_sq - S * hK,
      mul_assoc, PowerSeries.mul_inv_cancel _ (by simp [map_ofNat]), mul_one]
  · obtain ⟨k, rfl⟩ := le_iff_exists_add'.1 hn
    have c := rec_U _ hK k
    simp [← map_ofNat C, coeff_X_pow_mul', coeff_X_pow, a_eq] at c ⊢
    linear_combination -1 / 2 * c
