import OMAReductions.R_wp_sunflower_conjecture_R1

-- Reduction wp-sunflower-conjecture.R1.H2.R2 of step wp-sunflower-conjecture.R1.H2
-- Credit: @MonMothma1ABY

-- Source: https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/lean/OAI/Combinatorics/Sunflower/FixedBase.lean
-- OpenAI, An exponential bound for sunflowers (2026), sections 2 through 5.
-- https://github.com/openai/math/blob/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/An-exponential-bound-for-sunflowers-November-24-2026/paper.pdf
/-
A reduction to two tensor statements. The proof below uses two sites per group and
shrinks the alphabet one symbol at a time. It includes the broadcast construction,
the equality test with a bound uniform in the alphabet, and the transfer to sets.

Write T(f) for the sum over i of the elementary tensors with basis label f s i
at site s. P is a logarithmic value on these tensors. Its two laws say that it
adds on tensor products and cannot increase under linear maps at individual sites.
In a block indexed by u, two source sites share a J u label, and the two target
sites share an independent J u label. All four sites see u. The others see none.

H1 asks for a value with a positive gap between a shared label and independent
group labels, and explicit values on the four-site blocks. A route using Euclidean
prices is to put h = r * 4^(r-1), with vertical segments of height h at horizontal
coordinates 0 and h+r for A and B. Place the other pairs on the bottom edge at
r*4^i and r*4^i + 1 for 1 ≤ i ≤ r-2. The full semiperimeter W = 2h+r exceeds the
sum of the group lengths by 2. For A,B as sources take their bottom endpoints.
For a single anchor source take its top endpoint. Use left endpoints of satellite
sources. In each case the sum of the source and target lengths exceeds the hull
semiperimeter D of the four sites by at least one. For satellite sources at x < y,
twice the difference is y - 2x + h - sqrt(h^2+y^2), with x ≤ y/4 and y ≤ h/4.
Thus use ρ = 2/W, p = 1+1/W, θ = D/W and α the sum of the two lengths divided by D.
The power sum arises from the direct sum on the four sites padded by blank labels
elsewhere. Group terms in high tensor powers by multiplicities as in section 5.

H2 asks for a subadditive cost of excluding tuples using just the two laws.
One route is to take the infimum of price drops for controlled restrictions
that vanish on the specified tuples and return a fixed tensor on constant tuples.
Cap by the positive part of the diagonal gap, also using this cap if there are no
such restrictions. Products combine restrictions. Retaining the controlling
labels gives the lower bound for excluding every nonconstant tuple. For a single
implication the four displayed coefficient arrays give the local maps.
-/

namespace OMA.R_wp_sunflower_conjecture_R1_H2_R2

open Finset
open scoped Classical

/- A set of size k is rainbow for at least k! * k^(m-k) colorings.
Summing first over sets and then over colorings loses at most 3^k. -/

private lemma power_cost (k : ℕ) : k ^ k ≤ 3 ^ k * k.factorial := by
  have h : (k : ℝ) ^ k / k.factorial ≤ (3 : ℝ) ^ k := by
    apply (Real.pow_div_factorial_le_exp k (by positivity) k).trans
    rw [show Real.exp (k : ℝ) = Real.exp 1 ^ k by simp]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _
  have hh := (div_le_iff₀ (show 0 < (k.factorial : ℝ) by positivity)).mp h
  exact_mod_cast hh

private lemma rainbow_count {k m : ℕ} (A : Finset (Fin m)) (hA : A.card = k) :
    k ^ m ≤ 3 ^ k * (univ.filter fun c : Fin m → Fin k =>
      Function.Bijective (fun x : A => c x)).card := by
  let X := {x : Fin m // x ∉ A}
  let E : A ≃ Fin k := Fintype.equivFinOfCardEq (by simpa using hA)
  let T := (A ≃ Fin k) × (X → Fin k)
  let f (p : T) (x : Fin m) : Fin k := if h : x ∈ A then p.1 ⟨x,h⟩ else p.2 ⟨x,h⟩
  have hf (p : T) (x : A) : f p x = p.1 x := by simp [f]
  have hinj : Function.Injective f := by
    intro p q hp
    refine Prod.ext (Equiv.ext fun x => ?_) (funext fun x => ?_)
    · rw [← hf, ← hf, hp]
    · simpa [f, x.property] using congrFun hp x.val
  have hsub : univ.image f ⊆ (univ.filter fun c : Fin m → Fin k =>
      Function.Bijective (fun x : A => c x)) := by
    intro c hc
    obtain ⟨p, _, rfl⟩ := mem_image.mp hc
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    simp only [hf]
    exact p.1.bijective
  have hcnt := card_le_card hsub
  rw [card_image_of_injective _ hinj, card_univ] at hcnt
  have hx : Fintype.card X = m - k := by
    rw [Fintype.card_subtype_compl (fun x => x ∈ A), Fintype.card_fin, Fintype.card_coe, hA]
  have ht : Fintype.card T = k.factorial * k ^ (m - k) := by
    rw [Fintype.card_prod, Fintype.card_equiv E, Fintype.card_coe, hA, Fintype.card_fun,
      Fintype.card_fin, hx]
  rw [ht] at hcnt
  have hkm : k ≤ m := by simpa [hA] using card_le_univ A
  calc
    k ^ m = k ^ k * k ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hkm]
    _ ≤ (3 ^ k * k.factorial) * k ^ (m - k) := Nat.mul_le_mul_right _ (power_cost k)
    _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hcnt

private lemma find_rainbow {k m D : ℕ} (hk : 0 < k) (F : Finset (Finset (Fin m)))
    (hu : ∀ A ∈ F, A.card = k) (hc : (3 * D) ^ k < F.card) :
    ∃ (c : Fin m → Fin k) (L : Finset (Finset (Fin m))), L ⊆ F ∧ D ^ k < L.card ∧
      ∀ A ∈ L, Function.Bijective (fun x : A => c x) := by
  let P (A : Finset (Fin m)) (c : Fin m → Fin k) := Function.Bijective (fun x : A => c x)
  let L (c : Fin m → Fin k) := F.filter (fun A => P A c)
  by_contra h
  have hle (c : Fin m → Fin k) : (L c).card ≤ D ^ k := by
    by_contra! hlt
    exact h ⟨c, L c, filter_subset _ _, hlt, fun _ ha => (mem_filter.mp ha).2⟩
  have hsum : F.card * k ^ m ≤ (3 * D) ^ k * k ^ m := by
    calc
      F.card * k ^ m = ∑ _ ∈ F, k ^ m := by simp
      _ ≤ ∑ A ∈ F, 3 ^ k * (univ.filter (P A)).card :=
        sum_le_sum fun A ha => rainbow_count A (hu A ha)
      _ = 3 ^ k * ∑ c : Fin m → Fin k, (L c).card := by
        rw [← mul_sum]
        simp only [L, card_filter]
        rw [sum_comm]
      _ ≤ 3 ^ k * ∑ _c : Fin m → Fin k, D ^ k :=
        Nat.mul_le_mul_left _ (sum_le_sum fun c _ => hle c)
      _ = (3 * D) ^ k * k ^ m := by
        simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul,
          mul_pow]
        ring
  exact hc.not_ge (Nat.le_of_mul_le_mul_right hsum (pow_pos hk _))

/- Read a rainbow set in color order. A shared symbol in a column forces
membership in every row, so the common core is the intersection of all rows. -/

private lemma word_of_rainbow {r k m : ℕ} {F L : Finset (Finset (Fin m))}
    (hsub : L ⊆ F) (c : Fin m → Fin k)
    (hc : ∀ A ∈ L, Function.Bijective (fun x : A => c x))
    (hfree : ¬ ∃ G : Finset (Finset (Fin m)), G ⊆ F ∧ G.card = r ∧
      ∃ Y : Finset (Fin m), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y) :
    ∃ w : L → Fin k → Fin m, ∀ x : Fin r → L,
      (∀ j, (∀ a b, w (x a) j = w (x b) j) ∨ Function.Injective (fun a => w (x a) j)) →
      ∀ a b, x a = x b := by
  let e (A : L) : A.val ≃ Fin k := Equiv.ofBijective _ (hc A.val A.property)
  let w (A : L) (j : Fin k) : Fin m := ((e A).symm j).val
  have hmem (A : L) (z : Fin m) : z ∈ A.val ↔ w A (c z) = z := by
    constructor
    · intro hz
      change ((e A).symm (e A ⟨z, hz⟩)).val = z
      rw [Equiv.symm_apply_apply]
    · intro hz
      exact hz ▸ ((e A).symm (c z)).property
  have inj : Function.Injective w := by
    intro A B he
    apply Subtype.ext
    ext z
    rw [hmem, hmem, he]
  refine ⟨w, ?_⟩
  intro x hx a b
  by_contra hne
  have hix : Function.Injective (fun i => (x i).val) := by
    intro i j hij
    have hi : x i = x j := Subtype.ext hij
    by_contra hij'
    apply hne
    apply inj
    funext u
    rcases hx u with he | hiu
    · exact he a b
    · exact (hij' (hiu (congrArg (fun t => w t u) hi))).elim
  let g (i : Fin r) := (x i).val
  let Y := univ.filter (fun z : Fin m => ∀ i, z ∈ g i)
  apply hfree
  refine ⟨univ.image g, ?_, ?_, Y, ?_⟩
  · intro A hA
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    exact hsub (x i).property
  · rw [card_image_of_injective _ hix, card_univ, Fintype.card_fin]
  · intro A hA B hB hAB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hA
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    ext z
    simp only [mem_inter, Y, mem_filter, mem_univ, true_and, g, hmem]
    constructor
    · rintro ⟨hi,hj⟩ l
      rcases hx (c z) with he | hd
      · exact (he l i).trans hi
      · exact (hAB (congrArg g (hd (hi.trans hj.symm)))).elim
    · exact fun hz => ⟨hz i, hz j⟩

/- For any q > 1 choose a fixed dimension d. The grid has enough points
for a fiber of n elements even after fixing an integer in [0,d*b^2).
The ambient group of side 3b still has size at most K*n^q. -/

private lemma grid_scale (q : ℝ) (hq : 1 < q) :
    ∃ (d : ℕ) (K : ℝ), 0 < d ∧ 0 < K ∧ ∀ n : ℕ, 1 ≤ n → ∃ b : ℕ,
      0 < b ∧ d * b ^ 2 * n ≤ b ^ d ∧ ((3 * b : ℕ) : ℝ) ^ d ≤ K * (n : ℝ) ^ q := by
  obtain ⟨a, ha⟩ := exists_nat_gt (3 / (q-1))
  have hap : (0 : ℝ) < a := lt_trans (by positivity) ha
  have ha0 : a ≠ 0 := by exact_mod_cast hap.ne'
  have hbound : (a : ℝ)⁻¹ * ↑(a + 3) ≤ q := by
    rw [inv_mul_le_iff₀ hap]
    push_cast
    nlinarith [(div_lt_iff₀ (by linarith : 0 < q-1)).mp ha]
  let d := a + 3
  refine ⟨d, (3 * ((d : ℝ) + 2)) ^ d, by unfold d; omega, by positivity, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := (n : ℝ) ^ (a : ℝ)⁻¹
  have hx : 1 ≤ x := Real.one_le_rpow hn1 (by positivity)
  let b := ⌈x⌉₊ + d
  have hb : d ≤ b := Nat.le_add_left _ _
  have hbx : x ≤ b := (Nat.le_ceil x).trans (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have hn' : n ≤ b ^ a := by
    have h := pow_le_pow_left₀ (by linarith : 0 ≤ x) hbx a
    rw [show x ^ a = n from Real.rpow_inv_natCast_pow (Nat.cast_nonneg n) ha0] at h
    exact_mod_cast h
  refine ⟨b, by dsimp [d] at *; omega, ?_, ?_⟩
  · calc
      _ ≤ b * b ^ 2 * b ^ a := Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) hn'
      _ = b ^ d := by unfold d; rw [pow_add]; ring
  · have hb' : (b : ℝ) ≤ ((d : ℝ) + 2) * x := by
      dsimp [b]
      rw [Nat.cast_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (sub_nonneg.mpr hx), Nat.ceil_lt_add_one (show 0 ≤ x by linarith), (Nat.cast_nonneg (α := ℝ) d)]
    push_cast
    calc
      _ ≤ (3 * (((d : ℝ) + 2) * x)) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = (3 * ((d : ℝ) + 2)) ^ d * (n : ℝ) ^ ((a : ℝ)⁻¹ * (d : ℝ)) := by
        rw [← mul_assoc, mul_pow, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn1 hbound) (by positivity)

private lemma grid_fiber {n b d : ℕ} (hb : 0 < b)
    (hsize : d * b ^ 2 * n ≤ b ^ d) (f : (Fin d → Fin b) → Fin d → Fin b) (hd : 0 < d) :
    ∃ w : Fin n ↪ (Fin d → Fin b), ∀ i j,
      ∑ l, ((w i l).val * (f (w i) l).val) = ∑ l, ((w j l).val * (f (w j) l).val) := by
  let s (x : Fin d → Fin b) := ∑ l, (x l).val * (f x l).val
  have hmem : ∀ x ∈ (univ : Finset (Fin d → Fin b)), s x ∈ range (d * b^2) := by
    intro x _
    rw [mem_range]
    have : NeZero d := ⟨hd.ne'⟩
    calc
      _ < ∑ _l : Fin d, b^2 := by
        refine sum_lt_sum_of_nonempty univ_nonempty fun l _ => ?_
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (x l).isLt.le)
          (by rw [sq]; exact Nat.mul_lt_mul_of_pos_left (f x l).isLt hb)
      _ = _ := by simp
  have hcard : (range (d*b^2)).card * n ≤ (univ : Finset (Fin d → Fin b)).card := by
    simpa [Fintype.card_fun] using hsize
  obtain ⟨y,_,hy⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hmem
    (nonempty_range_iff.mpr (by positivity)) hcard
  let T := univ.filter (fun x => s x = y)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin n) ≤ Fintype.card T by rw [Fintype.card_fin, Fintype.card_coe]; exact hy)
  have he (i : Fin n) : s (g i).val = y := (mem_filter.mp (g i).property).2
  exact ⟨⟨fun i => (g i).val, Subtype.val_injective.comp g.injective⟩, fun i j =>
    (he i).trans (he j).symm⟩

/- On a sphere, equality in the dot product bound forces equality of points. -/

private lemma sphere_eq {n d b : ℕ} (w : Fin n ↪ (Fin d → Fin b))
    (hw : ∀ i j, ∑ l, ((w i l).val * (w i l).val) = ∑ l, ((w j l).val * (w j l).val))
    (x y : Fin n) (h : ∑ l, ((w x l).val * (w x l).val) ≤
      ∑ l, ((w y l).val * (w x l).val)) : y = x := by
  apply w.injective
  by_contra hne
  obtain ⟨m,hm⟩ := Function.ne_iff.mp hne
  have hlt : ∑ l, (2 * ((w y l).val * (w x l).val)) <
      ∑ l, ((w x l).val * (w x l).val + (w y l).val * (w y l).val) := by
    apply sum_lt_sum
    · intro l _
      nlinarith [sq_nonneg (((w x l).val : ℤ) - (w y l).val)]
    · refine ⟨m,mem_univ m,?_⟩
      have hh : (w y m).val ≠ (w x m).val := fun h' => hm (Fin.ext h')
      rcases lt_or_gt_of_ne hh with ha | ha <;> nlinarith
  rw [← mul_sum, sum_add_distrib, hw y x] at hlt
  omega

private lemma separate_grid {n d b : ℕ} (w : Fin n ↪ (Fin d → Fin b))
    (hw : ∀ i j, ∑ l, ((w i l).val * (w i l).val) = ∑ l, ((w j l).val * (w j l).val))
    (v : Fin n → Fin n ↪ (Fin d → Fin b))
    (hv : ∀ x i j, ∑ l, ((v x i l).val * (w x l).val) = ∑ l, ((v x j l).val * (w x l).val))
    (x i j y z : Fin n)
    (h : ∀ l, (w y l).val + (w z l).val + (v x i l).val =
      (w x l).val + (w x l).val + (v x j l).val) :
    i = j ∧ y = x ∧ z = x := by
  have hp := sum_congr (s₁ := univ) rfl (fun l _ => congrArg (· * (w x l).val) (h l))
  simp only [add_mul, sum_add_distrib] at hp
  rw [hv x i j, Nat.add_right_cancel_iff] at hp
  have hyz : y = x ∧ z = x := by
    by_cases hy : ∑ l, ((w x l).val * (w x l).val) ≤ ∑ l, ((w y l).val * (w x l).val)
    · have he := sphere_eq w hw x y hy
      subst y
      exact ⟨rfl, sphere_eq w hw x z (by omega)⟩
    · have he := sphere_eq w hw x z (by omega)
      subst z
      omega
  obtain ⟨hy,hz⟩ := hyz
  subst y
  subst z
  refine ⟨(v x).injective ?_,rfl,rfl⟩
  funext l
  exact Fin.ext (Nat.add_left_cancel (h l))

/- First pigeonhole by squared norm, then, for each selected vector, by
inner product with it. All coordinate sums are less than 3b. -/

private lemma additive_grid : ∀ q : ℝ, 1 < q → ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, let X := Fin (n + 2)
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Fintype G) (u : X → G) (v : X → X → G),
      (Fintype.card G : ℝ) ≤ K * ((n : ℝ) + 2) ^ q ∧
      ∀ x i j y z, u y + u z + v x i = u x + u x + v x j ↔ i = j ∧ y = x ∧ z = x := by
  intro q hq
  obtain ⟨d,K,hd,hK,h⟩ := grid_scale q hq
  refine ⟨K,hK,fun n => ?_⟩
  obtain ⟨b,hb,hs,hc⟩ := h (n+2) (by omega)
  obtain ⟨w,hw⟩ := grid_fiber hb hs id hd
  choose v hv using fun x => grid_fiber hb hs (fun _ => w x) hd
  let G := Fin d → ZMod (3 * b)
  have : NeZero (3 * b) := ⟨by omega⟩
  let embed (u : Fin d → Fin b) : G := fun l => (u l).val
  refine ⟨G, inferInstance, inferInstance, fun x => embed (w x),
    fun x i => embed (v x i), ?_, ?_⟩
  · simpa only [G, Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow,
      Nat.cast_add, Nat.cast_ofNat] using hc
  intro x i j y z
  constructor
  · intro he
    refine separate_grid w hw v hv x i j y z ?_
    intro l
    have he' := congrFun he l
    change ((w y l).val : ZMod (3*b)) + (w z l).val + (v x i l).val =
      ((w x l).val : ZMod (3*b)) + (w x l).val + (v x j l).val at he'
    simp only [← Nat.cast_add, ZMod.natCast_eq_natCast_iff'] at he'
    have small (a c f : Fin b) : (a.val + c.val + f.val) % (3*b) = a.val + c.val + f.val :=
      Nat.mod_eq_of_lt (by omega)
    rwa [small,small] at he'
  · rintro ⟨rfl,rfl,rfl⟩
    rfl

/- A character sum imposes the vector equation. The two source coefficients
use a common x and return the diagonal on i,j. The other two sites receive x. -/

private lemma broadcast_bound :
    ∀ q : ℝ, 1 < q → ∃ K : ℝ, 0 < K ∧
    ∀ n : ℕ, let X := Fin (n + 2)
    ∃ (I : Type) (_ : Fintype I) (A B : I → X → X → ℂ) (C D : I → X → ℂ),
      (Fintype.card I : ℝ) ≤ K * ((n : ℝ) + 2) ^ q ∧
      ∀ x i j y z : X, ∑ u, A u x i * B u x j * C u y * D u z =
        if i = j ∧ y = x ∧ z = x then 1 else 0 := by
  intro q hq
  obtain ⟨K,hK,h⟩ := additive_grid q hq
  refine ⟨K,hK,fun n => ?_⟩
  obtain ⟨G,ga,gf,u,v,hg,hv⟩ := h n
  let N : ℂ := Fintype.card G
  have hn : N ≠ 0 := by unfold N; exact_mod_cast (Fintype.card_pos (α := G)).ne'
  refine ⟨AddChar G ℂ, inferInstance,
    fun χ x i => N⁻¹ * χ (v x i - (u x + u x)),
    fun χ x j => χ (-(v x j)), fun χ y => χ (u y), fun χ z => χ (u z), ?_, ?_⟩
  · rwa [AddChar.card_eq]
  intro x i j y z
  let d := v x i - (u x + u x) + -(v x j) + u y + u z
  have hd : d = 0 ↔ i = j ∧ y = x ∧ z = x := by
    rw [← hv]
    unfold d
    constructor <;> intro h' <;> linear_combination (norm := abel) h'
  have hs : (∑ χ : AddChar G ℂ, N⁻¹ * χ d) =
      if i = j ∧ y = x ∧ z = x then 1 else 0 := by
    rw [← mul_sum, AddChar.sum_apply_eq_ite]
    split_ifs <;> first | exact inv_mul_cancel₀ hn | simp
    all_goals grind
  simpa only [d, AddChar.map_add_eq_mul, mul_assoc] using hs

/- Two broadcasts cost O(m^(2q)) for m symbols. The m(m-1) ordered
merges and the returned m^p label give a summable error for 2q < p+1. -/

private lemma error_series :
    ∀ p : ℝ, 1 < p → ∃ e : ℕ → ℝ, Summable e ∧ (∀ n, 0 ≤ e n) ∧
    ∀ n : ℕ, let X := Fin (n + 2)
    ∃ (I : Type) (_ : Fintype I) (A B : I → X → X → ℂ) (C D : I → X → ℂ),
      2 * (Fintype.card I : ℝ) ^ 2 ≤ e n * ((n : ℝ) + 2) * (n + 1) * ((n : ℝ) + 2) ^ p ∧
      ∀ x i j y z : X, ∑ u, A u x i * B u x j * C u y * D u z =
        if i = j ∧ y = x ∧ z = x then 1 else 0 := by
  intro p hp
  let q := 1 + (p - 1) / 4
  let d := q + q - 2 - p
  have hd : d < -1 := by dsimp [d,q]; linarith
  obtain ⟨K,hK,h⟩ := broadcast_bound q (by dsimp [q]; linarith)
  let e (n : ℕ) := 4 * K ^ 2 * ((n : ℝ) + 2) ^ d
  refine ⟨e, ?_, ?_, ?_⟩
  · have hs := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ d) 2).mpr
      (Real.summable_nat_rpow.mpr hd)
    simpa only [e, Nat.cast_add, Nat.cast_ofNat] using hs.mul_left (4 * K ^ 2)
  · intro n
    dsimp [e]
    positivity
  intro n
  obtain ⟨I,fi,A,B,C,D,hi,he⟩ := h n
  refine ⟨I,fi,A,B,C,D,?_,he⟩
  let m := (n : ℝ) + 2
  have hm : 0 < m := by unfold m; positivity
  have hpow : m ^ q * m ^ q = m ^ d * m ^ (2 : ℕ) * m ^ p := by
    rw [← Real.rpow_two, ← Real.rpow_add hm, ← Real.rpow_add hm, ← Real.rpow_add hm]
    congr 1
    dsimp [d]
    ring
  calc
    2 * (Fintype.card I : ℝ) ^ 2 ≤ 2 * (K * m ^ q)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hi _) (by norm_num)
    _ = e n * m * (m / 2) * m ^ p := by
        dsimp only [e]
        rw [mul_pow, sq (m ^ q), hpow]
        unfold m
        ring
    _ ≤ _ := by
        have he0 : 0 ≤ e n := by dsimp [e]; positivity
        have hhalf : m / 2 ≤ (n : ℝ) + 1 := by dsimp [m]; linarith [(Nat.cast_nonneg (α := ℝ) n)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf
          (mul_nonneg he0 hm.le)) (Real.rpow_nonneg hm.le _)

/- Each ordered pair of distinct symbols defines one map to a smaller
alphabet. Only those two symbols can collide. -/

private lemma pair_maps (n : ℕ) :
    let X := Fin (n + 2)
    let D := X × Fin (n + 1)
    ∃ (a b : D → X) (π : D → X → Fin (n + 1)), (∀ u, a u ≠ b u) ∧
      Function.Injective (fun u => (a u, b u)) ∧
      ∀ u x y, π u x = π u y ↔ x = y ∨ (x = a u ∧ y = b u) ∨ (x = b u ∧ y = a u) := by
  let X := Fin (n + 2)
  let D := X × Fin (n + 1)
  let e (x : X) : {y : X // y ≠ x} ≃ Fin (n + 1) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl (· = x), Fintype.card_subtype_eq, Fintype.card_fin]
      omega)
  let b (u : D) := (e u.1).symm u.2
  let f (u : D) (x : X) : {y : X // y ≠ u.1} := if h : x = u.1 then b u else ⟨x, h⟩
  refine ⟨Prod.fst, fun u => (b u).val, fun u x => e u.1 (f u x), fun u => (b u).property.symm, ?_, ?_⟩
  · rintro ⟨x,i⟩ ⟨y,j⟩ he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    have hi := (e x).symm.injective (Subtype.ext h)
    exact Prod.ext rfl hi
  · intro u x y
    rw [(e u.1).injective.eq_iff, Subtype.ext_iff]
    have hb := (b u).property
    by_cases hx : x = u.1 <;> by_cases hy : y = u.1 <;>
      simp [f, hx, hy]
    grind

/- Broadcast both ways to reconstruct the ordered pair at all four sites. -/

private lemma cross_term {X D I : Type} [DecidableEq X] [DecidableEq D] [Fintype I] (a b : D → X)
    (hab : Function.Injective (fun u => (a u, b u)))
    (A B : I → X → X → ℂ) (C E : I → X → ℂ)
    (hbc : ∀ x i j y z : X, ∑ u, A u x i * B u x j * C u y * E u z =
      if i = j ∧ y = x ∧ z = x then 1 else 0)
    (x y i j k l : X) (s t u v : D) :
    ∑ w : I × I,
      ((if x = a s then A w.1 x i * C w.2 (b s) else 0) *
       (if x = a t then B w.1 x j * E w.2 (b t) else 0)) *
      ((if y = b u then A w.2 y k * C w.1 (a u) else 0) *
       (if y = b v then B w.2 y l * E w.1 (a v) else 0)) =
    if (x = a s ∧ y = b s) ∧ i = j ∧ k = l ∧ s = t ∧ s = u ∧ s = v then 1 else 0 := by
  have he (d e : D) (ha : a d = a e) (hb : b d = b e) : d = e :=
    hab (Prod.ext ha hb)
  calc
    _ = if x = a s ∧ x = a t ∧ y = b u ∧ y = b v then
        (∑ w, A w x i * B w x j * C w (a u) * E w (a v)) *
        (∑ w, A w y k * B w y l * C w (b s) * E w (b t)) else 0 := by
          rw [Fintype.sum_prod_type]
          by_cases hs : x = a s
          · by_cases ht : x = a t
            · by_cases hu : y = b u
              · by_cases hv : y = b v
                · rw [if_pos ⟨hs, ht, hu, hv⟩, sum_mul]
                  simp only [if_pos hs, if_pos ht, if_pos hu, if_pos hv, mul_sum]
                  apply sum_congr rfl
                  intro w _
                  apply sum_congr rfl
                  intro z _
                  ring
                · simp [hv]
              · simp [hu]
            · simp [ht]
          · simp [hs]
    _ = _ := by
      rw [hbc, hbc]
      split_ifs <;> try norm_num
      all_goals grind

/- Include the two orientations. The correction is supported precisely
on distinct inputs that become equal under the selected merge. -/

private lemma correction {X Y D I : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D] [Fintype I] (a b : D → X) (π : D → X → Y)
    (hn : ∀ u, a u ≠ b u) (hab : Function.Injective (fun u => (a u, b u)))
    (hπ : ∀ u x y, π u x = π u y ↔ x = y ∨ (x = a u ∧ y = b u) ∨ (x = b u ∧ y = a u))
    (A B : I → X → X → ℂ) (C E : I → X → ℂ)
    (hbc : ∀ x i j y z : X, ∑ u, A u x i * B u x j * C u y * E u z =
      if i = j ∧ y = x ∧ z = x then 1 else 0) :
    ∃ F G H T : (Bool × I × I) → X → X → D → ℂ, (∀ (x y i j k l : X) (s t u v : D),
      ∑ w, (F w x i s * G w x j t) * (H w y k u * T w y l v) =
        if (x ≠ y ∧ π s x = π s y) ∧ i = j ∧ k = l ∧ s = t ∧ s = u ∧ s = v then 1 else 0) := by
  let p (o : Bool) := if o then a else b
  let q (o : Bool) := if o then b else a
  refine ⟨fun w x i s => if x = p w.1 s then A w.2.1 x i * C w.2.2 (q w.1 s) else 0,
          fun w x j t => if x = p w.1 t then B w.2.1 x j * E w.2.2 (q w.1 t) else 0,
          fun w y k u => if y = q w.1 u then A w.2.2 y k * C w.2.1 (p w.1 u) else 0,
          fun w y l v => if y = q w.1 v then B w.2.2 y l * E w.2.1 (p w.1 v) else 0, ?_⟩
  intro x y i j k l s t u v
  have hba : Function.Injective (fun u => (b u, a u)) := by
    intro u v h
    exact hab (congrArg Prod.swap h)
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [p, q, if_true, Bool.false_eq_true, if_false]
  rw [cross_term a b hab A B C E hbc, cross_term b a hba A B C E hbc]
  simp only [hπ]
  have := hn s
  split_ifs <;> simp <;> grind

/- Sums for carrying an extra diagonal through a branch of the construction. -/

private lemma sum_pad {J Z D : Type} [DecidableEq Z] [DecidableEq D] [Fintype J] [Fintype Z]
    (f g : J → ℂ) (s t u : D) (i j : Z) :
    (∑ v : J × Z, (if s = u ∧ i = v.2 then f v.1 else 0) *
      (if t = u ∧ j = v.2 then g v.1 else 0)) =
    if s = u ∧ s = t ∧ i = j then ∑ w, f w * g w else 0 := by
  rw [Fintype.sum_prod_type]
  by_cases hs : s = u
  · subst u
    by_cases ht : t = s
    · subst t
      simp [ite_mul]
    · simp [ht, Ne.symm ht]
  · simp [hs]

private lemma sum_copy {Z D : Type} [DecidableEq Z] [DecidableEq D] [Fintype Z]
    (f g : ℂ) (s t u : D) (i j : Z) :
    (∑ v : Z, (if s = u ∧ i = v then f else 0) *
      (if t = u ∧ j = v then g else 0)) =
    if s = u ∧ s = t ∧ i = j then f * g else 0 := by
  by_cases hs : s = u
  · subst u
    by_cases ht : t = s
    · subst t
      simp [ite_mul]
    · simp [ht, Ne.symm ht]
  · simp [hs]

private lemma sum_select {D U : Type} [DecidableEq D] [Fintype D] [Fintype U]
    (f g : D → U → ℂ) (s t u v : D) (P Q : Prop) [Decidable P] [Decidable Q] :
    (∑ z : D × U, (if s = z.1 ∧ s = t ∧ P then f z.1 z.2 else 0) *
      (if u = z.1 ∧ u = v ∧ Q then g z.1 z.2 else 0)) =
    if s = t ∧ s = u ∧ s = v ∧ P ∧ Q then ∑ w, f s w * g s w else 0 := by
  rw [Fintype.sum_prod_type, sum_eq_single s]
  · by_cases e : s = u
    · subst u
      simp only [true_and, ite_mul, mul_ite]
      split_ifs <;> simp_all
      grind
    · simp [e, Ne.symm e]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

private lemma matched_sum {X Y M L D U : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D]
    [Fintype U] [Fintype D] [Fintype X] (J : U → Type) [∀ u, Fintype (J u)]
    (f g h t : ∀ u, Y → J u → M → L → ℂ)
    (he : (∀ (x y : Y) (i j k l : M) (a b c d : L),
        ∑ u, (∑ v, f u x v i a * g u x v j b) * (∑ v, h u y v k c * t u y v l d) =
          if x = y ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d then 1 else 0))
    (π : D → X → Y) (x y : X) (i j k l : M) (a b c d : L)
    (e m n o : X) (r s u v : D) :
    (∑ z : D × U,
      (∑ w : J z.2 × X,
        (if r = z.1 ∧ e = w.2 then f z.2 (π z.1 x) w.1 i a else 0) *
        (if s = z.1 ∧ m = w.2 then g z.2 (π z.1 x) w.1 j b else 0)) *
      (∑ w : J z.2 × X,
        (if u = z.1 ∧ n = w.2 then h z.2 (π z.1 y) w.1 k c else 0) *
        (if v = z.1 ∧ o = w.2 then t z.2 (π z.1 y) w.1 l d else 0))) =
      if π r x = π r y ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d ∧
        e = m ∧ n = o ∧ r = s ∧ r = u ∧ r = v then 1 else 0 := by
  trans (∑ z : D × U,
    (if r = z.1 ∧ r = s ∧ e = m then
      ∑ p, f z.2 (π z.1 x) p i a * g z.2 (π z.1 x) p j b else 0) *
    (if u = z.1 ∧ u = v ∧ n = o then
      ∑ p, h z.2 (π z.1 y) p k c * t z.2 (π z.1 y) p l d else 0))
  · refine sum_congr rfl fun z _ => ?_
    exact congrArg₂ (· * ·)
      (sum_pad (fun p => f z.2 (π z.1 x) p i a) (fun p => g z.2 (π z.1 x) p j b) r s z.1 e m)
      (sum_pad (fun p => h z.2 (π z.1 y) p k c) (fun p => t z.2 (π z.1 y) p l d) u v z.1 n o)
  rw [sum_select
    (fun z w => ∑ p, f w (π z x) p i a * g w (π z x) p j b)
    (fun z w => ∑ p, h w (π z y) p k c * t w (π z y) p l d) r s u v (e = m) (n = o), he]
  split_ifs <;> grind

private lemma error_sum {X Y M L D R : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D] [Fintype R] [Fintype L] [Fintype M]
    (π : D → X → Y) (F G H T : R → X → X → D → ℂ)
    (herr : (∀ (x y i j k l : X) (s t u v : D),
      ∑ w, (F w x i s * G w x j t) * (H w y k u * T w y l v) =
        if (x ≠ y ∧ π s x = π s y) ∧ i = j ∧ k = l ∧ s = t ∧ s = u ∧ s = v then 1 else 0))
    (x y : X) (i j k l : M) (a b c d : L) (e m n o : X) (r s u v : D) :
    (∑ z : L × R,
      (∑ w : M,
        (if a = z.1 ∧ i = w then -F z.2 x e r else 0) *
        (if b = z.1 ∧ j = w then G z.2 x m s else 0)) *
      (∑ w : M,
        (if c = z.1 ∧ k = w then H z.2 y n u else 0) *
        (if d = z.1 ∧ l = w then T z.2 y o v else 0))) =
      -(if (x ≠ y ∧ π r x = π r y) ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d ∧
        e = m ∧ n = o ∧ r = s ∧ r = u ∧ r = v then 1 else 0) := by
  simp_rw [sum_copy]
  rw [sum_select (fun _ w => -F w x e r * G w x m s) (fun _ w => H w y n u * T w y o v) a b c d (i = j) (k = l)]
  simp only [neg_mul, sum_neg_distrib, herr]
  split_ifs <;> first | rfl | simp
  all_goals grind

/- Form the direct sum of the shorter test and the negative correction.
Their shared output carries the old and new labels. The size cap remains
valid and the normalized power sum increases by at most δ. -/

set_option maxHeartbeats 1200000 in
private lemma merge_test {X Y D R : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq D] [Fintype X] [Fintype D] [Fintype R]
    [Nonempty X] [Nonempty D] {p C δ : ℝ}
    (π : D → X → Y) (F G H T : R → X → X → D → ℂ)
    (herr : (∀ (x y i j k l : X) (s t u v : D),
      ∑ w, (F w x i s * G w x j t) * (H w y k u * T w y l v) =
        if (x ≠ y ∧ π s x = π s y) ∧ i = j ∧ k = l ∧ s = t ∧ s = u ∧ s = v then 1 else 0))
    (hr : (Fintype.card R : ℝ) ≤ δ * Fintype.card D * (Fintype.card X : ℝ) ^ p)
    (hsmall : (∃ (U M L : Type) (_ : Fintype U) (_ : Fintype M) (_ : Fintype L)
      (_ : Nonempty M) (_ : Nonempty L) (J : U → Type) (_ : ∀ u, Fintype (J u))
      (f g h t : ∀ u, Y → J u → M → L → ℂ),
      (∀ u, Fintype.card (J u) ≤ Fintype.card M) ∧
      (∑ u, (Fintype.card (J u) : ℝ) ^ p) ≤ C * Fintype.card L * (Fintype.card M : ℝ) ^ p ∧
      (∀ (x y : Y) (i j k l : M) (a b c d : L),
        ∑ u, (∑ v, f u x v i a * g u x v j b) * (∑ v, h u y v k c * t u y v l d) =
          if x = y ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d then 1 else 0))) :
    (∃ (U M L : Type) (_ : Fintype U) (_ : Fintype M) (_ : Fintype L)
      (_ : Nonempty M) (_ : Nonempty L) (J : U → Type) (_ : ∀ u, Fintype (J u))
      (f g h t : ∀ u, X → J u → M → L → ℂ),
      (∀ u, Fintype.card (J u) ≤ Fintype.card M) ∧
      (∑ u, (Fintype.card (J u) : ℝ) ^ p) ≤ (C + δ) * Fintype.card L * (Fintype.card M : ℝ) ^ p ∧
      (∀ (x y : X) (i j k l : M) (a b c d : L),
        ∑ u, (∑ v, f u x v i a * g u x v j b) * (∑ v, h u y v k c * t u y v l d) =
          if x = y ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d then 1 else 0)) := by
  obtain ⟨U, M, L, _, _, _, _, _, J, _, f, g, h, t, hJ, cost, he⟩ := hsmall
  let W := (D × U) ⊕ (L × R)
  let K : W → Type := Sum.elim (fun z => J z.2 × X) (fun _ => M)
  let kfin : ∀ z : W, Fintype (K z) := Sum.rec (motive := fun z => Fintype (K z))
    (fun w => (inferInstance : Fintype (J w.2 × X))) (fun _ => (inferInstance : Fintype M))
  let pad (f₀ : ∀ u, Y → J u → M → L → ℂ) (F₀ : R → X → X → D → ℂ) :
      ∀ z, X → K z → M × X → L × D → ℂ
    | .inl z, x, w, i, a =>
      if a.2 = z.1 ∧ i.2 = w.2 then f₀ z.2 (π z.1 x) w.1 i.1 a.1 else 0
    | .inr z, x, w, i, a =>
      if a.1 = z.1 ∧ i.1 = w then F₀ z.2 x i.2 a.2 else 0
  refine ⟨W, M × X, L × D, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, K, kfin, pad f (-F), pad g G, pad h H, pad t T, ?_, ?_, ?_⟩
  · rintro (⟨d, u⟩ | ⟨l, w⟩)
    · change Fintype.card (J u × X) ≤ _
      rw [Fintype.card_prod, Fintype.card_prod]
      exact Nat.mul_le_mul_right _ (hJ u)
    · change Fintype.card M ≤ _
      rw [Fintype.card_prod]
      exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  · rw [Fintype.sum_sum_type]
    change (∑ z : D × U, (Fintype.card (J z.2 × X) : ℝ) ^ p) +
      (∑ _z : L × R, (Fintype.card M : ℝ) ^ p) ≤ _
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, Real.mul_rpow
      (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
    calc
      _ ≤ (Fintype.card D : ℝ) * ((C * Fintype.card L * (Fintype.card M : ℝ) ^ p) *
          (Fintype.card X : ℝ) ^ p) + (Fintype.card L : ℝ) *
          ((δ * Fintype.card D * (Fintype.card X : ℝ) ^ p) * (Fintype.card M : ℝ) ^ p) := by
            change (∑ _ : D, ∑ u : U, (Fintype.card (J u) : ℝ) ^ p) *
                (Fintype.card X : ℝ) ^ p + _ ≤ _
            rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc (Fintype.card D : ℝ),
              mul_assoc (Fintype.card L : ℝ) (Fintype.card R : ℝ)]
            refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right cost
              ?_) ?_) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr ?_) ?_)
            all_goals positivity
      _ = _ := by ring
  · rintro x y ⟨i,e⟩ ⟨j,m⟩ ⟨k,n⟩ ⟨l,o⟩ ⟨a,r⟩ ⟨b,s⟩ ⟨c,u⟩ ⟨d,v⟩
    rw [Fintype.sum_sum_type]
    dsimp only [pad, K, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, kfin]
    rw [matched_sum J f g h t he π x y i j k l a b c d e m n o r s u v,
      error_sum π F G H T herr x y i j k l a b c d e m n o r s u v]
    simp only [Prod.mk.injEq]
    split_ifs <;> try norm_num
    all_goals grind

/- Start on one symbol and bound all finite error sums by their series. -/

private lemma uniform_test (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, (∃ (U M L : Type) (_ : Fintype U) (_ : Fintype M) (_ : Fintype L)
      (_ : Nonempty M) (_ : Nonempty L) (J : U → Type) (_ : ∀ u, Fintype (J u))
      (f g h t : ∀ u, Fin (m + 1) → J u → M → L → ℂ),
      (∀ u, Fintype.card (J u) ≤ Fintype.card M) ∧
      (∑ u, (Fintype.card (J u) : ℝ) ^ p) ≤ C * Fintype.card L * (Fintype.card M : ℝ) ^ p ∧
      (∀ (x y : Fin (m + 1)) (i j k l : M) (a b c d : L),
        ∑ u, (∑ v, f u x v i a * g u x v j b) * (∑ v, h u y v k c * t u y v l d) =
          if x = y ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d then 1 else 0)) := by
  obtain ⟨e, he, he0, hbc⟩ := error_series p hp
  refine ⟨1 + ∑' n, e n, le_add_of_nonneg_right (tsum_nonneg he0), fun m => ?_⟩
  have aux (n : ℕ) : (∃ (U M L : Type) (_ : Fintype U) (_ : Fintype M) (_ : Fintype L)
      (_ : Nonempty M) (_ : Nonempty L) (J : U → Type) (_ : ∀ u, Fintype (J u))
      (f g h t : ∀ u, Fin (n + 1) → J u → M → L → ℂ),
      (∀ u, Fintype.card (J u) ≤ Fintype.card M) ∧
      (∑ u, (Fintype.card (J u) : ℝ) ^ p) ≤ (1 + ∑ j ∈ range n, e j) * Fintype.card L * (Fintype.card M : ℝ) ^ p ∧
      (∀ (x y : Fin (n + 1)) (i j k l : M) (a b c d : L),
        ∑ u, (∑ v, f u x v i a * g u x v j b) * (∑ v, h u y v k c * t u y v l d) =
          if x = y ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d then 1 else 0)) := by
    induction n with
    | zero =>
      let f : Unit → Fin 1 → Unit → Unit → Unit → ℂ := fun _ _ _ _ _ => 1
      refine ⟨Unit, Unit, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
        inferInstance, fun _ => Unit, fun _ => inferInstance, f, f, f, f, ?_, ?_, ?_⟩
      · exact fun _ => le_rfl
      · simp
      · intro x y i j k l a b c d
        simp [f]
        exact Subsingleton.elim (α := Fin 1) x y
    | succ n ih =>
      obtain ⟨a,b,π,hn,hi,ha⟩ := pair_maps n
      obtain ⟨I,finI,A,B,C,E,hc,heq⟩ := hbc n
      obtain ⟨F,G,H,T,ht⟩ := correction a b π hn hi ha A B C E heq
      rw [sum_range_succ, ← add_assoc]
      refine merge_test π F G H T ht ?_ ih
      simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      simpa only [sq, mul_assoc, show (n : ℝ) + 1 + 1 = n + 2 by ring] using hc
  obtain ⟨U,M,L,fu,fm,fl,nm,nl,J,fj,f,g,h,t,hJ,hc,heq⟩ := aux m
  refine ⟨U,M,L,fu,fm,fl,nm,nl,J,fj,f,g,h,t,hJ,hc.trans ?_,heq⟩
  have hb := he.sum_le_tsum (range m) (fun n _ => he0 n)
  gcongr

/- Equal anchors force a constant column. With unequal anchors every
other collision would force the anchors to agree. -/

private lemma anchor_cover {r : ℕ} {X : Type} (A B : Fin r)
    (w : Fin r → X)
    (h : ∀ a b c : Fin r, ((a = A ∧ b = B ∧ c ≠ A ∧ c ≠ B) ∨
       (a = A ∧ b ≠ A ∧ b ≠ B ∧ c = B) ∨
       (a = B ∧ b ≠ A ∧ b ≠ B ∧ c = A) ∨
       (a ≠ A ∧ a ≠ B ∧ b ≠ A ∧ b ≠ B ∧ a ≠ b ∧ c = A)) →
        w a = w b → w a = w c) :
    (∀ i j, w i = w j) ∨ Function.Injective w := by
  by_cases he : w A = w B
  · left
    have e (i : Fin r) : w A = w i := by
      by_cases ha : i = A
      · rw [ha]
      by_cases hb : i = B
      · rw [hb, he]
      exact h A B i (.inl ⟨rfl, rfl, ha, hb⟩) he
    exact fun i j => (e i).symm.trans (e j)
  · right
    have notA (i : Fin r) (hi : i ≠ A) : w A ≠ w i := by
      by_cases h' : i = B
      · rwa [h']
      exact fun hw => he (h A i B (.inr (.inl ⟨rfl,hi,h',rfl⟩)) hw)
    have notB (i : Fin r) (hi : i ≠ B) : w B ≠ w i := by
      by_cases h' : i = A
      · rw [h']
        exact Ne.symm he
      exact fun hw => he (h B i A (.inr (.inr (.inl ⟨rfl,h',hi,rfl⟩))) hw).symm
    intro i j hij
    by_contra hne
    by_cases ia : i = A
    · subst i
      exact notA j (Ne.symm hne) hij
    by_cases ib : i = B
    · subst i
      exact notB j (Ne.symm hne) hij
    by_cases ja : j = A
    · subst j
      exact notA i hne hij.symm
    by_cases jb : j = B
    · subst j
      exact notB i hne hij.symm
    exact notA i ia (h i j A (.inr (.inr (.inr ⟨ia,ib,ja,jb,hne,rfl⟩))) hij).symm

private lemma cover_cost {ι X : Type} [Fintype ι] (v : Set X → ℝ) (hv : Monotone v)
    (h0 : v ∅ ≤ 0) (hadd : ∀ S T, v (S ∪ T) ≤ v S + v T)
    (S : Set X) (E : ι → Set X) {c : ℝ} (hc : ∀ i, v (E i) ≤ c)
    (hcov : ∀ x ∈ S, ∃ i, x ∈ E i) : v S ≤ Fintype.card ι * c := by
  let U (s : Finset ι) := {x | ∃ i ∈ s, x ∈ E i}
  have aux (s : Finset ι) : v (U s) ≤ s.card * c := by
    induction s using Finset.induction_on with
    | empty => simpa [U] using h0
    | @insert i s hi ih =>
      have hU : U (insert i s) ⊆ E i ∪ U s := by
        rintro x ⟨j,hj,hx⟩
        rcases mem_insert.mp hj with rfl | h
        · exact .inl hx
        · exact .inr ⟨j,h,hx⟩
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      exact (hv hU).trans ((hadd _ _).trans (add_le_add (hc i) ih))
  rw [← card_univ]
  apply le_trans _ (aux univ)
  apply hv
  intro x hx
  obtain ⟨i,hi⟩ := hcov x hx
  exact ⟨i,mem_univ _,hi⟩

/- Raising the exponent only decreases powers of the normalized sizes.
The zero block uses the convention Real.log 0 = 0. -/

private lemma block_cost {p α θ C : ℝ} (hp : 1 < p) (ha : p ≤ α) (ht : 0 < θ)
    (ht' : θ ≤ 1) (hc : 1 ≤ C)
    {U M L : Type} [Fintype U] [Fintype M] [Fintype L] [Nonempty M] [Nonempty L]
    (J : U → Type) [∀ u, Fintype (J u)] (hj : ∀ u, Fintype.card (J u) ≤ Fintype.card M)
    (hs : (∑ u, (Fintype.card (J u) : ℝ) ^ p) ≤ C * Fintype.card L * (Fintype.card M : ℝ) ^ p) :
    θ * Real.log (∑ u, (Fintype.card (J u) : ℝ) ^ α) -
      θ * Real.log (∑ _ : L, (Fintype.card M : ℝ) ^ α) ≤ Real.log C := by
  let m : ℝ := Fintype.card M
  let l : ℝ := Fintype.card L
  have hm : 1 ≤ m := by unfold m; exact_mod_cast Fintype.card_pos (α := M)
  have hl : 1 ≤ l := by unfold l; exact_mod_cast Fintype.card_pos (α := L)
  have hb : 1 ≤ l * m ^ α := one_le_mul_of_one_le_of_one_le hl
    (Real.one_le_rpow hm (by linarith))
  have hsum : (∑ u, (Fintype.card (J u) : ℝ) ^ α) ≤ C * (l * m ^ α) := by
    calc
      _ ≤ ∑ u, (Fintype.card (J u) : ℝ) ^ p * m ^ (α-p) := by
        refine sum_le_sum fun u _ => ?_
        have he (x : ℝ) (hx : 0 ≤ x) : x ^ α = x ^ p * x ^ (α-p) := by
          rw [← Real.rpow_add_of_nonneg hx (by linarith : 0 ≤ p) (sub_nonneg.mpr ha),
            add_sub_cancel]
        rw [he _ (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (hj u)) (sub_nonneg.mpr ha)) (by positivity)
      _ = (∑ u, (Fintype.card (J u) : ℝ) ^ p) * m ^ (α-p) := (sum_mul _ _ _).symm
      _ ≤ C * l * m ^ p * m ^ (α-p) := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = _ := by
        rw [mul_assoc _ (m ^ p), ← Real.rpow_add (by linarith : 0 < m), add_sub_cancel, mul_assoc]
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sub]
  have hle : Real.log (∑ u, (Fintype.card (J u) : ℝ) ^ α) ≤
      Real.log C + Real.log (l * m ^ α) := by
    rw [← Real.log_mul (by linarith : C ≠ 0) (by linarith : l * m ^ α ≠ 0)]
    rcases (show 0 ≤ ∑ u, (Fintype.card (J u) : ℝ) ^ α by positivity).eq_or_lt with h|h
    · rw [← h, Real.log_zero]
      exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le hc hb)
    exact Real.log_le_log h hsum
  exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr hle) ht.le).trans
    (mul_le_of_le_one_left (Real.log_nonneg hc) ht')

def H1 : Prop :=
  ∀ (r : ℕ) (A B : Fin r), 2 < r → A ≠ B →
    let S := Fin r × Bool
    ∃ (P : ∀ I X : Type, (S → I → X) → ℝ) (p ρ : ℝ), 1 < p ∧ 0 < ρ ∧
    ((∀ (I X J Y : Type) [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
      [Nonempty I] [Nonempty J] (f : S → I → X) (g : S → J → Y),
      P (I × J) (X × Y) (fun s z => (f s z.1, g s z.2)) = P I X f + P J Y g) ∧
    (∀ (I X J Y : Type) [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
      [Nonempty I] [Nonempty J] (f : S → I → X) (g : S → J → Y) (M : S → X → Y → ℂ),
      (∀ y : S → Y, ∑ i, ∏ s, M s (f s i) (y s) =
        ∑ j, ∏ s, (if g s j = y s then (1 : ℂ) else 0)) → P J Y g ≤ P I X f)) ∧
    (∀ (N : Type) [Fintype N] [Nonempty N], ρ * Real.log (Fintype.card N) ≤
      P N N (fun _ i => i) - P (Fin r → N) N (fun s i => i s.1)) ∧
    ∀ a b c, ((a = A ∧ b = B ∧ c ≠ A ∧ c ≠ B) ∨
       (a = A ∧ b ≠ A ∧ b ≠ B ∧ c = B) ∨
       (a = B ∧ b ≠ A ∧ b ≠ B ∧ c = A) ∨
       (a ≠ A ∧ a ≠ B ∧ b ≠ A ∧ b ≠ B ∧ a ≠ b ∧ c = A)) →
    ∃ o l : Bool,
    let V (U : Type) (J : U → Type) :=
      P (Σ u, J u × J u) (Option (Σ u, J u)) fun s i =>
        if s = (a,o) ∨ s = (b,l) then some ⟨i.1,i.2.1⟩ else
        if s.1 = c then some ⟨i.1,i.2.2⟩ else none
    ∃ α θ : ℝ, p ≤ α ∧ 0 < θ ∧ θ ≤ 1 ∧
      ∀ (U : Type) [Fintype U] (J : U → Type) [∀ u, Fintype (J u)],
        V U J = θ * Real.log (∑ u, (Fintype.card (J u) : ℝ) ^ α)

def H2 : Prop :=
  ∀ (r : ℕ), 2 < r →
    let S := Fin r × Bool
    ∀ P : ∀ I X : Type, (S → I → X) → ℝ,
    ((∀ (I X J Y : Type) [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
      [Nonempty I] [Nonempty J] (f : S → I → X) (g : S → J → Y),
      P (I × J) (X × Y) (fun s z => (f s z.1, g s z.2)) = P I X f + P J Y g) ∧
    (∀ (I X J Y : Type) [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
      [Nonempty I] [Nonempty J] (f : S → I → X) (g : S → J → Y) (M : S → X → Y → ℂ),
      (∀ y : S → Y, ∑ i, ∏ s, M s (f s i) (y s) =
        ∑ j, ∏ s, (if g s j = y s then (1 : ℂ) else 0)) → P J Y g ≤ P I X f)) →
    ∀ (N : Type) [Fintype N] [Nonempty N],
    ∃ v : Set (Fin r → N) → ℝ, Monotone v ∧ v ∅ ≤ 0 ∧
    (∀ E F, v (E ∪ F) ≤ v E + v F) ∧
    P N N (fun _ i => i) - P (Fin r → N) N (fun s i => i s.1) ≤ v {x | ¬ ∀ i j, x i = x j} ∧
    ∀ (a b c : Fin r) (o l : Bool), a ≠ b → a ≠ c → b ≠ c →
    let B (U : Type) (J : U → Type) :=
      P (Σ u, J u × J u) (Option (Σ u, J u)) fun s i =>
        if s = (a,o) ∨ s = (b,l) then some ⟨i.1,i.2.1⟩ else
        if s.1 = c then some ⟨i.1,i.2.2⟩ else none
    ∀ (X : Type) [DecidableEq X] (w : N → X)
      (U M L : Type) (_ : Fintype U) (_ : Fintype M) (_ : Fintype L)
      (_ : Nonempty M) (_ : Nonempty L) (J : U → Type) (_ : ∀ u, Fintype (J u))
      (f g h t : ∀ u, X → J u → M → L → ℂ),
      (∀ (x y : X) (i j k l : M) (a b c d : L),
        ∑ u, (∑ v, f u x v i a * g u x v j b) * (∑ v, h u y v k c * t u y v l d) =
          if x = y ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d then 1 else 0) →
      v {x | w (x a) = w (x b) ∧ w (x a) ≠ w (x c)} ≤ B U J - B L (fun _ => M)

theorem main : H1 → H2 → OMA.R_wp_sunflower_conjecture_R1.H2 := by
  intro hp ht
  /- Normalize by the surplus so covering the nondiagonal costs at least log N. -/

  have prices (h₁ : H1) (h₂ : H2) :
      ∀ (r : ℕ) (A B : Fin r), 2 < r → A ≠ B →
    ∃ p z : ℝ, 1 < p ∧ 0 < z ∧ ∀ (N : Type) [Fintype N] [Nonempty N],
      ∃ v : Set (Fin r → N) → ℝ, Monotone v ∧ v ∅ ≤ 0 ∧
      (∀ S T, v (S ∪ T) ≤ v S + v T) ∧
      Real.log (Fintype.card N) ≤ v {x | ¬ ∀ i j, x i = x j} ∧
      ∀ (a b c : Fin r), ((a = A ∧ b = B ∧ c ≠ A ∧ c ≠ B) ∨
         (a = A ∧ b ≠ A ∧ b ≠ B ∧ c = B) ∨
         (a = B ∧ b ≠ A ∧ b ≠ B ∧ c = A) ∨
         (a ≠ A ∧ a ≠ B ∧ b ≠ A ∧ b ≠ B ∧ a ≠ b ∧ c = A)) →
      ∀ (X : Type) [DecidableEq X] (w : N → X) (C : ℝ), 1 ≤ C →
      (∃ (U M L : Type) (_ : Fintype U) (_ : Fintype M) (_ : Fintype L)
        (_ : Nonempty M) (_ : Nonempty L) (J : U → Type) (_ : ∀ u, Fintype (J u))
        (f g h t : ∀ u, X → J u → M → L → ℂ),
        (∀ u, Fintype.card (J u) ≤ Fintype.card M) ∧
        (∑ u, (Fintype.card (J u) : ℝ) ^ p) ≤ C * Fintype.card L * (Fintype.card M : ℝ) ^ p ∧
        (∀ (x y : X) (i j k l : M) (a b c d : L),
          ∑ u, (∑ v, f u x v i a * g u x v j b) * (∑ v, h u y v k c * t u y v l d) =
            if x = y ∧ i = j ∧ k = l ∧ a = b ∧ a = c ∧ a = d then 1 else 0)) →
      v {x | w (x a) = w (x b) ∧ w (x a) ≠ w (x c)} ≤ z * Real.log C := by
    intro r A B hr hAB
    obtain ⟨P,p,ρ,hp,hρ,hspec,hfull,htest⟩ := h₁ r A B hr hAB
    refine ⟨p,ρ⁻¹,hp,inv_pos.mpr hρ,?_⟩
    intro N _ _
    obtain ⟨v,hv,h0,hadd,hdiag,hbound⟩ := h₂ r hr P hspec N
    refine ⟨fun Z => ρ⁻¹ * v Z, fun _ _ h => mul_le_mul_of_nonneg_left (hv h)
      (by positivity), mul_nonpos_of_nonneg_of_nonpos (by positivity) h0, ?_, ?_, ?_⟩
    · intro S T
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hadd _ _) (by positivity)
    · rw [le_inv_mul_iff₀ hρ]
      exact (hfull N).trans hdiag
    · intro a b c h X _ w C hc he
      obtain ⟨o,l,α,θ,hα,hθ,hθ',hcost⟩ := htest a b c h
      obtain ⟨U,M,L,fu,fm,fl,nm,nl,J,fj,f,g,d,t,hJ,hC,ht⟩ := he
      have hn : a ≠ b ∧ a ≠ c ∧ b ≠ c := by grind
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (hbound a b c o l hn.1 hn.2.1 hn.2.2 X w U M L fu fm fl nm nl J fj f g d t ht).trans ?_
      rw [hcost U J, hcost L (fun _ => M)]
      exact block_cost hp hα hθ hθ' hc J hJ hC

  /- At most k*r^3 tests cover all nonconstant tuples from a free family. -/

  have word_bound (h₁ : H1) (h₂ : H2) (r : ℕ) (hr : 2 < r) :
      ∃ D : ℕ, ∀ (k m : ℕ) (N : Type) [Fintype N] [Nonempty N] (w : N → Fin k → Fin (m+1)),
        (∀ x : Fin r → N, (∀ j, (∀ a b, w (x a) j = w (x b) j) ∨
          Function.Injective (fun a => w (x a) j)) → ∀ a b, x a = x b) →
        Fintype.card N ≤ D ^ k := by
    let A : Fin r := ⟨0, by omega⟩
    let B : Fin r := ⟨1, by omega⟩
    have hAB : A ≠ B := by simp [A,B]
    obtain ⟨p,z,pp,hz,hprice⟩ := prices h₁ h₂ r A B hr hAB
    obtain ⟨C, hC, hc⟩ := uniform_test p pp
    let cost := z * Real.log C
    have hcost : 0 ≤ cost := mul_nonneg hz.le (Real.log_nonneg hC)
    obtain ⟨D,hD⟩ := exists_nat_gt (Real.exp ((r : ℝ)^3 * cost))
    refine ⟨D, ?_⟩
    intro k m N _ _ w hfree
    obtain ⟨v,hv,h0,hadd,hlog,h⟩ := hprice N
    let Rule (a b c : Fin r) := ((a = A ∧ b = B ∧ c ≠ A ∧ c ≠ B) ∨
         (a = A ∧ b ≠ A ∧ b ≠ B ∧ c = B) ∨
         (a = B ∧ b ≠ A ∧ b ≠ B ∧ c = A) ∨
         (a ≠ A ∧ a ≠ B ∧ b ≠ A ∧ b ≠ B ∧ a ≠ b ∧ c = A))
    let I := Fin k × Fin r × Fin r × Fin r
    let E (i : I) : Set (Fin r → N) :=
      if Rule i.2.1 i.2.2.1 i.2.2.2 then
        {x | w (x i.2.1) i.1 = w (x i.2.2.1) i.1 ∧ w (x i.2.1) i.1 ≠ w (x i.2.2.2) i.1}
      else ∅
    have he : ∀ i, v (E i) ≤ cost := by
      rintro ⟨j,a,b,c⟩
      by_cases hrule : Rule a b c
      · simp only [E, if_pos hrule]
        exact h a b c hrule _ (fun x => w x j) C hC (hc m)
      · simp only [E, if_neg hrule]
        exact h0.trans hcost
    have hcov : ∀ x ∈ {x : Fin r → N | ¬ ∀ i j, x i = x j}, ∃ i, x ∈ E i := by
      intro x hx
      by_contra! hnone
      apply hx
      apply hfree
      intro j
      apply anchor_cover A B (fun a => w (x a) j)
      intro a b c hrule hab
      by_contra hne
      apply hnone (j,a,b,c)
      change Rule a b c at hrule
      simp only [E, if_pos hrule]
      exact ⟨hab,hne⟩
    have hle := hlog.trans (cover_cost v hv h0 hadd _ E he hcov)
    have hpos : (0 : ℝ) < Fintype.card N := by positivity
    have hreal : (Fintype.card N : ℝ) ≤ (D : ℝ) ^ k := by
      calc
        _ = Real.exp (Real.log (Fintype.card N)) := (Real.exp_log hpos).symm
        _ ≤ Real.exp ((k : ℝ) * ((r : ℝ)^3 * cost)) := by
          apply Real.exp_le_exp.mpr
          refine hle.trans_eq ?_
          simp only [I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
          ring
        _ ≤ (D : ℝ) ^ k := by
          rw [Real.exp_nat_mul]
          exact pow_le_pow_left₀ (Real.exp_pos _).le hD.le _
    exact_mod_cast hreal
  intro r hr
  obtain ⟨D, hD⟩ := word_bound hp ht r hr
  refine ⟨3 * D, ?_⟩
  intro k m hk hm F hu _ hsize
  obtain ⟨c,L,hL,hlarge,hc⟩ := find_rainbow (by omega) F hu hsize
  by_contra hno
  obtain ⟨w, hw⟩ := word_of_rainbow hL c hc hno
  have : Nonempty L := (Finset.card_pos.mp (Nat.zero_lt_of_lt hlarge)).to_subtype
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  exact hlarge.not_ge (by simpa only [Fintype.card_coe] using hD k m L w hw)

end OMA.R_wp_sunflower_conjecture_R1_H2_R2

