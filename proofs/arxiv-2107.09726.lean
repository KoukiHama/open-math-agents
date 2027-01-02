import OMAStatements.S_arxiv_2107_09726

namespace OMA.TreeHeightProof

open OMA.S_arxiv_2107_09726 MvPolynomial
variable {n : ℕ}

/-- The polynomials with natural coefficients. -/
private noncomputable abbrev S (n : ℕ) : Subsemiring (TreePoly n) :=
  (map (Nat.castRingHom ℤ)).rangeS

private theorem gx (i : Degree n) : X i ∈ S n := ⟨X i, map_X _ _⟩

/-- The `k`-th derivative of the recursion for `trees`. -/
private noncomputable def G (k : ℕ) (x : TreePoly n) : TreePoly n :=
  ∑ j : Degree n, j.val.descFactorial k • (X j * x ^ (j.val - k))

private theorem q5 (k : ℕ) {x : TreePoly n} (hx : x ∈ S n) : G k x ∈ S n :=
  sum_mem fun _ _ => nsmul_mem (mul_mem (gx _) (pow_mem hx _)) _

private theorem q7 (i : Degree n) (k : ℕ) (x : TreePoly n) :
    pderiv i (G k x) = i.val.descFactorial k • x ^ (i.val - k) + G (k+1) x * pderiv i x := by
  simp [G, Pi.single_apply, Finset.sum_add_distrib, Finset.sum_mul,
    Nat.descFactorial_succ, Nat.sub_sub, mul_comm, mul_left_comm, mul_assoc]

private theorem q2 : ∀ h, trees n h ∈ S n
  | 0 => zero_mem _
  | h+1 => sum_mem fun _ _ => mul_mem (gx _) (pow_mem (q2 h) _)

private theorem q1 {x y : TreePoly n} (hx : x ∈ S n) (hy : y ∈ S n) (hxy : x - y ∈ S n)
    (k : ℕ) : x^k - y^k ∈ S n :=
  geom_sum₂_mul x y k ▸ mul_mem (sum_mem fun _ _ => mul_mem (pow_mem hx _) (pow_mem hy _)) hxy

private theorem q3 : ∀ h, trees n (h+1) - trees n h ∈ S n
  | 0 => by simpa [trees] using q2 (n := n) 1
  | h+1 => by
    simpa only [trees, mul_sub, Finset.sum_sub_distrib] using
      sum_mem fun j (_ : j ∈ Finset.univ) => mul_mem (gx j) (q1 (q2 _) (q2 _) (q3 h) j.val)

private theorem key (a b c : Degree n) (hc : c.val = a.val + b.val) (h : ℕ) :
    let d i := pderiv i (trees n h)
    (∀ y ∈ S n, y - trees n h ∈ S n → (∀ i : Degree n, y ^ i.val * d 0 - d i ∈ S n) ∧
      d c + y ^ c.val * d 0 - y ^ b.val * d a - y ^ a.val * d b ∈ S n) ∧
    d 0 * d c - d a * d b ∈ S n ∧ pderiv 0 (d c) - pderiv b (d a) ∈ S n := by
  induction h with
  | zero => simp [trees]
  | succ h ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hx := q2 (n := n) h
    obtain ⟨h4, h5⟩ := h1 _ hx (by simp)
    have hf := q5 1 hx
    have e : trees n (h+1) = G 0 (trees n h) := by simp [G, trees]
    refine ⟨fun y hy hyx => ?_, ?_, ?_⟩
    · have hyz : y - trees n h ∈ S n := by simpa using add_mem hyx (q3 h)
      obtain ⟨h6, h7⟩ := h1 y hy hyz
      have q := q1 hy hx hyz
      refine ⟨fun i => ?_, ?_⟩
      · convert add_mem (q i.val) (mul_mem hf (h6 i)) using 1
        simp [e, q7]; ring
      · convert add_mem (mul_mem (q a.val) (q b.val)) (mul_mem hf h7) using 1
        simp [e, q7, hc, pow_add]; ring
    · convert add_mem (mul_mem hf h5) (mul_mem (mul_mem hf hf) h2) using 1
      simp [e, q7, hc, pow_add]; ring
    · have hk (k) := mul_mem (natCast_mem (S n) k) (pow_mem hx (k-1))
      convert add_mem (add_mem (mul_mem (hk a.val) (h4 b)) (mul_mem (hk b.val) (h4 a)))
        (add_mem (mul_mem (q5 2 hx) h2) (mul_mem hf h3)) using 1
      have := congr_arg (pderiv (0 : Degree n)) (show trees n h ^ c.val =
        trees n h ^ a.val * trees n h ^ b.val by rw [hc, pow_add])
      simp only [pderiv_mul, pderiv_pow, hc, Nat.cast_add] at this
      simp [e, q7, hc]
      linear_combination this

private theorem markPerm {d e : List (Degree n)} (hp : d.Perm e) (p : TreePoly n) :
    mark d p = mark e p := by
  refine hp.foldl_eq' (fun i _ j _ q => ?_) p
  obtain rfl | h := eq_or_ne i j
  · rfl
  ext m
  simp [coeff_pderiv, h, h.symm, add_right_comm, mul_right_comm]

private theorem q17 : ∀ (l : List (Degree n)) (p q : TreePoly n), p - q ∈ S n →
    mark l p - mark l q ∈ S n
  | [], _, _, h => h
  | i :: l, _, _, ⟨r, h⟩ => q17 l _ _ ⟨pderiv i r, by rw [← pderiv_map, h, map_sub]⟩

private theorem step {d e : List (Degree n)} (s : d.Perm e ∨ Split d e) (t : ℝ) :
    heightCDF e t ≤ heightCDF d t := by
  unfold heightCDF
  obtain hp | ⟨a,b,c,rest,-,-,hc,hd,he⟩ := s
  · rw [markPerm hp]
  split
  · rfl
  · rw [markPerm hd, markPerm he]
    gcongr
    obtain ⟨r, hr⟩ := q17 rest _ _ (key a b c hc (⌊t⌋₊+1)).2.2
    have := congr_arg (coeff 0) hr
    rw [coeff_map, coeff_sub] at this
    exact sub_nonneg.1 (this ▸ Int.natCast_nonneg _)

end OMA.TreeHeightProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09726.main := by
  rintro n d e - - - - - h t
  induction h with
  | refl => rfl
  | tail _ hs ih => exact (OMA.TreeHeightProof.step hs t).trans ih
