import OMAReductions.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

-- Credit: @bigdegenenergy

namespace OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1_H1

open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open BigOperators
open scoped ComplexConjugate

private lemma eq_of_testBit_fin {n : ℕ} (a c : Register n)
    (h : ∀ i : Fin n, a.val.testBit i.val = c.val.testBit i.val) : a = c := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact h ⟨k, hk⟩
  · have ha : a.val < 2 ^ k :=
      lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hk))
    have hc : c.val < 2 ^ k :=
      lt_of_lt_of_le c.isLt (Nat.pow_le_pow_right (by norm_num) (le_of_not_gt hk))
    rw [Nat.testBit_lt_two_pow ha, Nat.testBit_lt_two_pow hc]

private lemma pauliStringEntry_zero {n : ℕ} (a c : Register n) :
    pauliStringEntry (fun _ : Fin n => (0 : Fin 4)) a c = if a = c then 1 else 0 := by
  unfold pauliStringEntry
  by_cases hac : a = c
  · subst hac
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    simp [pauliEntry]
  · simp only [hac, ↓reduceIte]
    have hne : ∃ i : Fin n, a.val.testBit i.val ≠ c.val.testBit i.val := by
      by_contra hall
      exact hac (eq_of_testBit_fin a c fun i => by
        by_contra h
        exact hall ⟨i, h⟩)
    rcases hne with ⟨i, hi⟩
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [pauliEntry, hi]

private lemma sum_fin_lt {m r : ℕ} (hr : r ≤ m) (f : Fin r → ℂ) :
    (∑ c : Fin m, if h : c.val < r then f ⟨c.val, h⟩ else 0) = ∑ i : Fin r, f i := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hr)))]
  · rw [Finset.sum_image (g := Fin.castLE hr)
      (fun a _ b _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))]
    apply Finset.sum_congr rfl; intro i _
    simp [Fin.castLE]
  · intro c _ hc
    have hge : ¬ c.val < r := by
      intro hlt
      exact hc (Finset.mem_image.mpr ⟨⟨c.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp [hge]

private lemma localAction_cbState {n r : ℕ} (hr : r ≤ 2 ^ n) (μ : Fin r → ℝ)
    (W Z : LocalMatrix n) (a b : Register n) :
    localAction W Z (cbState (nA := n) (nB := n) μ) a b =
      ∑ i : Fin r, W a (Fin.castLE hr i) * Z b (Fin.castLE hr i) * (μ i : ℂ) := by
  unfold localAction cbState
  have hinner : ∀ c : Register n,
      (∑ d : Register n, W a c * Z b d *
        (if h : c.val < r then if c.val = d.val then (μ ⟨c.val, h⟩ : ℂ) else 0 else 0)) =
      if h : c.val < r then W a c * Z b c * (μ ⟨c.val, h⟩ : ℂ) else 0 := by
    intro c
    split_ifs with hc
    · rw [Finset.sum_eq_single c]
      · simp
      · intro d _ hdc
        have hval : c.val ≠ d.val := fun h => hdc (Fin.ext h.symm)
        simp [hval]
      · intro hmem
        exact absurd (Finset.mem_univ c) hmem
    · simp
  simp_rw [hinner]
  exact sum_fin_lt hr (fun i => W a (Fin.castLE hr i) * Z b (Fin.castLE hr i) * (μ i : ℂ))

private lemma pauliExpectation_zero_eq_one {n r : ℕ} (hr : r ≤ 2 ^ n)
    (μ : Fin r → ℝ) (hμnorm : (∑ i, (μ i) ^ 2) = 1)
    (W Z : LocalMatrix n) (hW : IsLocalUnitary W) (hZ : IsLocalUnitary Z) :
    pauliExpectation (localAction W Z (cbState (nA := n) (nB := n) μ))
      (fun _ => 0) (fun _ => 0) = 1 := by
  unfold pauliExpectation
  simp_rw [pauliStringEntry_zero]
  have hsimp :
      (∑ a : Register n, ∑ b : Register n, ∑ c : Register n, ∑ d : Register n,
        conj (localAction W Z (cbState (nA := n) (nB := n) μ) a b) *
          (if a = c then (1 : ℂ) else 0) * (if b = d then (1 : ℂ) else 0) *
          localAction W Z (cbState (nA := n) (nB := n) μ) c d) =
      ∑ a : Register n, ∑ b : Register n,
        conj (localAction W Z (cbState (nA := n) (nB := n) μ) a b) *
          localAction W Z (cbState (nA := n) (nB := n) μ) a b := by
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro d _ hdb; simp [Ne.symm hdb]
      · intro h; exact absurd (Finset.mem_univ b) h
    · intro c _ hca
      apply Finset.sum_eq_zero; intro d _
      simp [Ne.symm hca]
    · intro h; exact absurd (Finset.mem_univ a) h
  rw [hsimp]
  have hsum :
      (∑ a : Register n, ∑ b : Register n,
        conj (localAction W Z (cbState (nA := n) (nB := n) μ) a b) *
          localAction W Z (cbState (nA := n) (nB := n) μ) a b) = 1 := by
    simp_rw [localAction_cbState hr, map_sum, map_mul, Complex.conj_ofReal, Finset.sum_mul,
      Finset.mul_sum]
    have hswap : ∀ f : Register n → Register n → Fin r → Fin r → ℂ,
        (∑ a, ∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ a, ∑ b, f a b i j := by
      intro f
      simp_rw [show ∀ a, (∑ b, ∑ i, ∑ j, f a b i j) = ∑ i, ∑ j, ∑ b, f a b i j from fun a => by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_comm]]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_comm]
    rw [hswap]
    have hterm : ∀ i j : Fin r,
        (∑ a : Register n, ∑ b : Register n,
          conj (W a (Fin.castLE hr i)) * conj (Z b (Fin.castLE hr i)) * (μ i : ℂ) *
            (W a (Fin.castLE hr j) * Z b (Fin.castLE hr j) * (μ j : ℂ))) =
        (if i = j then (μ i : ℂ) ^ 2 else 0) := by
      intro i j
      have hfac :
          (∑ a : Register n, ∑ b : Register n,
            conj (W a (Fin.castLE hr i)) * conj (Z b (Fin.castLE hr i)) * (μ i : ℂ) *
              (W a (Fin.castLE hr j) * Z b (Fin.castLE hr j) * (μ j : ℂ))) =
          ((∑ a : Register n, conj (W a (Fin.castLE hr i)) * W a (Fin.castLE hr j)) *
           (∑ b : Register n, conj (Z b (Fin.castLE hr i)) * Z b (Fin.castLE hr j))) *
          ((μ i : ℂ) * (μ j : ℂ)) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro b _
        ring
      rw [hfac, hW, hZ]
      by_cases hij : i = j
      · subst hij; simp [sq]
      · have hne : Fin.castLE hr i ≠ Fin.castLE hr j :=
          fun h => hij (Fin.ext (congrArg (Fin.val : Register n → ℕ) h))
        simp [hij, hne]
    simp_rw [hterm]
    have hdiag : (∑ i : Fin r, ∑ j : Fin r, if i = j then (μ i : ℂ) ^ 2 else 0) =
        ∑ i : Fin r, (μ i : ℂ) ^ 2 := by
      apply Finset.sum_congr rfl; intro i _
      simp
    rw [hdiag]
    have hcast : (∑ i : Fin r, (μ i : ℂ) ^ 2) = ((∑ i : Fin r, (μ i) ^ 2 : ℝ) : ℂ) := by
      simp
    rw [hcast, hμnorm, Complex.ofReal_one]
  rw [hsum, Complex.one_re]

theorem main_proof :
    OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1.H1 := by
  intro n r _hn _hr hrn μ hμnorm W Z hW hZ
  unfold stabilizerPurity
  apply div_pos
  · have h0 : (1 : ℝ) ≤ ∑ p : (Fin n → Fin 4), ∑ q : (Fin n → Fin 4),
        (pauliExpectation (localAction W Z (cbState (nA := n) (nB := n) μ)) p q) ^ 4 := by
      have hterm : (1 : ℝ) = (pauliExpectation (localAction W Z (cbState (nA := n) (nB := n) μ))
          (fun _ => 0) (fun _ => 0)) ^ 4 := by
        rw [pauliExpectation_zero_eq_one hrn μ hμnorm W Z hW hZ]; norm_num
      rw [hterm]
      have hinner : (pauliExpectation (localAction W Z (cbState (nA := n) (nB := n) μ))
          (fun _ => 0) (fun _ => 0)) ^ 4 ≤
          ∑ q : (Fin n → Fin 4),
            (pauliExpectation (localAction W Z (cbState (nA := n) (nB := n) μ))
              (fun _ => 0) q) ^ 4 :=
        Finset.single_le_sum
          (f := fun q : Fin n → Fin 4 =>
            (pauliExpectation (localAction W Z (cbState (nA := n) (nB := n) μ)) (fun _ => 0) q) ^ 4)
          (fun q _ => Even.pow_nonneg ⟨2, rfl⟩ _) (Finset.mem_univ (fun _ => 0))
      exact hinner.trans (Finset.single_le_sum
        (f := fun p : Fin n → Fin 4 => ∑ q : Fin n → Fin 4,
          (pauliExpectation (localAction W Z (cbState (nA := n) (nB := n) μ)) p q) ^ 4)
        (fun p _ => Finset.sum_nonneg (fun q _ => Even.pow_nonneg ⟨2, rfl⟩ _))
        (Finset.mem_univ (fun _ => 0)))
    linarith
  · positivity

end OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1_H1

theorem OMA.solution :
    OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1.H1 :=
  OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1_H1.main_proof
