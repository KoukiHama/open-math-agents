import OMAReductions.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

-- Credit: @bigdegenenergy

namespace OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1_H2

open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open BigOperators
open scoped ComplexConjugate

private abbrev Edge (r : ℕ) := Fin r × Fin r
private abbrev Cube (r : ℕ) := (Edge r × Edge r) × (Edge r × Edge r)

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

private lemma conj_pauliEntry_symm (p : Fin 4) (b c : Bool) :
    conj (pauliEntry p b c) = pauliEntry p c b := by
  fin_cases p <;> cases b <;> cases c <;> simp [pauliEntry]

private lemma conj_pauliStringEntry_symm {n : ℕ} (p : Fin n → Fin 4) (a c : Register n) :
    conj (pauliStringEntry p a c) = pauliStringEntry p c a := by
  unfold pauliStringEntry
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro i _
  exact conj_pauliEntry_symm (p i) _ _

private noncomputable def complexExp {n : ℕ} (ψ : State n n)
    (p q : Fin n → Fin 4) : ℂ :=
  ∑ a : Register n, ∑ b : Register n, ∑ c : Register n, ∑ d : Register n,
    conj (ψ a b) * pauliStringEntry p a c * pauliStringEntry q b d * ψ c d

private lemma conj_complexExp {n : ℕ} (ψ : State n n) (p q : Fin n → Fin 4) :
    conj (complexExp ψ p q) = complexExp ψ p q := by
  unfold complexExp
  simp only [map_sum, map_mul, starRingEnd_self_apply, conj_pauliStringEntry_symm]
  have hswap : ∀ f : Register n → Register n → Register n → Register n → ℂ,
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
    intro f
    simp_rw [show ∀ a, (∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ b, f a b c d from fun a => by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_comm]]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
  rw [hswap]
  apply Finset.sum_congr rfl; intro c _
  apply Finset.sum_congr rfl; intro d _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

private lemma ofReal_pauliExpectation {n : ℕ} (ψ : State n n) (p q : Fin n → Fin 4) :
    ((pauliExpectation ψ p q : ℝ) : ℂ) = complexExp ψ p q := by
  change (((complexExp ψ p q).re : ℝ) : ℂ) = complexExp ψ p q
  exact Complex.conj_eq_iff_re.mp (conj_complexExp ψ p q)

private noncomputable def elem {n r : ℕ} (hr : r ≤ 2 ^ n) (W : LocalMatrix n)
    (p : Fin n → Fin 4) (e : Edge r) : ℂ :=
  ∑ a : Register n, ∑ c : Register n,
    conj (W a (Fin.castLE hr e.1)) * pauliStringEntry p a c * W c (Fin.castLE hr e.2)

private def w {r : ℕ} (μ : Fin r → ℝ) (e : Edge r) : ℝ := μ e.1 * μ e.2

private def wt {r : ℕ} (μ : Fin r → ℝ) (c : Cube r) : ℝ :=
  w μ c.1.1 * w μ c.1.2 * (w μ c.2.1 * w μ c.2.2)

private def word {r : ℕ} (f : Edge r → ℂ) (c : Cube r) : ℂ :=
  f c.1.1 * f c.1.2 * conj (f c.2.1 * f c.2.2)

private lemma pairSum {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → ℂ) (g : κ → ℂ) :
    (∑ i, f i) * (∑ j, g j) = ∑ z : ι × κ, f z.1 * g z.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private lemma complexExp_localAction {n r : ℕ} (hr : r ≤ 2 ^ n) (μ : Fin r → ℝ)
    (W Z : LocalMatrix n) (p q : Fin n → Fin 4) :
    complexExp (localAction W Z (cbState (nA := n) (nB := n) μ)) p q =
      ∑ e : Edge r, (w μ e : ℂ) * elem hr W p e * elem hr Z q e := by
  unfold complexExp
  simp_rw [localAction_cbState hr, map_sum, map_mul, Complex.conj_ofReal]
  have h1 : ∀ a b c d : Register n,
      (∑ i : Fin r, conj (W a (Fin.castLE hr i)) * conj (Z b (Fin.castLE hr i)) * (μ i : ℂ)) *
        pauliStringEntry p a c * pauliStringEntry q b d *
      (∑ j : Fin r, W c (Fin.castLE hr j) * Z d (Fin.castLE hr j) * (μ j : ℂ)) =
      ∑ e : Edge r, (w μ e : ℂ) *
        (conj (W a (Fin.castLE hr e.1)) * pauliStringEntry p a c * W c (Fin.castLE hr e.2)) *
        (conj (Z b (Fin.castLE hr e.1)) * pauliStringEntry q b d * Z d (Fin.castLE hr e.2)) := by
    intro a b c d
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    simp only [w, Complex.ofReal_mul]
    ring
  simp_rw [h1]
  have hpull : ∀ f : Register n → Register n → Register n → Register n → Edge r → ℂ,
      (∑ a, ∑ b, ∑ c, ∑ d, ∑ e, f a b c d e) = ∑ e, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d e := by
    intro f
    simp_rw [show ∀ a b c, (∑ d, ∑ e, f a b c d e) = ∑ e, ∑ d, f a b c d e from fun _ _ _ => Finset.sum_comm]
    simp_rw [show ∀ a b, (∑ c, ∑ e, ∑ d, f a b c d e) = ∑ e, ∑ c, ∑ d, f a b c d e from fun _ _ => Finset.sum_comm]
    simp_rw [show ∀ a, (∑ b, ∑ e, ∑ c, ∑ d, f a b c d e) = ∑ e, ∑ b, ∑ c, ∑ d, f a b c d e from fun _ => Finset.sum_comm]
    exact Finset.sum_comm
  rw [hpull]
  apply Finset.sum_congr rfl; intro e _
  rw [elem, elem]
  have hswap : ∀ f : Register n → Register n → Register n → Register n → ℂ,
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := by
    intro f
    apply Finset.sum_congr rfl; intro a _
    exact Finset.sum_comm
  rw [hswap]
  calc
    (∑ a : Register n, ∑ c : Register n, ∑ b : Register n, ∑ d : Register n,
      (w μ e : ℂ) * (conj (W a (Fin.castLE hr e.1)) * pauliStringEntry p a c * W c (Fin.castLE hr e.2)) *
        (conj (Z b (Fin.castLE hr e.1)) * pauliStringEntry q b d * Z d (Fin.castLE hr e.2)))
      = ∑ a : Register n, ∑ c : Register n,
          ((w μ e : ℂ) * (conj (W a (Fin.castLE hr e.1)) * pauliStringEntry p a c * W c (Fin.castLE hr e.2))) *
          (∑ b : Register n, ∑ d : Register n,
            conj (Z b (Fin.castLE hr e.1)) * pauliStringEntry q b d * Z d (Fin.castLE hr e.2)) := by
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro c _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro b _
        rw [Finset.mul_sum]
    _ = (∑ a : Register n, ∑ c : Register n,
          (w μ e : ℂ) * (conj (W a (Fin.castLE hr e.1)) * pauliStringEntry p a c * W c (Fin.castLE hr e.2))) *
          (∑ b : Register n, ∑ d : Register n,
            conj (Z b (Fin.castLE hr e.1)) * pauliStringEntry q b d * Z d (Fin.castLE hr e.2)) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.sum_mul]
    _ = (w μ e : ℂ) * (∑ a : Register n, ∑ c : Register n,
          conj (W a (Fin.castLE hr e.1)) * pauliStringEntry p a c * W c (Fin.castLE hr e.2)) *
          (∑ b : Register n, ∑ d : Register n,
            conj (Z b (Fin.castLE hr e.1)) * pauliStringEntry q b d * Z d (Fin.castLE hr e.2)) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum]

private lemma fourth_expand {r : ℕ} (μ : Fin r → ℝ) (f g : Edge r → ℂ) :
    ((∑ e : Edge r, (w μ e : ℂ) * f e * g e) * (∑ e : Edge r, (w μ e : ℂ) * f e * g e)) *
      conj ((∑ e : Edge r, (w μ e : ℂ) * f e * g e) * (∑ e : Edge r, (w μ e : ℂ) * f e * g e)) =
      ∑ c : Cube r, (wt μ c : ℂ) * word f c * word g c := by
  rw [pairSum, map_sum, pairSum]
  apply Finset.sum_congr rfl; intro c _
  simp only [wt, word, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

private noncomputable def moment {n r : ℕ} (hr : r ≤ 2 ^ n) (W : LocalMatrix n)
    (c : Cube r) : ℂ :=
  ((2 : ℂ) ^ n)⁻¹ * ∑ p : Fin n → Fin 4, word (elem hr W p) c

private lemma purity_eq_sum {n r : ℕ} (hr : r ≤ 2 ^ n) (μ : Fin r → ℝ)
    (W Z : LocalMatrix n) :
    (stabilizerPurity (localAction W Z (cbState (nA := n) (nB := n) μ)) : ℂ) =
      ∑ c : Cube r, (wt μ c : ℂ) * moment hr W c * moment hr Z c := by
  unfold stabilizerPurity
  rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_sum]
  simp_rw [Complex.ofReal_sum, Complex.ofReal_pow, ofReal_pauliExpectation]
  have h4 : ∀ p q : Fin n → Fin 4,
      (complexExp (localAction W Z (cbState (nA := n) (nB := n) μ)) p q) ^ 4 =
        ∑ c : Cube r, (wt μ c : ℂ) * word (elem hr W p) c * word (elem hr Z q) c := by
    intro p q
    have hreal := conj_complexExp (localAction W Z (cbState (nA := n) (nB := n) μ)) p q
    have hpow : (complexExp (localAction W Z (cbState (nA := n) (nB := n) μ)) p q) ^ 4 =
        (complexExp (localAction W Z (cbState (nA := n) (nB := n) μ)) p q *
         complexExp (localAction W Z (cbState (nA := n) (nB := n) μ)) p q) *
        conj (complexExp (localAction W Z (cbState (nA := n) (nB := n) μ)) p q *
         complexExp (localAction W Z (cbState (nA := n) (nB := n) μ)) p q) := by
      rw [map_mul, hreal]; ring
    rw [hpow, complexExp_localAction hr]
    exact fourth_expand μ (elem hr W p) (elem hr Z q)
  simp_rw [h4]
  have hexchange : ∀ f : (Fin n → Fin 4) → (Fin n → Fin 4) → Cube r → ℂ,
      (∑ p, ∑ q, ∑ c, f p q c) = ∑ c, ∑ p, ∑ q, f p q c := by
    intro f
    simp_rw [show ∀ p, (∑ q, ∑ c, f p q c) = ∑ c, ∑ q, f p q c from fun _ => Finset.sum_comm]
    exact Finset.sum_comm
  rw [hexchange, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro c _
  simp only [moment, pow_add, mul_inv, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

private noncomputable def phaseSign {n : ℕ} (p : Fin n → Fin 4) : ℂ :=
  ∏ i : Fin n, if (p i).val = 2 then (-1 : ℂ) else 1

private lemma phaseSign_sq {n : ℕ} (p : Fin n → Fin 4) :
    phaseSign p * phaseSign p = 1 := by
  unfold phaseSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> norm_num

private lemma conj_pauliEntry_sign (p : Fin 4) (b c : Bool) :
    (if p.val = 2 then (-1 : ℂ) else 1) * conj (pauliEntry p b c) = pauliEntry p b c := by
  fin_cases p <;> cases b <;> cases c <;> simp [pauliEntry]

private lemma conj_pauliStringEntry_sign {n : ℕ} (p : Fin n → Fin 4) (a c : Register n) :
    phaseSign p * conj (pauliStringEntry p a c) = pauliStringEntry p a c := by
  unfold phaseSign pauliStringEntry
  rw [map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact conj_pauliEntry_sign (p i) _ _

private lemma elem_bar {n r : ℕ} (hr : r ≤ 2 ^ n) (W : LocalMatrix n)
    (p : Fin n → Fin 4) (e : Edge r) :
    elem hr (fun a b => conj (W a b)) p e = phaseSign p * conj (elem hr W p e) := by
  unfold elem
  simp only [starRingEnd_self_apply, map_sum, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro c _
  calc
    W a (Fin.castLE hr e.1) * pauliStringEntry p a c * conj (W c (Fin.castLE hr e.2))
      = W a (Fin.castLE hr e.1) * (phaseSign p * conj (pauliStringEntry p a c)) *
          conj (W c (Fin.castLE hr e.2)) := by rw [conj_pauliStringEntry_sign]
    _ = phaseSign p * (W a (Fin.castLE hr e.1) * conj (pauliStringEntry p a c) *
          conj (W c (Fin.castLE hr e.2))) := by ring

private lemma moment_bar {n r : ℕ} (hr : r ≤ 2 ^ n) (W : LocalMatrix n) (c : Cube r) :
    moment hr (fun a b => conj (W a b)) c = conj (moment hr W c) := by
  unfold moment
  simp only [map_mul, map_inv₀, map_pow, map_ofNat, map_sum]
  congr 1
  apply Finset.sum_congr rfl; intro p _
  have h2 : ∀ e₁ e₂ : Edge r,
      elem hr (fun a b => conj (W a b)) p e₁ * elem hr (fun a b => conj (W a b)) p e₂ =
        conj (elem hr W p e₁ * elem hr W p e₂) := by
    intro e₁ e₂
    rw [elem_bar, elem_bar, map_mul]
    calc
      phaseSign p * conj (elem hr W p e₁) * (phaseSign p * conj (elem hr W p e₂))
        = (phaseSign p * phaseSign p) * (conj (elem hr W p e₁) * conj (elem hr W p e₂)) := by ring
      _ = conj (elem hr W p e₁) * conj (elem hr W p e₂) := by rw [phaseSign_sq, one_mul]
  unfold word
  rw [h2, h2]
  simp only [map_mul]

private noncomputable def score {n r : ℕ} (hr : r ≤ 2 ^ n) (μ : Fin r → ℝ)
    (W : LocalMatrix n) : ℝ :=
  ∑ c : Cube r, wt μ c * Complex.normSq (moment hr W c)

private lemma paired_eq_score {n r : ℕ} (hr : r ≤ 2 ^ n) (μ : Fin r → ℝ)
    (W : LocalMatrix n) :
    stabilizerPurity (localAction W (fun a b => conj (W a b)) (cbState (nA := n) (nB := n) μ)) =
      score hr μ W := by
  apply Complex.ofReal_injective
  rw [purity_eq_sum hr, score, Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro c _
  rw [moment_bar, mul_assoc, Complex.mul_conj, Complex.ofReal_mul]

theorem main_proof :
    OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1.H2 := by
  intro n r hr μ hμ W Z
  rw [paired_eq_score hr, paired_eq_score hr]
  have h := congrArg Complex.re (purity_eq_sum hr μ W Z)
  simp only [Complex.ofReal_re, Complex.re_sum, mul_assoc, Complex.re_ofReal_mul] at h
  unfold score
  rw [h, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  have hw' : ∀ e : Edge r, 0 ≤ w μ e := fun e => mul_nonneg (hμ _).le (hμ _).le
  have hw : 0 ≤ wt μ c := mul_nonneg (mul_nonneg (hw' _) (hw' _)) (mul_nonneg (hw' _) (hw' _))
  have hz := Complex.normSq_nonneg (moment hr W c - conj (moment hr Z c))
  rw [Complex.normSq_sub, Complex.normSq_conj, starRingEnd_self_apply] at hz
  rw [← mul_add, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) hw

end OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1_H2

theorem OMA.solution :
    OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1.H2 :=
  OMA.P_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R2_H1_R1_H2.main_proof
