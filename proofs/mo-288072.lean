import OMAStatements.S_mo_288072
import Mathlib

namespace OMA.Sol288072

open Set MeasureTheory

/-- All real functions on the line; topologised by convergence in (outer) measure on `(0,1]`. -/
def FR := ℝ → ℝ deriving CommRing

/-- outer Lebesgue measure of the part inside `(0,1]` of the set where `p` fails -/
noncomputable def phi (p : ℝ → Prop) := volume.restrict (Ioc (0 : ℝ) 1) {t | ¬p t}

theorem phi_le {p q r : ℝ → Prop} (h : ∀ t, q t → r t → p t) : phi p ≤ phi q + phi r := by
  refine le_trans (measure_mono fun t c => ?_) (measure_union_le _ _)
  exact not_and_or.1 fun d => c (h t d.1 d.2)

noncomputable instance : PseudoEMetricSpace FR where
  edist x y := phi fun t => x t = y t
  edist_self x := by simp [phi]
  edist_comm x y := by simp only [eq_comm]
  edist_triangle x y z := phi_le fun t => Eq.trans

theorem cont (g : ℝ → ℝ → ℝ) : Continuous (Y := FR) fun a : FR × FR => fun t => g (a.1 t) (a.2 t) := by
  refine (show LipschitzWith 2 _ from fun a b => ?_).continuous
  rw [ENNReal.coe_ofNat, two_mul]
  exact (phi_le fun t => congrArg₂ g).trans (add_le_add (le_max_left _ _) (le_max_right _ _))

instance : IsTopologicalRing FR :=
  IsTopologicalSemiring.toIsTopologicalRing
    { continuous_add := cont (· + ·), continuous_mul := cont (· * ·) }

end OMA.Sol288072

open OMA.Sol288072 Set MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_288072.main) := by
  intro h
  obtain ⟨M, hMo, hMm, h1M, hMN⟩ := h FR {x | 0 < phi fun t => x t = 0}
    (isOpen_lt continuous_const (continuous_id.edist continuous_const))
    (fun x hx => ⟨1, show 0 < phi fun t => x t * 1 * x t = 0 by simpa using hx⟩)
    1 (show 0 < phi fun _ => (1 : ℝ) = 0 by simp [phi])
  obtain ⟨ε, hε, hball⟩ := EMetric.isOpen_iff.mp hMo 1 h1M
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk
  have key : ∀ j : ℕ, ∃ z ∈ M, ∀ t : ℝ, 0 < t → t ≤ j / k → z t = 0 := by
    intro j
    induction j with
    | zero => exact ⟨1, h1M, fun t a b => by simp at b; linarith⟩
    | succ j ih =>
      obtain ⟨z, hzM, hz⟩ := ih
      obtain ⟨g, hg⟩ := hMm z hzM (fun t => if t ∈ Ioc ((j : ℝ) / k) ((j + 1) / k) then 0 else 1 : FR)
        (hball (by
          refine lt_of_le_of_lt (le_trans (measure_mono fun t a => ?_)
            (Measure.restrict_le_self (Ioc ((j : ℝ) / k) ((j + 1) / k)))) ?_
          · exact by_contra fun c => a (if_neg c)
          simpa [add_div, Nat.pos_of_ne_zero hk0]))
      refine ⟨_, hg, fun t h0 ht => ?_⟩
      rcases le_or_gt t (j / k) with hc | hc
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (hz t h0 hc) _) _
      · exact mul_eq_zero_of_right _ (if_pos ⟨hc, by exact_mod_cast ht⟩)
  obtain ⟨z, hzM, hz⟩ := key k
  exact (hMN hzM).ne' (ae_iff.1 ((ae_restrict_mem measurableSet_Ioc).mono fun t c =>
    hz t c.1 (c.2.trans_eq (div_self (Nat.cast_ne_zero.2 hk0)).symm)))
