import OMAStatements.S_arxiv_1809_08330_c2
import Mathlib

/-! Proof: replacing one null p-value by `0` gives a rejection number that is independent of that p-value and agrees with
the original one whenever the index is selected; Fubini then turns the expectation into a one-dimensional computation. -/

namespace BHProof
open MeasureTheory ProbabilityTheory OMA.S_arxiv_1809_08330_c2

variable {n : ℕ}

lemma count_le_count (p q : Fin n → ℝ) (s t : ℝ) (h : ∀ j, p j ≤ s → q j ≤ t) : count p s ≤ count q t :=
  Finset.card_le_card (Finset.monotone_filter_right _ fun j _ => h j)

lemma rej_spec (α : ℝ) (p : Fin n → ℝ) : rejections α p ≤ count p (α * rejections α p / n) := by
  classical
  exact Nat.findGreatest_spec (P := fun k => k ≤ count p (α * k / n)) n.zero_le (Nat.zero_le _)

lemma le_rej (α : ℝ) (p : Fin n → ℝ) {k : ℕ} (hk : k ≤ count p (α * k / n)) : k ≤ rejections α p := by
  classical
  exact Nat.le_findGreatest (hk.trans (card_finset_fin_le _)) hk

/-- the rejection number after setting the `i`-th entry to zero -/
noncomputable def looRej (α : ℝ) (p : Fin n → ℝ) (i : Fin n) : ℕ := rejections α fun j => if j = i then 0 else p j

/-- the contribution of one null index, as a function of its p-value and the leave-one-out rejection number -/
noncomputable def looTerm (α : ℝ) (n : ℕ) (z : ℝ × ℕ) : ℝ := (Set.Iic (α * z.2 / n)).indicator (fun _ => (z.2 : ℝ)⁻¹) z.1

lemma loo {α : ℝ} (hα : 0 < α) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (i : Fin n) :
    1 ≤ looRej α p i ∧ (p i ≤ α * rejections α p / n → p i ≤ α * looRej α p i / n) ∧
      (p i ≤ α * looRej α p i / n → looRej α p i = rejections α p) := by
  have hle : rejections α p ≤ looRej α p i := le_rej _ _ ((rej_spec α p).trans (count_le_count _ _ _ _ fun j hj => by
    split_ifs <;> linarith [hp j]))
  refine ⟨le_rej _ _ (Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (if_pos (rfl : i = i)).trans_le (by positivity)⟩⟩),
    fun h => h.trans (by gcongr), fun h => le_antisymm (le_rej _ _ ((rej_spec α _).trans
      (count_le_count _ _ _ _ fun j hj => ?_))) hle⟩
  split_ifs at hj with h'
  exacts [h' ▸ h, hj]

lemma fdp_eq {α : ℝ} (hα : 0 < α) (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (H₀ : Finset (Fin n)) :
    FDP H₀ (BH α p) = ∑ i ∈ H₀, looTerm α n (p i, looRej α p i) := by
  classical
  have hc : (BH α p).card = rejections α p := le_antisymm (le_rej α p (count_le_count _ _ _ _ fun _ h =>
    h.trans (by gcongr; exact rej_spec α p))) (rej_spec α p)
  rw [FDP, hc, Finset.inter_comm, ← Finset.filter_mem_eq_inter, ← Finset.sum_boole, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨h1, h2, h3⟩ := loo hα p hp i
  have e : i ∈ BH α p ↔ p i ≤ α * looRej α p i / n :=
    Finset.mem_filter.trans ⟨fun h => h2 h.2, fun h => ⟨Finset.mem_univ _, by rwa [← h3 h]⟩⟩
  simp only [e, looTerm, Set.indicator_apply, Set.mem_Iic]
  split_ifs with h
  · rw [← h3 h, max_eq_left h1, one_div]
  · exact zero_div _

lemma meas_rej {β : Type} [MeasurableSpace β] (α : ℝ) (g : β → Fin n → ℝ) (hg : ∀ j, Measurable fun b => g b j) :
    Measurable fun b => rejections α (g b) := by
  classical
  refine measurable_findGreatest fun k _ => measurableSet_le measurable_const ?_
  simp only [count, Finset.card_filter]
  exact Finset.measurable_sum _ fun j _ => .ite (measurableSet_le (hg j) measurable_const) measurable_const
    measurable_const

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma fdr {α : ℝ} (hα : 0 < α) {p : Fin n → Ω → ℝ} (hm : ∀ i, Measurable (p i)) (hi : iIndepFun p P)
    (hp : ∀ i ω, 0 ≤ p i ω) (H₀ : Finset (Fin n)) :
    ∃ T : Fin n → Ω → ℝ, (∀ i ω, 0 < T i ω ∧ T i ω ≤ α) ∧ ∫ ω, FDP H₀ (BH α fun i => p i ω) ∂P =
      ∑ i ∈ H₀, ∫ ω, α / n * (P.real {x | p i x ≤ T i ω} / T i ω) ∂P := by
  have hn := fun i : Fin n => (Nat.cast_pos.2 i.pos : (0 : ℝ) < n)
  refine ⟨fun i ω => α * looRej α (fun j => p j ω) i / n, fun i ω => ⟨div_pos (mul_pos hα
    (Nat.cast_pos.2 (loo hα _ (fun j => hp j ω) i).1)) (hn i), (div_le_iff₀ (hn i)).2 (mul_le_mul_of_nonneg_left
    (Nat.cast_le.2 (Nat.findGreatest_le _)) hα.le)⟩, ?_⟩
  have hW : ∀ i, Measurable fun ω => looRej α (fun j => p j ω) i := fun i =>
    meas_rej α _ fun j => by split_ifs; exacts [measurable_const, hm j]
  have hf : Measurable (looTerm α n) := (by fun_prop : Measurable fun z : ℝ × ℕ => (z.2 : ℝ)⁻¹).indicator
    (measurableSet_le measurable_fst (by fun_prop))
  have hb : ∀ (μ : Measure (ℝ × ℕ)) [IsFiniteMeasure μ], Integrable (looTerm α n) μ := fun μ _ =>
    .of_bound hf.aestronglyMeasurable 1 (ae_of_all _ fun z =>
      (norm_indicator_le_norm_self _ _).trans (by simp [Nat.cast_inv_le_one]))
  simp only [fun ω => fdp_eq hα (fun i => p i ω) (fun i => hp i ω) H₀]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have h : IndepFun (p i) (fun ω => looRej α (fun j => p j ω) i) P :=
      (hi.indepFun_finset {i} (Finset.univ.erase i) (by simp) hm).comp
        (measurable_pi_apply (⟨i, Finset.mem_singleton_self i⟩ : ({i} : Finset (Fin n))))
        (meas_rej α (fun (w : Finset.univ.erase i → ℝ) j => if h : j = i then 0 else w ⟨j, by simp [h]⟩) fun j => by split_ifs <;> fun_prop)
    rw [← integral_map ((hm i).prodMk (hW i)).aemeasurable hf.aestronglyMeasurable,
      (indepFun_iff_map_prod_eq_prod_map_map (hm i).aemeasurable (hW i).aemeasurable).1 h, integral_prod_symm,
      integral_map (hW i).aemeasurable .of_discrete]
    · refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      simp only [looTerm]
      rw [integral_indicator_const _ measurableSet_Iic, map_measureReal_apply (hm i) measurableSet_Iic, smul_eq_mul,
        mul_div_left_comm, div_div_div_cancel_right₀ (hn i).ne', div_mul_cancel_left₀ hα.ne']
      rfl
    · exact hb _
  · exact fun i _ => (hb _).comp_measurable ((hm i).prodMk (hW i))

/-! ### the normal tail -/

instance : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero

lemma cdf_cont : Continuous (cdf (gaussianReal 0 1)) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h := (cdf (gaussianReal 0 1)).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  rw [(monotone_cdf _).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
  exact ((monotone_cdf _).leftLim_le le_rfl).antisymm h

lemma upper_anti : StrictAnti upperTail := fun a b h => by
  refine sub_lt_sub_left (sub_pos.1 (ENNReal.ofReal_pos.1 ?_)) _
  rw [← (cdf (gaussianReal 0 1)).measure_Ioc, measure_cdf]
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have := gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
  simp at this
  linarith

lemma upper_meas : Measurable upperTail := measurable_const.sub (monotone_cdf _).measurable

lemma upper_unif {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : (gaussianReal 0 1).real {x | upperTail x ≤ t} = t := by
  obtain ⟨q, -, hq⟩ := isPreconnected_univ.intermediate_value_Ioo (l₁ := .atBot) (l₂ := .atTop) (by simp) (by simp)
    cdf_cont.continuousOn (tendsto_cdf_atBot _) (tendsto_cdf_atTop _) ⟨sub_pos.2 h1, sub_lt_self 1 h0⟩
  have hq' : upperTail q = t := by rw [upperTail, hq, sub_sub_cancel]
  rw [show {x | upperTail x ≤ t} = Set.Ici q from Set.ext fun x => hq' ▸ upper_anti.le_iff_ge,
    ← measureReal_congr Ioi_ae_eq_Ici, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real]
  exact hq'

lemma upper_zero : upperTail 0 = 1 / 2 := by
  have h := map_measureReal_apply (μ := gaussianReal 0 1) measurable_neg (measurableSet_Iic (a := (0 : ℝ)))
  simp only [gaussianReal_map_neg, neg_zero, Set.neg_preimage, Set.neg_Iic] at h
  rw [← measureReal_congr Ioi_ae_eq_Ici, ← Set.compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real] at h
  rw [upperTail]
  linarith

lemma null_law {Y : Ω → ℝ} (hY : Measurable Y) {θ : ℝ} {σ : NNReal} (hσ : 0 < σ) (h : P.map Y = gaussianReal θ (σ ^ 2))
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : P.real {ω | upperTail ((Y ω - θ) / σ) ≤ t} = t := by
  have hm := (gaussianReal_div_const (gaussianReal_sub_const ⟨hY.aemeasurable, h⟩ θ) σ).map_eq
  rw [sub_self, zero_div, show σ ^ 2 / .mk ((σ : ℝ) ^ 2) (sq_nonneg _) = 1 from div_self (pow_ne_zero 2 hσ.ne')] at hm
  refine .trans ?_ (upper_unif h0 h1)
  rw [← hm, map_measureReal_apply (by fun_prop) (measurableSet_le upper_meas measurable_const)]
  rfl

end BHProof

open BHProof OMA.S_arxiv_1809_08330_c2 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08330_c2.main := by
  intro n Ω _ P _ Y H₀ θ σ α hY hi hσ hnull hα hα1
  have hN := fun i hi0 t (h0 : (0 : ℝ) < t) (h1 : t ≤ α) => null_law (hY i) hσ (hnull i hi0) h0 (h1.trans_lt hα1)
  have hM := fun u s : ℝ => fdr (p := fun i ω => pval u s (fun j => Y j ω) i) hα
    (fun i => upper_meas.comp (by have := hY i; fun_prop))
    (hi.comp (fun _ x => upperTail ((x - u) / s)) fun _ => upper_meas.comp (by fun_prop)) (fun _ _ => sub_nonneg.2 (ProbabilityTheory.cdf_le_one _ _)) H₀
  refine ⟨?_, fun hα2 u s hu hs => ?_⟩
  · obtain ⟨T, hT, h⟩ := hM θ σ
    rw [h, mul_comm α, mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun i hi0 => ?_
    simp [pval, fun ω => hN i hi0 _ (hT i ω).1 (hT i ω).2, fun ω => (hT i ω).1.ne']
  · obtain ⟨T, hT, h⟩ := hM u s
    rw [h, mul_comm α, mul_div_assoc, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi0 => ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun ω => mul_nonneg (by positivity)
      (div_nonneg measureReal_nonneg (hT i ω).1.le)) (integrable_const (α / n)) (ae_of_all _ fun ω => ?_)).trans_eq (by simp)
    refine mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ ?_ (hT i ω).1.le)
    refine (measureReal_mono fun x (hx : upperTail ((Y i x - u) / s) ≤ T i ω) => ?_).trans
      (hN i hi0 _ (hT i ω).1 (hT i ω).2).le
    have h2 : 0 ≤ (Y i x - u) / s :=
      upper_anti.le_iff_ge.1 ((hx.trans ((hT i ω).2.trans hα2)).trans_eq upper_zero.symm)
    have hσ' : (0 : ℝ) < σ := hσ
    have h3 := (le_div_iff₀ (hσ'.trans_le hs)).1 h2
    exact (upper_anti.antitone (div_le_div₀ (by linarith) (by linarith) hσ' hs)).trans hx
