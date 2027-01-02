import OMAReductions.R_Green3_green_3_R2_H1_R1
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

-- Step Green3.green_3.R2.H1.R1.H2: hypothesis H2 of reduction Green3.green_3.R2.H1.R1
-- Credit: @tongenspace

/-!
Proof of Franchi-Gowers-Yip Lemma 4.4 (`OMA.R_Green3_green_3_R2_H1_R1.H2`).
Let `g y = |A ∩ [0, y - 1]| + |A ∩ [0, y]| + |A ∩ [0, y + 1]| - y`.
Then `g` is continuous, `g 1 ≤ 0`, and `g z > 0`. Taking `t0 = sSup {y ∈ [1, z] | g y ≤ 0}`
and `t1` to be the least shifted endpoint of `A` (or `z`) strictly above `t0`, each of
`(t0 - 1, t1 - 1)`, `(t0, t1)`, `(t0 + 1, t1 + 1)` is either contained in `A` or disjoint
from `A`. Since `g t1 - g t0 > 0` and `A` is sum-free with `1 ∈ A`, both `(t0 - 1, t1 - 1)`
and `(t0 + 1, t1 + 1)` must lie in `A`. Choosing `x = (t0 + t1) / 2` and `ε = (t1 - t0) / 4`
gives the claim.
-/

namespace G3R2H1R1H2

open Set MeasureTheory

lemma f_continuous (A : Set ℝ) : Continuous fun y => volume.real (A ∩ Icc 0 y) :=
  (LipschitzWith.of_le_add fun a b => by
    have h : A ∩ Icc 0 a ⊆ A ∩ Icc 0 b ∪ uIcc b a := fun x hx =>
      (le_total x b).imp (fun h => ⟨hx.1, hx.2.1, h⟩) fun h => Icc_subset_uIcc ⟨h, hx.2.2⟩
    refine (measureReal_mono h (measure_union_ne_top
      (measure_inter_ne_top_of_right_ne_top (by simp)) (by simp))).trans
        ((measureReal_union_le _ _).trans_eq ?_)
    rw [Real.volume_real_interval, Real.dist_eq]).continuous

lemma f_sub_eq {A : Set ℝ} (hAm : MeasurableSet A) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume.real (A ∩ Icc 0 b) - volume.real (A ∩ Icc 0 a) = volume.real (A ∩ Ioc a b) := by
  rw [← Icc_union_Ioc_eq_Icc ha hab, inter_union_distrib_left,
    measureReal_union (disjoint_left.2 fun x h h' => h'.2.1.not_ge h.2.2)
      (hAm.inter measurableSet_Ioc) (measure_inter_ne_top_of_right_ne_top (by simp))
      (measure_inter_ne_top_of_right_ne_top (by simp)), add_sub_cancel_left]

lemma dichotomy {s : Finset (ℝ × ℝ)} {A : Set ℝ} (hA : A = ⋃ p ∈ s, Icc p.1 p.2) {a b : ℝ}
    (hab : a ≤ b) (hno : ∀ p ∈ s, p.1 ∉ Ioo a b ∧ p.2 ∉ Ioo a b) :
    Ioo a b ⊆ A ∧ volume.real (A ∩ Ioc a b) = b - a ∨
      Disjoint (Ioo a b) A ∧ volume.real (A ∩ Ioc a b) = 0 := by
  rw [← measureReal_congr (Filter.EventuallyEq.rfl.inter Ioo_ae_eq_Ioc)]
  by_cases h : Disjoint (Ioo a b) A
  · exact Or.inr ⟨h, by rw [h.symm.inter_eq, measureReal_empty]⟩
  obtain ⟨w, hw, hwA⟩ := not_disjoint_iff.1 h
  rw [hA, mem_iUnion₂] at hwA
  obtain ⟨p, hps, hp⟩ := hwA
  have h1 : p.1 ≤ a := le_of_not_gt fun h => (hno p hps).1 ⟨h, hp.1.trans_lt hw.2⟩
  have h2 : b ≤ p.2 := le_of_not_gt fun h => (hno p hps).2 ⟨hw.1.trans_le hp.2, h⟩
  have hsub : Ioo a b ⊆ A := fun u hu =>
    hA ▸ mem_biUnion hps ⟨h1.trans hu.1.le, hu.2.le.trans h2⟩
  exact Or.inl ⟨hsub, by rw [inter_eq_right.2 hsub, Real.volume_real_Ioo_of_le hab]⟩

end G3R2H1R1H2

open Set MeasureTheory in
theorem OMA.solution : OMA.R_Green3_green_3_R2_H1_R1.H2 := by
  intro A ⟨s, hs⟩ hleast hsf z hz1 hz
  have hAm : MeasurableSet A := hs ▸ s.measurableSet_biUnion fun _ _ => measurableSet_Icc
  let f : ℝ → ℝ := fun y => volume.real (A ∩ Icc 0 y)
  let g : ℝ → ℝ := fun y => f (y - 1) + f y + f (y + 1) - y
  have hf : Continuous f := G3R2H1R1H2.f_continuous A
  have hg_cont : Continuous g := by fun_prop
  have hf_le : ∀ y, f y ≤ max (y - 1) 0 := fun y => by
    rw [← Real.volume_real_Icc]
    exact measureReal_mono (fun x hx => ⟨hleast.2 hx.1, hx.2.2⟩) (by simp)
  have hg1 : g 1 ≤ 0 := sub_nonpos.2 <|
    (add_le_add_three (hf_le _) (hf_le _) (hf_le _)).trans (by norm_num)
  have hgz : 0 < g z := sub_pos.2 hz
  obtain ⟨t0, ⟨⟨ht0, htz⟩, hgt0 : g t0 ≤ 0⟩, hmax⟩ :=
    (isCompact_Icc.inter_right (isClosed_Iic.preimage hg_cont)).exists_isGreatest
      ⟨1, ⟨le_rfl, hz1⟩, hg1⟩
  have hg_pos : ∀ y ∈ Ioc t0 z, 0 < g y := fun y hy =>
    lt_of_not_ge fun h => hy.1.not_ge (hmax ⟨⟨ht0.trans hy.1.le, hy.2⟩, h⟩)
  let E : Finset ℝ := insert z (s.biUnion fun p => Finset.image₂ (· - ·) {p.1, p.2} {-1, 0, 1})
  have hzE : z ∈ E.filter (t0 < ·) := Finset.mem_filter.2
    ⟨Finset.mem_insert_self _ _, htz.lt_of_ne fun h => (h ▸ hgt0).not_gt hgz⟩
  obtain ⟨t1, ht1, hmin⟩ := (E.filter (t0 < ·)).exists_min_image id ⟨z, hzE⟩
  have h01 : t0 < t1 := (Finset.mem_filter.1 ht1).2
  have ht1z : t1 ≤ z := hmin z hzE
  have hd : ∀ k ∈ ({-1, 0, 1} : Finset ℝ),
      Ioo (t0 + k) (t1 + k) ⊆ A ∧ volume.real (A ∩ Ioc (t0 + k) (t1 + k)) = t1 - t0 ∨
        Disjoint (Ioo (t0 + k) (t1 + k)) A ∧ volume.real (A ∩ Ioc (t0 + k) (t1 + k)) = 0 := by
    intro k hk
    rw [← add_sub_add_right_eq_sub t1 t0 k]
    refine G3R2H1R1H2.dichotomy hs (by linarith) fun p hp => ?_
    have key : ∀ e ∈ ({p.1, p.2} : Finset ℝ), e ∉ Ioo (t0 + k) (t1 + k) := fun e he h => by
      have : t1 ≤ e - k := hmin _ <| Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem <|
        Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image₂_of_mem he hk⟩, by linarith [h.1]⟩
      linarith [h.2]
    exact ⟨key _ (by simp), key _ (by simp)⟩
  have d1 := hd (-1) (by simp)
  have d2 := hd 0 (by simp)
  have d3 := hd 1 (by simp)
  simp only [← sub_eq_add_neg, add_zero] at d1 d2
  obtain ⟨m, hm0, hm1⟩ := exists_between h01
  have h12 : Ioo (t0 - 1) (t1 - 1) ⊆ A → Ioo t0 t1 ⊆ A → False := fun h h' =>
    hsf (m - 1) (h ⟨by linarith, by linarith⟩) 1 hleast.1 (by
      rw [sub_add_cancel]; exact h' ⟨hm0, hm1⟩)
  have h23 : Ioo t0 t1 ⊆ A → Ioo (t0 + 1) (t1 + 1) ⊆ A → False := fun h h' =>
    hsf m (h ⟨hm0, hm1⟩) 1 hleast.1 (h' ⟨by linarith, by linarith⟩)
  have hboth : Ioo (t0 - 1) (t1 - 1) ⊆ A ∧ Ioo (t0 + 1) (t1 + 1) ⊆ A := by
    have hdg : 0 < g t1 - g t0 := by linarith [hg_pos t1 ⟨h01, ht1z⟩]
    have e1 := G3R2H1R1H2.f_sub_eq hAm (a := t0 - 1) (b := t1 - 1) (by linarith) (by linarith)
    have e2 := G3R2H1R1H2.f_sub_eq hAm (a := t0) (b := t1) (by linarith) h01.le
    have e3 := G3R2H1R1H2.f_sub_eq hAm (a := t0 + 1) (b := t1 + 1) (by linarith) (by linarith)
    dsimp only [g, f] at hdg
    rcases d1 with ⟨h1, v1⟩ | ⟨-, v1⟩ <;> rcases d2 with ⟨h2, v2⟩ | ⟨-, v2⟩ <;>
      rcases d3 with ⟨h3, v3⟩ | ⟨-, v3⟩ <;> first
        | exact ⟨h1, h3⟩
        | exact (h12 h1 h2).elim
        | exact (h23 h2 h3).elim
        | linarith
  refine ⟨(t0 + t1) / 2, (t1 - t0) / 4, by linarith, by linarith,
    fun y hy => sub_pos.1 (hg_pos y ⟨by linarith [hy.1], by linarith [hy.2]⟩),
    fun u hu => hboth.1 ⟨by linarith [hu.1], by linarith [hu.2]⟩,
    fun u hu => hboth.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩
