import OMAReductions.R_arxiv_2404_11393_c2_R1_H1_R1
import Mathlib

-- Proof of arxiv-2404.11393-c2.R1.H1.R1.H1: a weakly malnormal standard parabolic subgroup of an Artin group contains no direct factor.

namespace OMA.P_arxiv_2404_11393_c2_R1_H1_R1_H1

open OMA.S_arxiv_2404_11393_c2

lemma alt_map {G H : Type} [Group G] [Group H] (f : G →* H) (a b : G) :
    ∀ n : ℕ, f (alt a b n) = alt (f a) (f b) n
  | 0 => map_one f
  | n + 1 => by simp only [alt, map_mul, alt_map f b a n]

lemma alt_const {G : Type} [Group G] (x : G) :
    ∀ n : ℕ, alt x x n = x ^ n
  | 0 => by simp [alt]
  | n + 1 => by simp [alt, alt_const x n, pow_succ']

/-- The exponent-sum homomorphism from an Artin group to (ℤ, +). -/
def expSum {B : Type} (M : CoxeterMatrix B) : Artin M →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : B => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    rcases hr with ⟨i, j, _hij, _hM, rfl⟩
    have hlift : ∀ a b : B, FreeGroup.lift (fun _ : B => Multiplicative.ofAdd (1 : ℤ))
        (alt (FreeGroup.of a) (FreeGroup.of b) (M i j)) =
        Multiplicative.ofAdd (1 : ℤ) ^ M i j := by
      intro a b
      rw [alt_map]
      simp [alt_const]
    simp only [map_mul, map_inv, hlift, mul_inv_cancel])

lemma of_comm_of_M_eq_two {B : Type} (M : CoxeterMatrix B) {i j : B}
    (hij : i ≠ j) (h2 : M i j = 2) :
    (PresentedGroup.of i : Artin M) * PresentedGroup.of j =
    PresentedGroup.of j * PresentedGroup.of i := by
  have hmem : alt (FreeGroup.of i) (FreeGroup.of j) (M i j) *
      (alt (FreeGroup.of j) (FreeGroup.of i) (M i j))⁻¹ ∈ rels M :=
    ⟨i, j, hij, by omega, rfl⟩
  have hrel : PresentedGroup.mk (rels M)
      (alt (FreeGroup.of i) (FreeGroup.of j) (M i j) *
        (alt (FreeGroup.of j) (FreeGroup.of i) (M i j))⁻¹) = 1 :=
    PresentedGroup.one_of_mem hmem
  rw [h2] at hrel
  have heq : (PresentedGroup.of i : Artin M) * PresentedGroup.of j *
      ((PresentedGroup.of j : Artin M) * PresentedGroup.of i)⁻¹ = 1 := by
    simpa [alt, mul_assoc, PresentedGroup.of] using hrel
  exact eq_of_mul_inv_eq_one heq

lemma parabolic_normal_of_directFactor {B : Type} (M : CoxeterMatrix B) {T : Set B}
    (hDF : IsDirectFactor M T) :
    (parabolic M T).Normal := by
  constructor
  intro x hx g
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective g
  change PresentedGroup.mk (rels M) w * x * (PresentedGroup.mk (rels M) w)⁻¹ ∈ parabolic M T
  have hall : ∀ (u : FreeGroup B) (y : Artin M), y ∈ parabolic M T →
      PresentedGroup.mk (rels M) u * y * (PresentedGroup.mk (rels M) u)⁻¹ ∈ parabolic M T := by
    intro u
    refine FreeGroup.induction_on u ?_ ?_ ?_ ?_
    · intro y hy; simpa using hy
    · intro b y hy
      by_cases hb : b ∈ T
      · have hb_mem : (PresentedGroup.of b : Artin M) ∈ parabolic M T :=
          Subgroup.subset_closure ⟨b, hb, rfl⟩
        exact (parabolic M T).mul_mem ((parabolic M T).mul_mem hb_mem hy)
          ((parabolic M T).inv_mem hb_mem)
      · have hcomm_y : Commute (PresentedGroup.of b : Artin M) y := by
          refine Subgroup.closure_induction (p := fun z _ => Commute (PresentedGroup.of b : Artin M) z)
            ?_ (Commute.one_right _) (fun _ _ _ _ ha hc => ha.mul_right hc)
            (fun _ _ ha => ha.inv_right) hy
          rintro _ ⟨t, ht, rfl⟩
          have hbt : b ≠ t := fun h => hb (h ▸ ht)
          have hM2 : M b t = 2 := by
            rw [M.symmetric b t]
            exact hDF.2 t ht b hb
          exact of_comm_of_M_eq_two M hbt hM2
        have hmk : PresentedGroup.mk (rels M) (FreeGroup.of b) = PresentedGroup.of b := rfl
        have heq : (PresentedGroup.of b : Artin M) * y * (PresentedGroup.of b : Artin M)⁻¹ = y := by
          rw [hcomm_y.eq, mul_assoc, mul_inv_cancel, mul_one]
        rwa [hmk, heq]
    · intro b _ih y hy
      by_cases hb : b ∈ T
      · have hb_mem : (PresentedGroup.of b : Artin M) ∈ parabolic M T :=
          Subgroup.subset_closure ⟨b, hb, rfl⟩
        simpa [PresentedGroup.of, map_inv] using
          (parabolic M T).mul_mem ((parabolic M T).mul_mem ((parabolic M T).inv_mem hb_mem) hy)
            hb_mem
      · have hcomm_y : Commute (PresentedGroup.of b : Artin M) y := by
          refine Subgroup.closure_induction (p := fun z _ => Commute (PresentedGroup.of b : Artin M) z)
            ?_ (Commute.one_right _) (fun _ _ _ _ ha hc => ha.mul_right hc)
            (fun _ _ ha => ha.inv_right) hy
          rintro _ ⟨t, ht, rfl⟩
          have hbt : b ≠ t := fun h => hb (h ▸ ht)
          have hM2 : M b t = 2 := by
            rw [M.symmetric b t]
            exact hDF.2 t ht b hb
          exact of_comm_of_M_eq_two M hbt hM2
        have hmk : PresentedGroup.mk (rels M) (FreeGroup.of b) = PresentedGroup.of b := rfl
        have heq : (PresentedGroup.of b : Artin M)⁻¹ * y * (PresentedGroup.of b : Artin M) = y := by
          rw [mul_assoc, ← hcomm_y.eq, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [map_inv, hmk, inv_inv, heq]
        exact hy
    · intro u1 u2 ih1 ih2 y hy
      have hmul : PresentedGroup.mk (rels M) (u1 * u2) * y * (PresentedGroup.mk (rels M) (u1 * u2))⁻¹ =
          PresentedGroup.mk (rels M) u1 *
            (PresentedGroup.mk (rels M) u2 * y * (PresentedGroup.mk (rels M) u2)⁻¹) *
            (PresentedGroup.mk (rels M) u1)⁻¹ := by
        simp [map_mul, mul_assoc]
      rw [hmul]
      exact ih1 _ (ih2 _ hy)
  exact hall w x hx

end OMA.P_arxiv_2404_11393_c2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_arxiv_2404_11393_c2_R1_H1_R1.H1 := by
  intro B _inst M S _hne _hS hwm ⟨T, hTS, hDF⟩
  obtain ⟨g, hfin⟩ := hwm
  obtain ⟨t, ht⟩ := hDF.1
  have hnorm : (OMA.S_arxiv_2404_11393_c2.parabolic M T).Normal :=
    OMA.P_arxiv_2404_11393_c2_R1_H1_R1_H1.parabolic_normal_of_directFactor M hDF
  have hsub : OMA.S_arxiv_2404_11393_c2.parabolic M T ≤ OMA.S_arxiv_2404_11393_c2.parabolic M S :=
    Subgroup.closure_mono (Set.image_mono hTS)
  have hrange : Set.range (fun k : ℤ => (PresentedGroup.of t : OMA.S_arxiv_2404_11393_c2.Artin M) ^ k) ⊆
      {x | x ∈ OMA.S_arxiv_2404_11393_c2.parabolic M S ∧
        g⁻¹ * x * g ∈ OMA.S_arxiv_2404_11393_c2.parabolic M S} := by
    rintro _ ⟨k, rfl⟩
    have hmemT : (PresentedGroup.of t : OMA.S_arxiv_2404_11393_c2.Artin M) ^ k ∈
        OMA.S_arxiv_2404_11393_c2.parabolic M T :=
      (OMA.S_arxiv_2404_11393_c2.parabolic M T).zpow_mem (Subgroup.subset_closure ⟨t, ht, rfl⟩) k
    have hconjT : g⁻¹ * (PresentedGroup.of t : OMA.S_arxiv_2404_11393_c2.Artin M) ^ k * g ∈
        OMA.S_arxiv_2404_11393_c2.parabolic M T := by
      simpa [mul_assoc] using hnorm.conj_mem _ hmemT g⁻¹
    exact ⟨hsub hmemT, hsub hconjT⟩
  have hinj : Function.Injective
      (fun k : ℤ => (PresentedGroup.of t : OMA.S_arxiv_2404_11393_c2.Artin M) ^ k) := by
    intro k1 k2 heq
    have h := congrArg (OMA.P_arxiv_2404_11393_c2_R1_H1_R1_H1.expSum M) heq
    simp only [map_zpow, OMA.P_arxiv_2404_11393_c2_R1_H1_R1_H1.expSum,
      PresentedGroup.toGroup.of] at h
    have h' := congrArg Multiplicative.toAdd h
    simpa [toAdd_zpow] using h'
  exact Set.infinite_range_of_injective hinj (hfin.subset hrange)
