import OMAStatements.S_arxiv_2509_25938_c2
import Mathlib

namespace Pf250925938
open OMA.S_arxiv_2509_25938_c2 Finsupp

variable {K : Type} [DivisionRing K]

/-- conjugation by `u` and by `u⁻¹` preserves `R` -/
def Nrm (R : Subring K) : Submonoid K where
  carrier := {u | ∀ r ∈ R, u * r * u⁻¹ ∈ R ∧ u⁻¹ * r * u ∈ R}
  one_mem' r hr := by simpa using hr
  mul_mem' hu hv r hr := ⟨by simpa [mul_assoc] using (hu _ (hv r hr).1).1,
    by simpa [mul_assoc] using (hv _ (hu r hr).2).2⟩

lemma Nrm.inv {R : Subring K} {u : K} (hu : u ∈ Nrm R) : u⁻¹ ∈ Nrm R :=
  fun r hr => by simpa using (hu r hr).symm

lemma nrm_of {m : ℕ} {ω : K} {y : Fin m → K} (hω : ω ≠ 0) (hc : ∀ z : K, ω * z = z * ω) {u : K}
    (hu : u ≠ 0) (h : ∀ i, ∃ c : ℤ, u * y i = ω ^ c * (y i * u)) : u ∈ Nrm (frozenRing ω y) := by
  have G : ∀ g ∈ {ω, ω⁻¹} ∪ Set.range y ∪ Set.range (fun i => (y i)⁻¹), g ∈ frozenRing ω y :=
    fun _ h => Subring.subset_closure h
  have ωz (c : ℤ) : ω ^ c ∈ frozenRing ω y := by
    cases c <;> simp [← inv_pow, pow_mem, G]
  have gen : ∀ v : K, v ≠ 0 → (∀ i, ∃ c : ℤ, v * y i * v⁻¹ = ω ^ c * y i) →
      ∀ r ∈ frozenRing ω y, v * r * v⁻¹ ∈ frozenRing ω y := by
    intro v hv hh r hr
    let f := MulSemiringAction.toRingHom _ K (ConjAct.toConjAct (Units.mk0 v hv))
    have hf : ∀ r, f r = v * r * v⁻¹ := fun r => by simp [f, ConjAct.units_smul_def]
    have fω : f ω = ω := by rw [hf, ← hc, mul_inv_cancel_right₀ hv]
    rw [← hf]
    refine (Subring.closure_le (t := (frozenRing ω y).comap f)).2 ?_ hr
    rintro g (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩) <;>
      simp only [SetLike.mem_coe, Subring.mem_comap, map_inv₀, fω]
    · exact G _ (by simp)
    · exact G _ (by simp)
    all_goals obtain ⟨c, e⟩ := hh i
    · rw [hf, e]; exact mul_mem (ωz c) (G _ (by simp))
    · rw [hf, e, mul_inv_rev, ← zpow_neg]; exact mul_mem (G _ (by simp)) (ωz _)
  have H : ∀ i, (∃ c : ℤ, u * y i * u⁻¹ = ω ^ c * y i) ∧
      ∃ c : ℤ, u⁻¹ * y i * u⁻¹⁻¹ = ω ^ c * y i := fun i => by
    obtain ⟨c, e⟩ := h i
    refine ⟨⟨c, by rw [e, ← mul_assoc, mul_inv_cancel_right₀ hu]⟩, -c, ?_⟩
    rw [inv_inv, zpow_neg, eq_inv_mul_iff_mul_eq₀ (zpow_ne_zero c hω), mul_assoc u⁻¹, ← mul_assoc,
      Commute.zpow_left₀ (hc u⁻¹) c, mul_assoc, ← e, inv_mul_cancel_left₀ hu]
  exact fun r hr => ⟨gen u hu (fun i => (H i).1) r hr,
    by simpa using gen u⁻¹ (inv_ne_zero hu) (fun i => (H i).2) r hr⟩

lemma le_sp {R : Subring K} {u : K} (hu : u ≠ 0) (I : AddSubmonoid ℤ) {S : Set K}
    (hS : ∀ g ∈ S, g ∈ Nrm R ∧ ∃ i ∈ I, u ^ i = g) (f : K)
    (hf : f ∈ Subring.closure ((R : Set K) ∪ S)) :
    f ∈ Submodule.span R ((fun k : ℤ => u ^ k) '' I) := by
  refine (AddSubgroup.closure_le (Submodule.span R _).toAddSubgroup).2 (fun m hm => ?_)
    (Subring.mem_closure_iff.1 hf)
  obtain ⟨r, hr, k, hk, rfl⟩ : ∃ r ∈ R, ∃ k ∈ I, r * u ^ k = m := by
    induction hm using Submonoid.closure_induction_left with
    | one => exact ⟨1, one_mem _, 0, zero_mem _, by simp⟩
    | mul_left g hg m _ ih =>
      obtain ⟨r, hr, k, hk, rfl⟩ := ih
      rcases hg with hg | hg
      · exact ⟨g * r, mul_mem hg hr, k, hk, mul_assoc _ _ _⟩
      · obtain ⟨ng, i, hi, rfl⟩ := hS g hg
        exact ⟨_, (ng r hr).1, i + k, add_mem hi hk,
          by simp [zpow_add₀ hu, mul_assoc, zpow_ne_zero _ hu]⟩
  exact Submodule.smul_mem _ (⟨r, hr⟩ : R) (Submodule.subset_span ⟨k, hk, rfl⟩)

/-- the expansions of one element in the powers of `x` and of `w` agree term by term -/
lemma key {R : Subring K} {x w : K} (hx : x ≠ 0) (hw : w ≠ 0) (nx : x ∈ Nrm R) (nw : w ∈ Nrm R)
    (hwx : w⁻¹ * x ∈ R) (hli : LinearIndependent R (fun k : ℤ => x ^ k)) (a b : ℤ →₀ R)
    (e : linearCombination R (fun k : ℤ => x ^ k) a = linearCombination R (fun k : ℤ => w ^ k) b)
    (i : ℤ) : (a i : K) * x ^ i = b i * w ^ i := by
  set N := ∑ j ∈ b.support, j.natAbs with hN
  have hE : ∀ m : ℕ, w⁻¹ ^ m * x ^ m ∈ R := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' w⁻¹, pow_succ x]
      simpa [mul_assoc, hx] using mul_mem hwx (nx _ ih).2
  set D := x ^ N * w⁻¹ ^ N with hD'
  have D0 : D ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (inv_ne_zero hw))
  have nD : D ∈ Nrm R := mul_mem (pow_mem nx _) (pow_mem (Nrm.inv nw) _)
  have hD : ∀ j : ℤ, j ≤ N → D * (w ^ j * x ^ (-j)) ∈ R := by
    intro j hj
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = N - m := ⟨(N - j).toNat, by omega⟩
    convert (pow_mem nx N _ (hE m)).1 using 1
    simp [D, zpow_sub₀, hx, hw, div_eq_mul_inv, mul_assoc]
  have DR : D ∈ R := by simpa using hD 0 (by omega)
  have hc : ∀ j, D * b j * (w ^ j * x ^ (-j)) ∈ R := by
    intro j
    by_cases hj : j ∈ b.support
    · have h1 : j.natAbs ≤ N := Finset.single_le_sum (f := Int.natAbs) (fun _ _ => Nat.zero_le _) hj
      simpa [mul_assoc, D0] using mul_mem (nD _ (b j).2).1 (hD j (by omega))
    · simp [notMem_support_iff.1 hj]
  have : (⟨D, DR⟩ : R) • a = onFinset b.support (fun j => ⟨_, hc j⟩)
      (fun j h => mem_support_iff.2 fun h0 => h (Subtype.ext (by simp [h0]))) := by
    apply hli
    rw [map_smul, e, linearCombination_apply, linearCombination_apply, onFinset_sum _ (by simp), sum,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by simp [Subring.smul_def, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hx)]
  have h : D * a i = D * (b i * (w ^ i * x ^ (-i))) := by
    rw [← mul_assoc D]; exact congrArg (fun c : ℤ →₀ R => (c i : K)) this
  simp [mul_left_cancel₀ D0 h, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hx)]

end Pf250925938

open Pf250925938 OMA.S_arxiv_2509_25938_c2 Finsupp in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_25938_c2.main := by
  intro K _ m s
  set R := frozenRing s.ω s.y with hR
  have nx : s.x ∈ Nrm R := nrm_of s.ω_ne s.ω_central s.x_ne s.x_comm
  have nP : s.P ∈ Nrm R := nrm_of s.ω_ne s.ω_central s.P_ne s.P_comm
  have hz0 : s.x' ≠ 0 := mul_ne_zero s.P_ne (inv_ne_zero s.x_ne)
  have nz : s.x' ∈ Nrm R := mul_mem nP (Nrm.inv nx)
  have hRA : ∀ S : Set K, R ≤ s.adjoin S := fun S r hr => Subring.subset_closure (.inl hr)
  have hSA : ∀ S : Set K, ∀ g ∈ S, g ∈ s.adjoin S := fun S g hg => Subring.subset_closure (.inr hg)
  have x'T : s.x' ∈ s.torus := mul_mem (hRA _ s.P_mem) (hSA _ _ (.inr rfl))
  have xT' : s.x ∈ s.torus' := by
    have h1 : s.x = s.x'⁻¹ * s.P := by simp [RankOneSeed.x', s.P_ne]
    rw [h1]; exact mul_mem (hSA _ _ (.inr rfl)) (hRA _ s.P_mem)
  have hle : s.adjoin {s.x, s.x'} ≤ s.upper := by
    refine Subring.closure_le.2 (Set.union_subset (fun r hr => ⟨hRA _ hr, hRA _ hr⟩) ?_)
    rintro g (rfl | rfl)
    · exact ⟨hSA _ _ (.inl rfl), xT'⟩
    · exact ⟨x'T, hSA _ _ (.inl rfl)⟩
  have Kx := key s.x_ne (inv_ne_zero hz0) nx (Nrm.inv nz)
    (by simpa [RankOneSeed.x', s.x_ne] using s.P_mem) s.indep
  refine ⟨le_antisymm ?_ hle, hle (hSA _ _ (.inr rfl)), fun h => ?_⟩
  · rintro f ⟨h1, h2⟩
    have g1 := le_sp s.x_ne ⊤ (S := {s.x, s.x⁻¹}) (by
      rintro g (rfl | rfl)
      exacts [⟨nx, 1, trivial, zpow_one _⟩, ⟨(Nrm.inv nx), -1, trivial, zpow_neg_one _⟩]) f h1
    have g2 := le_sp (inv_ne_zero hz0) ⊤ (S := {s.x', s.x'⁻¹}) (by
      rintro g (rfl | rfl)
      exacts [⟨nz, -1, trivial, by simp⟩, ⟨(Nrm.inv nz), 1, trivial, zpow_one _⟩]) f h2
    obtain ⟨a, -, ea⟩ := (mem_span_image_iff_linearCombination R).1 g1
    obtain ⟨b, -, rfl⟩ := (mem_span_image_iff_linearCombination R).1 g2
    refine sum_mem fun i _ => ?_
    show (b i : K) * s.x'⁻¹ ^ i ∈ s.adjoin {s.x, s.x'}
    obtain ⟨n, rfl | rfl⟩ := i.eq_nat_or_neg
    · rw [← Kx a b ea, zpow_natCast]
      exact mul_mem (hRA _ (a n).2) (pow_mem (hSA _ _ (.inl rfl)) n)
    · simpa using mul_mem (hRA _ (b (-n)).2) (pow_mem (hSA _ s.x' (.inr rfl)) n)
  · have g1 := le_sp s.x_ne (AddSubmonoid.nonneg ℤ) (S := {s.x})
      (fun g hg => ⟨hg ▸ nx, 1, by simp, by rw [zpow_one, hg]⟩) _ h
    obtain ⟨a, ha, ea⟩ := (mem_span_image_iff_linearCombination R).1 g1
    have := Kx a (single (-1) 1) (by simp [ea]) (-1)
    rw [(mem_supported' _ _).1 ha (-1) (by simp)] at this
    exact hz0 (by simpa using this.symm)
