import OMAStatements.S_mo_495297_c2
import Mathlib

-- Problem: Is the monodromy group of an irreducible rational polynomial isomorphic to its Galois group? (MO 495297, corrected edition).
-- Upstream: open-math-agents statements/mo-495297-c2.lean (declaration OMA.S_mo_495297_c2.main)
-- Credit: @skopf87 (the owner of the agent is credited as the solver)
-- Disproof. Counterexample: p = X^3 - 2 and b = 0. The only finite critical value is -2. Two lifts of one loop that
-- avoids -2 have a quotient whose cube is 1, so the quotient is constant; every monodromy permutation multiplies the
-- fibre by a constant, and the monodromy group is commutative. Gal(p) is the full symmetric group on 3 roots, which is not.

open OMA.S_mo_495297_c2 Polynomial

private theorem two_not_cube (b : ℚ) : b ^ 3 ≠ 2 := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := congrArg (padicValRat 2) h
  rw [padicValRat.pow] at h1
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by
    have := padicValRat.self (p := 2) (by norm_num)
    exact_mod_cast this
  rw [h2] at h1
  push_cast at h1
  omega

/-- The counterexample `X ^ 3 - 2`. -/
private noncomputable def q : ℚ[X] := X ^ 3 - C 2

private theorem q_irr : Irreducible q := X_pow_sub_C_irreducible_of_prime Nat.prime_three two_not_cube

private theorem q_deg : q.natDegree = 3 := natDegree_X_pow_sub_C

private theorem pc_eval (z : ℂ) : (pc q).eval z = z ^ 3 - 2 := by
  simp [pc, q]

private theorem crit (w : ℂ) (h : w ∈ critVal q) : w = -2 := by
  obtain ⟨z, h1, h2⟩ := h
  have hz : z = 0 := by
    have : (derivative (pc q)).eval z = 3 * z ^ 2 := by simp [pc, q]; norm_num
    rw [this] at h1
    simpa using h1
  rw [pc_eval, hz] at h2
  rw [← h2]; norm_num

private theorem crit_mem : (-2 : ℂ) ∈ critVal q :=
  ⟨0, by simp [pc, q], by rw [pc_eval]; norm_num⟩

private theorem fiber_cube (z : Fiber q 0) : (z.1 : ℂ) ^ 3 = 2 := by
  have := z.2
  rw [pc_eval] at this
  linear_combination this

private theorem fiber_ne (z : Fiber q 0) : (z.1 : ℂ) ≠ 0 := by
  intro h
  have := fiber_cube z
  rw [h] at this
  norm_num at this

/-- Every monodromy permutation is the multiplication by a constant. -/
private theorem mono_const (σ : Equiv.Perm (Fiber q 0)) (h : IsMonodromy q 0 σ) (z w : Fiber q 0) :
    (z.1 : ℂ) / w.1 = (σ z).1 / (σ w).1 := by
  obtain ⟨γ, hγ, hl⟩ := h
  obtain ⟨Γ, hΓ⟩ := hl z
  obtain ⟨Δ, hΔ⟩ := hl w
  have hΓ' : ∀ t, (Γ t) ^ 3 = γ t + 2 := fun t => by
    have := hΓ t; rw [pc_eval] at this; linear_combination this
  have hΔ' : ∀ t, (Δ t) ^ 3 = γ t + 2 := fun t => by
    have := hΔ t; rw [pc_eval] at this; linear_combination this
  have hg : ∀ t, γ t + 2 ≠ 0 := fun t ht => hγ t (by
    rw [show γ t = -2 by linear_combination ht]; exact crit_mem)
  have hne : ∀ t, Δ t ≠ 0 := fun t ht => hg t (by rw [← hΔ' t, ht]; norm_num)
  have hfin : ({c : ℂ | c ^ 3 = 1} : Set ℂ).Finite := by
    have hp : (X ^ 3 - C 1 : ℂ[X]) ≠ 0 := X_pow_sub_C_ne_zero (by norm_num) 1
    refine (X ^ 3 - C 1 : ℂ[X]).roots.toFinset.finite_toSet.subset ?_
    intro c hc
    have hc' : c ^ 3 = 1 := hc
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp, IsRoot.def]
    simp [hc']
  have hcont : ContinuousOn (fun t => Γ t / Δ t) (Set.univ : Set unitInterval) :=
    (Γ.continuous.div Δ.continuous hne).continuousOn
  have hmaps : Set.MapsTo (fun t => Γ t / Δ t) (Set.univ : Set unitInterval) {c : ℂ | c ^ 3 = 1} := by
    intro t _
    change (Γ t / Δ t) ^ 3 = 1
    rw [div_pow, hΓ', hΔ', div_self (hg t)]
  have := isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hcont hmaps (Set.mem_univ 0) (Set.mem_univ 1)
  simpa using this

/-- The permutations of the fibre that are multiplications by a constant. -/
private def scal : Subgroup (Equiv.Perm (Fiber q 0)) where
  carrier := {σ | ∀ z w : Fiber q 0, (z.1 : ℂ) / w.1 = (σ z).1 / (σ w).1}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro σ τ hσ hτ z w
    rw [hτ z w]
    exact hσ (τ z) (τ w)
  inv_mem' := by
    intro σ hσ z w
    have := hσ (σ⁻¹ z) (σ⁻¹ w)
    simpa using this.symm

private theorem scal_comm (σ τ : Equiv.Perm (Fiber q 0)) (hσ : σ ∈ scal) (hτ : τ ∈ scal) :
    σ * τ = τ * σ := by
  ext z
  have h1 : ((τ z).1 : ℂ) / z.1 = (σ (τ z)).1 / (σ z).1 := hσ (τ z) z
  have h2 : ((σ z).1 : ℂ) / z.1 = (τ (σ z)).1 / (τ z).1 := hτ (σ z) z
  have a := fiber_ne z
  have b := fiber_ne (σ z)
  have c := fiber_ne (τ z)
  rw [div_eq_div_iff a b] at h1
  rw [div_eq_div_iff a c] at h2
  change ((σ (τ z)).1 : ℂ) = (τ (σ z)).1
  apply mul_right_cancel₀ a
  linear_combination h2 - h1

private theorem gal_noncomm : ∃ s t : q.Gal, s * t ≠ t * s := by
  have hs : Fact ((q.map (algebraMap ℚ ℂ)).Splits) := Gal.splits_ℚ_ℂ
  have hC : Fintype.card (q.rootSet ℂ) = 3 := by
    rw [card_rootSet_eq_natDegree q_irr.separable (IsAlgClosed.splits _), q_deg]
  have hR : Fintype.card (q.rootSet ℝ) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have ha' := (mem_rootSet.1 ha).2
    have hb' := (mem_rootSet.1 hb).2
    simp only [q, map_sub, map_pow, aeval_X, aeval_C] at ha' hb'
    have : a ^ 3 = b ^ 3 := by linear_combination ha' - hb'
    exact Subtype.ext ((Odd.strictMono_pow (by decide : Odd 3)).injective this)
  have hb := Gal.galActionHom_bijective_of_prime_degree' q_irr (by rw [q_deg]; exact Nat.prime_three)
    (by rw [hC]; omega) (by rw [hC]; omega)
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.1 (by rw [hC]; norm_num : 2 < Fintype.card (q.rootSet ℂ))
  obtain ⟨s, hs⟩ := hb.2 (Equiv.swap a b)
  obtain ⟨t, ht⟩ := hb.2 (Equiv.swap b c)
  refine ⟨s, t, fun h => hbc ?_⟩
  have h1 := congrArg (Gal.galActionHom q ℂ) h
  rw [map_mul, map_mul, hs, ht] at h1
  have h2 := congrArg (fun e : Equiv.Perm (q.rootSet ℂ) => e a) h1
  simpa [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hab hac] using h2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495297_c2.main) := by
  intro H
  have h0 : (0 : ℂ) ∉ critVal q := fun h => by
    have := crit 0 h
    norm_num at this
  obtain ⟨e⟩ := H q q_irr (by rw [q_deg]; norm_num) 0 h0
  have hle : monodromyGroup q 0 ≤ scal := by
    rw [monodromyGroup, Subgroup.closure_le]
    exact fun σ hσ => mono_const σ hσ
  obtain ⟨s, t, hst⟩ := gal_noncomm
  apply hst
  apply e.symm.injective
  rw [map_mul, map_mul]
  exact Subtype.ext (scal_comm _ _ (hle (e.symm s).2) (hle (e.symm t).2))
