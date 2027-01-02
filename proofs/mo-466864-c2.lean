import OMAStatements.S_mo_466864_c2

open OMA.S_mo_466864_c2
open scoped BigOperators

private theorem pack_injective {G A : Type} [Group G]
    (f : A → {x : G × G // Commute x.1 x.2})
    (h : ∀ a b, (simConj G).r (f a) (f b) → a = b) :
    Function.Injective (fun a => Quotient.mk (simConj G) (f a)) :=
  fun a b hab => h a b (Quotient.exact hab)

private theorem conj_center {G : Type} [Group G] (z : Subgroup.center G)
    (k : G) : k * (z : G) * k⁻¹ = z := by
  rw [Subgroup.mem_center_iff.mp z.property k, mul_inv_cancel_right]

private theorem pow_eq_fin {G : Type} [Group G] {g : G}
    {i j : Fin (orderOf g)} (h : g ^ i.val = g ^ j.val) : i = j := by
  apply Fin.ext
  have hc := (pow_eq_pow_iff_modEq).mp h
  change i.val % orderOf g = j.val % orderOf g at hc
  exact (Nat.mod_eq_of_lt i.isLt).symm.trans (hc.trans (Nat.mod_eq_of_lt j.isLt))

private theorem card_bound {G A : Type} [Group G] [Finite G] [Fintype A]
    (f : A → {x : G × G // Commute x.1 x.2})
    (h : ∀ a b, (simConj G).r (f a) (f b) → a = b) :
    Fintype.card A ≤ rank G := by
  classical
  letI := Fintype.ofFinite (Quotient (simConj G))
  rw [rank, Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_injective _ (pack_injective f h)

theorem OMA.solution : type_of% @OMA.S_mo_466864_c2.main := by
  classical
  intro G _ _
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (Subgroup.center G)
  constructor
  · intro R hR
    let N := R.filter (fun g => g ∉ Subgroup.center G)
    let A := (Subgroup.center G × ↥R) ⊕ (Σ g : ↥N, Fin (orderOf (g : G)))
    let f : A → {x : G × G // Commute x.1 x.2}
      | .inl (z, g) => ⟨(z, g), (Subgroup.mem_center_iff.mp z.property g).symm⟩
      | .inr ⟨g, i⟩ => ⟨(g, (g : G) ^ i.val), (Commute.refl (g : G)).pow_right _⟩
    have rep (g h : ↥R) (hc : IsConj (g : G) h) : g = h := by
      obtain ⟨a, _, ha⟩ := hR g
      exact Subtype.ext ((ha g ⟨g.property, IsConj.refl (g : G)⟩).trans
        (ha h ⟨h.property, hc⟩).symm)
    have inj : ∀ a b, (simConj G).r (f a) (f b) → a = b := by
      rintro (⟨z, g⟩ | ⟨g, i⟩) (⟨w, h⟩ | ⟨h, j⟩) ⟨k, h₁, h₂⟩
      · change k * (z : G) * k⁻¹ = w at h₁
        change k * (g : G) * k⁻¹ = h at h₂
        rw [conj_center] at h₁
        have hz : z = w := Subtype.ext h₁
        have hg : g = h := rep g h (isConj_iff.mpr ⟨k, h₂⟩)
        subst w
        subst h
        rfl
      · change k * (z : G) * k⁻¹ = h at h₁
        rw [conj_center] at h₁
        exact ((Finset.mem_filter.mp h.property).2 (h₁ ▸ z.property)).elim
      · change k * (g : G) * k⁻¹ = w at h₁
        have eq : (g : G) = w := by
          calc
            (g : G) = k⁻¹ * (k * (g : G) * k⁻¹) * k := by group
            _ = w := by rw [h₁]; simpa using conj_center w k⁻¹
        exact ((Finset.mem_filter.mp g.property).2 (eq.symm ▸ w.property)).elim
      · change k * (g : G) * k⁻¹ = h at h₁
        change k * ((g : G) ^ i.val) * k⁻¹ = (h : G) ^ j.val at h₂
        have hc : IsConj (g : G) (h : G) :=
          isConj_iff.mpr ⟨k, h₁⟩
        have eq : g = h := Subtype.ext (congrArg (fun x : ↥R => (x : G)) (rep
          ⟨g, (Finset.mem_filter.mp g.property).1⟩
          ⟨h, (Finset.mem_filter.mp h.property).1⟩ hc))
        subst h
        have hpow := congrArg (· ^ i.val) h₁
        rw [conj_pow] at hpow
        have hij : i = j := pow_eq_fin (hpow.symm.trans h₂)
        subst j
        rfl
    have bound := card_bound f inj
    change Fintype.card A ≤ rank G at bound
    have sum_eq :
        (∑ᶠ g ∈ {g : G | g ∈ R ∧ g ∉ Subgroup.center G}, orderOf g) =
          ∑ g ∈ N, orderOf g := by
      have hN : (N : Set G) = {g : G | g ∈ R ∧ g ∉ Subgroup.center G} := by
        ext g
        simp [N]
      rw [← hN]
      exact finsum_mem_finset_eq_sum (fun g : G => orderOf g) N
    rw [sum_eq, Nat.card_eq_fintype_card, ← Finset.sum_attach N]
    simpa [A, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma] using bound
  · intro p hp hd
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    have hg₁ : g ≠ 1 := by
      intro h
      apply hp.ne_one
      simpa [h] using hg.symm
    let A := Fin (orderOf g) ⊕ Unit
    let f : A → {x : G × G // Commute x.1 x.2}
      | .inl i => ⟨(g, g ^ i.val), (Commute.refl g).pow_right _⟩
      | .inr _ => ⟨(1, 1), Commute.refl 1⟩
    have inj : ∀ a b, (simConj G).r (f a) (f b) → a = b := by
      rintro (i | ⟨⟩) (j | ⟨⟩) ⟨k, h₁, h₂⟩
      · change k * g * k⁻¹ = g at h₁
        change k * g ^ i.val * k⁻¹ = g ^ j.val at h₂
        have hpow := congrArg (· ^ i.val) h₁
        rw [conj_pow] at hpow
        exact congrArg Sum.inl (pow_eq_fin (hpow.symm.trans h₂))
      · change k * g * k⁻¹ = 1 at h₁
        refine (hg₁ ?_).elim
        calc
          g = k⁻¹ * (k * g * k⁻¹) * k := by group
          _ = 1 := by rw [h₁]; simp
      · change k * 1 * k⁻¹ = g at h₁
        exact (hg₁ (by simpa using h₁.symm)).elim
      · rfl
    have bound := card_bound f inj
    change Fintype.card A ≤ rank G at bound
    simpa [A, Fintype.card_sum, hg, Nat.succ_le_iff] using bound
