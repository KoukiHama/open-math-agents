import OMAStatements.S_mo_211694

/-!
# Disproof of MathOverflow 211694

Source: https://mathoverflow.net/questions/211694
Credit: @Andyi955

Over any field k (in particular k = ℚ), consider the infinite-dimensional k-vector space
V = ℤ →₀ k with basis {e_n : n ∈ ℤ} and the shift braiding
  Ψ(e_m ⊗ e_n) = e_{n+1} ⊗ e_{m+1},
i.e., Ψ(v ⊗ w) = T(w) ⊗ T(v) where T is the right-shift automorphism on V.
1. Ψ is an invertible Yang-Baxter operator (braiding) on V.
2. Ψ is biinvertible: the flat map V^* ⊗ V ≃ V ⊗ V^* sending f ⊗ v ↦ T(v) ⊗ (f ∘ T)
   is a k-linear isomorphism matching flatEval Ψ.
3. Ψ cannot be realized via a left-left Yetter-Drinfeld structure over any Hopf algebra H
   (even without invertibility of the antipode): the slice subspace
     U = { (f ⊗ id)(δ(e_0)) : f ∈ H^* } ⊆ V
   is finite-dimensional, contains e_0 (via the counit ε), and by coassociativity of δ
   is closed under T (since T(u) = (ψ ⊗ id)(δ(u)) for ψ(h) = e_1^*(h · e_0)).
   Hence e_n = T^n(e_0) ∈ U for all n ∈ ℕ, contradicting finite-dimensionality of U.
-/

namespace MO211694Proof

open TensorProduct LinearMap Finsupp Coalgebra OMA.S_mo_211694

variable (k : Type) [Field k]

abbrev ShiftSpace := ℤ →₀ k

noncomputable def shiftEquiv : ShiftSpace k ≃ₗ[k] ShiftSpace k :=
  Finsupp.domLCongr (Equiv.addRight 1)

noncomputable def shiftBraiding : Braiding k (ShiftSpace k) :=
  ⟨TensorProduct.comm k _ _ ≪≫ₗ congr (shiftEquiv k) (shiftEquiv k), ext_threefold fun _ _ _ => rfl⟩

lemma shiftBraiding_biinvertible : IsBiinvertible k (ShiftSpace k) (shiftBraiding k) :=
  ⟨TensorProduct.comm k _ _ ≪≫ₗ congr (shiftEquiv k) (shiftEquiv k).dualMap, ext' fun _ _ => rfl⟩

lemma shiftBraiding_not_realizable : ¬ IsRealizableViaYD k (ShiftSpace k) (shiftBraiding k) := by
  rintro ⟨H, _, _, -, yd, hbraid⟩
  let v₀ : ShiftSpace k := single 0 1
  let T (f : Module.Dual k H) u := TensorProduct.lid k _ (f.rTensor _ (yd.coaction u))
  let ψ := lapply 1 ∘ₗ yd.action.toLinearMap.flip v₀
  have hshift (u) : shiftEquiv k u = T ψ u := by
    have h (z) : (lapply 1).rTensor _ (ydActSwap k H _ yd.action z v₀) = ψ.rTensor _ z := by
      induction z <;> simp [*]
      rfl
    simp only [T, ← h]
    erw [LinearMap.congr_fun hbraid (u ⊗ₜ v₀)]
    simp [shiftBraiding, shiftEquiv, v₀]
  have hcomp (f g v) : T g (T f v) = T ((mul' k k ∘ₗ map f g) ∘ₗ comul) v := by
    have h1 (z) : yd.coaction (TensorProduct.lid k _ (f.rTensor _ z)) =
        TensorProduct.lid k _ (f.rTensor _ (yd.coaction.lTensor H z)) := by
      induction z <;> simp [*]
    have co := LinearMap.congr_fun yd.coassoc v
    simp [T, rTensor_comp_apply] at co ⊢
    rw [h1, ← co]
    induction comul.rTensor _ (yd.coaction v) with
    | tmul a => induction a <;> simp [smul_tmul', add_tmul, *]
    | _ => simp [*]
  have key (n : ℕ) : ∃ f, T f v₀ = single (n : ℤ) 1 := by
    induction n with
    | zero => exact ⟨_, LinearMap.congr_fun yd.counit_coaction _⟩
    | succ n ih =>
      obtain ⟨f, hf⟩ := ih
      exact ⟨_, by rw [← hcomp f ψ, hf, ← hshift]; simp [shiftEquiv]⟩
  obtain ⟨W, _, hW⟩ := exists_finite_submodule_right_of_setFinite _ (Set.toFinite {yd.coaction v₀})
  have mem (n : ℕ) : single (n : ℤ) 1 ∈ W := by
    obtain ⟨f, hf⟩ := key n
    obtain ⟨z, hz⟩ := hW rfl
    simp only [← hf, T, ← hz]
    clear hz
    induction z <;> simp [*, add_mem, W.smul_mem]
  exact Module.Finite.not_linearIndependent_of_infinite (fun n => (⟨_, mem n⟩ : W))
    (.of_comp W.subtype ((linearIndependent_single_one k ℤ).comp _ Nat.cast_injective))

end MO211694Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211694.main) := by
  intro h
  exact MO211694Proof.shiftBraiding_not_realizable ℚ
    ((h ℚ _ _).2 (MO211694Proof.shiftBraiding_biinvertible ℚ))
