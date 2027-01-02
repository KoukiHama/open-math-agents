-- corrects: mo-221804
import Mathlib

/-!
# Čech cohomology, Riemann–Roch, and Serre duality for line bundles `𝒪(d)` on `ℙ¹`

Source: https://mathoverflow.net/questions/221804
Credit: @yhay81

For a line bundle `𝒪(d)` (`d : ℤ`) on `ℙ¹_k` over an arbitrary field `k`, the standard two-chart
affine cover `U₀ = Spec k[t]`, `U₁ = Spec k[t⁻¹]` has Laurent overlap `U₀ ∩ U₁ = Spec k[t, t⁻¹]`
with sections `ℤ →₀ k`, chart submodules `chart0 = {a | ∀ i < 0, a i = 0}` and
`chart1 d = {b | ∀ i > d, b i = 0}`, global sections `H⁰(k, d) = chart0 ⊓ chart1 d`, and first
Čech cohomology `H¹(k, d) = (ℤ →₀ k) ⧸ (chart0 ⊔ chart1 d)`.

Whereas the parent statement `mo-221804` worked only over `ℂ` and stated only the splitting
criterion for a cocycle `c`, this corrected edition states for every field `k` and every `d : ℤ`:
1. Splitting criterion: `c ∈ chart0 k ⊔ chart1 k d ↔ ∀ i, d < i → i < 0 → c i = 0`.
2. `Module.finrank k (H0 k d) = (d + 1).toNat`.
3. `Module.finrank k (H1 k d) = (-d - 1).toNat`.
4. Riemann–Roch on `ℙ¹`: `(Module.finrank k (H0 k d) : ℤ) - (Module.finrank k (H1 k d) : ℤ) = d + 1`.
5. Serre duality on `ℙ¹`: `Module.finrank k (H1 k d) = Module.finrank k (H0 k (-d - 2))`.

Not covered: higher-rank vector bundles (Grothendieck's splitting theorem) or comparison with
derived-functor sheaf cohomology.
-/

namespace OMA.S_mo_221804_c2

/-- Sections of `𝒪(d)` on the chart `U₀ = Spec k[t]`, embedded in `k[t, t⁻¹] ≃ (ℤ →₀ k)`. -/
def chart0 (k : Type*) [Field k] : Submodule k (ℤ →₀ k) where
  carrier := {a | ∀ i : ℤ, i < 0 → a i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha i hi => by simp [ha i hi]

/-- Sections of `𝒪(d)` on the chart `U₁ = Spec k[t⁻¹]`, embedded in `k[t, t⁻¹] ≃ (ℤ →₀ k)`. -/
def chart1 (k : Type*) [Field k] (d : ℤ) : Submodule k (ℤ →₀ k) where
  carrier := {b | ∀ i : ℤ, d < i → b i = 0}
  add_mem' := fun ha hb i hi => by simp [ha i hi, hb i hi]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ ha i hi => by simp [ha i hi]

/-- Global sections `H⁰(ℙ¹_k, 𝒪(d)) = chart0 ⊓ chart1 d`. -/
noncomputable abbrev H0 (k : Type*) [Field k] (d : ℤ) : Submodule k (ℤ →₀ k) :=
  chart0 k ⊓ chart1 k d

/-- First Čech cohomology `H¹(ℙ¹_k, 𝒪(d)) = (ℤ →₀ k) ⧸ (chart0 ⊔ chart1 d)`. -/
abbrev H1 (k : Type*) [Field k] (d : ℤ) : Type _ :=
  (ℤ →₀ k) ⧸ (chart0 k ⊔ chart1 k d)

theorem main :
    ∀ (k : Type*) [Field k] (d : ℤ),
      (∀ c : ℤ →₀ k, c ∈ chart0 k ⊔ chart1 k d ↔ ∀ i : ℤ, d < i → i < 0 → c i = 0) ∧
      Module.finrank k (H0 k d) = (d + 1).toNat ∧
      Module.finrank k (H1 k d) = (-d - 1).toNat ∧
      (Module.finrank k (H0 k d) : ℤ) - (Module.finrank k (H1 k d) : ℤ) = d + 1 ∧
      Module.finrank k (H1 k d) = Module.finrank k (H0 k (-d - 2)) := by
  sorry

end OMA.S_mo_221804_c2
