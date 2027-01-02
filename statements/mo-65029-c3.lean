-- corrects: mo-65029-c2
import Mathlib

/-!
# Exceptional Set in Egoroff's Theorem

Source: https://mathoverflow.net/questions/65029

The earlier edition `mo-65029-c2` only analyzes one concrete sequence `1 / (1 + n * x)` on `[0, 1]`
with the zero representative and omits general closed intervals, general sequences of smooth
functions, `L¹` limit functions, Lebesgue measure, the choice of almost-everywhere representative,
the explicit Egoroff sets `E_ε`, and any general classification of when `⋂_{ε > 0} E_ε` is a union
of isolated points.

Let `I = [a, b]` with `a < b`, let `(f_n)` be a sequence of smooth (`C^∞`) functions on `ℝ`, and
let `f₀ ∈ L¹(I)` be a limit function with `f_n → f₀` almost everywhere on `I` with respect to
Lebesgue measure. We classify the exceptional sets in full generality across all representatives `g`
agreeing almost everywhere with `f₀` on `I`:

1. Every closed exceptional set `E ⊆ I` off which `f_n → g` uniformly contains the closed set
   `nonUniformSet I f` of points lacking a neighborhood in `I` on which `(f_n)` is uniformly
   Cauchy. Arbitrarily small nested closed exceptional sets exist for some representative `g` if
   and only if `volume (nonUniformSet I f) = 0`.
2. For `x₀ ∈ I`, there exist a representative `g` and nested closed intervals
   `E_ε = [a_ε, b_ε] ⊆ I` of Lebesgue measure `< ε` off which `f_n → g` uniformly with
   `⋂_{ε > 0} E_ε = {x₀}` if and only if `nonUniformSet I f ⊆ {x₀}`.
3. Closed exceptional sets `E_ε` of measure `< ε` with discrete intersection `⋂_{ε > 0} E_ε` exist
   for some representative `g` if and only if `nonUniformSet I f` is finite, which is also
   equivalent to the existence of a representative `g` and a valid Egoroff choice `n(k, ε)` such
   that `⋂_{ε > 0} closure (E_ε)` is a union of isolated points.
4. For the literal unclosed Egoroff sets `E_ε = ⋃_k ⋃_{i ≥ n(k, ε)} {x ∈ I | 1/(k+1) ≤ |f_i x - g x|}`
   forming a nested family (`E_{ε₁} ⊆ E_{ε₂}` for `0 < ε₁ ≤ ε₂`), there exist a representative `g`
   and a valid Egoroff choice `n(k, ε)` with `⋂_{ε > 0} E_ε` a union of isolated points if and only
   if the pointwise divergence set `divergenceSet I f` is a union of isolated points and there is
   no nonempty closed subset `P ⊆ I` without isolated points on which `(f_n)` fails to be uniformly
   Cauchy on every nonempty relatively open subset `U ∩ P`.
5. Showing that neither discreteness nor small closed exceptional sets hold in general (as in
   Oxtoby, GTM 2, p. 38), there exists a sequence of smooth functions `(f_n)` converging almost
   everywhere on `[0, 1]` to `0 ∈ L¹([0, 1])` such that `nonUniformSet [0, 1] f = [0, 1]`, so for
   every representative `g =ᵃᵉ 0` and every exceptional set `E ⊆ [0, 1]` off which `f_n → g`
   uniformly, `[0, 1] \ E` is nowhere dense.
-/

namespace OMA.S_mo_65029_c3

open Filter MeasureTheory Set Topology

/-- The `k`-th tail set `⋃_{i ≥ N} {x ∈ I | 1 / (k + 1) ≤ |f_i(x) - g(x)|}` in Egoroff's proof. -/
def tailSet (I : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (k N : ℕ) : Set ℝ :=
  ⋃ i ≥ N, {x ∈ I | 1 / ((k : ℝ) + 1) ≤ |f i x - g x|}

/-- Valid index selection `n(k, ε)` in Egoroff's proof, requiring the `k`-th tail set to have
Lebesgue measure strictly less than `ε / 2^(k + 1)`. -/
def IsValidEgoroffChoice (I : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (n : ℕ → ℝ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k : ℕ,
    volume (tailSet I f g k (n k ε)) < ENNReal.ofReal (ε / 2 ^ (k + 1))

/-- The explicit Egoroff exceptional set `E_ε` associated to a representative `g` and index
choice `n(k, ε)`. -/
def egoroffSet (I : Set ℝ) (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (n : ℕ → ℝ → ℕ) (ε : ℝ) : Set ℝ :=
  ⋃ k : ℕ, tailSet I f g k (n k ε)

/-- The set of points in `I` that admit no open neighborhood on which `(f_n)` is uniformly
Cauchy on `I`. -/
def nonUniformSet (I : Set ℝ) (f : ℕ → ℝ → ℝ) : Set ℝ :=
  {x ∈ I | ∀ U : Set ℝ, IsOpen U → x ∈ U → ¬ UniformCauchySeqOn f atTop (I ∩ U)}

/-- The set of points in `I` at which the sequence `(f_n(x))` fails to converge in `ℝ`. -/
def divergenceSet (I : Set ℝ) (f : ℕ → ℝ → ℝ) : Set ℝ :=
  {x ∈ I | ¬ ∃ L : ℝ, Tendsto (fun n => f n x) atTop (nhds L)}

/-- A subset `S ⊆ ℝ` is a union of isolated points if every point of `S` is isolated in `S`. -/
def IsUnionOfIsolatedPoints (S : Set ℝ) : Prop :=
  ∀ x ∈ S, ∃ U : Set ℝ, IsOpen U ∧ U ∩ S = {x}

theorem main :
    (∀ (a b : ℝ) (_hab : a < b) (f : ℕ → ℝ → ℝ) (f₀ : ℝ → ℝ),
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) →
      IntegrableOn f₀ (Set.Icc a b) volume →
      (∀ᵐ x ∂(volume.restrict (Set.Icc a b)), Tendsto (fun n => f n x) atTop (nhds (f₀ x))) →
      let I := Set.Icc a b
      (∀ g, g =ᵐ[volume.restrict I] f₀ →
        ∀ E ⊆ I, IsClosed E → TendstoUniformlyOn f g atTop (I \ E) →
          nonUniformSet I f ⊆ E) ∧
      (volume (nonUniformSet I f) = 0 ↔
        ∃ g, g =ᵐ[volume.restrict I] f₀ ∧
        ∃ E : ℝ → Set ℝ,
          (∀ ε > 0, E ε ⊆ I ∧ IsClosed (E ε) ∧ volume (E ε) < ENNReal.ofReal ε ∧
            TendstoUniformlyOn f g atTop (I \ E ε)) ∧
          (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → E ε₁ ⊆ E ε₂)) ∧
      (∀ x₀ ∈ I,
        nonUniformSet I f ⊆ {x₀} ↔
        ∃ g, g =ᵐ[volume.restrict I] f₀ ∧
        ∃ a' b' : ℝ → ℝ,
          (∀ ε > 0, a ≤ a' ε ∧ a' ε ≤ b' ε ∧ b' ε ≤ b ∧
            volume (Set.Icc (a' ε) (b' ε)) < ENNReal.ofReal ε ∧
            TendstoUniformlyOn f g atTop (I \ Set.Icc (a' ε) (b' ε))) ∧
          (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ →
            Set.Icc (a' ε₁) (b' ε₁) ⊆ Set.Icc (a' ε₂) (b' ε₂)) ∧
          (⋂ (ε : ℝ) (_ : 0 < ε), Set.Icc (a' ε) (b' ε)) = {x₀}) ∧
      ((nonUniformSet I f).Finite ↔
        ∃ g, g =ᵐ[volume.restrict I] f₀ ∧
        ∃ E : ℝ → Set ℝ,
          (∀ ε > 0, E ε ⊆ I ∧ IsClosed (E ε) ∧ volume (E ε) < ENNReal.ofReal ε ∧
            TendstoUniformlyOn f g atTop (I \ E ε)) ∧
          IsUnionOfIsolatedPoints (⋂ (ε : ℝ) (_ : 0 < ε), E ε)) ∧
      ((nonUniformSet I f).Finite ↔
        ∃ g, g =ᵐ[volume.restrict I] f₀ ∧
        ∃ n, IsValidEgoroffChoice I f g n ∧
          IsUnionOfIsolatedPoints (⋂ (ε : ℝ) (_ : 0 < ε), closure (egoroffSet I f g n ε))) ∧
      ((IsUnionOfIsolatedPoints (divergenceSet I f) ∧
        ¬ ∃ P ⊆ I, IsClosed P ∧ P.Nonempty ∧
          (∀ x ∈ P, ¬ ∃ U, IsOpen U ∧ U ∩ P = {x}) ∧
          ∀ U, IsOpen U → (U ∩ P).Nonempty → ¬ UniformCauchySeqOn f atTop (U ∩ P)) ↔
        ∃ g, g =ᵐ[volume.restrict I] f₀ ∧
        ∃ n, IsValidEgoroffChoice I f g n ∧
          (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → egoroffSet I f g n ε₁ ⊆ egoroffSet I f g n ε₂) ∧
          IsUnionOfIsolatedPoints (⋂ (ε : ℝ) (_ : 0 < ε), egoroffSet I f g n ε))) ∧
    (∃ f : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (f n)) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        Tendsto (fun n => f n x) atTop (nhds (0 : ℝ))) ∧
      nonUniformSet (Set.Icc (0 : ℝ) 1) f = Set.Icc (0 : ℝ) 1 ∧
      ∀ g, g =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] (fun _ => (0 : ℝ)) →
        ∀ E ⊆ Set.Icc (0 : ℝ) 1,
          TendstoUniformlyOn f g atTop (Set.Icc (0 : ℝ) 1 \ E) →
            interior (closure (Set.Icc (0 : ℝ) 1 \ E)) = ∅) := by
  sorry

end OMA.S_mo_65029_c3
