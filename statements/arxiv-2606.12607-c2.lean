-- corrects: arxiv-2606.12607
import Mathlib

/-!
Compatibility of Higher-Order Slow-Manifold Reduction and Continuum Limits in Adaptive Networks
(Christian Kuehn, Fergal Murphy, Jan-Eric Sulzbach), https://arxiv.org/abs/2606.12607

The question: for `θ_i' = ω_i + (1/N) ∑_j a_ij Γ(θ_j - θ_i)`, `ε a_ij' = -a_ij + H(θ_i, θ_j)`, does the higher-order
structure produced by slow-manifold reduction survive the dense-graph limit `N → ∞`, and does the order of the two
operations matter? The paper answers this to first order in `ε`; its Conjecture 6.1 says that reduction and continuum
limit "commute to all orders in ε", as "a statement about the asymptotic ε-series".

Partial answer: the formal `ε`-series commute with the continuum limit at every order. Inserting `a = ∑ ε^k a_k(θ)` in the
invariance equation `ε Da(θ)[θ'] = -a + H` and comparing powers of `ε` gives `a_0 = H(θ x, θ y)` and
`a_{k+1}(θ) = -∑_{j ≤ k} Da_{k-j}(θ)[V_j(θ)]`, where `V_j(θ)` is the coefficient of `ε^j` in the reduced phase vector field
(`coef` and `field` below). `main`: let `Γ`, `H` be smooth with all derivatives bounded and `ω`, `θ` continuous on `[0, 1]`, and
sample them at the nodes `i/(N+1)` of a network with `N + 1` nodes. Then for every `k` the coefficients `a_k` and `V_k` of the
finite networks converge, uniformly over the nodes, to those of the continuum equation as `N → ∞`.

What is not covered: that the exact (Lyapunov-Perron) slow manifolds have these series as asymptotic expansions, hence the
`O(ε^{k+1})` remainder in Conjecture 6.1 (the paper proves it for `k = 1`); data that are only in `L^∞`; and whether the
coefficients beyond the first are genuinely nonpairwise. We did not check whether this is in the literature.
Model: one recursion is used for both systems, with label set `Fin (N+1)` and the arithmetic mean, or label set `[0, 1]` and the
Lebesgue integral; `Da(θ)[V]` is the derivative at `s = 0` of `a(θ + sV)` at each pair of labels. Phases are real lifts, and
periodicity of `Γ`, `H` is not needed. The parent compared exact slow-manifold selections, not this expansion.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2606_12607_c2

open scoped unitInterval

/-- The coefficient `a_k(θ)(x, y)` of `ε^k` in the formal slow manifold `a = ∑ ε^k a_k(θ)` of
`θ' = ω + avg_y a(x, y) Γ(θ y - θ x)`, `ε a' = -a + H(θ x, θ y)`, for labels in `X` and the averaging `avg`. -/
noncomputable def coef {X : Type} (avg : (X → ℝ) → ℝ) (Γ : ℝ → ℝ) (H : ℝ × ℝ → ℝ) (ω : X → ℝ) :
    ℕ → (X → ℝ) → X → X → ℝ
  | 0, θ, x, y => H (θ x, θ y)
  | k + 1, θ, x, y => -∑ j : Fin (k + 1), deriv (fun s : ℝ =>
      coef avg Γ H ω (k - j) (fun z => θ z + s * ((if (j : ℕ) = 0 then ω z else 0) +
        avg fun y' => coef avg Γ H ω j θ z y' * Γ (θ y' - θ z))) x y) 0

/-- The coefficient of `ε^k` in the reduced vector field on the phases. -/
noncomputable def field {X : Type} (avg : (X → ℝ) → ℝ) (Γ : ℝ → ℝ) (H : ℝ × ℝ → ℝ) (ω : X → ℝ)
    (k : ℕ) (θ : X → ℝ) (x : X) : ℝ :=
  (if k = 0 then ω x else 0) + avg fun y => coef avg Γ H ω k θ x y * Γ (θ y - θ x)

/-- The average over the nodes of the network with `N + 1` nodes. -/
noncomputable def mean (N : ℕ) (f : Fin (N + 1) → ℝ) : ℝ := (∑ i, f i) / (N + 1)

/-- The average over the continuum of labels `[0, 1]`. -/
noncomputable def integ (f : I → ℝ) : ℝ := ∫ y, f y

/-- The label `i / (N + 1)` of the node `i`. -/
noncomputable def node (N : ℕ) (i : Fin (N + 1)) : I :=
  ⟨(i : ℝ) / (N + 1), by positivity, by
    rw [div_le_one (by positivity)]; exact_mod_cast i.2.le⟩

theorem main : ∀ (Γ : ℝ → ℝ) (H : ℝ × ℝ → ℝ), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) Γ →
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) H →
    (∀ m : ℕ, ∃ C, ∀ u, ‖iteratedFDeriv ℝ m Γ u‖ ≤ C) → (∀ m : ℕ, ∃ C, ∀ u, ‖iteratedFDeriv ℝ m H u‖ ≤ C) →
    ∀ (ω θ : C(I, ℝ)) (k : ℕ), ∀ δ > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      (∀ i j, |coef (mean N) Γ H (fun i => ω (node N i)) k (fun i => θ (node N i)) i j -
        coef integ Γ H ω k θ (node N i) (node N j)| < δ) ∧
      (∀ i, |field (mean N) Γ H (fun i => ω (node N i)) k (fun i => θ (node N i)) i -
        field integ Γ H ω k θ (node N i)| < δ) := by sorry

end OMA.S_arxiv_2606_12607_c2
