-- corrects: arxiv-2608.27055
import Mathlib

/-!
# The upper-bound side at the symmetry floor: exact matching of the two regimes

Source: https://arxiv.org/abs/2608.27055 (Jocelyn Nembe, *How far can symmetry help? Phase
transitions and symmetry selection in sparse functional data analysis*), Corollary 5.3 (universal
floor) and Proposition 5.4 (the two regimes match exactly at `q♯`).
Credit: @pankajarm

With `P = n m²`, the paper's saturation order `q♯ = c_K^((2β+2)/(2β+1)) P^(1/(2β+1))`, bandwidths
`h_q = (P q)^(-1/(2β+2))` and `h♯ = (c_K P)^(-1/(2β+1))`, and floor `m_floor = c_K^(-1/2) n^(1/(4β))`,
`main` proves, for all `n, m, c_K, β > 0`, the identities of Proposition 5.4 with constants:
`h_{q♯} = h♯`, `(P q♯)^(-β/(β+1)) = (c_K P)^(-2β/(2β+1))` (the two rates agree) and `q♯ h♯ = c_K`;
that the saturated rate `(c_K n m²)^(-2β/(2β+1))` equals the parametric rate `1/n` exactly when
`m = m_floor`; and that at `m = m_floor` one has `q♯ = c_K n^(1/(2β))` and
`n^(1/(2β)) q♯^(-1/2) = m_floor`, i.e. the threshold `m*(q♯)` is the floor.

This is a background result, not the site question: it is only the exponent and constant algebra
of the upper bounds. The risk asymptotics themselves (Theorems 4.3 and 5.1), the minimax lower
bounds, and the polynomial gap between upper and lower bounds at the floor are not covered.

Earlier edition. The parent arxiv-2608.27055 (flagged 2026-12-13) states the projection identity
of Lemma 8.10 (proof PR 203256 by DanielZagaynov); this is a different part of the paper.
Earlier work. The identities are Nembe's; no earlier Lean proof found (no GitHub search run:
project rule for this pool).
-/

namespace OMA.S_arxiv_2608_27055_c2

/-- The saturation order `q♯ = c_K^((2β+2)/(2β+1)) (n m²)^(1/(2β+1))`. -/
noncomputable def qSharp (n m cK β : ℝ) : ℝ :=
  cK ^ ((2 * β + 2) / (2 * β + 1)) * (n * m ^ 2) ^ (1 / (2 * β + 1))

/-- The bandwidth below saturation, `h_q = (n m² q)^(-1/(2β+2))`. -/
noncomputable def hq (n m β q : ℝ) : ℝ := (n * m ^ 2 * q) ^ (-1 / (2 * β + 2))

/-- The saturated bandwidth `h♯ = (c_K n m²)^(-1/(2β+1))`. -/
noncomputable def hSharp (n m cK β : ℝ) : ℝ := (cK * n * m ^ 2) ^ (-1 / (2 * β + 1))

/-- The floor `m_floor = c_K^(-1/2) n^(1/(4β))`. -/
noncomputable def mFloor (n cK β : ℝ) : ℝ := cK ^ (-1 / 2 : ℝ) * n ^ (1 / (4 * β))

theorem main : ∀ n m cK β : ℝ, 0 < n → 0 < m → 0 < cK → 0 < β →
    hq n m β (qSharp n m cK β) = hSharp n m cK β ∧
    (n * m ^ 2 * qSharp n m cK β) ^ (-β / (β + 1)) = (cK * n * m ^ 2) ^ (-2 * β / (2 * β + 1)) ∧
    qSharp n m cK β * hSharp n m cK β = cK ∧
    ((cK * n * m ^ 2) ^ (-2 * β / (2 * β + 1)) = n⁻¹ ↔ m = mFloor n cK β) ∧
    qSharp n (mFloor n cK β) cK β = cK * n ^ (1 / (2 * β)) ∧
    n ^ (1 / (2 * β)) * (qSharp n (mFloor n cK β) cK β) ^ (-1 / 2 : ℝ) = mFloor n cK β := by
  sorry

end OMA.S_arxiv_2608_27055_c2
