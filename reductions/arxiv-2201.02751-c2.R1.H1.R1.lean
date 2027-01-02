import OMAReductions.R_arxiv_2201_02751_c2_R1

/-! Separate Gauss's classical biquadratic case n = 4 from even n >= 6. -/

namespace OMA.R_arxiv_2201_02751_c2_R1_H1_R1

open OMA.S_arxiv_2201_02751_c2
open Polynomial

/-- Classical biquadratic case n = 4. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≡ 1 [MOD 4] →
    ((∃ x : ℤ, x ^ 4 ≡ 2 [ZMOD p]) ↔ ∃ x : Fin 4 → ℤ, normForm 4 x = p)

/-- Higher even exponents n >= 6. -/
def H2 : Prop :=
  ∀ (n p : ℕ), n % 2 = 0 → 6 ≤ n → p.Prime → p ≡ 1 [MOD n] →
    ((∃ x : ℤ, x ^ n ≡ 2 [ZMOD p]) ↔ ∃ x : Fin n → ℤ, normForm n x = p)

theorem main : H1 → H2 → OMA.R_arxiv_2201_02751_c2_R1.H1 := by
  intro h1 h2 n p hev hn hp hmod
  by_cases hn4 : n = 4
  · subst hn4
    exact h1 p hp hmod
  · exact h2 n p hev (by omega) hp hmod

end OMA.R_arxiv_2201_02751_c2_R1_H1_R1
