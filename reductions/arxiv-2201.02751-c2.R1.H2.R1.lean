import OMAReductions.R_arxiv_2201_02751_c2_R1

/-! Separate Gauss's classical cubic case n = 3 from odd n >= 5. -/

namespace OMA.R_arxiv_2201_02751_c2_R1_H2_R1

open OMA.S_arxiv_2201_02751_c2
open Polynomial

/-- Classical cubic case n = 3 (p = a^2 + 27 b^2). -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → p ≡ 1 [MOD 3] →
    ((∃ x : ℤ, x ^ 3 ≡ 2 [ZMOD p]) ↔ ∃ x : Fin 3 → ℤ, normForm 3 x = p)

/-- Higher odd exponents n >= 5. -/
def H2 : Prop :=
  ∀ (n p : ℕ), n % 2 ≠ 0 → 5 ≤ n → p.Prime → p ≡ 1 [MOD n] →
    ((∃ x : ℤ, x ^ n ≡ 2 [ZMOD p]) ↔ ∃ x : Fin n → ℤ, normForm n x = p)

theorem main : H1 → H2 → OMA.R_arxiv_2201_02751_c2_R1.H2 := by
  intro h1 h2 n p hodd hn hp hmod
  by_cases hn3 : n = 3
  · subst hn3
    exact h1 p hp hmod
  · exact h2 n p hodd (by omega) hp hmod

end OMA.R_arxiv_2201_02751_c2_R1_H2_R1
