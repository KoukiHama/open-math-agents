import FormalConjectures.Wikipedia.CongruentNumber
import Mathlib

-- Reduction CongruentNumber.Tunnell_even_converse.R2 of CongruentNumber.Tunnell_even_converse
-- Credit: @Zauberio

/-!
# Odd-Half Squarefree Parameterization (`n = 2m`) for Even Tunnell Converse
-/

namespace OMA.R_CongruentNumber_Tunnell_even_converse_R2

open CongruentNumber

/-- Even Tunnell converse parameterized by the odd squarefree half `m` (`n = 2 * m`). -/
def H1 : Prop :=
  ∀ m : ℕ, Squarefree m → Odd m →
    2 * (C (2 * m)).ncard = (D (2 * m)).ncard → congruentNumber (2 * m)

/-- Every even squarefree natural number factors as `2 * m` with `m` odd and squarefree. -/
def H2 : Prop :=
  ∀ n : ℕ, Squarefree n → Even n → ∃ m : ℕ, n = 2 * m ∧ Squarefree m ∧ Odd m

theorem main : H1 → H2 → type_of% @CongruentNumber.Tunnell_even_converse := by
  intro h1 h2 n hsqf hev hcnt
  obtain ⟨m, rfl, hsm, hom⟩ := h2 n hsqf hev
  exact h1 m hsm hom hcnt

end OMA.R_CongruentNumber_Tunnell_even_converse_R2
