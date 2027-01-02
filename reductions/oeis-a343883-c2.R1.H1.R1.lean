import OMAReductions.R_oeis_a343883_c2_R1

/-! Separate the finite range k <= 54 (containing all even solutions) from even k >= 56. -/

namespace OMA.R_oeis_a343883_c2_R1_H1_R1

open OMA.S_oeis_a343883_c2

/-- Finite even range k <= 54. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 1 ≤ k → k ≤ 54 →
    (remainderSum k ∣ totativeSum k ↔
      k ∈ ({3, 4, 6, 8, 10, 16, 30, 54} : Finset ℕ))

/-- Tail even range k >= 56 where divisibility should fail. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 56 ≤ k → ¬ (remainderSum k ∣ totativeSum k)

theorem main : H1 → H2 → OMA.R_oeis_a343883_c2_R1.H1 := by
  intro h1 h2 k hev h1k
  by_cases hle : k ≤ 54
  · exact h1 k hev h1k hle
  · have hge : 56 ≤ k := by omega
    refine ⟨fun hd => (h2 k hev hge hd).elim, fun hm => ?_⟩
    have : k ≤ 54 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega
    omega

end OMA.R_oeis_a343883_c2_R1_H1_R1
