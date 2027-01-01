import OMAStatements.S_mo_455851_c2
import Mathlib

namespace W0_455851

/-- Congruent exponents give equal powers. -/
lemma pow_congr {M : Type} [Monoid M] (g : M) {a b : ℕ} (h : a % orderOf g = b % orderOf g) :
    g ^ a = g ^ b := by
  rw [← pow_mod_orderOf g a, ← pow_mod_orderOf g b, h]

/-- A polynomial with natural coefficients respects congruences in its argument. -/
lemma poly_modEq (c : ℕ → ℕ) (n : ℕ) : ∀ (K l m : ℕ), l ≡ m [MOD n] →
    (∑ i ∈ Finset.range K, c i * l ^ i) ≡ (∑ i ∈ Finset.range K, c i * m ^ i) [MOD n] := by
  intro K
  induction K with
  | zero => intro l m _; simp [Nat.ModEq]
  | succ K ih =>
    intro l m hlm
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact (ih l m hlm).add (Nat.ModEq.mul_left _ (hlm.pow _))

end W0_455851

theorem OMA.solution : type_of% @OMA.S_mo_455851_c2.main := by
  intro p g h hord
  set n := orderOf g with hn
  have hshift : ∀ l : ℕ, (l + n) ≡ l [MOD n] := by
    intro l; show (l + n) % n = l % n; simp [Nat.add_mod_right]
  refine ⟨?_, ?_, ?_⟩
  · intro c K l
    exact W0_455851.pow_congr g (W0_455851.poly_modEq c n K _ l (hshift l))
  · intro l m hlm
    have h1 : g ^ (l ^ 2) = g ^ (m ^ 2) :=
      W0_455851.pow_congr g (Nat.ModEq.pow 2 (show l ≡ m [MOD n] from hlm))
    have h2 : g ^ l = g ^ m := W0_455851.pow_congr g hlm
    rw [h1, h2]
  · constructor
    · rintro ⟨l, hl⟩
      refine ⟨l % n, Nat.mod_lt _ hord, ?_⟩
      have hmod : (l % n) % n = l % n := Nat.mod_mod_of_dvd l dvd_rfl
      have h1 : g ^ ((l % n) ^ 2) = g ^ (l ^ 2) :=
        W0_455851.pow_congr g (Nat.ModEq.pow 2 (show (l % n) ≡ l [MOD n] from hmod))
      have h2 : g ^ (l % n) = g ^ l := W0_455851.pow_congr g hmod
      rw [h1, h2]; exact hl
    · rintro ⟨l, _, hl⟩; exact ⟨l, hl⟩
