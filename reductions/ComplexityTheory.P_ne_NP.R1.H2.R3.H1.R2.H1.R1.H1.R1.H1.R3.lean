import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1
-- Credit: @Zauberio

/-!
# 2-Step Iterated One-Way Permutation (`g ∘ g`) Reduction (`ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1`)

Reduces `ComplexityTheory.P_ne_NP.R1.H2.R3.H1.R2.H1.R1.H1.R1.H1` to the existence of a plain length-preserving injective OWP `g` with cubic
inversion bound `< 1 / (4 * (2 * m + 1)^3)` by witnessing its 2-fold iterate `g ∘ g`: since `g`
induces an injection on `Fin m → Bool`, any inverter `Inv` for `g ∘ g` yields an inverter `g ∘ Inv`
for `g` with at least as many inverted inputs (`Finset.card_le_card_of_injOn`).
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R3

open ComplexityTheory Finset

/-- Plain non-uniform length-preserving injective OWP with strengthened cubic security bound. -/
def H1 : Prop :=
  ∃ g : List Bool → List Bool,
    IsPolyTime g ∧ Function.Injective g ∧ (∀ x, (g x).length = x.length) ∧
    ∀ Inv : (List Bool × List Bool) × List Bool → List Bool, IsPolyTime Inv →
      ∃ m : ℕ, 0 < m ∧ ∀ r v : List Bool,
        r.length ≤ 2 * m + 2 →
        v.length = (Nat.log 2 (8 * m * (2 * m + 1) ^ 2 + 1) + 1) * m →
        ((univ.filter fun x : Fin m → Bool =>
          Inv ((g (List.ofFn x), r), v) = List.ofFn x).card : ℚ) / 2 ^ m <
            1 / (4 * (2 * (m : ℚ) + 1) ^ 3)

/-- Polynomial-time closure of composing a length-preserving OWP with itself and with an inverter. -/
def H2 : Prop :=
  (∀ g : List Bool → List Bool, IsPolyTime g → IsPolyTime (fun x => g (g x))) ∧
  (∀ (g : List Bool → List Bool) (Inv : (List Bool × List Bool) × List Bool → List Bool),
    IsPolyTime g → IsPolyTime Inv → IsPolyTime (fun p => g (Inv p)))

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨g, hg, hinj, hlen, hsec⟩ ⟨hIter, hPost⟩
  refine ⟨fun x => g (g x), hIter g hg, hinj.comp hinj, fun x => by simp [hlen], fun Inv hInv => ?_⟩
  obtain ⟨m, hm, hbound⟩ := hsec (fun p => g (Inv p)) (hPost g Inv hg hInv)
  refine ⟨m, hm, fun r v hr hv => ?_⟩
  have hlt := hbound r v hr hv
  let Gm : (Fin m → Bool) → (Fin m → Bool) := fun x i =>
    (g (List.ofFn x))[i.1]'(by rw [hlen, List.length_ofFn]; exact i.2)
  have hGm_ofFn : ∀ x : Fin m → Bool, List.ofFn (Gm x) = g (List.ofFn x) := by
    intro x
    apply List.ext_getElem
    · rw [List.length_ofFn, hlen, List.length_ofFn]
    · intro i hi1 hi2
      simp [Gm]
  have hGm_inj : Function.Injective Gm := by
    intro x y hxy
    have h1 : g (List.ofFn x) = g (List.ofFn y) := by
      rw [← hGm_ofFn x, ← hGm_ofFn y, hxy]
    exact List.ofFn_injective (hinj h1)
  have hcard :
      (univ.filter fun x : Fin m → Bool => Inv ((g (g (List.ofFn x)), r), v) = List.ofFn x).card ≤
      (univ.filter fun u : Fin m → Bool => g (Inv ((g (List.ofFn u), r), v)) = List.ofFn u).card := by
    refine Finset.card_le_card_of_injOn Gm ?_ ?_
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
      rw [hGm_ofFn, hx]
    · intro x _ y _ hxy
      exact hGm_inj hxy
  have hdiv : ((univ.filter fun x : Fin m → Bool =>
      Inv ((g (g (List.ofFn x)), r), v) = List.ofFn x).card : ℚ) / 2 ^ m ≤
      ((univ.filter fun u : Fin m → Bool =>
      g (Inv ((g (List.ofFn u), r), v)) = List.ofFn u).card : ℚ) / 2 ^ m :=
    div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hmono : (1 : ℚ) / (4 * (2 * (m : ℚ) + 1) ^ 3) ≤ 1 / (4 * (2 * (m : ℚ) + 1)) := by
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    have hge1 : (1 : ℚ) ≤ 2 * (m : ℚ) + 1 := by linarith
    have hsq : (1 : ℚ) ≤ (2 * (m : ℚ) + 1) ^ 2 := by nlinarith
    have hle : 4 * (2 * (m : ℚ) + 1) ≤ 4 * (2 * (m : ℚ) + 1) ^ 3 := by
      have hpow : (2 * (m : ℚ) + 1) ^ 3 = (2 * (m : ℚ) + 1) * (2 * (m : ℚ) + 1) ^ 2 := by ring
      rw [hpow]; nlinarith
    exact one_div_le_one_div_of_le (by positivity) hle
  exact lt_of_le_of_lt hdiv (lt_of_lt_of_le hlt hmono)

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R3_H1_R2_H1_R1_H1_R1_H1_R3
