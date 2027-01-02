import OMAReductions.R_Green12_green_12_R3

-- Reduction Green12.green_12.R3.H2.R1 of step Green12.green_12.R3.H2
-- Credit: @adavidzh

open Finset
open scoped BigOperators

namespace OMA.R_Green12_green_12_R3_H2_R1

variable {G : Type*} [Fintype G]
open OMA.R_Green12_green_12_R3

/-- First half. -/
def H1 : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G), Nonempty G → let N := (Fintype.card G : ℝ)
    let p := A.card / N
    let f := fun a => if a ∈ A then 1 / p else 0
    let Q := fun a b c => 𝔼 z, f (z+a) * f (z+b) * f (z+c)
    let T := fun a b => Q 0 a b
    let r := fun a => 𝔼 z, f z * f (z+a)
    let s := ((A ×ˢ A).image (fun t => t.1 - t.2)).card / N
    let M := 𝔼 a, r a^3
    let e := 𝔼 a, r a^2
    let B := fun a b c => Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c))
    let R := fun b c a d => Q a b c * Q d b c * T a d *
      (Real.sqrt (T a b) * Real.sqrt (T d c) - Real.sqrt (T a c) * Real.sqrt (T d b))^2
    ∀ g : G → ℝ, (∀ a, 0 ≤ g a) → (∀ a, g a^15 = r a) →
    let W := 𝔼 a, g a^27
    0 < p → p * e^6 < 1 → p * M^2 < 1 → p * W^10 < 1 → W^5 < M →
    p < s^8 → 2 < e →
    1 ≤ (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, R b c a d) / 2 +
      (𝔼 b, 𝔼 c, 𝔼 z, f z * (𝔼 a, f (z+a) * B a b c)^2)

/-- Second half. -/
def H2 : Prop :=
  ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G), ¬ Nonempty G → let N := (Fintype.card G : ℝ)
    let p := A.card / N
    let f := fun a => if a ∈ A then 1 / p else 0
    let Q := fun a b c => 𝔼 z, f (z+a) * f (z+b) * f (z+c)
    let T := fun a b => Q 0 a b
    let r := fun a => 𝔼 z, f z * f (z+a)
    let s := ((A ×ˢ A).image (fun t => t.1 - t.2)).card / N
    let M := 𝔼 a, r a^3
    let e := 𝔼 a, r a^2
    let B := fun a b c => Q a b c * (Real.sqrt (T a b) * Real.sqrt (T a c))
    let R := fun b c a d => Q a b c * Q d b c * T a d *
      (Real.sqrt (T a b) * Real.sqrt (T d c) - Real.sqrt (T a c) * Real.sqrt (T d b))^2
    ∀ g : G → ℝ, (∀ a, 0 ≤ g a) → (∀ a, g a^15 = r a) →
    let W := 𝔼 a, g a^27
    0 < p → p * e^6 < 1 → p * M^2 < 1 → p * W^10 < 1 → W^5 < M →
    p < s^8 → 2 < e →
    1 ≤ (𝔼 b, 𝔼 c, 𝔼 a, 𝔼 d, R b c a d) / 2 +
      (𝔼 b, 𝔼 c, 𝔼 z, f z * (𝔼 a, f (z+a) * B a b c)^2)

theorem main : H1 → H2 →
    OMA.R_Green12_green_12_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1 _inst2 _inst3 A
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 _inst2 _inst3 A hc
  · exact @h2 G _inst1 _inst2 _inst3 A hc

end OMA.R_Green12_green_12_R3_H2_R1
