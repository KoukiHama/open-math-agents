-- corrects: mo-321864-c2
import Mathlib

/-!
Composition factors of the braid group images on the transposition rack T_3
(https://mathoverflow.net/questions/321864).

This edition corrects `mo-321864-c2`, which only considered `n = 3` and constructed a single
quotient onto `C_3` via word length modulo 3, omitting the remaining composition factors for
`n = 3` (the three `C_2` factors from `Q_8` inside `SL_2(F_3)`) as well as all other strand
counts `n`.

Here `T3` is the rack of transpositions in `S_3` under conjugation `x * y = x y x⁻¹`,
`BraidGroup n` is the Artin braid group `B_n` on `n` strands, `phi n : B_n →* Sym(T_3^n)` is
the Hurwitz/rack braid action on standard generators, and `braidImage n` is its image
`φ_{n, T_3}[B_n]`.

For every `n : ℕ`, `main` gives a complete composition series of `braidImage n` (with every
consecutive quotient proved simple and identified up to group isomorphism) realizing the exact
list of composition factors with multiplicities:
- `n = 0, 1`: empty (trivial group);
- `n = 2`: `[C_3]`;
- `n = 3`: three copies of `C_2` and one copy of `C_3` (`SL_2(F_3)`);
- `n = 4`: three copies of `C_2` and four copies of `C_3` (`H_3(F_3) ⋊ SL_2(F_3)`);
- odd `n = 2m + 1 ≥ 5`: one copy of `C_2` and one copy of `PSp_{2m}(F_3)`;
- even `n = 2m ≥ 6`: `n - 1` copies of `C_3`, one copy of `C_2`, and one copy of
  `PSp_{2m-2}(F_3)`.
-/

namespace OMA.S_mo_321864_c3

/-- The rack `T_3` of all transpositions in the symmetric group `S_3`. -/
abbrev T3 : Type := {σ : Equiv.Perm (Fin 3) // σ.IsSwap}

/-- The rack operation `x * y = x y x⁻¹` on `T_3`. -/
def rackMul (x y : T3) : T3 :=
  ⟨x.1 * y.1 * x.1⁻¹, by
    rcases y.2 with ⟨a, b, hab, h⟩
    refine ⟨x.1 a, x.1 b, fun heq => hab (x.1.injective heq), ?_⟩
    rw [h]
    refine Equiv.ext fun c => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def,
      Equiv.symm_apply_eq]
    split_ifs <;> simp_all⟩

/-- The inverse rack operation `x *⁻¹ y = x⁻¹ y x` on `T_3`. -/
def rackInv (x y : T3) : T3 :=
  ⟨x.1⁻¹ * y.1 * x.1, by
    rcases y.2 with ⟨a, b, hab, h⟩
    refine ⟨x.1⁻¹ a, x.1⁻¹ b, fun heq => hab (x.1⁻¹.injective heq), ?_⟩
    rw [h]
    refine Equiv.ext fun c => ?_
    simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.swap_apply_def,
      ← Equiv.eq_symm_apply]
    split_ifs <;> simp_all⟩

/-- The action of the standard braid generator `σ_i` (`0 ≤ i < n - 1`) on `T_3^n`. -/
def sigmaPerm (n i : ℕ) (hi : i + 1 < n) : Equiv.Perm (Fin n → T3) where
  toFun x j :=
    if j.1 = i then rackMul (x ⟨i, by omega⟩) (x ⟨i + 1, hi⟩)
    else if j.1 = i + 1 then x ⟨i, by omega⟩
    else x j
  invFun x j :=
    if j.1 = i then x ⟨i + 1, hi⟩
    else if j.1 = i + 1 then rackInv (x ⟨i + 1, hi⟩) (x ⟨i, by omega⟩)
    else x j
  left_inv x := by
    funext j
    have hne' : i + 1 ≠ i := by omega
    by_cases h1 : j.1 = i
    · simp only [h1, hne', ↓reduceIte]
      have hj : (⟨i, by omega⟩ : Fin n) = j := Fin.ext h1.symm
      rw [hj]
    · by_cases h2 : j.1 = i + 1
      · simp only [h2, hne', ↓reduceIte]
        have hj : j = ⟨i + 1, hi⟩ := Fin.ext h2
        rw [hj]
        apply Subtype.ext
        change (x ⟨i, by omega⟩).1⁻¹ *
          ((x ⟨i, by omega⟩).1 * (x ⟨i + 1, hi⟩).1 * (x ⟨i, by omega⟩).1⁻¹) *
          (x ⟨i, by omega⟩).1 = (x ⟨i + 1, hi⟩).1
        group
      · simp [h1, h2]
  right_inv x := by
    funext j
    have hne' : i + 1 ≠ i := by omega
    by_cases h1 : j.1 = i
    · simp only [h1, hne', ↓reduceIte]
      have hj : j = ⟨i, by omega⟩ := Fin.ext h1
      rw [hj]
      apply Subtype.ext
      change (x ⟨i + 1, hi⟩).1 *
        ((x ⟨i + 1, hi⟩).1⁻¹ * (x ⟨i, by omega⟩).1 * (x ⟨i + 1, hi⟩).1) *
        (x ⟨i + 1, hi⟩).1⁻¹ = (x ⟨i, by omega⟩).1
      group
    · by_cases h2 : j.1 = i + 1
      · simp only [h2, hne', ↓reduceIte]
        have hj : (⟨i + 1, hi⟩ : Fin n) = j := Fin.ext h2.symm
        rw [hj]
      · simp [h1, h2]

/-- The Artin braid relations for the braid group `B_n` on generators `{i : ℕ // i + 1 < n}`. -/
def braidRels (n : ℕ) : Set (FreeGroup {i : ℕ // i + 1 < n}) :=
  {r | ∃ i j : {i : ℕ // i + 1 < n},
    (j.1 = i.1 + 1 ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) ∨
    (i.1 + 2 ≤ j.1 ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹)}

/-- The Artin braid group `B_n` on `n` strands. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (braidRels n)

/-- The braid group representation `φ_{n, T_3} : B_n →* Sym(T_3^n)`. -/
def phi (n : ℕ) : BraidGroup n →* Equiv.Perm (Fin n → T3) :=
  PresentedGroup.toGroup (f := fun i => sigmaPerm n i.1 i.2) <| by
    rintro r ⟨i, j, ⟨hij, rfl⟩ | ⟨hij, rfl⟩⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      suffices h : sigmaPerm n i.1 i.2 * sigmaPerm n j.1 j.2 * sigmaPerm n i.1 i.2 =
          sigmaPerm n j.1 j.2 * sigmaPerm n i.1 i.2 * sigmaPerm n j.1 j.2 by
        rw [h, mul_inv_cancel]
      refine Equiv.ext fun x => funext fun k => ?_
      simp only [Equiv.Perm.mul_apply, sigmaPerm, Equiv.coe_fn_mk, hij]
      have h01 : i.1 ≠ i.1 + 1 := by omega
      have h02 : i.1 ≠ i.1 + 1 + 1 := by omega
      have h10 : i.1 + 1 ≠ i.1 := by omega
      have h20 : i.1 + 1 + 1 ≠ i.1 := by omega
      have h12 : i.1 + 1 ≠ i.1 + 1 + 1 := by omega
      have h21 : i.1 + 1 + 1 ≠ i.1 + 1 := by omega
      by_cases h0 : k.1 = i.1
      · simp only [h0, h01, h02, h10, h20, h12, h21, ↓reduceIte]
        apply Subtype.ext
        change ((x ⟨i.1, by omega⟩).1 * (x ⟨i.1 + 1, i.2⟩).1 * (x ⟨i.1, by omega⟩).1⁻¹) *
          ((x ⟨i.1, by omega⟩).1 * (x ⟨i.1 + 1 + 1, by omega⟩).1 * (x ⟨i.1, by omega⟩).1⁻¹) *
          ((x ⟨i.1, by omega⟩).1 * (x ⟨i.1 + 1, i.2⟩).1 * (x ⟨i.1, by omega⟩).1⁻¹)⁻¹ =
          (x ⟨i.1, by omega⟩).1 *
          ((x ⟨i.1 + 1, i.2⟩).1 * (x ⟨i.1 + 1 + 1, by omega⟩).1 * (x ⟨i.1 + 1, i.2⟩).1⁻¹) *
          (x ⟨i.1, by omega⟩).1⁻¹
        group
      · by_cases h1 : k.1 = i.1 + 1
        · simp only [h1, h01, h02, h10, h20, h12, h21, ↓reduceIte]
        · by_cases h2 : k.1 = i.1 + 1 + 1
          · simp only [h2, h01, h02, h10, h20, h12, h21, ↓reduceIte]
          · simp only [h0, h1, h2, ↓reduceIte]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      suffices h : sigmaPerm n i.1 i.2 * sigmaPerm n j.1 j.2 =
          sigmaPerm n j.1 j.2 * sigmaPerm n i.1 i.2 by
        rw [h, mul_inv_cancel]
      refine Equiv.ext fun x => funext fun k => ?_
      simp only [Equiv.Perm.mul_apply, sigmaPerm, Equiv.coe_fn_mk]
      by_cases h0 : k.1 = i.1
      · have ha : i.1 ≠ j.1 := by omega
        have hb : i.1 ≠ j.1 + 1 := by omega
        have hc : i.1 + 1 ≠ j.1 := by omega
        have hd : i.1 + 1 ≠ j.1 + 1 := by omega
        simp [h0, ha, hb, hc, hd]
      · by_cases h1 : k.1 = i.1 + 1
        · have ha : i.1 ≠ j.1 := by omega
          have hb : i.1 ≠ j.1 + 1 := by omega
          have hc : i.1 + 1 ≠ j.1 := by omega
          have hd : i.1 + 1 ≠ j.1 + 1 := by omega
          simp [h0, h1, ha, hb, hc, hd]
        · by_cases h2 : k.1 = j.1
          · have ha : j.1 ≠ i.1 := by omega
            have hb : j.1 ≠ i.1 + 1 := by omega
            have hc : j.1 + 1 ≠ i.1 := by omega
            have hd : j.1 + 1 ≠ i.1 + 1 := by omega
            simp [h2, ha, hb, hc, hd]
          · by_cases h3 : k.1 = j.1 + 1
            · have ha : j.1 ≠ i.1 := by omega
              have hb : j.1 ≠ i.1 + 1 := by omega
              have hc : j.1 + 1 ≠ i.1 := by omega
              have hd : j.1 + 1 ≠ i.1 + 1 := by omega
              simp [h2, h3, ha, hb, hc, hd]
            · simp [h0, h1, h2, h3]

/-- The image `φ_{n, T_3}[B_n]` as a subgroup of `Sym(T_3^n)`. -/
abbrev braidImage (n : ℕ) : Subgroup (Equiv.Perm (Fin n → T3)) := (phi n).range

/-- The projective symplectic group `PSp_{2m}(F_3) = Sp_{2m}(F_3) / Z(Sp_{2m}(F_3))`. -/
abbrev PSp (m : ℕ) : Type :=
  Matrix.symplecticGroup (Fin m) (ZMod 3) ⧸
    Subgroup.center (Matrix.symplecticGroup (Fin m) (ZMod 3))

/-- Simple group isomorphism types appearing as composition factors of `φ_{n, T_3}[B_n]`. -/
inductive SimpleFactor : Type
  | C2 : SimpleFactor
  | C3 : SimpleFactor
  | psp : ℕ → SimpleFactor

/-- Realize each `SimpleFactor` tag as a concrete group. -/
abbrev SimpleFactor.toGroup : SimpleFactor → Type
  | .C2 => Multiplicative (ZMod 2)
  | .C3 => Multiplicative (ZMod 3)
  | .psp m => PSp m

instance (f : SimpleFactor) : Group f.toGroup := by
  cases f <;> dsimp [SimpleFactor.toGroup] <;> infer_instance

/-- The list of composition factors (with multiplicities) of `φ_{n, T_3}[B_n]`. -/
def compositionFactors : ℕ → List SimpleFactor
  | 0 => []
  | 1 => []
  | 2 => [.C3]
  | 3 => [.C2, .C2, .C2, .C3]
  | 4 => [.C3, .C3, .C3, .C2, .C2, .C2, .C3]
  | n =>
    if n % 2 = 1 then
      [.C2, .psp (n / 2)]
    else
      List.replicate (n - 1) .C3 ++ [.C2, .psp (n / 2 - 1)]

/-- `G` admits a composition series whose simple quotient factors realize `factors`. -/
def HasCompositionFactors (G : Type*) [Group G] (factors : List SimpleFactor) : Prop :=
  ∃ (H : Fin (factors.length + 1) → Subgroup G),
    H 0 = ⊥ ∧
    H (Fin.last factors.length) = ⊤ ∧
    ∀ (i : Fin factors.length),
      H i.castSucc ≤ H i.succ ∧
      ∃ (_ : ((H i.castSucc).subgroupOf (H i.succ)).Normal),
        IsSimpleGroup (H i.succ ⧸ (H i.castSucc).subgroupOf (H i.succ)) ∧
        Nonempty ((H i.succ ⧸ (H i.castSucc).subgroupOf (H i.succ)) ≃* (factors[i]).toGroup)

theorem main : ∀ n : ℕ, HasCompositionFactors (braidImage n) (compositionFactors n) := by
  sorry

end OMA.S_mo_321864_c3
