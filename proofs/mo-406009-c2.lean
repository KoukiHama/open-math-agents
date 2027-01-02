import OMAStatements.S_mo_406009_c2

open OMA.S_mo_406009_c2
open Equiv Equiv.Perm

private theorem alternation {M : Type} [CommGroup M] {n : ℕ} (hn : 5 ≤ n)
    (f : alternatingGroup (Fin n) →* M) (x : alternatingGroup (Fin n)) : f x = 1 := by
  have hker : commutator (alternatingGroup (Fin n)) ≤ f.ker := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    simp [map_commutatorElement, commutatorElement_eq_one_iff_commute, Commute.all]
  rw [commutator_alternatingGroup_eq_top (by simpa using hn)] at hker
  exact hker (Subgroup.mem_top x)

private theorem swap_image {M : Type} [CommGroup M] {n : ℕ}
    (f : Perm (Fin n) →* M) {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    f (swap a b) = f (swap c d) := by
  exact isConj_iff_eq.mp (f.map_isConj (isConj_swap hab hcd))

private theorem block_swap {n : ℕ} (a b : Fin n) :
    blockSum (swap a b) (1 : Perm (Fin 1)) =
      swap (Fin.castAdd 1 a) (Fin.castAdd 1 b) := by
  ext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  cases i with
  | inl i =>
    by_cases ha : i = a
    · subst i
      simp [blockSum]
    · by_cases hb : i = b
      · subst i
        simp [blockSum, Equiv.swap_apply_def, ha, Ne.symm ha]
      · simp [blockSum, Equiv.swap_apply_def, ha, hb]
  | inr i =>
    have h (j : Fin n) : Fin.natAdd n i ≠ Fin.castAdd 1 j := by
      intro he
      have he' := congrArg Fin.val he
      simp at he'
      omega
    simp [blockSum, Equiv.swap_apply_def, h]

theorem OMA.solution : type_of% @OMA.S_mo_406009_c2.main := by
  intro M _
  refine ⟨?_, ?_, ?_⟩
  · intro ψ hs n x
    let lift (k : ℕ) (y : alternatingGroup (Fin (2 * k))) :
        alternatingGroup (Fin (2 * (k + 1))) :=
      ⟨blockSum y.val (1 : Perm (Fin 2)), by
        change sign (blockSum y.val (1 : Perm (Fin 2))) = 1
        simpa [blockSum] using mem_alternatingGroup.mp y.property⟩
    have hl (k) (y) : ψ (k + 1) (lift k y) = ψ k y := hs k y (lift k y) rfl
    rw [← hl n x, ← hl (n+1), ← hl (n+1+1)]
    exact alternation (by omega) _ _
  · intro φ hs n σ
    let c := φ 2 (swap 0 1)
    have hc : c * c = 1 := by
      dsimp [c]
      rw [← map_mul, swap_mul_self, map_one]
    have hswap (n) (a b : Fin n) (hab : a ≠ b) : φ n (swap a b) = c := by
      induction n with
      | zero => exact Fin.elim0 a
      | succ n ih =>
        cases n with
        | zero => exact (hab (Fin.ext (by omega))).elim
        | succ n =>
          cases n with
          | zero => exact swap_image _ hab (by decide : (0 : Fin 2) ≠ 1)
          | succ n =>
            let p : Fin (n + 2) := 0
            let q : Fin (n + 2) := 1
            have hpq : p ≠ q := by simp [p, q, Fin.ext_iff]
            rw [swap_image (φ _) hab (show Fin.castAdd 1 p ≠ Fin.castAdd 1 q from
              fun h => hpq (Fin.castAdd_injective _ _ h)), ← block_swap, hs]
            exact ih p q hpq
    change φ n σ = if sign σ = 1 then 1 else c
    induction σ using swap_induction_on' with
    | one => simp
    | mul_swap σ a b hab ih =>
      rw [map_mul, map_mul, ih, hswap n a b hab, sign_swap hab]
      rcases Int.units_eq_one_or (sign σ) with h | h <;> simp [h, hc]
  · intro c hc
    have hc' : c * c = 1 := by simpa [pow_two] using hc
    let f : ℤˣ →* M :=
      { toFun := fun u => if u = 1 then 1 else c
        map_one' := by simp
        map_mul' := by
          intro u v
          rcases Int.units_eq_one_or u with hu | hu <;>
            rcases Int.units_eq_one_or v with hv | hv <;> simp [hu, hv, hc'] }
    refine ⟨fun _ => f.comp sign, ?_, ?_⟩
    · intro n σ
      change f (sign (blockSum σ 1)) = f (sign σ)
      simp [blockSum]
    · change f (sign (swap (0 : Fin 2) 1)) = c
      rw [sign_swap (by decide : (0 : Fin 2) ≠ 1)]
      simp [f]
