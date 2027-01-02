import OMAStatements.S_mo_99527_c2
import Mathlib

namespace OMA.MO99527C2

open OMA.S_mo_99527_c2

open OMA.S_mo_99527_c2

open MvPolynomial

theorem mo995_split {α M : Type} [DecidableEq α] [CommRing M] (f : α → M) (s : Finset α) (i : α)
    (hi : i ∉ s) (m : ℕ) :
    ∑ t ∈ Finset.powersetCard (m + 1) (insert i s), ∏ l ∈ t, f l =
      ∑ t ∈ Finset.powersetCard (m + 1) s, ∏ l ∈ t, f l +
        f i * ∑ t ∈ Finset.powersetCard m s, ∏ l ∈ t, f l := by
  have hnot : ∀ t ∈ Finset.powersetCard m s, i ∉ t := fun t ht h =>
    hi ((Finset.mem_powersetCard.1 ht).1 h)
  have hdis : Disjoint (Finset.powersetCard (m + 1) s)
      ((Finset.powersetCard m s).image (insert i)) := by
    rw [Finset.disjoint_left]
    intro t ht hti
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 hti
    exact hi ((Finset.mem_powersetCard.1 ht).1 (Finset.mem_insert_self i u))
  have hinj : Set.InjOn (insert i : Finset α → Finset α) (Finset.powersetCard m s) := by
    intro t1 ht1 t2 ht2 h
    have h1 : i ∉ t1 := hnot t1 ht1
    have h2 : i ∉ t2 := hnot t2 ht2
    have h3 : (insert i t1).erase i = (insert i t2).erase i := by rw [h]
    rwa [Finset.erase_insert h1, Finset.erase_insert h2] at h3
  rw [Finset.powersetCard_succ_insert hi, Finset.sum_union hdis, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.prod_insert (hnot t ht)]

noncomputable def mo995_E (n : ℕ) (R : Type) [CommRing R] (i : Fin n) (m : ℕ) : MvPolynomial (Fin n) R :=
  ∑ t ∈ Finset.powersetCard m (Finset.univ.erase i), ∏ l ∈ t, MvPolynomial.X l

theorem mo995_A (n : ℕ) (R : Type) [CommRing R] (i : Fin n) (t : Finset (Fin n)) (hi : i ∉ t) :
    MvPolynomial.pderiv i (∏ l ∈ t, (MvPolynomial.X l : MvPolynomial (Fin n) R)) = 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 : i ∉ t := fun h => hi (Finset.mem_insert_of_mem h)
    have h2 : a ≠ i := fun h => hi (by rw [← h]; exact Finset.mem_insert_self a t)
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih h1, MvPolynomial.pderiv_X_of_ne h2]
    simp

theorem mo995_B (n : ℕ) (R : Type) [CommRing R] (i : Fin n) (m : ℕ) :
    MvPolynomial.esymm (Fin n) R (m + 1) =
      mo995_E n R i (m + 1) + MvPolynomial.X i * mo995_E n R i m := by
  have h := mo995_split (fun l : Fin n => (MvPolynomial.X l : MvPolynomial (Fin n) R))
    (Finset.univ.erase i) i (Finset.notMem_erase i _) m
  rw [Finset.insert_erase (Finset.mem_univ i)] at h
  exact h

theorem mo995_C (n : ℕ) (R : Type) [CommRing R] (i : Fin n) (m : ℕ) :
    MvPolynomial.pderiv i (mo995_E n R i m) = 0 := by
  unfold mo995_E
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro t ht
  exact mo995_A n R i t (fun h => Finset.notMem_erase i _ ((Finset.mem_powersetCard.1 ht).1 h))

theorem mo995_D (n : ℕ) (R : Type) [CommRing R] (i : Fin n) (m : ℕ) :
    MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) R (m + 1)) = mo995_E n R i m := by
  rw [mo995_B n R i m, map_add, MvPolynomial.pderiv_mul, mo995_C, mo995_C,
    MvPolynomial.pderiv_X_self]
  simp

theorem mo995_E0 (n : ℕ) (R : Type) [CommRing R] (i : Fin n) : mo995_E n R i 0 = 1 := by
  simp [mo995_E]

theorem mo995_F (n : ℕ) (R : Type) [CommRing R] (i : Fin n) : ∀ j N : ℕ, j < N →
    ∑ k ∈ Finset.range N, (-(MvPolynomial.X i : MvPolynomial (Fin n) R)) ^ k *
      (if k ≤ j then MvPolynomial.esymm (Fin n) R (j - k) else 0) = mo995_E n R i j := by
  intro j
  induction j with
  | zero =>
    intro N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero, mo995_E0]
    · simp [MvPolynomial.esymm_zero]
    · intro k _
      rw [if_neg (by omega), mul_zero]
  | succ j ih =>
    intro N hN
    obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1 : ∑ k ∈ Finset.range N', (-(MvPolynomial.X i : MvPolynomial (Fin n) R)) ^ (k + 1) *
        (if k + 1 ≤ j + 1 then MvPolynomial.esymm (Fin n) R (j + 1 - (k + 1)) else 0) =
        (-(MvPolynomial.X i : MvPolynomial (Fin n) R)) *
          ∑ k ∈ Finset.range N', (-(MvPolynomial.X i : MvPolynomial (Fin n) R)) ^ k *
            (if k ≤ j then MvPolynomial.esymm (Fin n) R (j - k) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k ≤ j
      · rw [if_pos hk, if_pos (by omega), Nat.add_sub_add_right, pow_succ]
        ring
      · rw [if_neg hk, if_neg (by omega), mul_zero, mul_zero, mul_zero]
    rw [Finset.sum_range_succ', h1, ih N' (by omega), if_pos (Nat.zero_le _), pow_zero, one_mul,
      Nat.sub_zero, mo995_B n R i j]
    ring

theorem main' : 
    ∀ (R : Type) [CommRing R] (n : ℕ),
      (Matrix.of (fun i j : Fin n =>
          pderiv i (esymm (Fin n) R (j.val + 1)))).det
        = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (X i - X j : MvPolynomial (Fin n) R)
    := by
  intro R _ n
  have hfac : (Matrix.of (fun i j : Fin n =>
      MvPolynomial.pderiv i (MvPolynomial.esymm (Fin n) R (j.val + 1)))) =
      Matrix.vandermonde (fun i : Fin n => -(MvPolynomial.X i : MvPolynomial (Fin n) R)) *
        Matrix.of (fun k j : Fin n => if (k : ℕ) ≤ (j : ℕ) then
          MvPolynomial.esymm (Fin n) R ((j : ℕ) - (k : ℕ)) else 0) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.vandermonde_apply]
    rw [mo995_D, ← mo995_F n R i j n j.isLt]
    exact (Fin.sum_univ_eq_sum_range (fun k => (-(MvPolynomial.X i : MvPolynomial (Fin n) R)) ^ k *
      (if k ≤ (j : ℕ) then MvPolynomial.esymm (Fin n) R ((j : ℕ) - k) else 0)) n).symm
  have hU : ∏ i : Fin n, (Matrix.of (fun k j : Fin n => if (k : ℕ) ≤ (j : ℕ) then
      MvPolynomial.esymm (Fin n) R ((j : ℕ) - (k : ℕ)) else 0)) i i = 1 :=
    Finset.prod_eq_one (fun i _ => by simp [MvPolynomial.esymm_zero])
  have hT : (Matrix.of (fun k j : Fin n => if (k : ℕ) ≤ (j : ℕ) then
      MvPolynomial.esymm (Fin n) R ((j : ℕ) - (k : ℕ)) else 0)).BlockTriangular id := by
    intro a b hab
    have h3 : (b : ℕ) < (a : ℕ) := hab
    simp only [Matrix.of_apply]
    rw [if_neg (by omega)]
  rw [hfac, Matrix.det_mul, Matrix.det_vandermonde, Matrix.det_of_isUpperTriangular hT, hU, mul_one]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  ring

end OMA.MO99527C2

theorem OMA.solution : type_of% @OMA.S_mo_99527_c2.main := by
  exact OMA.MO99527C2.main'
