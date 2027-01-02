import OMAStatements.S_mo_287040_c2
import Mathlib

namespace W3eTernary

open OMA.S_mo_287040_c2 Finset

noncomputable def box (n : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Icc (-n : ℤ) n ×ˢ Icc (-n : ℤ) n ×ˢ Icc (-n : ℤ) n).filter
    fun v => (n : ℤ) ^ 2 = v.1 ^ 2 + v.2.1 ^ 2 + 2 * v.2.2 ^ 2

theorem box_eq (n : ℕ) : (box n : Set (ℤ × ℤ × ℤ)) = Representations n := by
  ext ⟨x, y, z⟩
  simp only [box, coe_filter, mem_product, mem_Icc, ← abs_le, Representations, Set.mem_ofPred_eq]
  refine and_iff_right_of_imp fun h => ?_
  refine ⟨?_, ?_, ?_⟩ <;> refine abs_le_of_sq_le_sq ?_ (by positivity) <;>
    nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]

def rot (k : Fin 4) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (![v.1, -v.2.1, -v.1, v.2.1] k, ![v.2.1, v.1, -v.2.1, -v.1] k, v.2.2)

theorem rot_mem (n : ℕ) (k : Fin 4) (v) (hv : v ∈ box n) : rot k v ∈ box n := by
  rw [← mem_coe, box_eq] at *
  fin_cases k <;> simpa [Representations, rot, add_comm] using hv

theorem four_dvd (n : ℕ) (hn : 0 < n) : 4 ∣ (box n).card := by
  have := card_nbij (s := univ ×ˢ (box n).filter fun v => 0 < v.1 ∧ 0 ≤ v.2.1) (t := box n)
    (fun p : Fin 4 × _ => rot p.1 p.2) ?_ ?_ ?_
  · exact ⟨_, this.symm.trans <| card_product ..⟩
  · exact fun p hp => rot_mem n _ _ (mem_filter.1 (mem_product.1 hp).2).1
  · rintro ⟨k, x, y, z⟩ hp ⟨k', x', y', z'⟩ hp' he
    simp at hp hp'
    fin_cases k <;> fin_cases k' <;> simp [rot] at he ⊢ <;> omega
  · rintro ⟨x, y, z⟩ hv
    have : ¬(x = 0 ∧ y = 0) := by
      rintro ⟨rfl, rfl⟩
      have h := (mem_filter.1 hv).2
      have : (z : ℚ) ≠ 0 := by
        rintro h0
        simp_all [hn.ne']
      refine Nat.prime_two.not_isSquare <| Rat.isSquare_natCast_iff.1 ⟨n / z, ?_⟩
      field_simp
      exact_mod_cast (by simpa using h.symm : 2 * z ^ 2 = (n : ℤ) ^ 2)
    obtain ⟨k, hk⟩ : ∃ k, 0 < (rot k (x, y, z)).1 ∧ 0 ≤ (rot k (x, y, z)).2.1 := by
      simp [Fin.exists_fin_succ, rot]
      omega
    exact ⟨(-k, rot k (x, y, z)), by simp [rot_mem n k _ hv, hk], by fin_cases k <;> simp [rot]⟩

end W3eTernary

open OMA.S_mo_287040_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_287040_c2.main := by
  simp [← W3eTernary.box_eq, claimedCount]
  exact ⟨W3eTernary.four_dvd, rfl⟩
