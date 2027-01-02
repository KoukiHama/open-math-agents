import OMAReductions.R_oeis_a124648_R1_H1_R1_H1_R1

open Finset OMA.R_oeis_a124648_R1

set_option maxRecDepth 4000 in
theorem OMA.solution : OMA.R_oeis_a124648_R1_H1_R1_H1_R1.H1 := by
  intro k
  let S := (Ico (100^k) (100^(k+1))).filter (fun n => 0 ∉ Nat.digits 10 n)
  let T := (range (10^(2*k))).filter fun n =>
    ∀ t : Fin (2*k), n / 10 ^ t.val % 10 ≠ 0
  have hT : T.card = 81^k := by
    unfold T
    rw [count_zeroless_blocks,pow_mul]
    rfl
  have he : 100^k = 10^(2*k) := by rw [pow_mul]; rfl
  have bound : S.card ≤ ((range 100) ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun n => (n / 100^k, n % 100^k))
    · intro n hn
      change n ∈ S at hn
      unfold S at hn
      obtain ⟨hi,hd⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      rw [pow_succ'] at hu
      change (n / 100^k, n % 100^k) ∈ (range 100) ×ˢ T
      refine mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hu),?_⟩
      change n % 100^k ∈ T
      unfold T
      rw [he] at hl ⊢
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
      intro t
      rw [suffix_digit t.isLt]
      exact digit_ne_zero hd ((Nat.pow_le_pow_right (by decide) t.isLt.le).trans hl)
    · intro a _ b _ hab
      simp only [Prod.mk.injEq] at hab
      have h := Nat.mod_add_div a (100^k)
      rw [hab.1,hab.2,Nat.mod_add_div] at h
      exact h.symm
  rw [card_product,card_range,hT] at bound
  exact bound

