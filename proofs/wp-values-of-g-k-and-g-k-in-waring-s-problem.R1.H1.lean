import OMAReductions.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1

/-!
# The elementary part of the Waring table

* Every `n` is `[n]` (one first power), and `1` is not an empty sum: `g 1 = G 1 = 1`.
* Every `n` is a sum of four squares (Lagrange, `Nat.sum_four_squares`), and no `n ≡ 7 (mod 8)`
  is a sum of at most three squares (squares are `0, 1, 4` mod 8): `g 2 = G 2 = 4`.
* `G k ≤ g k`: if some `s` works for all `n > 0`, it works for all `n ≥ 1`. If none does, no `s`
  works for all large `n` either: `s` powers for `n ≥ N` and `n` ones below `N` would give
  `s + N` for every `n`; so both infima are `sInf ∅ = 0`.
-/

open OMA.S_wp_values_of_g_k_and_g_k_in_waring_s_problem in
theorem OMA.solution : OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1.H1 := by
  unfold OMA.R_wp_values_of_g_k_and_g_k_in_waring_s_problem_R1.H1
  have mono : ∀ k s t n, s ≤ t → IsSumOfPowers k s n → IsSumOfPowers k t n :=
    fun _ _ _ _ h ⟨l, hl, hs⟩ => ⟨l, hl.trans h, hs⟩
  have ones : ∀ k n, IsSumOfPowers k n n := fun k n => ⟨List.replicate n 1, by simp, by simp⟩
  have zero : ∀ k n, IsSumOfPowers k 0 n → n = 0 := by
    rintro k n ⟨l, hl, hs⟩
    cases l with
    | nil => simpa using hs.symm
    | cons a t => simp at hl
  have single : ∀ n, IsSumOfPowers 1 1 n := fun n => ⟨[n], by simp, by simp⟩
  have four : ∀ n, IsSumOfPowers 2 4 n := by
    intro n
    obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
    refine ⟨[a, b, c, d], by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [← h]; ring
  have mod8 : ∀ a b c : ℕ, (a ^ 2 + b ^ 2 + c ^ 2) % 8 ≠ 7 := by
    intro a b c h
    have t : ∀ x y z : ZMod 8, x ^ 2 + y ^ 2 + z ^ 2 ≠ 7 := by decide
    apply t a b c
    have h' : ((a ^ 2 + b ^ 2 + c ^ 2 : ℕ) : ZMod 8) = ((7 : ℕ) : ZMod 8) :=
      (ZMod.natCast_eq_natCast_iff' _ _ 8).mpr (by rw [h])
    push_cast at h'
    exact h'
  have three : ∀ n, n % 8 = 7 → ¬ IsSumOfPowers 2 3 n := by
    rintro n hn ⟨l, hl, hs⟩
    obtain ⟨a, b, c, habc⟩ : ∃ a b c : ℕ, (l.map (fun x => x ^ 2)).sum = a ^ 2 + b ^ 2 + c ^ 2 := by
      match l, hl with
      | [], _ => exact ⟨0, 0, 0, by simp⟩
      | [a], _ => exact ⟨a, 0, 0, by simp⟩
      | [a, b], _ => exact ⟨a, b, 0, by simp⟩
      | [a, b, c], _ => exact ⟨a, b, c, by simp [add_assoc]⟩
      | _ :: _ :: _ :: _ :: _, h => exact absurd h (by simp)
    exact mod8 a b c (by rw [← habc, hs]; exact hn)
  have sInf_eq : ∀ (P : ℕ → Prop) (m : ℕ), (∀ s t, s ≤ t → P s → P t) → P m → ¬ P (m - 1) →
      1 ≤ m → sInf {s | P s} = m := by
    intro P m hmono hm hm1 h1
    apply le_antisymm (Nat.sInf_le hm)
    apply le_csInf ⟨m, hm⟩
    intro s hs
    by_contra hlt
    push_neg at hlt
    exact hm1 (hmono s (m - 1) (by omega) hs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold g
    apply sInf_eq (fun s => ∀ n : ℕ, 0 < n → IsSumOfPowers 1 s n) 1
      (fun s t hst hs n hn => mono _ _ _ _ hst (hs n hn)) (fun n _ => single n) _ le_rfl
    intro h
    have := zero 1 1 (h 1 one_pos)
    omega
  · unfold g
    apply sInf_eq (fun s => ∀ n : ℕ, 0 < n → IsSumOfPowers 2 s n) 4
      (fun s t hst hs n hn => mono _ _ _ _ hst (hs n hn)) (fun n _ => four n) _ (by norm_num)
    intro h
    exact three 7 (by norm_num) (h 7 (by norm_num))
  · unfold G
    apply sInf_eq (fun s => ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers 1 s n) 1
      (fun s t hst ⟨N, hN⟩ => ⟨N, fun n hn => mono _ _ _ _ hst (hN n hn)⟩)
      ⟨0, fun n _ => single n⟩ _ le_rfl
    rintro ⟨N, hN⟩
    have := zero 1 (N + 1) (hN (N + 1) (by omega))
    omega
  · unfold G
    apply sInf_eq (fun s => ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers 2 s n) 4
      (fun s t hst ⟨N, hN⟩ => ⟨N, fun n hn => mono _ _ _ _ hst (hN n hn)⟩)
      ⟨0, fun n _ => four n⟩ _ (by norm_num)
    rintro ⟨N, hN⟩
    exact three (8 * N + 7) (by omega) (hN _ (by omega))
  · intro k
    unfold G g
    by_cases hS : ({s | ∀ n : ℕ, 0 < n → IsSumOfPowers k s n} : Set ℕ).Nonempty
    · have hm := Nat.sInf_mem hS
      apply Nat.sInf_le
      exact ⟨1, fun n hn => hm n (by omega)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      rw [hS, Nat.sInf_empty]
      have hE : ({s | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → IsSumOfPowers k s n} : Set ℕ) = ∅ := by
        ext s
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨N, hN⟩
        have hmem : (s + N) ∈ ({s | ∀ n : ℕ, 0 < n → IsSumOfPowers k s n} : Set ℕ) := by
          simp only [Set.mem_setOf_eq]
          intro n hn
          by_cases h : N ≤ n
          · exact mono _ _ _ _ (by omega) (hN n h)
          · exact mono _ _ _ _ (by omega) (ones k n)
        rw [hS] at hmem
        simp at hmem
      rw [hE, Nat.sInf_empty]
