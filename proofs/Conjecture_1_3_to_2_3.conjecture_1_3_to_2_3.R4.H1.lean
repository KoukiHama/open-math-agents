import OMAReductions.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R4

/-!
Proof of `OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R4.H1`.
-/

theorem OMA.solution : OMA.R_Conjecture_1_3_to_2_3_conjecture_1_3_to_2_3_R4.H1 := by
  intro P _ _ not_total hcard total_ext total_ext_def
  classical
  have h_incomp : ∃ x y : P, ¬ x ≤ y ∧ ¬ y ≤ x := by
    by_contra h
    push Not at h
    exact not_total ⟨fun a b => by by_cases hab : a ≤ b; exact Or.inl hab; exact Or.inr (h a b hab)⟩
  rcases h_incomp with ⟨x, y, hxy, hyx⟩
  have hne : x ≠ y := fun h => hxy (h ▸ le_rfl)
  let _ : Fintype P := Fintype.ofFinite P
  have hcard_fin : Fintype.card P ≤ 2 := by simpa [Nat.card_eq_fintype_card] using hcard
  have hxy_sub : ({x, y} : Finset P) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_pair hne]
    exact hcard_fin
  have hP_cases : ∀ z : P, z = x ∨ z = y := by
    intro z
    have hz : z ∈ ({x, y} : Finset P) := hxy_sub ▸ Finset.mem_univ z
    simpa [Finset.mem_insert, Finset.mem_singleton] using hz
  have hcard_eq : Nat.card P = 2 := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hxy_sub, Finset.card_pair hne]
  have h_le_eq : ∀ a b : P, a ≤ b → a = b := by
    intro a b hab
    rcases hP_cases a with ha | ha <;> rcases hP_cases b with hb | hb <;> subst ha hb
    · rfl
    · exact absurd hab hxy
    · exact absurd hab hyx
    · rfl
  let σ₁ : OrderHom P ℕ :=
    ⟨fun z => if z = x then 1 else 2, fun a b hab => by rw [h_le_eq a b hab]⟩
  let σ₂ : OrderHom P ℕ :=
    ⟨fun z => if z = x then 2 else 1, fun a b hab => by rw [h_le_eq a b hab]⟩
  have hσ₁_app : ∀ z : P, σ₁ z = if z = x then 1 else 2 := fun _ => rfl
  have hσ₂_app : ∀ z : P, σ₂ z = if z = x then 2 else 1 := fun _ => rfl
  have hσ₁_x : σ₁ x = 1 := if_pos rfl
  have hσ₁_y : σ₁ y = 2 := if_neg hne.symm
  have hσ₂_x : σ₂ x = 2 := if_pos rfl
  have hσ₂_y : σ₂ y = 1 := if_neg hne.symm
  have hσ_ne : σ₁ ≠ σ₂ := by
    intro h
    have : σ₁ x = σ₂ x := congrArg (fun f => f x) h
    omega
  have h_range_icc : Set.Icc (1 : ℕ) 2 = {1, 2} := by
    ext n
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hσ₁_mem : σ₁ ∈ total_ext := by
    rw [total_ext_def, hcard_eq, h_range_icc]
    ext n
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl⟩
      rw [hσ₁_app]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨x, hσ₁_x⟩
      · exact ⟨y, hσ₁_y⟩
  have hσ₂_mem : σ₂ ∈ total_ext := by
    rw [total_ext_def, hcard_eq, h_range_icc]
    ext n
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨z, rfl⟩
      rw [hσ₂_app]
      split_ifs <;> simp
    · rintro (rfl | rfl)
      · exact ⟨y, hσ₂_y⟩
      · exact ⟨x, hσ₂_x⟩
  have h_total_eq : total_ext = {σ₁, σ₂} := by
    ext σ
    constructor
    · intro hσ
      rw [total_ext_def, hcard_eq] at hσ
      have h1 : (1 : ℕ) ∈ Set.range σ := hσ ▸ ⟨by omega, by omega⟩
      have h2 : (2 : ℕ) ∈ Set.range σ := hσ ▸ ⟨by omega, by omega⟩
      rcases h1 with ⟨z₁, hz₁⟩
      rcases h2 with ⟨z₂, hz₂⟩
      rcases hP_cases z₁ with hz₁p | hz₁p <;> rcases hP_cases z₂ with hz₂p | hz₂p
      · rw [hz₁p] at hz₁; rw [hz₂p] at hz₂; omega
      · rw [hz₁p] at hz₁; rw [hz₂p] at hz₂
        left
        ext z
        rcases hP_cases z with rfl | rfl
        · rw [hz₁, hσ₁_x]
        · rw [hz₂, hσ₁_y]
      · rw [hz₁p] at hz₁; rw [hz₂p] at hz₂
        right
        ext z
        rcases hP_cases z with rfl | rfl
        · rw [hz₂, hσ₂_x]
        · rw [hz₁, hσ₂_y]
      · rw [hz₁p] at hz₁; rw [hz₂p] at hz₂; omega
    · rintro (rfl | rfl)
      · exact hσ₁_mem
      · exact hσ₂_mem
  have h_lt_eq : {σ ∈ total_ext | σ x < σ y} = {σ₁} := by
    ext σ
    simp only [Set.mem_singleton_iff, h_total_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | rfl, hlt⟩
      · rfl
      · omega
    · rintro rfl
      exact ⟨Or.inl rfl, by omega⟩
  refine ⟨x, y, ?_⟩
  rw [h_lt_eq, h_total_eq, Set.ncard_singleton, Set.ncard_pair hσ_ne]
  norm_num
