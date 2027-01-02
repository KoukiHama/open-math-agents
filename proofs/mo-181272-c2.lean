import OMAStatements.S_mo_181272_c2

open OMA.S_mo_181272_c2

theorem OMA.solution : type_of% @OMA.S_mo_181272_c2.main := by
  intro K _ _ _ t a b v
  let turn (p : Plane K) : Plane K := (-p.2, p.1)
  let norm (p : Plane K) : K := p.1 ^ 2 + p.2 ^ 2
  have norm_nonneg (p : Plane K) : 0 ≤ norm p :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  have norm_zero (p : Plane K) (h : norm p = 0) : p = (0, 0) := by
    change p.1 ^ 2 + p.2 ^ 2 = 0 at h
    apply Prod.ext
    · change p.1 = 0
      nlinarith only [h, sq_nonneg p.2, sq_nonneg p.1]
    · change p.2 = 0
      nlinarith only [h, sq_nonneg p.1, sq_nonneg p.2]
  have area_turn (p : Plane K) : area p (turn p) = norm p := by
    dsimp [area, turn, norm]
    ring
  have delta_turn (c s u : Plane K) :
      delta t c (turn s) (turn u) = turn (delta t c s u) := by
    apply Prod.ext <;> dsimp [delta, cmul, turn] <;> ring
  have delta_zero (c s : Plane K) : delta t c s (0, 0) = cmul c s := by
    simp [delta, cmul]
  have norm_cmul (c s : Plane K) : norm (cmul c s) = norm c * norm s := by
    dsimp [norm, cmul]
    ring
  constructor
  · intro h
    have hsum := h (turn v.1, turn v.2.1, turn v.2.2)
    change area v.2.1 (turn v.2.1) + area v.2.2 (turn v.2.2) +
      area (delta t a v.1 v.2.1) (delta t a (turn v.1) (turn v.2.1)) +
      area (delta t b v.1 v.2.2) (delta t b (turn v.1) (turn v.2.2)) = 0 at hsum
    rw [delta_turn, delta_turn] at hsum
    simp only [area_turn] at hsum
    have hu := norm_nonneg v.2.1
    have hv := norm_nonneg v.2.2
    have ha := norm_nonneg (delta t a v.1 v.2.1)
    have hb := norm_nonneg (delta t b v.1 v.2.2)
    have hu0 := norm_zero v.2.1 (by linarith only [hsum, hv, ha, hb, hu])
    have hv0 := norm_zero v.2.2 (by linarith only [hsum, hu, ha, hb, hv])
    have ha0 : norm (delta t a v.1 v.2.1) = 0 := by
      linarith only [hsum, hu, hv, ha, hb]
    have hb0 : norm (delta t b v.1 v.2.2) = 0 := by
      linarith only [hsum, hu, hv, ha, hb]
    rw [hu0, delta_zero, norm_cmul] at ha0
    rw [hv0, delta_zero, norm_cmul] at hb0
    refine ⟨hu0, hv0, ?_⟩
    by_cases hs : norm v.1 = 0
    · exact Or.inl (norm_zero _ hs)
    · exact Or.inr ⟨norm_zero _ ((mul_eq_zero.mp ha0).resolve_right hs),
        norm_zero _ ((mul_eq_zero.mp hb0).resolve_right hs)⟩
  · rintro ⟨hu, hv, hs | ⟨ha, hb⟩⟩ w
    · unfold pull
      rw [hu, hv, hs]
      simp [area, delta, cmul]
    · unfold pull
      rw [hu, hv, ha, hb]
      simp [area, delta, cmul]
