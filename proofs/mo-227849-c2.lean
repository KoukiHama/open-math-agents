import OMAStatements.S_mo_227849_c2

open OMA.S_mo_227849_c2

theorem OMA.solution : type_of% @OMA.S_mo_227849_c2.main := by
  intro I X _ _ wf f hf S hS hcomplete
  classical
  by_cases hs : S.Subsingleton
  · obtain ⟨z, hz⟩ := hS
    exact ⟨z, ⟨hz, Or.inl ⟨hs, hz⟩⟩, fun w hw => hs hw.1 hz⟩
  have hsplit : ( {i | Splits f S i} : Set I).Nonempty := by
    by_contra hn
    apply hs
    intro x hx y hy
    by_contra hxy
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · obtain ⟨i, _, hi⟩ := (hf x y).mp hlt
      exact hn ⟨i, x, hx, y, hy, hi⟩
    · obtain ⟨i, _, hi⟩ := (hf y x).mp hlt
      exact hn ⟨i, y, hy, x, hx, hi⟩
  obtain ⟨i, hi, hmin⟩ := wf.has_min _ hsplit
  change Splits f S i at hi
  change ∀ j, Splits f S j → ¬ j < i at hmin
  have heq (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S)
      (j : I) (hj : j < i) : (f x).digit j = (f y).digit j := by
    apply le_antisymm
    · exact le_of_not_gt fun h => hmin j ⟨y, hy, x, hx, h⟩ hj
    · exact le_of_not_gt fun h => hmin j ⟨x, hx, y, hy, h⟩ hj
  let D : Set ℕ := {n | ∃ x ∈ S, (f x).digit i = n}
  have hD : D.Nonempty := by
    obtain ⟨x, hx⟩ := hS
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨n, hn, hnmin⟩ := Nat.lt_wfRel.wf.has_min D hD
  obtain ⟨a, ha, han⟩ := hn
  have halo : a ∈ Low f S i := by
    refine ⟨ha, fun y hy => le_of_not_gt ?_⟩
    rw [han]
    exact hnmin _ ⟨y, hy, rfl⟩
  have hiWitness := hi
  obtain ⟨p, hp, q, hq, hpq⟩ := hiWitness
  have hub : ∃ y ∈ S, ∀ x ∈ Low f S i, x ≤ y := by
    refine ⟨q, hq, ?_⟩
    intro x hx
    have hx' : x ∈ S ∧ ∀ y ∈ S, (f x).digit i ≤ (f y).digit i := hx
    exact ((hf x q).mpr ⟨i, fun j hj => heq x hx'.1 q hq j hj,
      lt_of_le_of_lt (hx'.2 p hp) hpq⟩).le
  obtain ⟨z, hz⟩ := hcomplete (Low f S i) (fun _ hx => hx.1) ⟨a, halo⟩ hub
  refine ⟨z, ⟨hz.1, Or.inr ⟨i, hi, hmin, hz⟩⟩, ?_⟩
  rintro w ⟨hw, hsel⟩
  rcases hsel with ⟨hs', _⟩ | ⟨j, hj, hjmin, hwLub⟩
  · exact (hs hs').elim
  · have hji : j = i := le_antisymm (le_of_not_gt (hjmin i hi))
      (le_of_not_gt (hmin j hj))
    subst j
    exact le_antisymm (hwLub.2.2 z hz.1 hz.2.1) (hz.2.2 w hw hwLub.2.1)
