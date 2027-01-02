import OMAReductions.R_oeis_a194693_R2_H2_R1

-- Step oeis-a194693.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a194693.R2.H2.R1
-- Credit: @mikkolaaks0

-- Source: https://oeis.org/A194440 and https://oeis.org/A194693
-- Related direction bounds appear in @DoyeonKim3604's separate R3 route (#262196).
-- For this R2 invariant it suffices to track the vertical component alone.

open OMA.S_oeis_a194693 Finset

private def heightOK (n : ℕ) (e : Edge) : Prop :=
  |e.1.2 - e.2.2| ≤ 1 ∧ e.1.2 ≤ (n:ℤ) ∧ e.2.2 ≤ (n:ℤ)

private lemma neighborHeight {n : ℕ} {S : Finset Edge} {v u : Point}
    (hs : ∀ e ∈ S, heightOK n e) (hu : u ∈ neighbors S v) :
    |v.2 - u.2| ≤ 1 ∧ v.2 ≤ (n:ℤ) := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hu
  obtain ⟨he, h⟩ := mem_filter.mp he
  obtain ⟨hd, ha, hb⟩ := hs e he
  split
  · next hv => rw [← hv]; exact ⟨hd, ha⟩
  · next hv => rw [← h.resolve_left hv, abs_sub_comm]; exact ⟨hd, hb⟩

private lemma turnHeight (d b : Point) (hd : |d.2| ≤ 1) (hb : b ∈ branchDirs d) :
    |b.2| ≤ 1 := by
  unfold branchDirs at hb
  split_ifs at hb <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hb <;>
    rcases hb with rfl | rfl <;> simp [hd]

theorem OMA.solution : OMA.R_oeis_a194693_R2_H2_R1.H1 := by
  change ∀ n : ℕ, ∀ e ∈ structureAt n, heightOK n e
  intro n
  induction n with
  | zero => simp [structureAt]
  | succ n ih =>
    cases n with
    | zero =>
      intro e he
      simp only [structureAt, seed, mem_singleton] at he
      subst e
      unfold heightOK
      decide
    | succ k =>
      intro e he
      rw [structureAt, step] at he
      rcases mem_union.mp he with he | he
      · obtain ⟨hl, ha, hb⟩ := ih e he
        exact ⟨hl, by omega, by omega⟩
      · have hr : e ∈ rawCandidates (structureAt (k + 1)) :=
          (mem_filter.mp (mem_filter.mp he).1).1
        obtain ⟨v, _, h⟩ := mem_biUnion.mp hr
        dsimp only at h
        split at h
        · obtain ⟨u, hu, hu'⟩ := mem_biUnion.mp h
          obtain ⟨b, hb, rfl⟩ := mem_image.mp hu'
          obtain ⟨hd, hv⟩ := neighborHeight ih hu
          have hd' := turnHeight (v.1 - u.1, v.2 - u.2) b hd (List.mem_toFinset.mp hb)
          unfold heightOK mkEdge
          split <;> simp only [abs_le] at * <;> constructor <;> omega
        · simp at h
