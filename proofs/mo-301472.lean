import OMAStatements.S_mo_301472

/- Based on the proof in #78701 and Sam Hopkins's comment on MathOverflow.
See also Per Alexandersson's answer https://mathoverflow.net/a/301490.
For uniqueness, compare partners
at each closing endpoint in increasing order. -/

namespace OMA.P301472

open Finset OMA.S_mo_301472

/-- Ballot condition: every initial segment has at least as many points of `U` as of `s \ U`, with
equality overall. -/
def Ballot {N : ℕ} (s U : Finset (Fin N)) : Prop :=
  U ⊆ s ∧ (∀ k : Fin N, ((s \ U).filter (· ≤ k)).card ≤ (U.filter (· ≤ k)).card) ∧
    U.card = (s \ U).card

section

variable {b : ℕ} {T : SYT b} {m m' : Equiv.Perm (Fin (2 * b))}

/-- If the second matching takes a later opener v for c, then the first
matching must close v strictly before c. The two matchings already agree there. -/
lemma closer_le (h : IsPerfectMatching m ∧ IsNoncrossing m ∧ Corresponds m T)
    (h' : IsPerfectMatching m' ∧ IsNoncrossing m' ∧ Corresponds m' T)
    {c : Fin (2 * b)} (hc : ∃ j, T.entry (1, j) = c)
    (ih : ∀ x, x < c → (∃ j, T.entry (1, j) = x) → m x = m' x) :
    m' c ≤ m c := by
  by_contra! hlt
  let v := m' c
  have hvc : v < c := (h'.2.2 c).2.mp hc
  have hv : m' v = c := (h'.1 c).2
  have ho : v < m v := (h.2.2 v).1.mp ((h'.2.2 v).1.mpr (hvc.trans_eq hv.symm))
  have ht : m v < c := by
    have hn := h.2.1 (m c) v hlt (by rw [(h.1 c).2]; exact hvc)
    rw [(h.1 c).2] at hn
    exact (not_lt.mp hn).lt_of_ne fun e => hlt.ne ((congrArg m e.symm).trans (h.1 v).2)
  have he := ih (m v) ht ((h.2.2 (m v)).2.mpr (by rwa [(h.1 v).2]))
  exact ht.ne (m'.injective (he.symm.trans (h.1 v).2))

theorem uniq (h : IsPerfectMatching m ∧ IsNoncrossing m ∧ Corresponds m T)
    (h' : IsPerfectMatching m' ∧ IsNoncrossing m' ∧ Corresponds m' T) : m = m' := by
  have close (c : Fin (2 * b)) : (∃ j, T.entry (1, j) = c) → m c = m' c := by
    induction c using WellFoundedLT.induction with
    | ind c ih =>
      exact fun hc => le_antisymm (closer_le h' h hc fun x hx hr => (ih x hx hr).symm)
        (closer_le h h' hc ih)
  refine Equiv.ext fun i => ?_
  rcases lt_or_gt_of_ne (h.1 i).1 with hi | hi
  · exact close i ((h.2.2 i).2.mpr hi)
  · have hc := close (m i) ((h.2.2 (m i)).2.mpr (by rwa [(h.1 i).2]))
    apply m'.injective
    rw [← hc, (h.1 i).2, (h'.1 i).2]

end

theorem exist {N : ℕ} (s : Finset (Fin N)) : ∀ U, Ballot s U → ∃ m : Fin N → Fin N,
    (∀ x ∈ s, m x ∈ s ∧ m x ≠ x ∧ m (m x) = x) ∧
    (∀ a ∈ s, ∀ c ∈ s, a < c → c < m a → ¬ m a < m c) ∧
    ∀ x ∈ s, (x ∈ U ↔ x < m x) := by
  induction s using Finset.strongInduction with
  | _ s ih =>
  intro U ⟨hUs, hpre, hcard⟩
  rcases (s \ U).eq_empty_or_nonempty with he | hcl
  · obtain rfl : U = ∅ := by simpa [he] using hcard
    obtain rfl : s = ∅ := by simpa using he
    exact ⟨id, by simp⟩
  obtain ⟨c, hc, hmin : ∀ x ∈ s \ U, c ≤ x⟩ := (s \ U).exists_min_image id hcl
  have hcmem := mem_sdiff.1 hc
  have : c ∈ (s \ U).filter (· ≤ c) := mem_filter.2 ⟨hc, le_rfl⟩
  obtain ⟨o, ho, hmax : ∀ x ∈ U.filter (· ≤ c), x ≤ o⟩ :=
    (U.filter (· ≤ c)).exists_max_image id (card_pos.1 ((card_pos.2 ⟨c, this⟩).trans_le (hpre c)))
  rw [mem_filter] at ho
  have hoU := ho.1
  have hos := hUs hoU
  have hoc : o < c := ho.2.lt_of_ne (ne_of_mem_of_not_mem hoU hcmem.2)
  have hmax' : ∀ x ∈ s, x < c → x ≤ o := fun x hx h => hmax x (mem_filter.2
    ⟨by_contra fun h' => (hmin x (mem_sdiff.2 ⟨hx, h'⟩)).not_gt h, h.le⟩)
  have hsd : (s.erase o).erase c \ U.erase o = (s \ U).erase c := by
    ext
    grind
  have hB' : Ballot ((s.erase o).erase c) (U.erase o) := by
    refine ⟨fun x hx => by grind, fun k => ?_, by
      rw [hsd, card_erase_of_mem hoU, card_erase_of_mem hc, hcard]⟩
    rw [hsd, filter_erase]
    obtain h | h := le_or_gt c k
    · rw [filter_erase, card_erase_of_mem (mem_filter.2 ⟨hc, h⟩),
        card_erase_of_mem (mem_filter.2 ⟨hoU, (hoc.le.trans h : _ ≤ k)⟩)]
      exact Nat.sub_le_sub_right (hpre k) 1
    · rw [filter_eq_empty_iff.2 fun x hx => (h.trans_le (hmin x hx)).not_ge]
      exact Nat.zero_le _
  obtain ⟨m', h1, h2, h3⟩ := ih _ ((erase_subset _ _).trans_ssubset (erase_ssubset hos)) _ hB'
  have hm' : ∀ x ∈ s, x ≠ c → x ≠ o → m' x ≠ c ∧ m' x ≠ o ∧ m' x ∈ s ∧ m' x ≠ x ∧
      m' (m' x) = x := fun x _ _ _ => by simpa [and_assoc] using h1 x (by simp [*])
  refine ⟨fun x => if x = o then c else if x = c then o else m' x, fun x hx => ?_,
    fun a ha d hd _ _ => ?_, fun x hx => ?_⟩
  · have := hm' x hx
    grind
  · have := hm' a ha
    have := hm' d hd
    have := hmax' d hd
    have := hmax' (m' a)
    have := h2 a
    grind
  · have := h3 x
    grind

/-- For a perfect matching, agreement on the first row gives the whole correspondence. -/
lemma corr {b : ℕ} {m : Equiv.Perm (Fin (2 * b))} {T : SYT b} (hm : IsPerfectMatching m)
    (h : ∀ i, (∃ j, T.entry (0, j) = i) ↔ i < m i) : Corresponds m T := fun i => ⟨h i, by
  rw [← (hm i).1.le_iff_lt, ← not_lt, ← h]
  obtain ⟨⟨r, j⟩, rfl⟩ := T.entry.surjective i
  fin_cases r <;> simp⟩

/-- The smaller endpoints of a perfect matching satisfy the ballot condition. -/
lemma pm_ballot {b : ℕ} (m : Equiv.Perm (Fin (2 * b))) (hm : IsPerfectMatching m) :
    Ballot univ (univ.filter fun i => i < m i) := by
  refine ⟨subset_univ _, fun k => card_le_card_of_injOn m (fun c hc => ?_) m.injective.injOn,
    card_equiv m fun i => by simp [(hm i).2, (hm i).1.symm.le_iff_lt]⟩
  simp [(hm c).2] at hc ⊢
  exact ⟨hc.1.lt_of_ne (hm c).1, hc.1.trans hc.2⟩

/-- Pair the two entries in each column. This perfect matching has
the first row as its openers, so the same ballot argument applies. -/
lemma syt_ballot {b : ℕ} (T : SYT b) :
    Ballot univ (univ.filter fun i => ∃ j, T.entry (0, j) = i) := by
  let m := T.entry.permCongr (Fin.revPerm.prodCongr 1)
  have hm : IsPerfectMatching m := fun i => by
    obtain ⟨⟨r, j⟩, rfl⟩ := T.entry.surjective i
    fin_cases r <;> simp [m]
  convert pm_ballot m hm using 2 with i
  obtain ⟨⟨r, j⟩, rfl⟩ := T.entry.surjective i
  fin_cases r <;> simp [m, T.col_lt j, (T.col_lt j).not_gt]

/-- A ballot set is the first row of a tableau. -/
lemma ballot_syt {b : ℕ} (U : Finset (Fin (2 * b))) (hB : Ballot univ U) :
    ∃ T : SYT b, ∀ i, (∃ j, T.entry (0, j) = i) ↔ i ∈ U := by
  obtain ⟨-, hpre, hcard⟩ := hB
  rw [← compl_eq_univ_sdiff] at hpre hcard
  have h := card_add_card_compl U
  rw [← hcard, Fintype.card_fin] at h
  have h0 : U.card = b := by omega
  have h1 := hcard.symm.trans h0
  let e0 := U.orderEmbOfFin h0
  let e1 := Uᶜ.orderEmbOfFin h1
  have hcol j : e0 j < e1 j := by
    refine lt_of_not_ge fun hle => ?_
    have hlt : e1 j < e0 j := hle.lt_of_ne fun h =>
      mem_compl.1 (Uᶜ.orderEmbOfFin_mem h1 j) (h ▸ U.orderEmbOfFin_mem h0 j)
    have c1 := card_le_card_of_injOn e1 (s := Iic j) (t := Uᶜ.filter (· ≤ e1 j))
      (fun i hi => mem_filter.2 ⟨Uᶜ.orderEmbOfFin_mem h1 i, e1.monotone (mem_Iic.1 hi)⟩)
      e1.injective.injOn
    have c2 : U.filter (· ≤ e1 j) ⊆ (Iio j).image e0 := fun x hx => by
      rw [mem_filter] at hx
      obtain ⟨i, rfl⟩ := (Set.ext_iff.1 (U.range_orderEmbOfFin h0) x).2 hx.1
      exact mem_image_of_mem _ (mem_Iio.2 (e0.lt_iff_lt.1 (hx.2.trans_lt hlt)))
    have := c1.trans ((hpre _).trans ((card_le_card c2).trans card_image_le))
    simp at this
  exact ⟨⟨((finTwoEquiv.prodCongr 1).trans (Equiv.boolProdEquivSum _)).trans (finSumEquivOfFinset h0 h1),
    Fin.forall_fin_two.2 ⟨fun _ _ h => e0.strictMono h, fun _ _ h => e1.strictMono h⟩, hcol⟩,
    Set.ext_iff.1 (U.range_orderEmbOfFin h0)⟩

/-- A matching corresponds to at most one tableau. -/
lemma syt_ext {b : ℕ} {m : Equiv.Perm (Fin (2 * b))} {T T' : SYT b} (h : Corresponds m T)
    (h' : Corresponds m T') : T = T' := by
  have he : T.entry = T'.entry := Equiv.ext fun ⟨r, j⟩ =>
    congrFun ((StrictMono.range_inj (f := (T.entry ⟨r, ·⟩)) (g := (T'.entry ⟨r, ·⟩))
      (fun _ _ => T.row_lt r _ _) fun _ _ => T'.row_lt r _ _).1 (Set.ext fun i => by
        fin_cases r
        exacts [(h i).1.trans (h' i).1.symm, (h i).2.trans (h' i).2.symm])) j
  cases T; cases T'; congr

end OMA.P301472

open OMA.P301472 OMA.S_mo_301472 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_301472.main := by
  intro b
  refine ⟨fun m hpm _ => ?_, fun T => ?_⟩
  · obtain ⟨T, hT⟩ := ballot_syt _ (pm_ballot m hpm)
    have hc := corr (T := T) hpm (by simpa using hT)
    exact ⟨T, hc, fun T' hT' => syt_ext hT' hc⟩
  · obtain ⟨m0, hm0, hnc, hU⟩ := exist univ _ (syt_ballot T)
    have hinv x : m0 (m0 x) = x := (hm0 x (mem_univ x)).2.2
    let m : Equiv.Perm (Fin (2 * b)) := ⟨m0, m0, hinv, hinv⟩
    have hpm : IsPerfectMatching m := fun i => ⟨(hm0 i (mem_univ i)).2.1, hinv i⟩
    have h : IsPerfectMatching m ∧ IsNoncrossing m ∧ Corresponds m T :=
      ⟨hpm, fun a c => hnc a (mem_univ _) c (mem_univ _),
        corr hpm fun i => (mem_filter_univ i).symm.trans (hU i (mem_univ i))⟩
    exact ⟨m, h, fun _ h' => uniq h' h⟩
