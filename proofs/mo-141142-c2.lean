import OMAStatements.S_mo_141142_c2

open Finset OMA.S_mo_141142_c2

namespace MatchingCount

variable {n k : ℕ} {H M : Finset (Finset (Fin n))} {e : Finset (Fin n)}

lemma mem_pm : M ∈ perfectMatchings H ↔ M ⊆ H ∧ ∀ v : Fin n, (starAt M v).card = 1 := by
  simp only [perfectMatchings, mem_filter, mem_powerset]

lemma count_filter {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  simpa only [Nat.cast_id] using (natCast_card_filter (R := ℕ) p s)

lemma incidence (hu : ∀ f ∈ H, f.card = k) (hs : M ⊆ H) :
    ∑ v : Fin n, (starAt M v).card = M.card * k := by
  simp only [starAt, count_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro f hf
  exact (card_eq_sum_ite (subset_univ f)).symm.trans (hu f (hs hf))

lemma size_pm (hu : ∀ f ∈ H, f.card = k) (h : M ∈ perfectMatchings H) :
    M.card * k = n := by
  rw [← incidence hu (mem_pm.mp h).1]
  simp [(mem_pm.mp h).2]

/- 已知所选边的总大小为 n 时，覆盖等价于恰好覆盖一次。 -/
def missed (M : Finset (Finset (Fin n))) :=
  univ.filter fun v : Fin n => ∀ f ∈ M, v ∉ f

lemma mem_missed {v : Fin n} : v ∈ missed M ↔ ∀ f ∈ M, v ∉ f := by
  simp [missed]

lemma covers_iff : missed M = ∅ ↔ ∀ v : Fin n, 1 ≤ (starAt M v).card := by
  simp [Finset.eq_empty_iff_forall_notMem, mem_missed, starAt, one_le_card,
    Finset.filter_nonempty_iff]

lemma exact_cover (hu : ∀ f ∈ H, f.card = k) (hs : M ⊆ H)
    (hc : M.card * k = n) (hm : missed M = ∅) : M ∈ perfectMatchings H := by
  have hle : ∀ v ∈ (univ : Finset (Fin n)), 1 ≤ (starAt M v).card :=
    fun v _ => covers_iff.mp hm v
  have hsum : (∑ _v : Fin n, (1 : ℕ)) = ∑ v : Fin n, (starAt M v).card := by
    rw [incidence hu hs, hc]
    simp
  exact mem_pm.mpr ⟨hs, fun v => ((sum_eq_sum_iff_of_le hle).mp hsum v (mem_univ v)).symm⟩

/- 对未覆盖点做容斥，先交换求和次序，再用二项式恒等式消去漏点的候选。 -/
lemma sieve {α β : Type} [DecidableEq β] (C : Finset α) (V : Finset β)
    (D : α → Finset β) (hd : ∀ a ∈ C, D a ⊆ V) :
    (∑ X ∈ V.powerset, (-1 : ℤ) ^ X.card *
      ((C.filter fun a => X ⊆ D a).card : ℤ)) =
      ((C.filter fun a => D a = ∅).card : ℤ) := by
  simp only [natCast_card_filter, mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_filter]
  have h : (V.powerset.filter fun X => X ⊆ D a) = (D a).powerset := by
    ext X
    simp only [mem_filter, mem_powerset]
    exact ⟨And.right, fun hx => ⟨hx.trans (hd a ha), hx⟩⟩
  rw [h, sum_powerset_neg_one_pow_card]

lemma candidates (m : ℕ) {X : Finset (Fin n)} (hx : X ∈ (eᶜ).powerset) :
    ((H.erase e).powersetCard m).filter (fun M => X ⊆ missed (insert e M)) =
      ((H.erase e).filter fun f => Disjoint X f).powersetCard m := by
  ext M
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hs, hc⟩, h⟩
    refine ⟨fun f hf => mem_filter.mpr ⟨hs hf, disjoint_left.mpr ?_⟩, hc⟩
    exact fun _ hv => mem_missed.mp (h hv) f (mem_insert_of_mem hf)
  · rintro ⟨hs, hc⟩
    refine ⟨⟨fun f hf => (mem_filter.mp (hs hf)).1, hc⟩, ?_⟩
    intro v hv
    apply mem_missed.mpr
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact mem_compl.mp (mem_powerset.mp hx hv)
    · exact disjoint_left.mp (mem_filter.mp (hs hf)).2 hv

lemma sieve_count (m : ℕ) (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) :
    (∑ X ∈ (eᶜ).powerset, (-1 : ℤ) ^ X.card *
      (((H.erase e).filter fun f => Disjoint X f).card.choose m : ℤ)) =
    ((((H.erase e).powersetCard m).filter fun M => missed (insert e M) = ∅).card : ℤ) := by
  have hs : ∀ M ∈ (H.erase e).powersetCard m, missed (insert e M) ⊆ eᶜ :=
    fun _ _ _ hv => mem_compl.mpr (mem_missed.mp hv e (mem_insert_self _ _))
  rw [← sieve _ _ (fun M => missed (insert e M)) hs]
  refine sum_congr rfl fun X hx => ?_
  rw [candidates m hx, card_powersetCard]

def through (H : Finset (Finset (Fin n))) (e : Finset (Fin n)) :=
  ((perfectMatchings H).filter fun M => e ∈ M).card

lemma root_count (hk : 0 < k) (hu : ∀ f ∈ H, f.card = k) (he : e ∈ H) :
    (through H e : ℤ) = completionSum H k e := by
  unfold completionSum through
  split
  next hd =>
    rw [sieve_count]
    apply congrArg (Nat.cast : ℕ → ℤ)
    refine card_bij' (fun M _ => M.erase e) (fun M _ => insert e M) ?_ ?_ ?_ ?_
    · intro M hM
      obtain ⟨hp, hm⟩ := mem_filter.mp hM
      obtain ⟨hs, hc⟩ := mem_pm.mp hp
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
      · intro f hf
        exact mem_erase.mpr ⟨(mem_erase.mp hf).1, hs (mem_erase.mp hf).2⟩
      · have hdiv := Nat.mul_div_cancel M.card hk
        rw [size_pm hu hp] at hdiv
        rw [card_erase_of_mem hm, hdiv]
      · rw [insert_erase hm, covers_iff]
        exact fun v => (hc v).ge
    · intro M hM
      obtain ⟨hs, hcov⟩ := mem_filter.mp hM
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp hs
      have hne : e ∉ M := fun h => notMem_erase _ _ (hsub h)
      refine mem_filter.mpr ⟨exact_cover hu ?_ ?_ hcov, mem_insert_self _ _⟩
      · exact insert_subset he (hsub.trans (erase_subset _ _))
      · have hkn : k ≤ n := by
          rw [← hu e he]
          simpa using card_le_univ e
        rw [card_insert_of_notMem hne, hc, Nat.sub_add_cancel (Nat.div_pos hkn hk),
          Nat.div_mul_cancel hd]
    · exact fun M hM => insert_erase (mem_filter.mp hM).2
    · intro M hM
      have hs := (mem_powersetCard.mp (mem_filter.mp hM).1).1
      exact erase_insert (fun h => notMem_erase _ _ (hs h))
  next hd =>
    have h : ((perfectMatchings H).filter fun M => e ∈ M) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro M hM
      exact hd ⟨M.card, by rw [mul_comm, size_pm hu (mem_filter.mp hM).1]⟩
    rw [h, card_empty, Nat.cast_zero]

/- 顶点置换作用在边集和匹配上，保留各顶点的覆盖次数。 -/
lemma star_map (σ : Equiv.Perm (Fin n)) (M : Finset (Finset (Fin n))) (v : Fin n) :
    (starAt (σ.finsetCongr.finsetCongr M) (σ v)).card = (starAt M v).card := by
  unfold starAt
  rw [Equiv.finsetCongr_apply, filter_map, card_map]
  congr 1
  apply filter_congr
  intro f _
  change σ.toEmbedding v ∈ f.map σ.toEmbedding ↔ v ∈ f
  exact mem_map' _

lemma through_eq (ht : EdgeTransitive H) (he : e ∈ H) {f} (hf : f ∈ H) :
    through H e = through H f := by
  obtain ⟨σ, hσ, rfl⟩ := ht e he f hf
  apply card_equiv σ.finsetCongr.finsetCongr
  intro M
  simp only [mem_filter, mem_pm]
  have hsub : σ.finsetCongr.finsetCongr M ⊆ H ↔ M ⊆ H := by
    conv_lhs => rhs; rw [← hσ]
    exact map_subset_map
  have hmem : σ.finsetCongr e ∈ σ.finsetCongr.finsetCongr M ↔ e ∈ M :=
    mem_map' σ.finsetCongr.toEmbedding
  rw [hsub, hmem, σ.surjective.forall (p := fun v =>
    (starAt (σ.finsetCongr.finsetCongr M) v).card = 1)]
  simp only [star_map]

/- 对 (匹配, 所选边) 的关联对做双计数。 -/
lemma count_hits (ht : EdgeTransitive H) (he : e ∈ H)
    {F : Finset (Finset (Fin n))} (hs : F ⊆ H) :
    ∑ M ∈ perfectMatchings H, (F ∩ M).card = F.card * through H e := by
  have h (M : Finset (Finset (Fin n))) : F ∩ M = F.filter fun f => f ∈ M := by
    ext
    simp
  simp only [h, count_filter]
  rw [sum_comm]
  apply sum_const_nat
  intro f hf
  rw [← count_filter]
  exact through_eq ht (hs hf) he

lemma star_hits {v : Fin n} (hM : M ∈ perfectMatchings H) :
    (starAt H v ∩ M).card = 1 := by
  obtain ⟨hs, hc⟩ := mem_pm.mp hM
  have h : starAt H v ∩ M = starAt M v := by
    ext f
    simp only [starAt, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs h.1, h.2⟩, h.1⟩⟩
  rw [h, hc]

lemma count_all (ht : EdgeTransitive H) (he : e ∈ H) (v : Fin n) :
    (perfectMatchings H).card = (starAt H v).card * through H e := by
  have hs : starAt H v ⊆ H := filter_subset _ _
  rw [← count_hits ht he hs, sum_const_nat (m := 1) (fun _ h => star_hits h), mul_one]

lemma blocks_iff {F : Finset (Finset (Fin n))} :
    ¬ (perfectMatchings (H \ F)).Nonempty ↔
      ∀ M ∈ perfectMatchings H, 1 ≤ (F ∩ M).card := by
  constructor
  · intro hb M hM
    obtain ⟨hs, hc⟩ := mem_pm.mp hM
    apply one_le_card.mpr
    by_contra h
    apply hb
    refine ⟨M, mem_pm.mpr ⟨?_, hc⟩⟩
    intro f hf
    exact mem_sdiff.mpr ⟨hs hf, fun hF => h ⟨f, mem_inter.mpr ⟨hF, hf⟩⟩⟩
  · rintro hb ⟨M, hM⟩
    obtain ⟨hs, hc⟩ := mem_pm.mp hM
    have hp := mem_pm.mpr ⟨hs.trans sdiff_subset, hc⟩
    obtain ⟨f, hf⟩ := one_le_card.mp (hb M hp)
    exact (mem_sdiff.mp (hs (mem_inter.mp hf).2)).2 (mem_inter.mp hf).1

lemma min_blocker (ht : EdgeTransitive H) (he : e ∈ H) (hr : 0 < through H e)
    {d : ℕ} (hd : (perfectMatchings H).card = d * through H e)
    {F : Finset (Finset (Fin n))} (hs : F ⊆ H)
    (hb : ¬ (perfectMatchings (H \ F)).Nonempty) :
    d ≤ F.card ∧ (F.card = d ↔ ∀ M ∈ perfectMatchings H, (F ∩ M).card = 1) := by
  have hle := blocks_iff.mp hb
  have hsum := sum_le_sum hle
  have heq := sum_eq_sum_iff_of_le hle
  rw [sum_const, smul_eq_mul, mul_one, hd, count_hits ht he hs] at hsum heq
  refine ⟨(mul_le_mul_iff_left₀ hr).mp hsum, ?_⟩
  constructor
  · intro h M hM
    exact (heq.mp (by rw [h]) M hM).symm
  · intro h
    exact mul_right_cancel₀ hr.ne' (heq.mpr fun M hM => (h M hM).symm).symm

end MatchingCount

open MatchingCount

theorem OMA.solution : type_of% @OMA.S_mo_141142_c2.main := by
  intro n k hk H hu ht e he
  obtain ⟨v, hv⟩ := card_pos.mp ((hu e he).symm ▸ hk : 0 < e.card)
  have hd : 0 < (starAt H v).card := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hv⟩⟩
  have hall := count_all ht he v
  have hpos : (perfectMatchings H).Nonempty ↔ 0 < through H e := by
    rw [← card_pos, hall, Nat.mul_pos_iff_of_pos_left hd]
  dsimp only
  rw [← root_count hk hu he]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast hpos
  · intro f hf
    exact congrArg (Nat.cast : ℕ → ℤ) (through_eq ht hf he)
  · intro w
    exact_mod_cast count_all ht he w
  · intro hp
    have hr := hpos.mp hp
    refine ⟨(starAt H v).card, hd, ?_, fun _ hs hb => min_blocker ht he hr hall hs hb⟩
    intro w
    refine ⟨mul_right_cancel₀ hr.ne' ((count_all ht he w).symm.trans hall), ?_⟩
    exact blocks_iff.mpr fun _ hM => (star_hits hM).ge
