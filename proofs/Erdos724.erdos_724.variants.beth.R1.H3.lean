import OMAReductions.R_Erdos724_erdos_724_variants_beth_R1

/-!
Wilson’s truncated transversal design recursion. The array gluing argument generalizes the four-column construction of @ptc-prover-bot in merged PR 3230, commit 02c8589. The arbitrary-size Latin square family and its conversion to and from an orthogonal array are supplied here.
-/
/-! Generalized from @ptc-prover-bot, merged PR 3230, commit 02c8589. -/
namespace W724
open Finset Erdos724 Function

def IsOA {α : Type*} (k : ℕ) (S : Set (Fin k → α)) : Prop :=
  ∀ a b : Fin k, a ≠ b → Set.BijOn (fun r => (r a, r b)) S Set.univ

lemma inj_of {α : Type*} {k : ℕ} {S : Set (Fin k → α)} (h : IsOA k S) {a b : Fin k} (hab : a ≠ b)
    {r r' : Fin k → α} (hr : r ∈ S) (hr' : r' ∈ S) (h1 : r a = r' a) (h2 : r b = r' b) : r = r' :=
  (h a b hab).injOn hr hr' (Prod.ext h1 h2)

lemma ex_of {α : Type*} {k : ℕ} {S : Set (Fin k → α)} (h : IsOA k S) {a b : Fin k} (hab : a ≠ b)
    (x y : α) : ∃ r ∈ S, r a = x ∧ r b = y := by
  simpa [Prod.ext_iff] using (h a b hab).surjOn (Set.mem_univ (x, y))

variable {T U M : Type*} {d : ℕ}

def row (β : Fin (d+1) → T) (k : U) (r : Fin d → Option M) : Fin d → (T × M) ⊕ U :=
  fun g => (r g).elim (.inr k) fun v => .inl (β g.castSucc, v)

lemma row_inr {β : Fin (d+1) → T} {k v : U} {r : Fin d → Option M} {g} (h : row β k r g = .inr v) :
    r g = none := by
  unfold row at h; cases hr : r g <;> simp [hr] at h ⊢

theorem glue [Nonempty U] {S5 : Set (Fin (d+1) → T)} {S3 : Set (Fin d → M)}
    {S4 : Set (Fin d → Option M)} {SU : Set (Fin d → U)} {ι : U → T}
    (h5 : IsOA (d+1) S5) (h3 : IsOA d S3) (h4 : IsOA d S4) (hnone : (fun _ => none) ∈ S4)
    (hU : IsOA d SU) (hι : Injective ι) : ∃ S : Set (Fin d → (T × M) ⊕ U), IsOA d S := by
  classical
  let κ (β : Fin (d+1) → T) := invFun ι (β (.last d))
  let R (β : Fin (d+1) → T) : Set (Fin d → Option M) :=
    if ι (κ β) = β (.last d) then S4 \ {fun _ => none} else (fun q g => some (q g)) '' S3
  refine ⟨{x | ∃ β ∈ S5, ∃ r ∈ R β, x = row β (κ β) r} ∪ (fun q g => .inr (q g)) '' SU,
    fun a b hab => ⟨Set.mapsTo_univ _ _, ?_, ?_⟩⟩
  · have h1 : ∀ β, ∀ r ∈ R β, ∀ g, r g = none → ι (κ β) = β (.last d) := fun β r hr g hg => by
      refine by_contra fun h => ?_
      simp [R, h] at hr
      obtain ⟨q,-,rfl⟩ := hr
      cases hg
    have nn : ∀ β, ∀ r ∈ R β, r a = none → r b = none → False := fun β r hr pa pb => by
      simp [R, h1 β r hr a pa] at hr
      exact hr.2 (inj_of h4 hab hr.1 hnone pa pb)
    have inj : ∀ β, ∀ r ∈ R β, ∀ s ∈ R β, r a = s a → r b = s b → r = s := fun β r hr s hs ea eb => by
      by_cases h : ι (κ β) = β (.last d) <;> simp [R, h] at hr hs
      · exact inj_of h4 hab hr.1 hs.1 ea eb
      · obtain ⟨q,hq,rfl⟩ := hr
        obtain ⟨q',hq',rfl⟩ := hs
        rw [inj_of h3 hab hq hq' (Option.some.inj ea) (Option.some.inj eb)]
    rintro _ (⟨β,hβ,r,hr,rfl⟩|⟨r,hr,rfl⟩) _ (⟨γ,hγ,s,hs,rfl⟩|⟨s,hs,rfl⟩) e <;>
      obtain ⟨x,y⟩ := Prod.mk.inj e
    · have E g (h : row β (κ β) r g = row γ (κ γ) s g) : r g = s g ∧
          (r g = none → β (.last d) = γ (.last d)) ∧ (r g ≠ none → β g.castSucc = γ g.castSucc) := by
        unfold row at h
        cases hr' : r g <;> cases hs' : s g <;> simp [hr', hs'] at h ⊢
        · rw [← h1 β r hr g hr', ← h1 γ s hs g hs', h]
        · exact h.symm
      obtain ⟨ea,la,ta⟩ := E a x
      obtain ⟨eb,lb,tb⟩ := E b y
      obtain rfl : β = γ := by
        by_cases pa : r a = none <;> by_cases pb : r b = none
        · exact (nn β r hr pa pb).elim
        · exact inj_of h5 (Fin.castSucc_ne_last b) hβ hγ (tb pb) (la pa)
        · exact inj_of h5 (Fin.castSucc_ne_last a) hβ hγ (ta pa) (lb pb)
        · exact inj_of h5 (by simpa using hab) hβ hγ (ta pa) (tb pb)
      rw [inj β r hr s hs ea eb]
    · exact (nn β r hr (row_inr x) (row_inr y)).elim
    · exact (nn γ s hs (row_inr x.symm) (row_inr y.symm)).elim
    · rw [inj_of hU hab hr hs (Sum.inr.inj x) (Sum.inr.inj y)]
  · have mix : ∀ a b : Fin d, a ≠ b → ∀ p α k, ∃ β ∈ S5, ∃ r ∈ R β,
        row β (κ β) r a = .inl (p, α) ∧ row β (κ β) r b = .inr k := fun a b hab p α k => by
      obtain ⟨β,hβ,e1,e2⟩ := ex_of h5 (Fin.castSucc_ne_last a) p (ι k)
      obtain ⟨r,hr,r1,r2⟩ := ex_of h4 hab (some α) none
      have : κ β = k := by simp [κ, e2, leftInverse_invFun hι k]
      refine ⟨β,hβ,r,?_,by simp [row, r1, e1],by simp [row, r2, this]⟩
      simp [R, this, e2]
      exact ⟨hr, fun h => by simp [h] at r1⟩
    rintro ⟨P|k, Q|k'⟩ -
    · obtain ⟨β,hβ,e1,e2⟩ := ex_of h5 (show a.castSucc ≠ b.castSucc by simpa using hab) P.1 Q.1
      obtain ⟨r,hr,r1,r2⟩ : ∃ r ∈ R β, r a = some P.2 ∧ r b = some Q.2 := by
        by_cases h : ι (κ β) = β (.last d)
        · obtain ⟨r,hr,r1,r2⟩ := ex_of h4 hab (some P.2) (some Q.2)
          exact ⟨r, by simp [R, h]; exact ⟨hr, fun h => by simp [h] at r1⟩, r1, r2⟩
        · obtain ⟨r,hr,r1,r2⟩ := ex_of h3 hab P.2 Q.2
          exact ⟨fun g => some (r g), by simp only [R, if_neg h]; exact ⟨r, hr, rfl⟩, by simp [r1], by simp [r2]⟩
      exact ⟨_, .inl ⟨β,hβ,r,hr,rfl⟩, by simp [row, r1, r2, e1, e2]⟩
    · obtain ⟨β,hβ,r,hr,h⟩ := mix a b hab P.1 P.2 k'
      exact ⟨_, .inl ⟨β,hβ,r,hr,rfl⟩, Prod.ext h.1 h.2⟩
    · obtain ⟨β,hβ,r,hr,h⟩ := mix b a hab.symm Q.1 Q.2 k
      exact ⟨_, .inl ⟨β,hβ,r,hr,rfl⟩, Prod.ext h.2 h.1⟩
    · obtain ⟨r,hr,r1,r2⟩ := ex_of hU hab k k'
      exact ⟨_, .inr ⟨r,hr,rfl⟩, by simp [r1, r2]⟩

lemma input {s n : ℕ} (h : s ≤ maxMOLS n) : ∃ f : Fin n × Fin n → Fin (s+2) → Fin n,
    ∀ {β : Type} (e : Fin (s+2) → Fin n ≃ β), IsOA (s+2) (Set.range fun p i => e i (f p i)) := by
  classical
  obtain ⟨S,hS,hp⟩ : maxMOLS n ∈ _ := Nat.sSup_mem ⟨0,∅,rfl,by simp⟩ ⟨_, fun _ ⟨S,h,_⟩ => h ▸ S.card_le_univ⟩
  obtain ⟨E⟩ := Embedding.nonempty_of_card_le (α := Fin s) (β := S) (by simp [hS, h])
  let f (p : Fin n × Fin n) : Fin (s+2) → Fin n := Fin.cons p.1 (Fin.cons p.2 fun v => (E v).1.mat p.1 p.2)
  refine ⟨f, fun e c d hcd => ?_⟩
  have inj : Injective fun p => (f p c, f p d) := by
    suffices ∀ c d : Fin (s+2), c < d → Injective fun p => (f p c, f p d) by
      obtain h | h := hcd.lt_or_gt
      exacts [this c d h, Prod.swap_injective.comp (this d c h)]
    intro c d
    refine Fin.cases ?_ (Fin.cases ?_ fun u => ?_) c <;> refine Fin.cases ?_ (Fin.cases ?_ fun v => ?_) d <;> intro h <;> simp at h
    · exact fun _ _ q => q
    · rintro ⟨i,j⟩ ⟨_,_⟩ q
      simp [f] at q
      obtain ⟨rfl, q⟩ := q
      rw [(E v).1.row_injective i q]
    · rintro ⟨i,j⟩ ⟨_,_⟩ q
      simp [f] at q
      obtain ⟨rfl, q⟩ := q
      rw [(E v).1.col_injective j q]
    · exact hp (E u).2 (E v).2 (Subtype.coe_injective.ne (E.injective.ne h.ne))
  have hg : Injective fun p => (e c (f p c), e d (f p d)) := ((e c).prodCongr (e d)).injective.comp inj
  refine ⟨Set.mapsTo_univ _ _, Injective.injOn_range hg, fun y _ => ?_⟩
  obtain ⟨p,q⟩ := hg.surjective_of_finite ((e c).prodCongr (e d)) y
  exact ⟨_, ⟨p,rfl⟩, q⟩

theorem output {s n : ℕ} (hn : 2≤n) {α : Type*} (e : α ≃ Fin n)
    {S : Set (Fin (s+2) → α)} (h : IsOA (s+2) S) : s ≤ maxMOLS n := by
  classical
  let c (i : Fin s) := i.succ.succ
  have hc (i) : (0 : Fin (s+2)) ≠ c i ∧ (1 : Fin (s+2)) ≠ c i := by simp [c, Fin.ext_iff]
  choose g hS h0 h1 using fun p : Fin n × Fin n => ex_of h (a := 0) (b := 1) (by simp) (e.symm p.1) (e.symm p.2)
  have key {u v : Fin (s+2)} (huv : u≠v) {p q} (hu : g p u = g q u) (hv : g p v = g q v) : p = q := by
    have eq := inj_of h huv (hS p) (hS q) hu hv
    exact Prod.ext (e.symm.injective (by rw [← h0, ← h0, eq])) (e.symm.injective (by rw [← h1, ← h1, eq]))
  let L (i : Fin s) : LatinSquare n := {
    mat := fun x y => e (g (x,y) (c i))
    row_injective := fun x y z q => congrArg Prod.snd (key (hc i).1 ((h0 (x,y)).trans (h0 (x,z)).symm) (e.injective q))
    col_injective := fun y x z q => congrArg Prod.fst (key (hc i).2 ((h1 (x,y)).trans (h1 (z,y)).symm) (e.injective q)) }
  have horth : Pairwise fun i j => IsOrthogonal (L i) (L j) := fun i j hij p q w =>
    key (fun E => hij (by simpa [c] using E)) (e.injective (Prod.mk.inj w).1) (e.injective (Prod.mk.inj w).2)
  have hinj : Injective L := fun i j E => by
    by_contra hij
    have hh := horth hij; simp only [E] at hh
    have := Fintype.card_le_of_injective (fun p : Fin n × Fin n => (L j).mat p.1 p.2) fun p q w => hh (Prod.ext w w)
    simp at this; nlinarith
  refine le_csSup ⟨_, fun _ ⟨S,h,_⟩ => h ▸ S.card_le_univ⟩ ⟨univ.map ⟨L,hinj⟩,by simp,?_⟩
  simpa using horth.range_pairwise

theorem wilson : OMA.R_Erdos724_erdos_724_variants_beth_R1.H3 := by
  intro m t u s hm hu hut h1 h2 h3 h4
  have : Nonempty (Fin u) := ⟨⟨0, hu⟩⟩
  obtain ⟨A,hA⟩ := input h3
  obtain ⟨B,hB⟩ := input h1
  obtain ⟨C,hC⟩ := input h2
  obtain ⟨D,hD⟩ := input h4
  obtain ⟨S,hS⟩ := glue (hA fun _ => .refl _) (hB fun _ => .refl _) (hC fun i => finSuccEquiv' (C 0 i))
    ⟨0, funext fun _ => finSuccEquiv'_at _⟩ (hD fun _ => .refl _) (Fin.castLEEmb hut).injective
  exact output (by nlinarith) (Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])) hS
end W724


theorem OMA.solution : OMA.R_Erdos724_erdos_724_variants_beth_R1.H3 := W724.wilson
