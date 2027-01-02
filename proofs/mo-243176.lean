import OMAStatements.S_mo_243176
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section

open OMA.S_mo_243176

namespace OMA.P_mo_243176

/-- The directed poset of countable subsets of the uncountable set `Set ℕ`. -/
abbrev Idx := {s : Set (Set ℕ) // s.Countable}

instance : SemilatticeSup Idx := Subtype.semilatticeSup fun _ _ => Set.Countable.union

/-- Injections `α → ℕ` with infinite complement. -/
def F (α : Idx) := {f : α.1 → ℕ // f.Injective ∧ (Set.range f)ᶜ.Infinite}

def res {α β : Idx} (h : α ≤ β) (f : F β) : F α :=
  ⟨f.1 ∘ Set.inclusion h, f.2.1.comp (Set.inclusion_injective h),
    f.2.2.mono (Set.compl_subset_compl.2 (Set.range_comp_subset_range _ _))⟩

lemma res_surjective {α β : Idx} (h : α ≤ β) : (res h).Surjective := by
  classical
  intro f
  have := f.2.2.to_subtype
  have := β.2.to_subtype
  let e := Infinite.natEmbedding ↥(Set.range f.1)ᶜ
  obtain ⟨j, hj⟩ := Countable.exists_injective_nat β.1
  refine ⟨⟨fun x => if hx : x.1 ∈ α.1 then f.1 ⟨x, hx⟩ else e (2 * j x), fun x y h => ?_,
    Set.infinite_of_injective_forall_mem (f := fun k => (e (2 * k + 1)).1) (fun a b h => ?_)
      fun k ⟨x, hx⟩ => ?_⟩, Subtype.ext (funext fun x => dif_pos x.2)⟩
  · dsimp only at h
    split_ifs at h with hx hy hy
    · exact Subtype.ext (congrArg Subtype.val (f.2.1 h) :)
    · exact ((e _).2 ⟨_, h⟩).elim
    · exact ((e _).2 ⟨_, h.symm⟩).elim
    · exact hj (by have := e.injective (Subtype.ext h); omega)
  · have := e.injective (Subtype.ext h); omega
  · dsimp only at hx
    split_ifs at hx
    · exact (e _).2 ⟨_, hx⟩
    · have := e.injective (Subtype.ext hx); omega

lemma F_nonempty (α : Idx) : Nonempty (F α) :=
  (res_surjective (α := ⟨∅, Set.countable_empty⟩) (β := α) (Set.empty_subset _)
    ⟨fun x => x.2.elim, fun x => x.2.elim, Set.infinite_univ.mono fun _ _ ⟨x, _⟩ => x.2.elim⟩).nonempty

abbrev B (α : Idx) := F α →₀ ℚ

abbrev aug (α : Idx) : B α →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ 1

abbrev M (α : Idx) := B α × B α × ℚ

/-- The complex `ker aug → B α → ℚ → 0`, placed inside `M α`. -/
def P (α : Idx) : ℕ → Submodule ℚ (M α)
  | 0 => (LinearMap.ker (aug α)).prod ⊥
  | 1 => .prod ⊥ (.prod ⊤ ⊥)
  | 2 => .prod ⊥ (.prod ⊥ ⊤)
  | _ + 3 => ⊥

/-- The differential. -/
def D (α : Idx) : M α →ₗ[ℚ] M α :=
  .inr ℚ _ _ ∘ₗ .prodMap .id (aug α ∘ₗ .fst ℚ _ _)

/-- The contracting homotopy. -/
def H (α : Idx) : M α →ₗ[ℚ] M α :=
  let L : ℚ →ₗ[ℚ] B α := Finsupp.lsingle (F_nonempty α).some
  .prod ((L ∘ₗ aug α - .id) ∘ₗ .fst ℚ _ _ ∘ₗ .snd ℚ _ _) (.prod (-L ∘ₗ .snd ℚ _ _ ∘ₗ .snd ℚ _ _) 0)

def T {α β : Idx} (g : F β → F α) : M β →ₗ[ℚ] M α :=
  let m := Finsupp.lmapDomain ℚ ℚ g
  m.prodMap (m.prodMap .id)

lemma D_mem (α : Idx) : ∀ n, ∀ x ∈ P α n, D α x ∈ P α (n + 1) := by
  rintro (_|_|_|n) x hx <;> simp_all [P, D]

lemma H_mem (α : Idx) : ∀ n, ∀ x ∈ P α (n + 1), H α x ∈ P α n := by
  rintro (_|_|_|n) x hx <;> simp_all [P, H]

lemma T_mem {α β : Idx} (g : F β → F α) : ∀ n, ∀ x ∈ P β n, T g x ∈ P α n := by
  rintro (_|_|_|n) x hx <;> simp_all [P, T]

lemma aug_fst (α : Idx) : ∀ n, ∀ x ∈ P α n, aug α x.1 = 0 := by
  rintro (_|_|_|n) x hx <;> simp_all [P]

def C (α : Idx) : CochainComplex ℚ where
  obj n := P α n
  d n := (D α).restrict (D_mem α n)
  d_comp_d n x := Subtype.ext (by simp [D, LinearMap.restrict_apply, aug_fst α n x.1 x.2])

abbrev sys : InverseSystem ℚ Idx where
  obj := C
  map h := ⟨fun n => (T (res h)).restrict (T_mem _ n), fun _ _ => Subtype.ext
    (show D _ (T _ _) = T _ (D _ _) by simp [D, T])⟩
  map_refl α n x := Subtype.ext (Prod.ext Finsupp.mapDomain_id (Prod.ext Finsupp.mapDomain_id rfl))
  map_trans h₁ h₂ n x :=
    have m (v : B _) := Finsupp.mapDomain_comp (v := v) (f := res h₂) (g := res h₁)
    Subtype.ext (Prod.ext (m _) (Prod.ext (m _) rfl))

lemma sys_surjective {α β : Idx} (h : α ≤ β) (n : ℕ) : Function.Surjective ((sys.map h).f n) := by
  intro x
  obtain ⟨s, hs⟩ := (res_surjective h).hasRightInverse
  have hm (v : B α) : (v.mapDomain s).mapDomain (res h) = v := by
    rw [← Finsupp.mapDomain_comp, hs.comp_eq_id, Finsupp.mapDomain_id]
  exact ⟨⟨T s x.1, T_mem s n _ x.2⟩, Subtype.ext (Prod.ext (hm _) (Prod.ext (hm _) rfl))⟩

lemma contract (α : Idx) : ∃ s : ∀ n, (sys.obj α).obj (n + 1) →ₗ[ℚ] (sys.obj α).obj n,
    (∀ x, 0 - x = s 0 ((sys.obj α).d 0 x)) ∧
      ∀ n x, 0 - x = (sys.obj α).d n (s n x) + s (n + 1) ((sys.obj α).d (n + 1) x) := by
  refine ⟨fun n => (H α).restrict (H_mem α n), fun x => Subtype.ext ?_, fun n x => Subtype.ext ?_⟩
  · change 0 - x.1 = H α (D α x.1)
    have : aug α x.1.1 = 0 ∧ x.1.2 = 0 := x.2
    simp [H, D, this, Prod.ext_iff]
  · change 0 - x.1 = D α (H α x.1) + H α (D α x.1)
    have := aug_fst α _ _ x.2
    simp [H, D, this, Prod.ext_iff]
    abel

lemma sys_homotopyEquiv {α β : Idx} (h : α ≤ β) : IsChainHomotopyEquiv (sys.map h) := by
  obtain ⟨s, h1, h2⟩ := contract α
  obtain ⟨t, h3, h4⟩ := contract β
  exact ⟨⟨fun _ => 0, fun _ _ => by simp⟩, t, s, h3, h4, fun _ => by erw [map_zero, h1], fun _ _ => by erw [map_zero, h2]⟩

/-- The inverse limit of the free modules `B α` vanishes. -/
lemma lim_eq_zero (x : ∀ α, B α) (hx : ∀ {α β : Idx} (h : α ≤ β), (x β).mapDomain (res h) = x α) (α) :
    x α = 0 := by
  classical
  have hsub {α β : Idx} (h : α ≤ β) : (x α).support ⊆ (x β).support.image (res h) :=
    hx h ▸ Finsupp.mapDomain_support
  have hcard {α β : Idx} (h : α ≤ β) : (x α).support.card ≤ (x β).support.card :=
    (Finset.card_le_card (hsub h)).trans Finset.card_image_le
  choose s hs using fun n : Set.range fun α => (x α).support.card => n.2
  let γ : Idx := ⟨⋃ n, (s n).1, Set.countable_iUnion fun n => (s n).2⟩
  have hmax β : (x β).support.card ≤ (x γ).support.card :=
    (hs ⟨_, β, rfl⟩).symm.trans_le (hcard (Set.subset_iUnion (fun n => (s n).1) _))
  have key {β δ : Idx} (h : β ≤ δ) (h0 : γ ≤ β) :
      (x β).support = (x δ).support.image (res h) ∧ Set.InjOn (res h) (x δ).support := by
    have hc := (hmax δ).trans (hcard h0)
    have e := Finset.eq_of_subset_of_card_le (hsub h) (Finset.card_image_le.trans hc)
    exact ⟨e, Finset.card_image_iff.1 (Finset.card_image_le.antisymm (e ▸ hc))⟩
  rcases (x γ).support.eq_empty_or_nonempty with h0 | ⟨f₀, hf₀⟩
  · simpa [h0] using hmax α
  exfalso
  let β (u : Set ℕ) : Idx := ⟨γ.1 ∪ {u}, γ.2.union (Set.countable_singleton u)⟩
  have hβ u : γ ≤ β u := Set.subset_union_left
  choose g hg hg' using fun u => Finset.mem_image.1 ((key (hβ u) le_rfl).1.le hf₀)
  refine Function.cantor_injective (fun u => (g u).1 ⟨u, Or.inr rfl⟩) fun u v huv => ?_
  obtain ⟨k, hk, hk'⟩ := Finset.mem_image.1
    ((key ((hβ u).trans (le_sup_left (b := β v))) le_rfl).1.le hf₀)
  have h w (hw : β w ≤ β u ⊔ β v) : res hw k = g w :=
    (key (hβ w) le_rfl).2 ((key hw (hβ w)).1.ge (Finset.mem_image_of_mem _ hk)) (hg w)
      (hk'.trans (hg' w).symm)
  simp only [← h u le_sup_left, ← h v le_sup_right] at huv
  exact congrArg Subtype.val (k.2.1 huv)

end OMA.P_mo_243176

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243176.main) := by
  intro hmain
  let α₀ : OMA.P_mo_243176.Idx := ⟨∅, Set.countable_empty⟩
  have : Nonempty OMA.P_mo_243176.Idx := ⟨α₀⟩
  have hbij := hmain ℚ _ OMA.P_mo_243176.sys (fun _ _ => inferInstance)
    OMA.P_mo_243176.sys_surjective OMA.P_mo_243176.sys_homotopyEquiv α₀ 2
  let z : cocycles (invLimit OMA.P_mo_243176.sys) 2 :=
    ⟨⟨fun α => ⟨(0, 0, 1), by simp [OMA.P_mo_243176.P]⟩, fun _ => rfl⟩, rfl⟩
  have htarget : ∀ w : Cohomology (OMA.P_mo_243176.sys.obj α₀) 2, w = 0 := fun w => by
    obtain ⟨s, -, hs⟩ := OMA.P_mo_243176.contract α₀
    refine Submodule.Quotient.induction_on _ w fun c =>
      (Submodule.Quotient.mk_eq_zero _).2 ⟨-s 1 c.1, ?_⟩
    have hc : (OMA.P_mo_243176.sys.obj α₀).d 2 c.1 = 0 := c.2
    have := hs 1 c.1
    rw [hc, map_zero, add_zero, zero_sub] at this
    rw [map_neg, ← this, neg_neg]
    rfl
  have h0 : (Submodule.Quotient.mk z : Cohomology (invLimit OMA.P_mo_243176.sys) 2) = 0 :=
    hbij.1 ((htarget _).trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  have hy0 := OMA.P_mo_243176.lim_eq_zero (fun α => (y.1 α).1.2.1)
    (fun h => congrArg (fun v : OMA.P_mo_243176.P _ 1 => v.1.2.1) (y.2 h)) α₀
  have : OMA.P_mo_243176.aug α₀ (y.1 α₀).1.2.1 = 1 :=
    congrArg (fun v : OMA.P_mo_243176.P α₀ 2 => v.1.2.2) (congrFun (congrArg Subtype.val hy) α₀)
  rw [hy0, map_zero] at this
  exact zero_ne_one this

end
