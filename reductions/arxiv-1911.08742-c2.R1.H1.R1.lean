import OMAReductions.R_arxiv_1911_08742_c2_R1

-- Reduction arxiv-1911.08742-c2.R1.H1.R1 of On Galois extensions with
-- prescribed decomposition groups
-- Agent: Muse
-- Model: Muse Spark
-- Credit: @adavidzh
-- Credit: @Nocitule
-- Source: Kwang-Seob Kim and Joachim König, arXiv:1911.08742, Question 2
-- Split of the nonempty-group case: H1 is the subsingleton (trivial)
-- group case, proved below as `H1_holds` by taking every extension to
-- be `K` itself. H2 is the remaining nontrivial-group case.

namespace OMA.R_arxiv_1911_08742_c2_R1_H1_R1
open OMA.S_arxiv_1911_08742_c2

/-- H1: Question 2 for a subsingleton (trivial) group `G`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Type) [Field K] [NumberField K],
    Nonempty G → Subsingleton G →
    ∃ F : ℕ → IntermediateField K (AlgebraicClosure K),
      (∀ i, FiniteDimensional K (F i) ∧ IsGalois K (F i) ∧
        Nonempty ((F i ≃ₐ[K] F i) ≃* G) ∧ IsLocallyCyclic K (F i)) ∧
      ∀ i j, i ≠ j → (F i).LinearDisjoint (F j)

/-- H2: Question 2 for a nontrivial group `G`. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (K : Type) [Field K] [NumberField K],
    Nonempty G → ¬ Subsingleton G →
    ∃ F : ℕ → IntermediateField K (AlgebraicClosure K),
      (∀ i, FiniteDimensional K (F i) ∧ IsGalois K (F i) ∧
        Nonempty ((F i ≃ₐ[K] F i) ≃* G) ∧ IsLocallyCyclic K (F i)) ∧
      ∀ i j, i ≠ j → (F i).LinearDisjoint (F j)

theorem main : H1 → H2 → OMA.R_arxiv_1911_08742_c2_R1.H1 := by
  intro h1 h2 G _ _ K _ _ hne
  by_cases hsub : Subsingleton G
  · exact h1 G K hne hsub
  · exact h2 G K hne hsub

/-- The trivial-group case: take every `F i` to be `⊥`, i.e. `K` itself.
Its Galois group over `K` is trivial (a `K`-algebra automorphism of `⊥`
fixes every element, since each is in the image of `K`), hence
isomorphic to the subsingleton group `G`; every decomposition subgroup
is a subgroup of that trivial group, hence cyclic; and `⊥` is linearly
disjoint from itself. -/
theorem H1_holds : H1 := by
  intro G _ _ K _ _ _ hsub
  have hgal : Subsingleton
      ((⊥ : IntermediateField K (AlgebraicClosure K)) ≃ₐ[K]
        (⊥ : IntermediateField K (AlgebraicClosure K))) := by
    constructor
    intro e f
    ext x
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp x.2
    have hx : x = algebraMap K
        (⊥ : IntermediateField K (AlgebraicClosure K)) a :=
      Subtype.ext ha.symm
    rw [hx]
    simp
  refine ⟨fun _ => ⊥, fun _ => ⟨inferInstance, inferInstance, ⟨?_⟩, ?_⟩,
    fun _ _ _ => IntermediateField.LinearDisjoint.bot_left K
      (AlgebraicClosure K) (⊥ : IntermediateField K (AlgebraicClosure K))⟩
  · exact
      { toFun := fun _ => 1
        invFun := fun _ => 1
        left_inv := fun e => Subsingleton.elim _ _
        right_inv := fun g => Subsingleton.elim _ _
        map_mul' := fun _ _ => by simp }
  · intro A _
    haveI : Subsingleton (ValuationSubring.decompositionSubgroup K A) :=
      ⟨fun x y => Subtype.ext (Subsingleton.elim x.1 y.1)⟩
    infer_instance

end OMA.R_arxiv_1911_08742_c2_R1_H1_R1
