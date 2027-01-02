import OMAReductions.R_LovaszConjecture_lovasz_conjecture_R5
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic

-- Proof of LovaszConjecture.lovasz_conjecture.R5.H1:
-- Every finite connected abelian-translation-invariant graph (every connected abelian Cayley
-- graph) has a Hamiltonian path, proved by the snake-across-cosets induction on generators.

private lemma abelian_subgroup_hamPath {A : Type} [Fintype A] [AddCommGroup A] (G : SimpleGraph A)
    (htrans : ∀ a b c : A, G.Adj b c → G.Adj (a + b) (a + c)) (S : Finset A) (hS : ∀ g ∈ S, G.Adj 0 g) :
    ∃ L : List A, L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj ∧
      ∀ x : A, x ∈ L ↔ x ∈ AddSubgroup.closure (S : Set A) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[0], by simp, by simp, by simp, by simp⟩
  | insert g S _ ih =>
    rw [Finset.forall_mem_insert] at hS
    obtain ⟨L', hne', hnd', hch', hcov'⟩ := ih hS.2
    rw [Finset.coe_insert, Set.insert_eq, AddSubgroup.closure_union, ← AddSubgroup.zmultiples_eq_closure]
    generalize AddSubgroup.closure (S : Set A) = H at hcov' ⊢
    have hex : ∃ k : ℕ, 0 < k ∧ k • g ∈ H := by
      obtain ⟨k, hk, h⟩ := (isOfFinAddOrder_of_finite g).exists_nsmul_eq_zero
      exact ⟨k, hk, h ▸ H.zero_mem⟩
    obtain ⟨hr, hrH⟩ := Nat.find_spec hex
    have hM := Function.Iterate.rec (fun M : List A => M.Perm L' ∧ M.IsChain G.Adj) (a := L')
      ⟨.refl L', hch'⟩ (f := List.reverse)
      (fun M h => ⟨M.reverse_perm.trans h.1, List.isChain_reverse.2 (h.2.imp fun _ _ h => h.symm)⟩)
    let B : ℕ → List A := fun j => (List.reverse^[j] L').map (j • g + ·)
    have hB : ∀ j x, x ∈ B j ↔ ∃ h ∈ H, j • g + h = x := fun j x => by
      simp [B, (hM j).1.mem_iff, hcov']
    have hne : ∀ j, B j ≠ [] := fun j => List.ne_nil_of_mem ((hB j _).2 ⟨0, H.zero_mem, rfl⟩)
    refine ⟨(List.range (Nat.find hex)).flatMap B, ?_, ?_, ?_, fun x => ?_⟩
    · exact List.ne_nil_of_mem (List.mem_flatMap.2 ⟨0, List.mem_range.2 hr, (hB 0 _).2 ⟨0, H.zero_mem, rfl⟩⟩)
    · refine List.nodup_flatMap.2 ⟨fun j _ => ((hM j).1.nodup_iff.2 hnd').map (add_right_injective _),
        List.pairwise_lt_range.imp_of_mem fun {i j} _ hj hij x hx hy => ?_⟩
      obtain ⟨h₁, hh₁, rfl⟩ := (hB _ _).1 hx
      obtain ⟨h₂, hh₂, h⟩ := (hB _ _).1 hy
      rw [List.mem_range] at hj
      refine Nat.find_min hex (show j - i < Nat.find hex by omega) ⟨by omega, ?_⟩
      rw [show (j - i) • g = h₁ - h₂ by rw [sub_nsmul _ hij.le]; linear_combination (norm := abel) h]
      exact H.sub_mem hh₁ hh₂
    · rw [List.flatMap_def, List.isChain_flatten (by simp [hne]), List.forall_mem_map, List.isChain_map,
        List.isChain_range]
      refine ⟨fun j _ => (List.isChain_map _).2 ((hM j).2.imp fun _ _ h => htrans _ _ _ h), fun m _ => ?_⟩
      simp only [B, Function.iterate_succ_apply', List.getLast?_map, List.head?_map, List.head?_reverse,
        Option.mem_def, Option.map_eq_some_iff]
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      cases ha.symm.trans hb
      simpa [succ_nsmul, add_right_comm] using htrans (m • g + a) 0 g hS.1
    · simp only [List.mem_flatMap, List.mem_range, hB, AddSubgroup.mem_sup]
      constructor
      · rintro ⟨j, _, h, hh, rfl⟩
        exact ⟨_, nsmul_mem (AddSubgroup.mem_zmultiples g) j, h, hh, rfl⟩
      · rintro ⟨y, hy, h, hh, rfl⟩
        obtain ⟨k, rfl⟩ := mem_multiples_iff_mem_zmultiples.2 hy
        refine ⟨k % Nat.find hex, Nat.mod_lt _ hr, (k / Nat.find hex) • (Nat.find hex • g) + h,
          H.add_mem (H.nsmul_mem hrH _) hh, ?_⟩
        rw [← add_assoc, ← mul_nsmul, ← add_nsmul, Nat.mod_add_div]

open SimpleGraph in
theorem OMA.solution : OMA.R_LovaszConjecture_lovasz_conjecture_R5.H1 := by
  classical
  rintro n G _ hconn ⟨A, _, e, htrans⟩
  have := Fintype.ofEquiv _ e.symm
  obtain ⟨L, hne, hnd, hch, hcov⟩ := abelian_subgroup_hamPath (G.comap e) htrans
    {x | G.Adj (e 0) (e x)} (by simp)
  have hall : ∀ v, e.symm v ∈ L := fun v => by
    rw [hcov]
    induction (reachable_iff_reflTransGen _ _).1 (hconn (e 0) v) with
    | refl => simp
    | @tail u v _ huv ih =>
      have : e.symm v - e.symm u ∈
          AddSubgroup.closure (({x | G.Adj (e 0) (e x)} : Finset A) : Set A) :=
        AddSubgroup.subset_closure (by
          simpa [neg_add_eq_sub] using htrans (-e.symm u) (e.symm u) (e.symm v) (by simpa))
      simpa using add_mem this ih
  exact ⟨_, _, Walk.ofSupport (L.map e) (by simpa) ((List.isChain_map _).2 hch), fun v => by
    rw [Walk.support_ofSupport]
    exact List.count_eq_one_of_mem (hnd.map e.injective)
      (List.mem_map.2 ⟨_, hall v, e.apply_symm_apply v⟩)⟩
