import OMAReductions.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic

/-!
# Wolf (1968): Finitely Generated Nilpotent Groups Have Polynomial Growth

Elementary inductive proof along the upper central series of `G` establishing
`OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H2`.
Words of length at most `n` are the elements of the pointwise power `T ^ n` for `1 ∈ T`.
-/

section

open scoped commutatorElement Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

-- The one numerical inequality behind both length bounds.
private lemma pow_step (t k : ℕ) :
    (t + 1) ^ (k + 2) + ((t + 1) ^ (k + 1) + 1) ≤ (t + 1 + 1) ^ (k + 2) := by
  have : (t + 1) ^ (k + 1) < (t + 1 + 1) ^ (k + 1) := Nat.pow_lt_pow_left (by omega) (by omega)
  rw [pow_succ _ (k + 1), pow_succ _ (k + 1)]
  nlinarith [Nat.mul_le_mul_right (t + 1 + 1) this]

-- Moving `y ^ t` past `u` costs a correction term that is a word of polynomial length
-- in letters of lower central level.
private lemma conj_words (y : G) (k : ℕ) (U : Finset G)
    (hU : ∀ u ∈ U, u ∈ Subgroup.upperCentralSeries G k) :
    ∃ W : Finset G, 1 ∈ W ∧ (∀ w ∈ W, w ∈ Subgroup.upperCentralSeries G (k - 1)) ∧
      ∀ u ∈ U, ∀ t : ℕ, ⁅u⁻¹, (y ^ t)⁻¹⁆ ∈ W ^ (t + 1) ^ (k + 1) := by
  induction k generalizing U with
  | zero =>
    refine ⟨1, Finset.one_mem_one, by simp, fun u hu t => ?_⟩
    obtain rfl : u = 1 := by simpa using hU u hu
    simp
  | succ k ih =>
    let D := U.image fun u => ⁅u⁻¹, y⁻¹⁆
    have hD : ∀ w ∈ D, w ∈ Subgroup.upperCentralSeries G k :=
      Finset.forall_mem_image.2 fun u hu => inv_mem (hU u hu) _
    obtain ⟨W, h1, hW, h⟩ := ih _ hD
    have h1' := Finset.mem_union_right D h1
    refine ⟨D ∪ W, h1', Finset.forall_mem_union.2 ⟨hD, fun w hw =>
      Subgroup.upperCentralSeries_mono G (Nat.sub_le k 1) (hW w hw)⟩, fun u hu t => ?_⟩
    induction t with
    | zero => simp [h1]
    | succ t iht =>
      have hd := Finset.mem_image_of_mem (fun u => ⁅u⁻¹, y⁻¹⁆) hu
      rw [show ⁅u⁻¹, (y ^ (t + 1))⁻¹⁆ = ⁅u⁻¹, (y ^ t)⁻¹⁆ *
          (⁅u⁻¹, y⁻¹⁆ * ⁅⁅u⁻¹, y⁻¹⁆⁻¹, (y ^ t)⁻¹⁆) by
        simp only [commutatorElement_def, pow_succ']; group]
      have := Finset.mul_mem_mul iht (Finset.mul_mem_mul (Finset.mem_union_left W hd)
        (Finset.pow_subset_pow_left (Finset.subset_union_right (s₁ := D)) (h _ hd t)))
      rw [← pow_succ', ← pow_add] at this
      exact Finset.pow_subset_pow_right h1' (pow_step t k) this

private lemma ball_poly (r : ℕ) (T : Finset G) (h1 : 1 ∈ T)
    (hT : ∀ x ∈ T, x ∈ Subgroup.upperCentralSeries G r) :
    ∃ d, ∀ n, (T ^ n).card ≤ (n + 2) ^ d := by
  induction r generalizing T with
  | zero =>
    have hsub : T ⊆ 1 := fun x hx => by simpa using hT x hx
    exact ⟨0, fun n => by
      simpa using Finset.card_le_card (Finset.pow_subset_pow_left (n := n) hsub)⟩
  | succ r ih =>
    suffices ∀ s V : Finset G, 1 ∈ V → (∀ x ∈ s, x ∈ Subgroup.upperCentralSeries G (r + 1)) →
        (∀ x ∈ V, x ∈ Subgroup.upperCentralSeries G r) →
        ∃ d, ∀ n, ((s ∪ V) ^ n).card ≤ (n + 2) ^ d by
      simpa [h1] using this T {1} (Finset.mem_singleton_self 1) hT (by simp)
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun V h1 _ hV => by simpa using ih V h1 hV
    | insert y s _ ihs =>
      intro V h1 hs hV
      rw [Finset.forall_mem_insert] at hs
      obtain ⟨W, -, hW, h⟩ := conj_words y (r + 1) (s ∪ V) (Finset.forall_mem_union.2
        ⟨hs.2, fun u h => Subgroup.upperCentralSeries_mono G r.le_succ (hV u h)⟩)
      have h1' := Finset.mem_union_left W h1
      have hB := Finset.mem_union_right s h1'
      obtain ⟨d, hd⟩ := ihs _ h1' hs.2 (Finset.forall_mem_union.2 ⟨hV, hW⟩)
      have key : ∀ n, (insert y s ∪ V) ^ n ⊆
          (Finset.range (n + 1)).image (y ^ ·) * (s ∪ (V ∪ W)) ^ (n + 1) ^ (r + 3) := by
        intro n
        induction n with
        | zero => simp [Finset.subset_iff, Finset.mem_mul, h1]
        | succ n ihn =>
          rw [pow_succ', Finset.mul_subset_iff]
          intro a ha g hg
          obtain ⟨_, hx, w, hw, rfl⟩ := Finset.mem_mul.mp (ihn hg)
          obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
          rw [Finset.mem_range] at ht
          rw [Finset.insert_union, Finset.mem_insert] at ha
          rcases ha with rfl | ha
          · rw [← mul_assoc, ← pow_succ']
            exact Finset.mul_mem_mul (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
              (Finset.pow_subset_pow_right hB (Nat.pow_le_pow_left (by omega) _) hw)
          · rw [show a * (y ^ t * w) = y ^ t * (a * ⁅a⁻¹, (y ^ t)⁻¹⁆ * w) by
              simp only [commutatorElement_def]; group]
            have := Finset.mul_mem_mul (Finset.mul_mem_mul
              (Finset.union_assoc s V W ▸ Finset.mem_union_left W ha) (Finset.pow_subset_pow
                (Finset.subset_union_right.trans Finset.subset_union_right) hB
                (Nat.pow_le_pow_left ht _) (h a ha t))) hw
            rw [← pow_succ', ← pow_add] at this
            exact Finset.mul_mem_mul (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
              (Finset.pow_subset_pow_right hB ((add_comm ..).trans_le (pow_step n (r + 1))) this)
      refine ⟨(r + 3) * d + 1, fun n => ?_⟩
      have hR := (Nat.add_le_add_left (Nat.succ_le_succ (Nat.one_le_pow _ _ n.succ_pos)) _).trans
        (pow_step n (r + 1))
      calc ((insert y s ∪ V) ^ n).card
          ≤ _ := (Finset.card_le_card (key n)).trans Finset.card_mul_le
        _ ≤ (n + 2) * ((n + 2) ^ (r + 3)) ^ d :=
            Nat.mul_le_mul (Finset.card_image_le.trans (by simp))
              ((hd _).trans (Nat.pow_le_pow_left hR d))
        _ = (n + 2) ^ ((r + 3) * d + 1) := by rw [← pow_mul, ← pow_succ']

theorem OMA.solution : OMA.R_GromovPolynomialGrowth_GromovPolynomialGrowthTheorem_R1.H2 :=
  by
  intro G _ hfg hnil
  classical
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.mp hfg
  obtain ⟨c, hc⟩ := hnil.nilpotent'
  let T := insert 1 (hfin.toFinset ∪ hfin.toFinset⁻¹)
  obtain ⟨d, hd⟩ := ball_poly c T (Finset.mem_insert_self ..) fun x _ => hc ▸ Subgroup.mem_top x
  refine ⟨S, hfin, hS, 3 ^ d, d, by positivity, fun n hn => ?_⟩
  have hsub : GromovPolynomialGrowth.CayleyBall S n ⊆ ↑(T ^ n) := by
    rintro g ⟨l, hl, hlS, rfl⟩
    refine Finset.pow_subset_pow_right (Finset.mem_insert_self ..) hl
      (Finset.mem_pow.2 ⟨fun i => ⟨l[i], Finset.mem_insert_of_mem ?_⟩, by simp⟩)
    simpa using hlS _ (List.getElem_mem i.2)
  rw [← mul_pow]
  exact_mod_cast (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans <|
    (Set.ncard_coe_finset _).le.trans <|
      (hd n).trans (Nat.pow_le_pow_left (show n + 2 ≤ 3 * n by omega) d)

end
