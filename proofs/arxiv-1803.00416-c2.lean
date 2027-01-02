import OMAStatements.S_arxiv_1803_00416_c2
import Mathlib

namespace OMAProof.S_arxiv_1803_00416_c2

open OMA.S_arxiv_1803_00416_c2

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

abbrev ev (G : SimpleGraph V) (l : List (V × Bool)) : PCGroup G :=
  PresentedGroup.mk (relations G) (FreeGroup.mk l)

lemma exists_word (g : PCGroup G) :
    wordLength g ∈ {n | ∃ l : List (V × Bool), l.length = n ∧ ev G l = g} := by
  classical
  obtain ⟨x, rfl⟩ := PresentedGroup.mk_surjective (relations G) g
  exact Nat.sInf_mem ⟨_, x.toWord, rfl, by simp [ev, FreeGroup.mk_toWord]⟩

lemma len_ev (l : List (V × Bool)) : wordLength (ev G l) ≤ l.length := Nat.sInf_le ⟨l, rfl, rfl⟩

lemma len_mul (g h : PCGroup G) : wordLength (g * h) ≤ wordLength g + wordLength h := by
  obtain ⟨l, hl, rfl⟩ := exists_word g
  obtain ⟨m, hm, rfl⟩ := exists_word h
  rw [← hl, ← hm, ← List.length_append]
  exact len_ev (l ++ m)

lemma len_inv_le (g : PCGroup G) : wordLength g⁻¹ ≤ wordLength g := by
  obtain ⟨l, hl, rfl⟩ := exists_word g
  exact (len_ev (FreeGroup.invRev l)).trans (FreeGroup.invRev_length.trans hl).le

lemma len_one : wordLength (1 : PCGroup G) = 0 := Nat.le_zero.1 (len_ev (G := G) [])

lemma len_gen (v : V) : wordLength (generator G v) ≤ 1 := len_ev [(v, true)]

lemma len_prod (l : List (PCGroup G)) (s : ℕ) (h : ∀ x ∈ l, wordLength x ≤ s) :
    wordLength l.prod ≤ l.length * s :=
  (l.apply_prod_le_sum_map _ len_one.le len_mul).trans
    ((List.sum_le_card_nsmul _ s (List.forall_mem_map.2 h)).trans_eq (by simp))

noncomputable def ball [Finite V] (G : SimpleGraph V) (r : ℕ) : Finset (PCGroup G) :=
  (((List.finite_length_le (V × Bool) r).image (ev G)).subset (t := {g | wordLength g ≤ r})
    fun g hg => by
      obtain ⟨l, hl, rfl⟩ := exists_word g
      exact ⟨l, hl.trans_le hg, rfl⟩).toFinset

@[simp] lemma mem_ball [Finite V] (r : ℕ) (g : PCGroup G) : g ∈ ball G r ↔ wordLength g ≤ r :=
  Set.Finite.mem_toFinset _

def Dom [Finite V] [Finite W] (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∃ c M : ℕ, ∀ r, (ball G r).card ≤ M * (ball H (c * r + c)).card

lemma dom_of_map [Finite V] [Finite W] (g : PCGroup G → PCGroup H) (a b D : ℕ)
    (h1 : ∀ x, wordLength (g x) ≤ a * wordLength x + b)
    (h2 : ∀ y z, g y = g z → wordLength (y⁻¹ * z) ≤ D) : Dom G H := by
  classical
  refine ⟨a + b, (ball G D).card, fun r =>
    (Finset.card_le_mul_card_image (f := g) _ _ (Finset.forall_mem_image.2 fun y _ =>
      Finset.card_le_card_of_injOn (y⁻¹ * ·) (fun z hz => ?_) (mul_right_injective _).injOn)).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.image_subset_iff.2 fun y hy => ?_)))⟩
  · simpa using h2 y z (Finset.mem_filter.1 hz).2.symm
  · rw [mem_ball] at hy ⊢
    exact (h1 y).trans (by gcongr <;> omega)

lemma dom_of_qi [Finite V] [Finite W] (h : QuasiIsometric G H) : Dom G H ∧ Dom H G := by
  obtain ⟨f, A, B, h1, h2⟩ := h
  constructor
  · refine dom_of_map (fun x => (f 1)⁻¹ * f x) A B B (fun x => ?_) fun y z hyz => ?_
    · simpa [wordDist] using (h1 1 x).1
    · simpa [wordDist, mul_left_cancel hyz, len_one] using (h1 y z).2
  · choose g hg using h2
    refine dom_of_map g A (A * (wordLength (f 1)⁻¹ + B) + B) (B + B) (fun x => ?_) fun y z hyz => ?_
    · have e1 := (h1 1 (g x)).2
      have e2 := (len_inv_le _).trans (hg x)
      simp only [wordDist, inv_one, one_mul, mul_inv_rev, inv_inv] at e1 e2
      have e3 : wordLength ((f 1)⁻¹ * f (g x)) ≤ wordLength (f 1)⁻¹ + (wordLength x + B) :=
        (len_mul _ _).trans (Nat.add_le_add_left (by
          simpa using (len_mul x _).trans (Nat.add_le_add_left e2 _)) _)
      exact e1.trans ((Nat.add_le_add_right (Nat.mul_le_mul_left A e3) _).trans_eq (by ring))
    · have := hg z
      rw [← hyz] at this
      simpa [wordDist, mul_assoc] using
        (len_mul _ _).trans (Nat.add_le_add ((len_inv_le _).trans (hg y)) this)

/-- homomorphisms out of the group -/
def lift {K : Type} [Group K] (f : V → K) (hf : ∀ u v, G.Adj u v → f u * f v = f v * f u) :
    PCGroup G →* K :=
  PresentedGroup.toGroup (f := f) (rels := relations G) (by
    rintro r ⟨u, v, huv, rfl⟩
    simp [hf u v huv])

open Classical in
noncomputable def ab (G : SimpleGraph V) : PCGroup G →* (V → Multiplicative ℤ) :=
  lift (fun v => Pi.mulSingle v (Multiplicative.ofAdd 1)) fun _ _ _ => mul_comm _ _

lemma comm_gen {u v : V} (h : G.Adj u v) : Commute (generator G u) (generator G v) :=
  PresentedGroup.mk_eq_mk_of_mul_inv_mem ⟨u, v, h, rfl⟩

open Classical in
noncomputable def E [Fintype V] (hG : ∀ u v, u ≠ v → G.Adj u v) :
    PCGroup G ≃* (V → Multiplicative ℤ) :=
  MonoidHom.toMulEquiv (ab G)
    (MonoidHom.noncommPiCoprod (fun v => zpowersHom _ (generator G v)) fun u v h _ _ =>
      (comm_gen (hG u v h)).zpow_zpow _ _)
    (PresentedGroup.ext fun v => by simp [ab, lift, generator])
    (MonoidHom.functions_ext _ _ _ fun v x => by
      simp [ab, lift, generator, ← Int.ofAdd_mul, ← Pi.mulSingle_zpow])

lemma gen_inj : Function.Injective (generator G) := fun u v h => by
  classical
  by_contra hne
  simpa [ab, lift, generator, hne] using congrFun (congrArg (ab G) h) u

/-- the exponent box gives many elements -/
lemma box_le [Fintype V] (G : SimpleGraph V) (s : ℕ) :
    (s + 1) ^ Fintype.card V ≤ (ball G (Fintype.card V * s)).card := by
  classical
  let p : (V → Fin (s + 1)) → PCGroup G := fun e =>
    (Finset.univ.toList.map fun v => generator G v ^ (e v : ℕ)).prod
  have key : ∀ e, ab G (p e) = fun v => Multiplicative.ofAdd ((e v : ℕ) : ℤ) := fun e => by
    simp [p, ab, lift, generator, map_list_prod, Function.comp_def, Finset.prod_map_toList,
      ← Pi.mulSingle_pow, ← ofAdd_nsmul, Finset.univ_prod_mulSingle]
  have len_pow : ∀ v n, wordLength (generator G v ^ n) ≤ n := fun v n => by
    simpa using len_prod (List.replicate n (generator G v)) 1 (by simp [len_gen])
  calc (s + 1) ^ Fintype.card V = (Finset.univ : Finset (V → Fin (s + 1))).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn p
      (fun e _ => (mem_ball _ _).2 ((len_prod _ s (List.forall_mem_map.2 fun v _ =>
        (len_pow v _).trans (e v).is_le)).trans_eq (by simp)))
      fun e _ e' _ h => funext fun v => Fin.ext (by
        simpa [key] using congrFun (congrArg (ab G) h) v)

lemma abs_ab (g : PCGroup G) (v : V) : |(ab G g v).toAdd| ≤ wordLength g := by
  classical
  obtain ⟨l, hl, rfl⟩ := exists_word g
  rw [← hl]
  change |(FreeGroup.lift (fun w : V => Pi.mulSingle w (Multiplicative.ofAdd (1:ℤ)))
    (FreeGroup.mk l) v).toAdd| ≤ _
  rw [FreeGroup.lift_mk]
  refine (List.apply_prod_le_sum_map _ (fun x : V → Multiplicative ℤ => |(x v).toAdd|) (by simp)
    fun _ _ => abs_add_le _ _).trans ((List.sum_le_card_nsmul _ 1
      (List.forall_mem_map.2 (List.forall_mem_map.2 ?_))).trans_eq (by simp))
  rintro ⟨w, _ | _⟩ - <;> simp [Pi.mulSingle_apply] <;> split_ifs <;> simp

lemma ball_le_of_top [Fintype V] (hG : ∀ u v, u ≠ v → G.Adj u v) (r : ℕ) :
    (ball G r).card ≤ (2 * r + 1) ^ Fintype.card V := by
  classical
  refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : V => Finset.Icc (-(r:ℤ)) r)
    (fun g v => (E hG g v).toAdd) (fun g hg => ?_) fun a _ b _ h =>
      (E hG).injective (funext fun v => congrArg Multiplicative.ofAdd (congrFun h v))).trans ?_
  · simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc, ← abs_le]
    exact fun v => (abs_ab g v).trans (by simpa using hg)
  · simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_left (by omega) _

/-- two different non-adjacent vertices: retraction to a free group of rank 2 -/
lemma exists_free {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    ∃ ψ : PCGroup G →* FreeGroup Bool, ψ (generator G u) = FreeGroup.of true ∧
      ψ (generator G v) = FreeGroup.of false := by
  classical
  refine ⟨lift (fun w => if w = u then FreeGroup.of true else
    if w = v then FreeGroup.of false else 1) fun a b hab => ?_, by simp [lift, generator],
    by simp [lift, generator, huv.symm]⟩
  have hn' : ¬ G.Adj v u := mt .symm hn
  have := hab.ne
  split_ifs <;> simp_all

lemma mk_pos_inj : Function.Injective fun l : List Bool => (l.map FreeGroup.of).prod := fun l m h => by
  have hr (l : List Bool) : (l.map FreeGroup.of).prod.toWord = l.map (·, true) := by
    rw [show (l.map FreeGroup.of).prod = FreeGroup.mk (l.map (·, true)) by
      rw [← FreeGroup.lift_of_apply (FreeGroup.mk _), FreeGroup.lift_mk, List.map_map]; rfl,
      FreeGroup.toWord_mk]
    exact (show FreeGroup.IsReduced _ from
      (List.pairwise_map.2 <| List.pairwise_of_forall fun _ _ _ => rfl).isChain).reduce_eq
  exact List.map_injective_iff.2 (Prod.mk_left_injective true)
    (by simpa only [hr] using congrArg FreeGroup.toWord h)

lemma two_pow_le [Finite V] {u v : V} (huv : u ≠ v) (hn : ¬ G.Adj u v) (s : ℕ) :
    2 ^ s ≤ (ball G s).card := by
  classical
  obtain ⟨ψ, h1, h2⟩ := exists_free huv hn
  let p : (Fin s → Bool) → PCGroup G := fun w =>
    (List.ofFn fun i => generator G (if w i then u else v)).prod
  have e : ∀ w, ψ (p w) = ((List.ofFn w).map FreeGroup.of).prod := fun w => by
    have : ∀ b, ψ (generator G (if b then u else v)) = FreeGroup.of b := by simp [h1, h2]
    simp [p, map_list_prod, Function.comp_def, this]
  calc 2 ^ s = (Finset.univ : Finset (Fin s → Bool)).card := by simp
    _ ≤ _ := Finset.card_le_card_of_injOn p
        (fun w _ => (mem_ball _ _).2 ((len_prod _ 1 (by simp [len_gen])).trans_eq (by simp)))
        fun w _ w' _ h => List.ofFn_injective (mk_pos_inj (by simp only [← e, h]))

lemma exp_poly (M K n : ℕ) : ∃ s : ℕ, M * (K * (s + 1)) ^ n < 2 ^ s := by
  have h := ((tendsto_pow_const_div_const_pow_of_one_lt n one_lt_two).comp
    (Filter.tendsto_add_atTop_nat 1)).const_mul ((M:ℝ) * K ^ n * 2)
  rw [mul_zero] at h
  obtain ⟨s, hs⟩ := (h.eventually_lt_const one_pos).exists
  refine ⟨s, ?_⟩
  simp only [Function.comp] at hs
  rw [← mul_div_assoc, div_lt_one (by positivity), pow_succ] at hs
  rw [← Nat.cast_lt (α := ℝ)]
  push_cast [mul_pow] at hs ⊢
  linarith

lemma deg_le {M K m n : ℕ} (h : ∀ s : ℕ, (s + 1) ^ m ≤ M * (K * (s + 1)) ^ n) : m ≤ n := by
  by_contra! hlt
  have := (Nat.pow_le_pow_right (M * K ^ n).succ_pos hlt).trans (h _)
  rw [mul_pow, ← mul_assoc, pow_succ'] at this
  exact Nat.not_succ_le_self _ (Nat.le_of_mul_le_mul_right this (by positivity))

lemma dom_top [Fintype V] [Fintype W] (hH : ∀ u v, u ≠ v → H.Adj u v) (h : Dom G H) :
    (∀ u v, u ≠ v → G.Adj u v) ∧ Fintype.card V ≤ Fintype.card W := by
  obtain ⟨c, M, h⟩ := h
  have hb (r) : (ball G r).card ≤ M * ((2 * c + 1) * (r + 1)) ^ Fintype.card W :=
    (h r).trans (Nat.mul_le_mul_left _ ((ball_le_of_top hH _).trans
      (Nat.pow_le_pow_left (by linarith) _)))
  refine ⟨fun u v huv => by_contra fun hn => ?_,
    deg_le (M := M) (K := (2 * c + 1) * (Fintype.card V + 1)) fun s =>
      (box_le G s).trans ((hb _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)))⟩
  · obtain ⟨s, hs⟩ := exp_poly M (2 * c + 1) (Fintype.card W)
    exact hs.not_ge ((two_pow_le huv hn s).trans (hb s))
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (by linarith)

lemma top_of_comm (h : ∀ x y : PCGroup G, x * y = y * x) : ∀ u v, u ≠ v → G.Adj u v := by
  intro u v huv
  by_contra hn
  obtain ⟨ψ, h1, h2⟩ := exists_free huv hn
  have := congrArg ψ (h (generator G u) (generator G v))
  rw [map_mul, map_mul, h1, h2] at this
  exact absurd this (by decide)

def toExt (hG : ∀ u v, u ≠ v → G.Adj u v) : G ↪g extensionGraph G where
  toFun v := ⟨generator G v, v, 1, by simp⟩
  inj' u v h := gen_inj (congrArg Subtype.val h)
  map_rel_iff' := ⟨fun h => hG _ _ fun e => h.1 (by rw [e]),
    fun h => ⟨fun e => h.ne (gen_inj (congrArg Subtype.val e)), comm_gen h⟩⟩

theorem final : type_of% @OMA.S_arxiv_1803_00416_c2.main := by
  intro V W _ _ Δ Γ hq hc
  have := Fintype.ofFinite V
  have := Fintype.ofFinite W
  obtain ⟨d1, d2⟩ := dom_of_qi hq
  obtain ⟨hΔ, hΓ⟩ : (∀ u v, u ≠ v → Δ.Adj u v) ∧ (∀ u v, u ≠ v → Γ.Adj u v) := by
    rcases hc with h | h
    · exact ⟨top_of_comm h, (dom_top (top_of_comm h) d2).1⟩
    · exact ⟨(dom_top (top_of_comm h) d1).1, top_of_comm h⟩
  let e : V ≃ W := Fintype.equivOfCardEq (le_antisymm (dom_top hΓ d1).2 (dom_top hΔ d2).2)
  let i : Δ ≃g Γ := ⟨e, ⟨fun h => hΔ _ _ fun c => h.ne (congrArg e c),
    fun h => hΓ _ _ (e.injective.ne h.ne)⟩⟩
  exact ⟨⟨i⟩, ⟨(E hΔ).trans ((MulEquiv.arrowCongr e (.refl _)).trans (E hΓ).symm)⟩,
    ⟨(toExt hΓ).comp i.toEmbedding⟩, ⟨(toExt hΔ).comp i.symm.toEmbedding⟩⟩

end OMAProof.S_arxiv_1803_00416_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_00416_c2.main := @OMAProof.S_arxiv_1803_00416_c2.final
