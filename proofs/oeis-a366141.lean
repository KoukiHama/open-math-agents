import OMAStatements.S_oeis_a366141

/-!
# The complementary-column limit for Critzer's Frobenius-form matrix triangle

OEIS A366141 (Geoffrey Critzer, 2023) gives the labelled generating function
in terms of acyclic digraphs. We count the singleton-component matrices by
choosing their diagonal separately. Every additional matrix has a repeated
row and column in a strongly connected component, and deleting the larger
of two such indices preserves the marked-component count. This gives a
bounded error relative to the singleton count, which grows by a factor
of at least two to the power of the previous size at each new vertex.
-/

namespace Critzer
open OMA.S_oeis_a366141 Filter Topology

abbrev Mat (n : ℕ) := Fin n → Fin n → Bool
def Simple {n : ℕ} (r : Mat n) : Prop := ∀ i j, SameComp r i j → i=j
abbrev DAGType (n : ℕ) := {r : Mat n // Simple r ∧ ∀ i, r i i = false}
noncomputable def B (n k : ℕ) : ℕ := n.choose k * Nat.card (DAGType n)
def marks {n : ℕ} (r : Mat n) : Finset (Fin n) := Finset.univ.filter fun i => r i i
def paint {n : ℕ} (r : Mat n) (s : Finset (Fin n)) : Mat n :=
  fun i j => if i=j then decide (i∈s) else r i j

variable {n k : ℕ} {r : Mat n}

theorem paint_simple (hr : Simple r) (s) : Simple (paint r s) := fun i j h =>
  have f : Reach (paint r s) ≤ Reach r := Relation.reflTransGen_closed fun x y e => by
    by_cases q : x=y
    · exact q ▸ .refl
    · exact .single (by simpa [paint,q] using e)
  hr i j ⟨f _ _ h.1,f _ _ h.2⟩

theorem marked_ones (hr : Simple r) : numOnes r = (marks r).card := by
  rw [←Set.ncard_coe_finset,numOnes]
  congr; ext i
  simpa [marks] using fun _ j hj => (hr i j hj).le

theorem B_formula (n k : ℕ) : {r : Mat n | Simple r ∧ numOnes r=k}.ncard = B n k := by
  have e : {r : Mat n // Simple r ∧ numOnes r=k} ≃
      Finset.powersetCard k (.univ : Finset (Fin n)) × DAGType n :=
    { toFun := fun v => (⟨marks v.1,by simp [←marked_ones v.2.1,v.2.2]⟩,
        ⟨paint v.1 ∅,paint_simple v.2.1 _,by simp [paint]⟩)
      invFun := fun z => ⟨paint z.2.1 z.1.1,paint_simple z.2.2.1 _,
        (marked_ones (paint_simple z.2.2.1 _)).trans (by simpa [marks,paint] using (Finset.mem_powersetCard.1 z.1.2).2)⟩
      left_inv := fun v => by
        ext i j
        by_cases e : i=j <;> simp [paint,marks,e]
      right_inv := fun z => by
        ext i j
        · simp [marks,paint]
        · by_cases e : i=j <;> simp [paint,e,z.2.2.2] }
  rw [←Nat.card_coe_set_eq]
  exact (Nat.card_congr e).trans (by simp [B])

theorem B_pos (h : k ≤ n) : 0 < B n k :=
  have : Nonempty (DAGType n) := ⟨⟨fun _ _ => false,fun _ _ h =>
    (h.1.cases_tail.resolve_right (by simp)).symm,fun _ => rfl⟩⟩
  Nat.mul_pos (Nat.choose_pos h) Nat.card_pos

def sink (r : Mat n) (f : Fin n → Bool) : Mat (n+1) :=
  Fin.cases (fun _ => false) fun a => Fin.cases (f a) (r a)

theorem reach_sink {f a j} (h : Reach (sink r f) (Fin.succ a) j) :
    ∀ b : Fin n, j = b.succ → Reach r a b := by
  induction h with
  | refl => exact fun b h => Fin.succ_inj.1 h ▸ .refl
  | @tail c d _ e ih =>
    rintro b rfl
    cases c using Fin.cases with
    | zero => simp [sink] at e
    | succ c => exact (ih c rfl).tail e

def extension (p : (Fin n → Bool) × DAGType n) : DAGType (n+1) := by
  refine ⟨sink p.2.1 p.1,fun i j h => ?_,Fin.cases rfl p.2.2.2⟩
  cases i using Fin.cases with
  | zero => exact h.1.cases_head.resolve_right (by simp [sink])
  | succ a =>
    cases j using Fin.cases with
    | zero => exact (h.2.cases_head.resolve_right (by simp [sink])).symm
    | succ b => rw [p.2.2.1 a b ⟨reach_sink h.1 _ rfl,reach_sink h.2 _ rfl⟩]

theorem grow (n k : ℕ) : 2^n * B n k ≤ B (n+1) k := by
  have h := Nat.card_le_card_of_injective (extension (n:=n)) fun p q he => by
    have h := congrArg Subtype.val he
    exact Prod.ext (funext fun i => congrFun₂ h i.succ 0)
      (Subtype.ext <| funext₂ fun i j => congrFun₂ h i.succ j.succ)
  rw [Nat.card_prod,Nat.card_fun] at h
  rw [B,B,mul_left_comm]
  exact Nat.mul_le_mul (Nat.choose_le_choose k n.le_succ) (by simpa using h)

def smaller (d : Fin (n+1)) (r : Mat (n+1)) : Mat n :=
  fun i j => r (d.succAbove i) (d.succAbove j)
def shrink (d : Fin (n+1)) (z : Fin n) : Fin (n+1) → Fin n :=
  Fin.insertNth (α := fun _ => Fin n) d z id

theorem lift_same {m} {s : Mat m} (f : Fin n → Fin m) (e : ∀ i j, r i j → s (f i) (f j)) {i j}
    (h : SameComp r i j) : SameComp s (f i) (f j) :=
  ⟨h.1.lift (p := fun a b => s a b) f e,h.2.lift (p := fun a b => s a b) f e⟩

variable {r : Mat (n+1)} {d : Fin (n+1)} {z : Fin n}

theorem mirror (ht : SameComp r d (d.succAbove z)) (i) : SameComp r i (d.succAbove (shrink d z i)) := by
  cases i using Fin.succAboveCases d with
  | x => simpa [shrink] using ht
  | p => simp [shrink]; exact ⟨.refl,.refl⟩

theorem reconstruct (hr : Ok r) (ht : SameComp r d (d.succAbove z)) (i j) :
    r i j = smaller d r (shrink d z i) (shrink d z j) :=
  hr _ _ _ _ (mirror ht _) (mirror ht _)

theorem ok_smaller (hr : Ok r) : Ok (smaller d r) := fun _ _ _ _ hi hj =>
  hr _ _ _ _ (lift_same d.succAbove (fun _ _ e => e) hi) (lift_same d.succAbove (fun _ _ e => e) hj)

theorem num_smaller (hr : Ok r) (ht : SameComp r d (d.succAbove z)) (hz : d.succAbove z < d) :
    numOnes (smaller d r) = numOnes r := by
  unfold numOnes
  rw [←Set.ncard_image_of_injective _ d.succAbove_right_injective]
  congr 1; ext i
  constructor
  · rintro ⟨i,⟨hm,hl⟩,rfl⟩
    refine ⟨hm,fun j h => ?_⟩
    have hp := lift_same (s := smaller d r) (shrink d z) (fun a b e => reconstruct hr ht a b ▸ e) h
    refine (d.strictMono_succAbove.monotone (hl (shrink d z j) (by simpa [shrink] using hp))).trans ?_
    cases j using Fin.succAboveCases d with
    | x => simpa [shrink] using hz.le
    | p => simp [shrink]
  · rintro ⟨hm,hl⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show i ≠ d by rintro rfl; exact hz.not_ge (hl _ ht))
    exact ⟨j,⟨hm,fun x h => d.strictMono_succAbove.le_iff_le.1
      (hl _ (lift_same d.succAbove (fun _ _ e => e) h))⟩,rfl⟩

theorem twin_bound (n k : ℕ) : T (n+1) k ≤ B (n+1) k + (n+1)^2 * T n k := by
  have h : {r : Mat (n+1) | Ok r ∧ numOnes r=k} ⊆ {r | Simple r ∧ numOnes r=k} ∪
      (fun p : (Fin (n+1) × Fin n) × Mat n => fun i j => p.2 (shrink p.1.1 p.1.2 i) (shrink p.1.1 p.1.2 j)) ''
        (Set.univ ×ˢ {r | Ok r ∧ numOnes r=k}) := fun r hr => by
    by_cases h : Simple r
    · exact .inl ⟨h,hr.2⟩
    simp only [Simple,not_forall] at h
    obtain ⟨i,j,h,hn⟩ := h
    wlog hl : j < i generalizing i j
    · exact this j i ⟨h.2,h.1⟩ (Ne.symm hn) ((not_lt.1 hl).lt_of_ne hn)
    obtain ⟨z,rfl⟩ := Fin.exists_succAbove_eq hl.ne
    exact .inr ⟨((i,z),smaller i r),⟨⟨⟩,ok_smaller hr.1,(num_smaller hr.1 h hl).trans hr.2⟩,
      funext₂ fun x y => (reconstruct hr.1 h x y).symm⟩
  refine (Set.ncard_le_ncard h).trans <| (Set.ncard_union_le _ _).trans <|
    add_le_add (B_formula _ _).le <| le_trans Set.ncard_image_le ?_
  rw [Set.ncard_prod]
  simp [pow_two,T]
  gcongr; omega

theorem weight_tiny : ∀ n ≥ 10, 2*(n+1)^2 ≤ 2^n :=
  Nat.le_induction (by decide) fun n _ _ => by
    rw [pow_succ 2]; nlinarith

theorem bounded_rows : ∀ n ≥ 10, ∀ k, T n k ≤ 2^100 * B n k :=
  Nat.le_induction (fun k => by
    obtain h|⟨r,h⟩ := {r : Mat 10 | Ok r ∧ numOnes r=k}.eq_empty_or_nonempty
    · simp [T,h]
    exact (Set.ncard_le_card _).trans <| le_trans (by norm_num) <| Nat.le_mul_of_pos_right _ <|
      B_pos <| h.2 ▸ (Set.ncard_le_card _).trans_eq (Nat.card_fin _))
  fun n hn ih k => by
    have : 2*(n+1)^2*B n k ≤ B (n+1) k :=
      (Nat.mul_le_mul_right _ (weight_tiny n hn)).trans (grow n k)
    nlinarith [twin_bound n k,Nat.mul_le_mul_left ((n+1)^2) (ih k)]

theorem limit : type_of% @main := fun k => by
  have normed (f : ℕ → ℕ) (hf : ∀ᶠ n in atTop, f n ≤ n) :
      Tendsto (fun n => (T n (f n):ℝ)/B n (f n)) atTop (𝓝 1) := by
    have herr : Tendsto (fun n : ℕ => 1+2^101*((n:ℝ)^2/2^n)) atTop (𝓝 1) := by
      simpa using ((tendsto_pow_const_div_const_pow_of_one_lt 2 one_lt_two).const_mul (2^101)).const_add 1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr ?_ ?_
    · filter_upwards [hf] with n hn
      exact (one_le_div (mod_cast B_pos hn)).2 (mod_cast B_formula n (f n) ▸ Set.ncard_le_ncard
        fun _ h => ⟨fun i j i' j' hi hj => by rw [h.1 i i' hi,h.1 j j' hj],h.2⟩)
    · filter_upwards [hf,eventually_gt_atTop 10] with n hn _
      obtain _|m := n
      · omega
      generalize f (m+1) = j at hn ⊢
      have h := Nat.mul_le_mul_left (2^m) <| (twin_bound m j).trans <|
        Nat.add_le_add_left (Nat.mul_le_mul_left _ <| bounded_rows m (by omega) j) _
      have g := Nat.mul_le_mul_left ((m+1)^2*2^100) (grow m j)
      rify at h g
      rw [div_le_iff₀ (mod_cast B_pos hn),pow_succ (2:ℝ) m]
      push_cast
      field_simp
      nlinarith
  have h := (normed (fun _ => k) (eventually_ge_atTop k)).div
    (normed (·-k) (.of_forall fun _ => Nat.sub_le _ _)) one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  simp only [Pi.div_apply,B,Nat.choose_symm hn]
  exact div_div_div_cancel_right₀ (mod_cast (B_pos hn).ne') _ _

end Critzer

theorem OMA.solution : type_of% @OMA.S_oeis_a366141.main :=
  Critzer.limit
