import OMAReductions.R_mo_444983_R1
import Mathlib

/-!
# The deletion census distinguishes rectangles

For the rectangle hypothesis of the reduction introduced in PR 138873
(https://github.com/lefttosolve2/open-math-agents/pull/138873).
The reduction and the earlier desk handoff record the first-deficit argument.

A downward chain is determined by the ordered list of distinct cells it removes,
so every deletion count is at most the factorial of the area. Thus the digits of
the proposed census code recover all its counts. If there is at most one possible
first deletion, the diagram is empty or has a unique maximal cell and is a rectangle.

A deletion chain of length k from an a-by-b rectangle only touches a k-by-k corner,
so if k is at most both sides of a c-by-d rectangle, translating the removed cells
to the corner of the second one injects the chains (`pad`). If min(a,b) is smaller
than both c and d and k = min(a,b)+1, a column or a row of length k is missed, so
the inequality is strict. The shorter side and the area recover the other side.
-/

namespace YoungCensus

def downPaths (μ : YoungDiagram) (k : ℕ) : Set (Fin (k+1) → YoungDiagram) :=
  {c | c 0 = μ ∧ ∀ i : Fin k, c i.succ ≤ c i.castSucc ∧
    (c i.castSucc).cells.card = (c i.succ).cells.card + 1}

noncomputable def down (μ : YoungDiagram) (k : ℕ) : ℕ := (downPaths μ k).ncard

def box (a b : ℕ) : YoungDiagram where
  cells := Finset.range a ×ˢ Finset.range b
  isLowerSet := by simpa using (isLowerSet_Iio a).prod (isLowerSet_Iio b)

theorem mem_box {a b : ℕ} {x : ℕ × ℕ} : x ∈ box a b ↔ x.1 < a ∧ x.2 < b := by
  simp [box, ← YoungDiagram.mem_cells]

theorem path_antitone {μ k} (c : downPaths μ k) : Antitone c.1 :=
  Fin.antitone_iff_succ_le.mpr fun i => (c.2.2 i).1

theorem path_le {μ k} (c : downPaths μ k) (i) : c.1 i ≤ μ :=
  (path_antitone c (Fin.zero_le i)).trans c.2.1.le

theorem finite_downPaths (μ : YoungDiagram) (k : ℕ) : (downPaths μ k).Finite := by
  have h : (Set.Iic μ).Finite :=
    (μ.cells.powerset.finite_toSet.preimage fun _ _ _ _ => YoungDiagram.ext).subset
      fun _ h => Finset.mem_powerset.2 h
  exact (Set.Finite.pi' fun _ => h).subset fun c hc => path_le ⟨c, hc⟩

theorem box_of_few_corners (μ : YoungDiagram) (h : down μ 1 ≤ 1) : ∃ a b, μ = box a b := by
  rcases μ.cells.eq_empty_or_nonempty with hn | ⟨u, hu⟩
  · exact ⟨0, 0, YoungDiagram.ext (by simp [hn, box])⟩
  have key x (hx : Maximal (· ∈ μ.cells) x) : ∃ c ∈ downPaths μ 1, (c 1).cells = μ.cells.erase x := by
    refine ⟨![μ, ⟨μ.cells.erase x, ?_⟩], ⟨rfl, fun i => ?_⟩, rfl⟩
    · rw [Finset.coe_erase]
      exact μ.isLowerSet.erase fun b hb h => le_antisymm (hx.2 hb h) h
    · fin_cases i
      exact ⟨Finset.erase_subset _ _, (Finset.card_erase_add_one hx.1).symm⟩
  obtain ⟨x, -, hx⟩ := μ.cells.exists_le_maximal hu
  refine ⟨x.1+1, x.2+1, SetLike.ext fun y => ?_⟩
  rw [mem_box, Nat.lt_succ_iff, Nat.lt_succ_iff]
  refine ⟨fun hy => ?_, fun hy => μ.isLowerSet hy hx.1⟩
  obtain ⟨z, hyz, hz⟩ := μ.cells.exists_le_maximal hy
  obtain ⟨c, hc, ec⟩ := key x hx
  obtain ⟨d, hd, ed⟩ := key z hz
  rw [(Set.ncard_le_one (finite_downPaths μ 1)).1 h c hc d hd, ed, Finset.erase_inj _ hz.1] at ec
  exact ec ▸ hyz

theorem down_le_factorial {μ : YoungDiagram} {k : ℕ} (hk : k ≤ μ.cells.card) :
    down μ k ≤ μ.cells.card.factorial := by
  have step (c : downPaths μ k) (i : Fin k) :=
    Finset.exists_eq_insert_iff.2 ⟨(c.2.2 i).1, (c.2.2 i).2.symm⟩
  choose f h1 h2 using step
  have mem c i : f c i ∈ c.1 i.castSucc := by
    rw [← YoungDiagram.mem_cells, ← h2 c i]
    exact Finset.mem_insert_self _ _
  have ne c : Function.Injective (f c) := .of_lt_imp_ne fun i j h e =>
    h1 c i (e ▸ path_antitone c (show i.succ ≤ j.castSucc from h) (mem c j))
  let g (c : downPaths μ k) : Fin k ↪ μ.cells :=
    ⟨fun i => ⟨f c i, path_le c _ (mem c i)⟩, fun _ _ e => ne c (congrArg Subtype.val e)⟩
  have inj : Function.Injective g := fun c d e => Subtype.ext <| funext <|
    Fin.induction (c.2.1.trans d.2.1.symm) fun i ih => YoungDiagram.ext <| by
      have ef : f c i = f d i := congrArg (fun g : Fin k ↪ μ.cells => (g i).1) e
      rw [← Finset.erase_insert (h1 c i), ← Finset.erase_insert (h1 d i), h2, h2, ih, ef]
  refine (Nat.card_le_card_of_injective g inj).trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin,
    ← Nat.factorial_mul_descFactorial hk]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)

def pad (a b c d : ℕ) (ν : YoungDiagram) : YoungDiagram where
  cells := (box c d).cells.filter fun x => x.1+a < c ∨ x.2+b < d ∨ (x.1+a-c, x.2+b-d) ∈ ν
  isLowerSet x y le := by
    simp only [Finset.mem_coe, Finset.mem_filter]
    rintro ⟨h, h'⟩
    have := le.1
    have := le.2
    exact ⟨(box c d).isLowerSet le h, h'.imp (fun _ => by omega)
      (Or.imp (fun _ => by omega) (ν.isLowerSet ⟨by dsimp; omega, by dsimp; omega⟩))⟩

theorem card_pad {a b c d : ℕ} {ν : YoungDiagram}
    (h : ∀ x ∈ (box a b).cells \ ν.cells, a ≤ x.1+c ∧ b ≤ x.2+d) :
    ((box c d).cells \ (pad a b c d ν).cells).image (fun x => (x.1+a-c, x.2+b-d))
      = (box a b).cells \ ν.cells ∧
    (pad a b c d ν).cells.card + ((box a b).cells \ ν.cells).card = (box c d).cells.card := by
  have E : ((box c d).cells \ (pad a b c d ν).cells).image (fun x => (x.1+a-c, x.2+b-d))
      = (box a b).cells \ ν.cells := by
    ext ⟨i, j⟩
    simp only [Finset.mem_image, Finset.mem_sdiff, pad, Finset.mem_filter, YoungDiagram.mem_cells,
      mem_box, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨p, q, ⟨hb, hn⟩, rfl, rfl⟩
      simp only [not_and, not_or] at hn
      obtain ⟨_, _, h3⟩ := hn hb
      exact ⟨by omega, h3⟩
    · intro hx
      have := h (i,j) (by simpa [mem_box] using hx)
      obtain ⟨_, hn⟩ := hx
      refine ⟨i+c-a, j+d-b, ⟨by omega, fun h' => ?_⟩, by omega, by omega⟩
      have e : (i+c-a+a-c, j+d-b+b-d) = (i,j) := by ext <;> dsimp <;> omega
      rw [e] at h'
      rcases h'.2 with _ | _ | h'
      exacts [by omega, by omega, hn h']
  refine ⟨E, ?_⟩
  rw [← E, Finset.card_image_of_injOn, add_comm,
    Finset.card_sdiff_add_card_eq_card (s := (pad a b c d ν).cells) (Finset.filter_subset _ _)]
  intro x hx y hy e
  simp [pad, mem_box, Prod.ext_iff] at hx hy e ⊢
  omega

theorem down_box_gap {a b c d k : ℕ} (hk : k = min a b+1) (hc : k ≤ c) (hd : k ≤ d) :
    down (box a b) k < down (box c d) k := by
  have R : ∀ e ∈ downPaths (box a b) k, ∀ i : Fin (k+1),
      ((box a b).cells \ (e i).cells).card = i ∧
      ∀ x ∈ (box a b).cells \ (e i).cells, a ≤ x.1+c ∧ b ≤ x.2+d := fun e he i => by
    have area : ∀ i : Fin (k+1), (e i).cells.card + i = (box a b).cells.card :=
      Fin.induction (by simp [he.1]) fun i ih => by
        have := (he.2 i).2
        simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
        omega
    have h : ((box a b).cells \ (e i).cells).card = i := by
      have := Finset.card_sdiff_add_card_eq_card
        (show (e i).cells ⊆ (box a b).cells from path_le ⟨e, he⟩ i)
      have := area i
      omega
    refine ⟨h, fun x hx => ?_⟩
    have := Finset.card_le_card (show Finset.Ico x.1 a ×ˢ Finset.Ico x.2 b ⊆
        (box a b).cells \ (e i).cells from fun y hy => by
      simp [mem_box] at hx hy ⊢
      exact ⟨by omega, fun h => hx.2 ((e i).isLowerSet ⟨hy.1.1, hy.2.1⟩ h)⟩)
    rw [h, Finset.card_product, Nat.card_Ico, Nat.card_Ico] at this
    simp [mem_box] at hx
    have := Nat.le_mul_of_pos_right (a-x.1) (show 0 < b-x.2 by omega)
    have := Nat.le_mul_of_pos_left (b-x.2) (show 0 < a-x.1 by omega)
    omega
  let F (e : Fin (k+1) → YoungDiagram) i := pad a b c d (e i)
  have full p q (ν : YoungDiagram) (h : ∀ x ∈ box c d, x.1+p < c ∨ x.2+q < d ∨ (x.1+p-c, x.2+q-d) ∈ ν) :
      pad p q c d ν = box c d := YoungDiagram.ext (Finset.filter_true_of_mem h)
  have maps : Set.MapsTo F (downPaths (box a b) k) (downPaths (box c d) k) := fun e he => by
    have P i := (card_pad (R e he i).2).2
    simp only [(R e he _).1] at P
    refine ⟨?_, fun i => ⟨Finset.monotone_filter_right _ fun _ _ =>
      Or.imp_right (Or.imp_right ((he.2 i).1 ·)), ?_⟩⟩
    · simp only [F, he.1]
      exact full _ _ _ fun x hx => by
        simp only [mem_box] at hx ⊢
        omega
    · have h0 := P i.castSucc
      have h1 := P i.succ
      simp only [Fin.val_succ, Fin.val_castSucc] at h0 h1
      simp only [F]
      omega
  have inj : Set.InjOn F (downPaths (box a b) k) := fun e he e' he' h => funext fun i => by
    have E := (card_pad (R e he i).2).1
    rw [show pad a b c d (e i) = pad a b c d (e' i) from congrFun h i, (card_pad (R e' he' i).2).1] at E
    apply YoungDiagram.ext
    rw [← Finset.sdiff_sdiff_eq_self (show (e i).cells ⊆ (box a b).cells from path_le ⟨e, he⟩ i),
      ← E, Finset.sdiff_sdiff_eq_self (show (e' i).cells ⊆ (box a b).cells from path_le ⟨e', he'⟩ i)]
  obtain ⟨s, t, hs, hst, s0, t0, hsc, htd, hab⟩ : ∃ s t, s*t = k ∧ (s = 1 ∨ t = 1) ∧ 0 < s ∧ 0 < t ∧
      s ≤ c ∧ t ≤ d ∧ (a < s ∨ b < t) := by
    rcases le_total a b with h | h
    · exact ⟨k, 1, mul_one _, .inr rfl, by omega, one_pos, hc, by omega, by omega⟩
    · exact ⟨1, k, one_mul _, .inl rfl, one_pos, by omega, by omega, hd, by omega⟩
  let w (i : Fin (k+1)) := pad (min i s) (min i t) c d ⊥
  have P : ∀ n ≤ k, (pad (min n s) (min n t) c d ⊥).cells.card + n = (box c d).cells.card := fun n hn => by
    have h := (card_pad (a := min n s) (b := min n t) (c := c) (d := d) (ν := ⊥) fun _ _ => by omega).2
    have e : min n s * min n t = n := by
      rcases hst with rfl | rfl <;> cases n <;> simp at * <;> omega
    simpa [box, e] using h
  have hw : w ∈ downPaths (box c d) k := by
    refine ⟨full _ _ _ fun x hx => ?_, fun i => ⟨Finset.monotone_filter_right _ fun x _ => by
      simp
      omega, ?_⟩⟩
    · simp [mem_box] at hx ⊢
      omega
    · have h0 := P i (by omega)
      have h1 := P (i+1) (by omega)
      simp only [w, Fin.val_succ, Fin.val_castSucc]
      omega
  rw [down, down, ← inj.ncard_image]
  refine Set.ncard_lt_ncard ⟨Set.image_subset_iff.2 maps, fun sub => ?_⟩ (finite_downPaths _ _)
  obtain ⟨e, -, ew⟩ := sub hw
  have h : (c-s, d-t) ∈ (pad a b c d (e (Fin.last k))).cells :=
    Finset.mem_filter.2 ⟨mem_box.2 (by dsimp; omega), by dsimp; omega⟩
  rw [show pad a b c d (e (Fin.last k)) = w (Fin.last k) from congrFun ew _] at h
  have := Nat.le_mul_of_pos_right s t0
  have := Nat.le_mul_of_pos_left t s0
  simp [w, pad, mem_box] at h
  omega

end YoungCensus

theorem OMA.solution : OMA.R_mo_444983_R1.H2 := by
  intro n μ ν hm hn hm1 hn1 code
  obtain ⟨a, b, rfl⟩ := YoungCensus.box_of_few_corners μ hm1
  obtain ⟨c, d, rfl⟩ := YoungCensus.box_of_few_corners ν hn1
  have bd (α : YoungDiagram) (ha : α.cells.card = n) :
      ∀ x ∈ (List.range (n+1)).map (YoungCensus.down α), x < n.factorial+2 :=
    List.forall_mem_map.2 fun k hk => by
      have := YoungCensus.down_le_factorial (μ := α) (k := k)
        (ha.symm ▸ Nat.le_of_lt_succ (List.mem_range.1 hk))
      rw [ha] at this
      omega
  have eqk : ∀ k ≤ n, YoungCensus.down (YoungCensus.box a b) k
      = YoungCensus.down (YoungCensus.box c d) k := fun k hk =>
    List.map_inj_left.1 (Nat.ofDigits_inj_of_len_eq (Nat.le_add_left 2 _) (by simp)
      (bd _ hm) (bd _ hn) code) k (List.mem_range.2 (by omega))
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · exact Or.inl (YoungDiagram.ext ((Finset.card_eq_zero.1 (hn.trans h0)).trans
      (Finset.card_eq_zero.1 (hm.trans h0)).symm))
  have key (a b c d : ℕ) (h : c*d = n)
      (e : ∀ k ≤ n, YoungCensus.down (YoungCensus.box a b) k
        = YoungCensus.down (YoungCensus.box c d) k) :
      ¬min a b < min c d := fun l => by
    have hd : 0 < d := by omega
    have := Nat.le_mul_of_pos_right c hd
    exact (YoungCensus.down_box_gap (a := a) (b := b) (c := c) (d := d) rfl
      (by omega) (by omega)).ne (e _ (by omega))
  replace hm : a*b = n := by simpa [YoungCensus.box] using hm
  replace hn : c*d = n := by simpa [YoungCensus.box] using hn
  have e : min a b = min c d := by
    have := key a b c d hn eqk
    have := key c d a b hm fun k hk => (eqk k hk).symm
    omega
  have a0 : 0 < min a b := lt_min (Nat.pos_of_mul_pos_right (hm ▸ h0))
    (Nat.pos_of_mul_pos_left (hm ▸ h0))
  have := Nat.eq_of_mul_eq_mul_left a0 (show min a b * max a b = min a b * max c d by
    rw [min_mul_max, hm, e, min_mul_max, hn])
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : c = a ∧ d = b ∨ c = b ∧ d = a := by omega
  exacts [Or.inl rfl, Or.inr (SetLike.ext fun x => by simp [YoungCensus.mem_box, and_comm])]
