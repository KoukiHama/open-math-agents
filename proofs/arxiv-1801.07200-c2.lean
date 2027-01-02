import OMAStatements.S_arxiv_1801_07200_c2
import Mathlib

namespace C1801
open OMA.S_arxiv_1801_07200_c2
open Finset

variable {l e : ℕ} {κ x y z : Fin l → ℤ} {i j : Fin l}

def P (e : ℕ) (κ x y : Fin l → ℤ) : Prop := ∃ w ∈ affineWeyl e κ, w x = y

lemma P.trans (h : P e κ x y) (h' : P e κ y z) : P e κ x z := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := h'
  exact ⟨v * w, mul_mem hv hw, rfl⟩

lemma P.refl : P e κ x x := ⟨1, one_mem _, rfl⟩

lemma refl_app (h : i ≠ j) (m : ℤ) (x : Fin l → ℤ) (k : Fin l) : reflect e κ i j m x k =
    x (Equiv.swap i j k) - κ (Equiv.swap i j k) + κ k + m * e * (Pi.single i 1 - Pi.single j 1 : Fin l → ℤ) k := by
  simp only [reflect, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> first | contradiction | ring

lemma refl_inv (h : i ≠ j) (m : ℤ) : Function.Involutive (reflect e κ i j m) := fun x => by
  funext k
  simp [reflect, h, h.symm]
  ring

lemma P_ne (h : i ≠ j) (m : ℤ) (x : Fin l → ℤ) : P e κ x (reflect e κ i j m x) := by
  wlog h' : i < j generalizing i j m
  · rw [show reflect e κ i j m x = reflect e κ j i (-m) x by unfold reflect; module]
    exact this h.symm _ (h.symm.lt_of_le (not_lt.1 h'))
  exact ⟨(refl_inv h m).toPerm _, Subgroup.subset_closure ⟨i, j, h', m, fun _ => rfl⟩, rfl⟩

lemma P_perm (σ : Equiv.Perm (Fin l)) : ∀ x, P e κ x (fun k => x (σ k) - κ (σ k) + κ k) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp [P.refl]
  | swap_mul σ i j h ih =>
    intro x
    convert (P_ne h 0 x).trans (ih _) using 1
    simp [refl_app h]

lemma P_shift (v x : Fin l → ℤ) (hv : ∑ i, v i = 0) : P e κ x (x + (e : ℤ) • v) := by
  obtain _ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty (Fin l)
  · simp [Subsingleton.elim v 0, P.refl]
  have : (e : ℤ) • v = ∑ i, (v i * e) • (Pi.single i 1 - Pi.single o 1) := by
    funext k
    simp [mul_sub, ← Finset.sum_mul, hv, Pi.single_apply, mul_comm]
  rw [this]
  refine Finset.sum_induction _ (fun w => ∀ x, P e κ x (x + w)) (fun a b ha hb x => ?_) (by simp [P.refl])
    (fun i _ x => ?_) x
  · rw [← add_assoc]; exact (ha x).trans (hb _)
  · obtain rfl | h := eq_or_ne i o
    · simp [P.refl]
    convert (P_ne h 0 x).trans (P_ne h (v i) _) using 1
    funext k
    simp [refl_app h]

def N (e : ℕ) (κ x : Fin l → ℤ) (c : ZMod e) : ℕ := #{i | ((κ i - x i : ℤ) : ZMod e) = c}

lemma N_inv (w : Equiv.Perm (Fin l → ℤ)) (hw : w ∈ affineWeyl e κ) : ∀ x c, N e κ (w x) c = N e κ x c := by
  unfold affineWeyl at hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i, j, hij, m, h⟩ := hw
    intro x c
    exact Finset.card_equiv (Equiv.swap i j) (by simp [h, refl_app hij.ne])
  | one => simp
  | mul a b _ _ ha hb => simp [ha, hb]
  | inv a _ ha => exact fun x c => by simpa using (ha (a⁻¹ x) c).symm

lemma content_diff (a : Fin l → ℕ) (c : ZMod e) :
    (content e κ a c : ℤ) - content e κ a (c + 1) = N e κ 0 c - N e κ (point a) c := by
  simp only [content, N, Nat.cast_sum, Finset.natCast_card_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_)
    ((Finset.sum_range_sub' (fun r : ℕ => if residue e κ i r = c then (1:ℤ) else 0) (a i)).trans ?_)
  · simp [residue, ← sub_sub, sub_eq_iff_eq_add]
  · simp [residue, point]

lemma content_sum [NeZero e] (a : Fin l → ℕ) : ∑ c, content e κ a c = ∑ i, a i := by
  unfold content
  rw [Finset.sum_comm]
  simp [Finset.sum_card_fiberwise_eq_card_filter]

lemma content_iff [NeZero e] (a b : Fin l → ℕ) (hs : ∑ i, a i = ∑ i, b i) :
    (∀ c, content e κ a c = content e κ b c) ↔ ∀ c, N e κ (point a) c = N e κ (point b) c := by
  constructor
  · intro h c
    have := content_diff (κ := κ) a c
    rw [h, h, content_diff] at this
    omega
  · intro h c
    have hd : Function.Periodic (fun c => (content e κ a c : ℤ) - content e κ b c) 1 := fun c => by
      have := content_diff (κ := κ) b c
      rw [← h, ← content_diff] at this
      linarith
    have h1 : ∀ y, (content e κ a y : ℤ) - content e κ b y = content e κ a c - content e κ b c := fun y => by
      simpa using hd.nat_mul (y - c).val c
    have h2 : ∑ y : ZMod e, ((content e κ a y : ℤ) - content e κ b y) = 0 := by
      simp [Finset.sum_sub_distrib, ← Nat.cast_sum, content_sum, hs]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_const, smul_eq_zero] at h2
    have := h2.resolve_left (by simp [NeZero.ne e])
    omega

lemma orbit_iff [NeZero e] (a b : Fin l → ℕ) (hs : ∑ i, a i = ∑ i, b i) :
    P e κ (point a) (point b) ↔ ∀ c, content e κ a c = content e κ b c := by
  rw [content_iff a b hs]
  constructor
  · rintro ⟨w, hw, h⟩ c
    rw [← h, N_inv w hw]
  · intro h
    have E (c : ZMod e) : {i // ((κ i - point b i : ℤ) : ZMod e) = c} ≃ {i // ((κ i - point a i : ℤ) : ZMod e) = c} :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_subtype]; exact (h c).symm)
    have hE := Equiv.ofFiberEquiv_map E
    generalize Equiv.ofFiberEquiv E = σ at hE
    choose v hv using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (hE i)
    have hv0 : (e : ℤ) * ∑ i, v i = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => hv i, Finset.sum_sub_distrib,
        Equiv.sum_comp σ fun i => κ i - point a i]
      simp [point, ← Nat.cast_sum, hs]
    simp [NeZero.ne e] at hv0
    convert (P_perm σ (point a)).trans (P_shift (-v) _ (by simp [hv0])) using 1
    funext i
    simp
    linarith [hv i]

lemma shape_sum {n : ℕ} (t : Fin n → Fin l) : ∑ i, shape t i = n := by
  simp [shape, Finset.sum_card_fiberwise_eq_card_filter]

lemma sum_rank {n : ℕ} (g : ℕ → ℕ) (s : Finset (Fin n)) :
    ∑ k ∈ s, g #{j ∈ s | j < k} = ∑ r ∈ range #s, g r := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have h : a ∉ s := fun h => (ha a h).false
    rw [sum_insert h, card_insert_of_notMem h, sum_range_succ, ← ih, add_comm, filter_insert,
      if_neg (lt_irrefl a), filter_true_of_mem ha]
    congr 1
    exact sum_congr rfl fun k hk => by rw [filter_insert, if_neg (ha k hk).asymm]

lemma content_shape (c : ZMod e) {n : ℕ} (t : Fin n → Fin l) :
    content e κ (shape t) c = ∑ k, if residueSeq e κ t k = c then 1 else 0 := by
  rw [← Finset.sum_fiberwise univ t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter, shape, ← sum_rank]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp at hk
  simp [residueSeq, hk, Finset.filter_filter, and_comm]

end C1801

theorem OMA.solution : type_of% @OMA.S_arxiv_1801_07200_c2.main := by
  intro l e he κ
  have : NeZero e := ⟨by omega⟩
  refine ⟨fun a b h => C1801.orbit_iff a b h, fun n s t h => ?_⟩
  refine (C1801.orbit_iff _ _ (by simp only [C1801.shape_sum])).2 fun c => ?_
  rw [C1801.content_shape, C1801.content_shape, h]
