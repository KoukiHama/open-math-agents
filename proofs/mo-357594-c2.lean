import OMAStatements.S_mo_357594_c2
import Mathlib

section
open Finset
open scoped Classical
open OMA.S_mo_357594_c2

namespace OMAProof357594

variable {n k : ℕ} (s : Fin n → Bool)

def fS (i : Fin n) (b : Fin 3) (j : Fin k) : Fin 3 :=
  if j.val = 0 ∧ (b = 1 ∨ b = 0 ∧ s i) then 1 else 0

def tgt (i : Fin n) (a b : Fin 3) (j : Fin k) : Fin n :=
  if a = fS s i b j then finRotate n i else i

def Gs : SimpleGraph (V n k) := .fromRel fun
  | (i, .inl a), (i', .inr (b, j)) => i' = tgt s i a b j
  | _, _ => False

lemma deg_hub (i : Fin n) (a : Fin 3) : (Gs s).degree ((i, .inl a) : V n k) = 3 * k := by
  have key : (Gs s).neighborFinset ((i, .inl a) : V n k) =
      univ.image fun p => (tgt s i a p.1 p.2, .inr p) := by
    ext ⟨i', c | ⟨b, j⟩⟩ <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [Gs, eq_comm]
  refine (congrArg card key).trans ?_
  rw [card_image_of_injective _ fun p q h => Sum.inr.inj (congrArg Prod.snd h)]
  simp

lemma deg_non (i' : Fin n) (b : Fin 3) (j : Fin k) : (Gs s).degree ((i', .inr (b, j)) : V n k) = 3 := by
  let f := Equiv.ofInjective (fun i => (i, fS s i b j)) fun _ _ h => congrArg Prod.fst h
  have he : ∀ i a, ((finRotate n).extendDomain f (i, a)).1 = tgt s i a b j := fun i a => by
    unfold tgt; split_ifs with h
    · subst h; exact congrArg Prod.fst ((finRotate n).extendDomain_apply_image f i)
    · rw [Equiv.Perm.extendDomain_apply_not_subtype]
      exact fun ⟨x, hx⟩ => h (by cases hx; rfl)
  have key : (Gs s).neighborFinset ((i', .inr (b, j)) : V n k) =
      (univ.filter fun p => tgt s p.1 p.2 b j = i').image (Prod.map id .inl) := by
    ext ⟨i, c | p⟩ <;> rw [SimpleGraph.mem_neighborFinset] <;> simp [Gs, eq_comm]
  refine (congrArg card key).trans ?_
  rw [card_image_of_injective _ (Function.injective_id.prodMap Sum.inl_injective),
    card_equiv ((finRotate n).extendDomain f) (t := {i'} ×ˢ univ) (fun ⟨i, a⟩ => by simp [he, Prod.ext_iff, eq_comm])]
  rfl

lemma conn (hn : 2 ≤ n) (hk : 1 ≤ k) : (Gs (k := k) s).Connected := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let G := Gs (k := k + 1) s
  have e : ∀ i a b j, G.Reachable (i, .inl a) (tgt s i a b j, .inr (b, j)) :=
    fun i a b j => SimpleGraph.Adj.reachable (by simp [G, Gs])
  have two : ∀ i b j, G.Reachable (i, .inl 2) (i, .inr (b, j)) := fun i b j => by
    simpa [tgt, fS, eq_ite_iff] using e i 2 b j
  have zero : ∀ i, G.Reachable (i, .inl 2) (i, .inl 0) := fun i =>
    (two i 1 0).trans (by simpa [tgt, fS] using (e i 0 1 0).symm)
  have one : ∀ i, G.Reachable (i, .inl 2) (i, .inl 1) := fun i =>
    (two i 2 0).trans (by simpa [tgt, fS] using (e i 1 2 0).symm)
  have step : ∀ i, G.Reachable (i, .inl 2) (i + 1, .inl 2) := fun i =>
    (zero i).trans (.trans (by simpa [tgt, fS] using e i 0 2 0) (two (i + 1) 2 0).symm)
  have base : ∀ i, G.Reachable (0, .inl 2) (i, .inl 2) :=
    Fin.induction .rfl fun i ih => ih.trans (by simpa using step i.castSucc)
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2
    ⟨(0, .inl 2), fun ⟨i, c⟩ => (base i).trans ?_⟩
  rcases c with c | ⟨b, j⟩
  · fin_cases c; exacts [zero i, one i, .rfl]
  · exact two i b j

lemma gs_inj (hn : 2 ≤ n) (hk : 1 ≤ k) : Function.Injective (Gs (n := n) (k := k)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine fun s t h => funext fun i => Bool.eq_iff_iff.2 ?_
  have key : ∀ t : Fin (n + 2) → Bool,
      (Gs (k := k + 1) t).Adj (i, .inl 1) (i + 1, .inr (0, 0)) ↔ t i := fun t => by
    cases h : t i <;> simp [Gs, tgt, fS, h]
  rw [← key s, ← key t, h]

lemma loc_step {r : ℕ} (hr : 1 ≤ r) (u v : Fin n) (h : v = finRotate n u ∨ v = u) :
    (u.val ≤ v.val + r ∧ v.val ≤ u.val + r) ∨ n + v.val ≤ u.val + r ∨ n + u.val ≤ v.val + r := by
  cases n
  · exact u.elim0
  have := u.isLt
  rcases h with rfl | rfl
  · simp only [coe_finRotate, Fin.ext_iff, Fin.val_last]; split_ifs <;> omega
  · omega

lemma prob_one {X : Type} [Fintype X] {P E : SimpleGraph X → Prop} (hne : 2 ^ n ≤ (sample P).card)
    (h : ∀ G, P G → E G) : probability P E = 1 := by
  rw [probability, filter_true_of_mem (s := sample P) fun G hG => h G (mem_filter.1 hG).2]
  exact div_self (Nat.cast_ne_zero.2 (by have := Nat.two_pow_pos n; omega))

lemma many (hn : 2 ≤ n) (hk : 1 ≤ k) {P : SimpleGraph (V n k) → Prop} (h : ∀ s, P (Gs s)) :
    2 ^ n ≤ (sample P).card := by
  simpa using card_le_card_of_injOn (s := univ) (t := sample P) Gs (fun s _ => by simp [sample, h])
    (gs_inj hn hk).injOn

lemma frag_one {G : SimpleGraph (V n k)} (h : Joint G) : Fragments G (hubs G) 1 := fun x _ =>
  (card_le_card (t := {x}) fun y hy => by
    rcases (mem_filter.1 hy).2.cases_head with rfl | ⟨z, ⟨hxz, hx, hz⟩, -⟩
    · exact mem_singleton_self _
    · exact absurd ((h.2.2.2 x z hxz).2 hz) hx).trans_eq (card_singleton x)

lemma part3 (X : Type) [Fintype X] (G : SimpleGraph X) (D m : ℕ) (S : Finset X)
    (hc : G.Connected) (hD : ∀ x, G.degree x ≤ D) (hF : Fragments G S m) :
    Fintype.card X ≤ max m (S.card * (1 + D * m)) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
  · obtain ⟨x0⟩ := hc.nonempty
    refine le_max_of_le_left ((card_le_card fun y _ => ?_).trans (hF x0 (notMem_empty _)))
    exact mem_filter.2 ⟨mem_univ _, Relation.ReflTransGen.mono
      (fun _ _ h => ⟨h, notMem_empty _, notMem_empty _⟩) _ _
      ((SimpleGraph.reachable_iff_reflTransGen ..).1 (hc.preconnected x0 y))⟩
  · let T := S.biUnion fun s => (G.neighborFinset s \ S).biUnion fun y => univ.filter (Survives G S y)
    have sub : ∀ x, x ∈ S ∪ T := fun x => by
      induction (SimpleGraph.reachable_iff_reflTransGen ..).1 (hc.preconnected s0 x) with
      | refl => exact mem_union_left _ hs0
      | @tail a b _ hab ih =>
        by_cases hb : b ∈ S
        · exact mem_union_left _ hb
        refine mem_union_right _ ?_
        simp only [T, mem_biUnion, mem_union, mem_sdiff, mem_filter, mem_univ, true_and,
          SimpleGraph.mem_neighborFinset] at ih ⊢
        by_cases ha : a ∈ S
        · exact ⟨a, ha, b, ⟨hab, hb⟩, .refl⟩
        obtain ⟨s, hs, y, hy, h⟩ := ih.resolve_left ha
        exact ⟨s, hs, y, hy, h.tail ⟨hab, ha, hb⟩⟩
    have bound : T.card ≤ S.card * (D * m) := card_biUnion_le_card_mul _ _ _ fun s _ =>
      (card_biUnion_le_card_mul _ _ _ fun y hy => hF y (mem_sdiff.1 hy).2).trans
        (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (hD s)))
    exact le_max_of_le_right (((card_le_card fun x _ => sub x).trans (card_union_le _ _)).trans (by linarith))

end OMAProof357594

open OMAProof357594

theorem OMA.solution : type_of% @OMA.S_mo_357594_c2.main := by
  refine ⟨fun k hk n hn => ?_, fun r hr => ?_, part3⟩
  · have hn2 : 2 ≤ n := by omega
    have hk1 : 1 ≤ k := by omega
    have hh : ∀ s : Fin n → Bool, hubs (Gs (k := k) s) = high n k := fun s => by
      ext ⟨i, c | ⟨b, j⟩⟩ <;> simp [hubs, high, deg_hub, deg_non]
      omega
    have hc : (high n k).card = 3 * n := by
      rw [high, card_image_of_injective _ fun p q h => by simpa [Prod.ext_iff] using h]
      simp [mul_comm]
    have joint : ∀ s : Fin n → Bool, Joint (Gs (k := k) s) := fun s => by
      refine ⟨conn s hn2 hk1, by rw [hh, hc], ?_, ?_⟩ <;> rw [hh]
      · rintro ⟨i, c | ⟨b, j⟩⟩ hx
        · simp [high] at hx
        · exact deg_non ..
      · rintro ⟨i, c | p⟩ ⟨i', c' | q⟩ h <;> simp [high, Gs] at h ⊢
    have pres : ∀ s : Fin n → Bool, Prescribed (Gs (k := k) s) := fun s => ⟨joint s, hh s⟩
    refine ⟨many hn2 hk1 joint, prob_one (many hn2 hk1 joint) fun G hG => ⟨?_, frag_one hG⟩,
      many hn2 hk1 pres, by rw [hc]; simp; ring,
      prob_one (many hn2 hk1 pres) fun G hG => hG.2 ▸ frag_one hG.1⟩
    rw [hG.2.1]; simp; ring
  · intro n
    have hn : n = r * (r * r) := rfl
    have hq0 : 0 < r * r := by positivity
    have hn2 : 2 ≤ n := by rw [hn]; nlinarith
    have loc : ∀ s : Fin n → Bool, LocalCubic r (Gs (k := 1) s) := fun s => by
      refine ⟨conn s hn2 le_rfl, ?_, ?_⟩
      · rintro ⟨i, a | ⟨b, j⟩⟩
        · exact deg_hub ..
        · exact deg_non ..
      · have h := fun i a b (j : Fin 1) => loc_step (r := r) (by omega) i _
          (ite_eq_or_eq (a = fS s i b j) (finRotate n i) i)
        rintro ⟨i, a | ⟨b, j⟩⟩ ⟨i', a' | ⟨b', j'⟩⟩ ⟨-, e | e⟩ <;> cases e
        exacts [h i a b' j', (h i' a' b j).imp .symm .symm]
    refine ⟨many hn2 le_rfl loc, univ.filter (fun i : Fin n => i.val % (r * r) < r) ×ˢ univ, ?_,
      prob_one (many hn2 le_rfl loc) fun G hG x _ => ?_⟩
    · have hA : (univ.filter fun i : Fin n => i.val % (r * r) < r).card ≤ (range r ×ˢ range r).card :=
        card_le_card_of_injOn (fun i => (i.val / (r * r), i.val % (r * r)))
          (fun i hi => mem_product.2 ⟨mem_range.2 ((Nat.div_lt_iff_lt_mul hq0).2 (hn ▸ i.isLt)),
            mem_range.2 (mem_filter.1 hi).2⟩)
          fun i _ j _ h => Fin.ext (Nat.ext_div_mod (Prod.mk.inj h).1 (Prod.mk.inj h).2)
      simp at hA ⊢
      nlinarith [Nat.mul_le_mul_left r hA]
    · have h1 : (univ.filter fun i : Fin n => i.val / (r * r) = x.1.val / (r * r)).card ≤
          (range (r * r)).card :=
        card_le_card_of_injOn (fun i => i.val % (r * r)) (fun i _ => mem_range.2 (Nat.mod_lt _ hq0))
          fun i hi j hj h => Fin.ext (Nat.ext_div_mod ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm) h)
      rw [card_range] at h1
      refine (card_le_card (t := _ ×ˢ univ) fun y hy => mem_product.2
        ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, mem_univ _⟩).trans ((card_product ..).trans_le
        ((Nat.mul_le_mul_right 6 h1).trans_eq (mul_comm ..)))
      replace hy := (mem_filter.1 hy).2
      induction hy with
      | refl => rfl
      | @tail a b _ h ih =>
        obtain ⟨hab, ha, hb⟩ := h
        simp at ha hb
        have := a.1.isLt
        have := b.1.isLt
        have := Nat.mod_le a.1.val (r * r)
        have := Nat.mod_le b.1.val (r * r)
        have le : ∀ a b : ℕ, r ≤ a % (r * r) → a ≤ b + r → a / (r * r) ≤ b / (r * r) := fun a b _ _ => by
          rw [Nat.le_div_iff_mul_le hq0]
          have := Nat.div_add_mod' a (r * r)
          omega
        rcases hG.2.2 a b hab with ⟨h1, h2⟩ | h | h
        · exact ((le _ _ hb h2).antisymm (le _ _ ha h1)).trans ih
        all_goals omega

end
