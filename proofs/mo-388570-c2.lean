import OMAStatements.S_mo_388570_c2

section

open OMA.S_mo_388570_c2

variable {V W A : Type}

def enc : List V → List (V ⊕ V)
  | [] => []
  | v :: l => .inl v :: .inr v :: enc l

theorem enc_mem (x : V ⊕ V) (l : List V) : x ∈ enc l ↔ Sum.elim id id x ∈ l := by
  induction l <;> cases x <;> simp_all [enc, eq_comm]

theorem enc_nd (l : List V) : (enc l).Nodup ↔ l.Nodup := by
  induction l <;> simp_all [enc, enc_mem]

theorem enc_walk [DecidableEq V] [Zero W] (G : Net V W) (l : List V) (a : Option V) :
    Walks (splitNet G).link (a.map .inr) (enc l) ↔ Walks G.link a l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons v l ih => cases a <;> simp [enc, Walks, splitNet, splitTable, ← ih]

theorem enc_weight [DecidableEq V] [AddZeroClass W] (G : Net V W) (l : List V) (a : Option V) :
    weight (splitNet G).cost (a.map .inr) (enc l) = weight G.cost a l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons v l ih => cases a <;> simp [enc, weight, splitNet, splitTable, ← ih]

theorem walk_shape [DecidableEq V] [Zero W] (G : Net V W) :
    ∀ p a, Walks (splitNet G).link (Option.map .inr a) p → enc (decode p) = p
  | [], _, _ => rfl
  | .inr _ :: _, a, h => by cases a <;> exact nomatch h.1
  | [.inl _], _, h => nomatch h.2
  | .inl _ :: .inl _ :: _, _, h => nomatch h.2.1
  | .inl v :: .inr w :: p, _, h => by
    obtain rfl : v = w := of_decide_eq_true h.2.1
    exact congrArg (.inl v :: .inr v :: ·) (walk_shape G p (some v) h.2.2)

theorem bridge_mem (v : V) (l : List V) (h : v ∈ l) (b) :
    (some (.inl v), some (.inr v)) ∈ arcs b (enc l) := by
  induction h generalizing b <;> simp [enc, arcs, *]

theorem arc_endpoints (l : List V) (a x y : Option V) (h : (x,y) ∈ arcs a l) (v : V)
    (e : x = some v ∨ y = some v) : a = some v ∨ v ∈ l := by
  induction l generalizing a <;> grind [arcs]

theorem direct_arc (l : List V) (a : Option V) :
    (none, none) ∈ arcs a l ↔ a = none ∧ l = [] := by
  induction l generalizing a <;> simp_all [arcs, eq_comm]

theorem pair_iff [DecidableEq V] [Zero W] (G : Net V W) (p q : List V) :
    ArcPair (splitNet G) (enc p, enc q) ↔ NodePair G (p,q) := by
  refine and_congr (and_congr (enc_walk G p none) <| and_congr (enc_walk G q none) <|
    and_congr (enc_nd p) (enc_nd q)) ⟨fun h => ⟨fun v hp hq => h (bridge_mem v p hp _) (bridge_mem v q hq _),
    not_and_or.1 fun ⟨e, f⟩ => by subst e f; exact h (.head _) (.head _)⟩, ?_⟩
  rintro ⟨h, hn⟩ ⟨x,y⟩ hp hq
  have m (l : List V) (hl : (x,y) ∈ arcs none (enc l)) (v) (e : x = some v ∨ y = some v) :
      Sum.elim id id v ∈ l :=
    (enc_mem _ _).1 ((arc_endpoints _ _ _ _ hl v e).resolve_left nofun)
  rcases x with _ | x
  rcases y with _ | y
  · exact hn.elim (· <| by cases p <;> simp_all [enc, direct_arc]) (· <| by cases q <;> simp_all [enc, direct_arc])
  · exact h (m p hp y (.inr rfl)) (m q hq y (.inr rfl))
  · exact h (m p hp x (.inl rfl)) (m q hq x (.inl rfl))

def liftP (l : List V) : List (V ⊕ Bool) := l.map .inl

theorem lift_walk [Fintype V] (G : Net V ℕ) (k : ℕ) (l : List V) (a : Option V) :
    Walks (gapNet G k).link (a.map .inl) (liftP l) ↔ Walks G.link a l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons v l ih => cases a <;> simp [liftP, Walks, gapNet, extendTable, old, ← ih]

theorem lift_weight {f : Table V ℕ} {e : ℕ} (l : List V) (a : Option V) :
    weight (extendTable f e) (a.map .inl) (liftP l) = weight f a l := by
  induction l generalizing a with
  | nil => cases a <;> rfl
  | cons v l ih => cases a <;> simp [liftP, weight, extendTable, old, ← ih]

theorem ones_weight (l : List V) (a : Option V) :
    weight (fun _ _ => (1 : ℕ)) a l = l.length + 1 := by
  induction l generalizing a <;> simp [weight, *, add_comm]

theorem lift_pair [Fintype V] (G : Net V ℕ) (k : ℕ) (p q : List V) :
    NodePair (gapNet G k) (liftP p, liftP q) ↔ NodePair G (p,q) :=
  and_congr (and_congr (lift_walk G k p none) <| and_congr (lift_walk G k q none) <|
      and_congr (List.nodup_map_iff Sum.inl_injective) (List.nodup_map_iff Sum.inl_injective))
    (and_congr ⟨List.Disjoint.of_map, List.disjoint_map Sum.inl_injective⟩
      (or_congr (not_congr List.map_eq_nil_iff) (not_congr List.map_eq_nil_iff)))

theorem exists_lift [Fintype V] (G : Net V ℕ) (k : ℕ) (a) (l : List (V ⊕ Bool))
    (h : weight (gapNet G k).cost a l ≤ k * budget V) : ∃ p, l = liftP p := by
  induction l generalizing a with
  | nil => exact ⟨[], rfl⟩
  | cons x l ih =>
    obtain ⟨p, rfl⟩ := ih (some x) (le_trans (Nat.le_add_left _ _) h)
    cases x with
    | inl v => exact ⟨v :: p, rfl⟩
    | inr v => rcases a with _|_|_ <;> simp [weight, gapNet, extendTable, old] at h <;> omega

theorem ext_sym (f : Table V A) (e : A) (hf : SymmetricTable f) : SymmetricTable (extendTable f e) :=
  fun x y => by cases x <;> cases y <;> first | rfl | exact hf _ _

theorem OMA.solution : type_of% @OMA.S_mo_388570_c2.main := by
  refine ⟨fun V W _ _ _ _ _ _ s hs G _ => ⟨by simp [two_mul], ?_⟩,
    fun V _ G h => ⟨⟨h.1, h.2.1, h.2.1⟩, fun T => ?_⟩, fun V _ G h T k hk => ?_⟩
  · have hs' := hs (splitNet G)
    unfold approx
    generalize s (splitNet G) = r at hs' ⊢
    rcases r with _ | ⟨p, q⟩
    · exact fun ⟨⟨p,q⟩, h⟩ => hs' ⟨_, (pair_iff G p q).2 h⟩
    rw [← walk_shape G p none hs'.1.1.1, ← walk_shape G q none hs'.1.1.2.1] at hs'
    refine And.intro ((pair_iff G _ _).1 hs'.1) fun ⟨a,b⟩ hab => ?_
    have hh := hs'.2 _ ((pair_iff G a b).2 hab)
    have w (l : List V) : weight (splitNet G).cost none (enc l) = weight G.cost none l :=
      enc_weight G l none
    simp only [total, w] at hh
    exact le_trans (max_le le_self_add le_add_self)
      (hh.trans (add_le_add (le_max_left _ _) (le_max_right _ _)))
  · have t : Threshold G T ↔ ∃ r, Limited (asDelay G) T r :=
      exists_congr fun _ => and_congr_right' max_le_iff
    refine ⟨t, fun o b out h => ?_⟩
    cases out
    · exact iff_of_false nofun fun ht => h (t.1 ht)
    · exact iff_of_true rfl (t.2 ⟨_, h.1⟩)
  · have hsym : Undirected (gapNet G k) :=
      ⟨ext_sym _ _ h.1, ext_sym _ _ fun _ _ => rfl, ext_sym _ _ h.2.1⟩
    have hfeas : ∃ r, Limited (gapNet G k) T r :=
      ⟨([.inr false], [.inr true]), by
        simp [Limited, NodePair, SimplePair, Walks, weight, gapNet, extendTable, old]⟩
    have hb : budget V ≤ k * budget V := Nat.le_mul_of_pos_left _ hk
    have key (o n) (h1 : budget V ≤ n) (h2 : n ≤ k * budget V) :
        Threshold G T ↔ ∃ r, Limited (gapNet G k) T r ∧ value o (gapNet G k) r ≤ n := by
      refine ⟨fun ⟨⟨p,q⟩, hp, hq⟩ => ?_, fun ⟨⟨p,q⟩, hr, hc⟩ => ?_⟩
      · have wc (l : List V) : weight (gapNet G k).cost none (liftP l) = l.length + 1 :=
          (lift_weight l none).trans (ones_weight l none)
        refine ⟨(liftP p, liftP q), ⟨(lift_pair G k p q).2 hp,
          (lift_weight p none).trans_le ((le_max_left _ _).trans hq),
          (lift_weight q none).trans_le ((le_max_right _ _).trans hq)⟩, le_trans ?_ h1⟩
        have := hp.1.2.2.1.length_le_card
        have := hp.1.2.2.2.length_le_card
        cases o <;> simp only [value, total, peak, wc, budget, max_le_iff] at * <;> omega
      · have : weight (gapNet G k).cost none p ≤ k * budget V ∧
            weight (gapNet G k).cost none q ≤ k * budget V := by
          cases o <;> simp only [value, total, peak, max_le_iff] at hc <;> omega
        obtain ⟨p', rfl⟩ := exists_lift G k none p this.1
        obtain ⟨q', rfl⟩ := exists_lift G k none q this.2
        exact ⟨(p',q'), (lift_pair G k p' q').1 hr.1,
          max_le ((lift_weight p' none).ge.trans hr.2.1) ((lift_weight q' none).ge.trans hr.2.2)⟩
    refine ⟨by simp, hsym, hfeas, fun o => ⟨key o _ le_rfl hb, key o _ hb le_rfl, fun alg halg => ?_⟩⟩
    have ha := halg _ T hsym hfeas
    simp only [decideThreshold, decide_eq_true_eq]
    refine ⟨fun hc => (key o _ hb le_rfl).2 ⟨_, ha.1, hc⟩, fun ht => ?_⟩
    obtain ⟨r, hr, hc⟩ := (key o _ le_rfl hb).1 ht
    exact (ha.2 r hr).trans (Nat.mul_le_mul_left k hc)

end
