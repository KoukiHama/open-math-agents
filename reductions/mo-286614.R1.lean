import OMAStatements.S_mo_286614
import Mathlib

-- Reduction mo-286614.R1 of On undefinability of well-orderings in $L_{\omega_1,\omega}$
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_286614_R1

open FirstOrder FirstOrder.Language OMA.S_mo_286614 Filter Set Cardinal
universe u v w z

/- The two remaining questions concern bounded colors of finite tuples.
We prove downward transfer, the first uncountable case and the whole
range from beth at omega-one onwards. We also handle coherent homogeneous
patterns at any size. All language and model universes are independent.

For background on the two ranges see the Hanf number argument in
A. Miller, M776 Model Theory, morley.pdf, Theorem 1, and D. Marker,
Lectures on Infinitary Model Theory, Corollary 6.9. Here the finite
patterns are constructed directly. A failed countable conjunction is
tracked by one natural color. A failed universal quantifier is tracked
by one model element. Closing under the resulting operations keeps the
size of the infinite set of generators. -/

/-- Bounded natural colors on finite approximations at successor sizes.
The bounds may depend on the tuple, but are fixed across all stages. -/
def H1 : Prop :=
  ∀ (X : Type) [LinearOrder X], WellFounded ((· < ·) : X → X → Prop) →
    (∀ x : X, #(Set.Iio x) < #X) → Cardinal.aleph 1 < #X → #X < beth (Ordinal.omega 1) →
    (∃ μ : Cardinal.{0}, #X = Order.succ μ) →
    ∀ c : ∀ k : ℕ, (Fin k → X) → ℕ,
    ¬ (∃ q : ∀ k : ℕ, (Fin k → Fin k → Prop) → ℕ,
      ∀ n m : ℕ, ∃ u : Finset X, u.card = m ∧
        ∀ k ≤ n, ∀ x : Fin k → X, (∀ i, x i ∈ u) → c k x = q k (fun i j => x i < x j)) →
    ∃ (d : ∀ k : ℕ, (Fin k → X) → ℕ) (a : ℕ → X), ∀ (s : Finset X) (n : ℕ),
        ∃ f : X → X, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → X, (∀ j, x j ∈ s) → c k (f ∘ x) ≤ d k x)

/-- The finite approximation question at limit sizes. -/
def H2 : Prop :=
  ∀ (X : Type) [LinearOrder X], WellFounded ((· < ·) : X → X → Prop) →
    (∀ x : X, #(Set.Iio x) < #X) → Cardinal.aleph 1 < #X → #X < beth (Ordinal.omega 1) →
    (∀ μ : Cardinal.{0}, μ < #X → Order.succ μ < #X) →
    ∀ c : ∀ k : ℕ, (Fin k → X) → ℕ,
    ¬ (∃ q : ∀ k : ℕ, (Fin k → Fin k → Prop) → ℕ,
      ∀ n m : ℕ, ∃ u : Finset X, u.card = m ∧
        ∀ k ≤ n, ∀ x : Fin k → X, (∀ i, x i ∈ u) → c k x = q k (fun i j => x i < x j)) →
    ∃ (d : ∀ k : ℕ, (Fin k → X) → ℕ) (a : ℕ → X), ∀ (s : Finset X) (n : ℕ),
        ∃ f : X → X, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → X, (∀ j, x j ∈ s) → c k (f ∘ x) ≤ d k x)

lemma chain_bad {M : Type w} {r : M → M → Prop} (x : ℕ → M)
    (hx : ∀ n, r (x (n+1)) (x n)) : ¬WellFounded r := by
  intro h
  exact (wellFounded_iff_isEmpty_descending_chain.mp h).false ⟨x, hx⟩

lemma test_conj {I : Type w} (U : Ultrafilter I) (p : I → ℕ → Prop)
    (c : I → ℕ) (hc : ∀ i, p i (c i) → ∀ j, p i j)
    (fixed : ∃ j, ∀ᶠ i in U, c i = j) :
    (∀ j, ∀ᶠ i in U, p i j) ↔ ∀ᶠ i in U, ∀ j, p i j := by
  obtain ⟨j, hj⟩ := fixed
  constructor
  · intro h
    filter_upwards [hj, h j] with i e hi
    exact hc i (e.symm ▸ hi)
  · intro h j
    exact h.mono fun i hi => hi j

lemma test_all {I M D : Type w} (U : Ultrafilter I) (p : I → M → Prop)
    (e : D → I → M) (f : I → M) (hf : ∀ i, p i (f i) → ∀ x, p i x)
    (fixed : ∃ d, ∀ᶠ i in U, e d i = f i) :
    (∀ d, ∀ᶠ i in U, p i (e d i)) ↔ ∀ᶠ i in U, ∀ x, p i x := by
  obtain ⟨d, hd⟩ := fixed
  constructor
  · intro h
    filter_upwards [hd, h d] with i eq hi
    exact hf i (eq ▸ hi)
  · intro h d
    exact h.mono fun i hi => hi (e d i)

lemma pick_failure {A : Type w} [Nonempty A] (p : A → Prop) :
    ∃ a, p a → ∀ b, p b := by
  by_cases h : ∀ b, p b
  · exact ⟨Classical.arbitrary A, fun _ => h⟩
  obtain ⟨a, ha⟩ := not_forall.mp h
  exact ⟨a, fun h' => (ha h').elim⟩

set_option maxHeartbeats 1200000 in
lemma support {L : FirstOrder.Language.{u,v}} {M : Type w} [sM : L.Structure M] [Nonempty M]
    {n : ℕ} (φ : InfFormula L n) :
    let Op := Σ k : ℕ, (Fin k → M) → M × ℕ
    let Works (F : Set Op) (D : Type w) [L.Structure D] (I : Type w)
        (U : Ultrafilter I) (e : D → I → M) :=
      (∀ a b, a = b ↔ e a =ᶠ[↑U] e b) ∧
      (∀ k (R : L.Relations k) (x : Fin k → D),
        Structure.RelMap R x ↔ ∀ᶠ i in U, Structure.RelMap R (fun j => e (x j) i)) ∧
      (∀ k (f : L.Functions k) (x : Fin k → D),
        (∃ y, ∀ᶠ i in U, e y i = Structure.funMap f (fun j => e (x j) i)) →
        ∀ᶠ i in U, e (Structure.funMap f x) i = Structure.funMap f (fun j => e (x j) i)) ∧
      ∀ t ∈ F, ∀ x : Fin t.1 → D, (∃ y, ∀ᶠ i in U, e y i = (t.2 (fun j => e (x j) i)).1) ∧
        (∃ m, ∀ᶠ i in U, (t.2 (fun j => e (x j) i)).2 = m)
    ∃ F : Set Op, F.Countable ∧ ∀ (D : Type w) [L.Structure D] (I : Type w) (U : Ultrafilter I)
      (e : D → I → M), Works F D I U e → ∀ x : Fin n → D,
        φ.realize x ↔ ∀ᶠ i in U, φ.realize (fun j => e (x j) i) := by
  classical
  intro Op Works
  have sub {F G : Set Op} {D : Type w} [L.Structure D] {I : Type w} {U : Ultrafilter I}
      {e : D → I → M} (h : Works G D I U e) (incl : F ⊆ G) : Works F D I U e :=
    ⟨h.1, h.2.1, h.2.2.1, fun t ht => h.2.2.2 t (incl ht)⟩
  have term {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) :
      ∃ F : Set Op, F.Countable ∧ ∀ (D : Type w) [L.Structure D] (I : Type w) (U : Ultrafilter I)
        (e : D → I → M), Works F D I U e → ∀ x : Fin k → D,
        ∀ᶠ i in U, e (t.realize (Sum.elim Empty.elim x)) i =
          t.realize (Sum.elim Empty.elim (fun j => e (x j) i)) := by
    induction t with
    | var v =>
      refine ⟨∅, Set.countable_empty, ?_⟩
      intro D s I U e h x
      cases v with
      | inl a => exact Empty.elim a
      | inr j => exact Eventually.of_forall fun _ => rfl
    | @func m f ts ih =>
      choose F hc hf using ih
      let t : Op := ⟨m, fun a => (Structure.funMap f a, 0)⟩
      refine ⟨insert t (⋃ j, F j), (Set.countable_iUnion hc).insert _, ?_⟩
      intro D s I U e h x
      let y (j : Fin m) := (ts j).realize (Sum.elim Empty.elim x)
      have he : ∀ᶠ i in U, ∀ j, e (y j) i =
          (ts j).realize (Sum.elim Empty.elim (fun b => e (x b) i)) :=
        eventually_all.mpr fun j => hf j D I U e
          (sub h (fun _ ha => Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨j,ha⟩))) x
      have hfun := h.2.2.1 m f y (h.2.2.2 t (Set.mem_insert _ _) y).1
      simp only [Term.realize_func]
      filter_upwards [hfun, he] with i hi hi'
      exact hi.trans (congrArg (Structure.funMap f) (funext hi'))
  let Good (k : ℕ) (P : ∀ D : Type w, L.Structure D → (Fin k → D) → Prop) :=
    ∃ F : Set Op, F.Countable ∧ ∀ (D : Type w) [s : L.Structure D] (I : Type w) (U : Ultrafilter I)
      (e : D → I → M), Works F D I U e → ∀ x : Fin k → D,
      P D s x ↔ ∀ᶠ i in U, P M sM (fun j => e (x j) i)
  have lift_all (k : ℕ) (P : ∀ D : Type w, L.Structure D → (Fin (k+1) → D) → Prop)
      (hp : Good (k+1) P) : Good k (fun D s x => ∀ d, P D s (Fin.snoc x d)) := by
    obtain ⟨F, hc, hF⟩ := hp
    choose f hf using fun x : Fin k → M => pick_failure (fun a => P M sM (Fin.snoc x a))
    let t : Op := ⟨k, fun x => (f x, 0)⟩
    refine ⟨insert t F, hc.insert _, ?_⟩
    intro D s I U e h x
    have h' := hF D I U e (sub h (Set.subset_insert _ _))
    refine (forall_congr' fun d => h' (Fin.snoc x d)).trans ?_
    let v (i : I) (j : Fin k) := e (x j) i
    have he (i : I) (d : D) :
        (fun j => e ((Fin.snoc x d : Fin (k+1) → D) j) i) = Fin.snoc (v i) (e d i) :=
      Fin.comp_snoc (fun a => e a i) x d
    simp only [he]
    exact test_all U (fun i a => P M sM (Fin.snoc (v i) a)) e (fun i => f (v i))
      (fun i => hf (v i)) (h.2.2.2 t (Set.mem_insert _ _) x).1
  have fo {k : ℕ} (p : L.BoundedFormula Empty k) :
      Good k (fun D s x => letI := s; p.Realize Empty.elim x) := by
    induction p with
    | falsum =>
      refine ⟨∅, Set.countable_empty, ?_⟩
      intro D s I U e h x
      change False ↔ ∀ᶠ _ : I in U, False
      exact ⟨False.elim, fun h => h.exists.choose_spec⟩
    | equal t t' =>
      obtain ⟨F,hc,hF⟩ := term t
      obtain ⟨G,hd,hG⟩ := term t'
      refine ⟨F ∪ G, hc.union hd, ?_⟩
      intro D s I U e h x
      change (t.realize (Sum.elim Empty.elim x) = t'.realize (Sum.elim Empty.elim x)) ↔
        ∀ᶠ i in U, t.realize (Sum.elim Empty.elim (fun j => e (x j) i)) =
                   t'.realize (Sum.elim Empty.elim (fun j => e (x j) i))
      rw [h.1]
      have h₁ := hF D I U e (sub h Set.subset_union_left) x
      have h₂ := hG D I U e (sub h Set.subset_union_right) x
      constructor
      · intro he
        filter_upwards [h₁,h₂,he] with i a b c
        exact a.symm.trans (c.trans b)
      · intro he
        filter_upwards [h₁,h₂,he] with i a b c
        exact a.trans (c.trans b.symm)
    | @rel k l R ts =>
      choose F hc hF using fun j => term (ts j)
      refine ⟨⋃ j, F j, Set.countable_iUnion hc, ?_⟩
      intro D s I U e h x
      let y (j : Fin l) := (ts j).realize (Sum.elim Empty.elim x)
      have he : ∀ᶠ i in U, (fun j => e (y j) i) =
          (fun j => (ts j).realize (Sum.elim Empty.elim (fun b => e (x b) i))) :=
        (eventually_all.mpr fun j => hF j D I U e (sub h (Set.subset_iUnion F j)) x).mono
          fun _ hi => funext hi
      refine (h.2.1 l R y).trans ?_
      exact eventually_congr (he.mono fun i hi => iff_of_eq (congrArg (Structure.RelMap R) hi))
    | imp a b iha ihb =>
      obtain ⟨F,hc,hF⟩ := iha
      obtain ⟨G,hd,hG⟩ := ihb
      refine ⟨F ∪ G, hc.union hd, ?_⟩
      intro D s I U e h x
      simp only [BoundedFormula.realize_imp, Ultrafilter.eventually_imp]
      exact imp_congr (hF D I U e (sub h Set.subset_union_left) x)
        (hG D I U e (sub h Set.subset_union_right) x)
    | @all k p ih =>
      exact lift_all k (fun D s x => letI := s; p.Realize Empty.elim x) ih
  induction φ with
  | firstOrder p => exact fo p
  | neg p ih =>
    obtain ⟨F, hc, hF⟩ := ih
    refine ⟨F, hc, ?_⟩
    intro D s I U e h x
    exact (not_congr (hF D I U e h x)).trans Ultrafilter.eventually_not.symm
  | @all k p ih => exact lift_all k (fun D s x => letI := s; p.realize x) ih
  | @conj k p ih =>
    choose F hc hF using ih
    choose c hchoose using fun x : Fin k → M => pick_failure (fun j => (p j).realize x)
    let t : Op := ⟨k, fun x => (Classical.arbitrary M, c x)⟩
    refine ⟨insert t (⋃ j, F j), (Set.countable_iUnion hc).insert _, ?_⟩
    intro D s I U e h x
    refine (forall_congr' fun j => hF j D I U e
      (sub h ((Set.subset_iUnion F j).trans (Set.subset_insert _ _))) x).trans ?_
    let v (i : I) (j : Fin k) := e (x j) i
    exact test_conj U (fun i j => (p j).realize (v i)) (fun i => c (v i))
      (fun i => hchoose (v i)) (h.2.2.2 t (Set.mem_insert _ _) x).2

/-- Close the projections under variable substitutions and the chosen operations.
The second component of an operation records a natural-valued test. -/
lemma terms {M : Type w} (F : Set (Σ k : ℕ, (Fin k → M) → M × ℕ)) (hc : F.Countable) :
    ∃ S : ∀ k : ℕ, Set ((Fin k → M) → M),
      (∀ k, (S k).Countable) ∧
      (∀ k (j : Fin k), (fun x => x j) ∈ S k) ∧
      (∀ k l (f : S k) (b : Fin k → Fin l), (fun x => f.1 (x ∘ b)) ∈ S l) ∧
      ∀ k (t : F) (b : Fin t.1.1 → S k),
        (fun x => (t.1.2 (fun j => (b j).1 x)).1) ∈ S k := by
  classical
  let := hc.to_subtype
  let C := ∀ k : ℕ, Set ((Fin k → M) → M)
  let step (P : C) : C := fun k =>
    P k ∪ (Set.range (fun a : Σ l, P l × (Fin l → Fin k) => fun x => a.2.1.1 (x ∘ a.2.2)) ∪
      Set.range (fun a : Σ t : F, Fin t.1.1 → P k =>
        fun x => (a.1.1.2 (fun j => (a.2 j).1 x)).1))
  let A : ℕ → C := Nat.rec (motive := fun _ => C)
    (fun k => Set.range (fun j : Fin k => fun x : Fin k → M => x j)) (fun _ => step)
  have cnt (m : ℕ) : ∀ k, (A m k).Countable := by
    induction m with
    | zero => intro k; exact Set.countable_range _
    | succ m ih =>
      have : ∀ l, Countable (A m l) := fun l => (ih l).to_subtype
      intro k
      exact (ih k).union ((Set.countable_range _).union (Set.countable_range _))
  have mono (k : ℕ) : Monotone (fun m => A m k) :=
    monotone_nat_of_le_succ fun _ => Set.subset_union_left
  let S : C := fun k => ⋃ m, A m k
  refine ⟨S, fun k => Set.countable_iUnion fun m => cnt m k, ?_, ?_, ?_⟩
  · intro k j
    exact Set.mem_iUnion.mpr ⟨0, j, rfl⟩
  · intro k l f b
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp f.2
    exact Set.mem_iUnion.mpr ⟨m+1, Or.inr (Or.inl ⟨⟨k, ⟨f.1,hm⟩, b⟩,rfl⟩)⟩
  · intro k t b
    choose n hn using fun j => Set.mem_iUnion.mp (b j).2
    let m := Finset.univ.sup n
    let a (j) : A m k :=
      ⟨(b j).1, mono k (Finset.le_sup (f := n) (Finset.mem_univ j)) (hn j)⟩
    exact Set.mem_iUnion.mpr ⟨m+1, Or.inr (Or.inr ⟨⟨t,a⟩,rfl⟩)⟩

lemma code_bound {A : Type w} [Infinite A] {T : Type w} [Countable T] (n : T → ℕ) :
    #(Σ t, Fin (n t) → A) ≤ #A := by
  let f (p : Σ t, Fin (n t) → A) := (p.1, List.ofFn p.2)
  have hf : Function.Injective f := by
    rintro ⟨t,x⟩ ⟨s,y⟩ h
    obtain rfl : t = s := congrArg Prod.fst h
    obtain rfl : x = y := List.ofFn_injective (congrArg Prod.snd h)
    rfl
  refine (Cardinal.mk_le_of_injective hf).trans ?_
  rw [mk_prod, lift_id, lift_id, mk_list_eq_mk]
  exact (mul_le_mul_left ((mk_le_aleph0_iff.mpr (inferInstance : Countable T)).trans (aleph0_le_mk A)) (#A)).trans
    (Cardinal.mul_eq_self (aleph0_le_mk A)).le

/-- Finitely many lists of parameters can be drawn from one finite tuple. -/
lemma join_params {A : Type w} {m : ℕ} {n : Fin m → ℕ} (a : ∀ j, Fin (n j) → A) :
    ∃ k : ℕ, ∃ b : Fin k → A, ∃ p : ∀ j, Fin (n j) → Fin k, ∀ j, b ∘ p j = a j := by
  let T := Σ j, Fin (n j)
  let e := Fintype.equivFin T
  let f (i : T) := a i.1 i.2
  refine ⟨_, f ∘ e.symm, (fun j i => e ⟨j,i⟩), ?_⟩
  intro j
  funext i
  exact congrArg f (e.symm_apply_apply (⟨j,i⟩ : T))

/- A countable family of ordinary natural-valued colorings suffices. If they
stabilize on each tuple of generators, the resulting hull preserves the
sentence. The generators also control the cardinality and the bad chain. -/
set_option maxHeartbeats 1400000 in
lemma hull {L : FirstOrder.Language.{u,v}} {M : Type w} [sM : L.Structure M] [Nonempty M]
    (φ : InfFormula L 0) (hφ : φ.realize (M := M) Fin.elim0) (r : L.Relations 2) :
    ∃ C : Set (Σ k : ℕ, (Fin k → M) → ℕ), C.Countable ∧
    ∀ (A : Type w) [Infinite A] (I : Type w) (U : Ultrafilter I) (g : I → A → M),
      (∀ c ∈ C, ∀ a : Fin c.1 → A, ∃ v, ∀ᶠ i in U, c.2 (g i ∘ a) = v) →
      (∀ a b, a ≠ b → ∀ᶠ i in U, g i a ≠ g i b) →
      (∃ x : ℕ → A, ∀ n, ∀ᶠ i in U, orderRelation r (g i (x (n+1))) (g i (x n))) →
      ∃ (N : Type w) (s : L.Structure N), letI := s
        φ.realize (M := N) Fin.elim0 ∧ #N = #A ∧ ¬WellFounded (orderRelation (M := N) r) := by
  classical
  obtain ⟨F,hc,hF⟩ := support φ (M := M)
  obtain ⟨S,hS,proj,reind,comp⟩ := terms F hc
  let := hc.to_subtype
  have : ∀ k, Countable (S k) := fun k => (hS k).to_subtype
  let B := Σ k : ℕ, Σ t : F, Fin t.1.1 → S k
  let color (b : B) : Σ k : ℕ, (Fin k → M) → ℕ :=
    ⟨b.1, fun z => (b.2.1.1.2 (fun j => (b.2.2 j).1 z)).2⟩
  refine ⟨Set.range color, Set.countable_range _, ?_⟩
  intro A ia I U g stable sep bad
  let T := Σ k, S k
  let Code := Σ t : T, Fin t.1 → A
  let run (c : Code) (i : I) := c.1.2.1 (g i ∘ c.2)
  let val (c : Code) : Germ (↑U : Filter I) M := ↑(run c)
  let D := Set.range val
  have hi (a : D) : ∃ c, val c = a.1 := a.2
  choose rep hrep using hi
  let e (a : D) := run (rep a)
  have he (a : D) : (↑(e a) : Germ (↑U : Filter I) M) = a.1 := hrep a
  have eq (a b : D) : a = b ↔ e a =ᶠ[↑U] e b := by
    rw [← Germ.coe_eq, he, he, Subtype.val_inj]
  let put (c : Code) : D := ⟨val c, c, rfl⟩
  have hp (c : Code) : e (put c) =ᶠ[↑U] run c := Germ.coe_eq.mp (he (put c))
  let emb (a : A) := put ⟨⟨1, ⟨_, proj 1 0⟩⟩, fun _ => a⟩
  have hb (a : A) : ∀ᶠ i in U, e (emb a) i = g i a :=
    hp ⟨⟨1, ⟨_,proj 1 0⟩⟩,fun _ => a⟩
  have hinj : Function.Injective emb := by
    intro a b h
    by_contra hn
    obtain ⟨i, hi, hj, hne⟩ := ((hb a).and ((hb b).and (sep a b hn))).exists
    exact hne (hi.symm.trans ((congrArg (fun y => e y i) h).trans hj))
  have size : #D = #A := le_antisymm
    (Cardinal.mk_range_le.trans (code_bound (A := A) (fun t : T => t.1)))
    (Cardinal.mk_le_of_injective hinj)
  have ops (t : F) (x : Fin t.1.1 → D) :
      (∃ y, ∀ᶠ i in U, e y i = (t.1.2 (fun j => e (x j) i)).1) ∧
      (∃ v, ∀ᶠ i in U, (t.1.2 (fun j => e (x j) i)).2 = v) := by
    let c (j) := rep (x j)
    obtain ⟨k,a,p,ha⟩ := join_params (fun j => (c j).2)
    let b (j) : S k := ⟨_, reind _ k (c j).1.2 (p j)⟩
    have hj (i : I) : (fun j => e (x j) i) = (fun j => (b j).1 (g i ∘ a)) := by
      funext j
      change (c j).1.2.1 (g i ∘ (c j).2) = (c j).1.2.1 ((g i ∘ a) ∘ p j)
      rw [Function.comp_assoc, ha]
    constructor
    · let d : Code := ⟨⟨k, ⟨_, comp k t b⟩⟩, a⟩
      refine ⟨put d, ?_⟩
      filter_upwards [hp d] with i hi
      rw [hj]
      exact hi
    · obtain ⟨v, hv⟩ := stable (color ⟨k,t,b⟩) ⟨_,rfl⟩ a
      refine ⟨v, ?_⟩
      filter_upwards [hv] with i hi
      rw [hj]
      exact hi
  have : Nonempty D := ⟨emb (Classical.arbitrary A)⟩
  let s : L.Structure D :=
    { funMap := fun {_} f a => Classical.epsilon
        (fun y => ∀ᶠ i in U, e y i = Structure.funMap f (fun j => e (a j) i))
      RelMap := fun {_} R a => ∀ᶠ i in U, Structure.RelMap R (fun j => e (a j) i) }
  refine ⟨D,s,?_,size,?_⟩
  · refine (hF D I U e ⟨eq, fun _ _ _ => Iff.rfl, fun _ _ _ h => Classical.epsilon_spec h,
      fun t ht => ops ⟨t,ht⟩⟩ Fin.elim0).mpr ?_
    apply Eventually.of_forall
    intro i
    rwa [Subsingleton.elim (fun j : Fin 0 => e (Fin.elim0 j) i) (Fin.elim0 : Fin 0 → M)]
  · obtain ⟨x,hx⟩ := bad
    apply chain_bad (fun n => emb (x n))
    intro n
    change ∀ᶠ i in U, Structure.RelMap r (fun j => e (![emb (x (n+1)), emb (x n)] j) i)
    filter_upwards [hx n, hb (x (n+1)), hb (x n)] with i hi h₁ h₂
    have hh : (fun j => e (![emb (x (n+1)), emb (x n)] j) i) = ![g i (x (n+1)), g i (x n)] := by
      funext j
      fin_cases j
      · exact h₁
      · exact h₂
    rw [hh]
    exact hi

/-- Downward transfer with a prescribed descending sequence among the generators. -/
lemma downward {L : FirstOrder.Language.{u,v}} {M : Type w} [sM : L.Structure M]
    (φ : InfFormula L 0) (hφ : φ.realize (M := M) Fin.elim0) (r : L.Relations 2)
    (hbad : ¬WellFounded (orderRelation (M := M) r)) (κ : Cardinal.{w})
    (hk : ℵ₀ ≤ κ) (hle : κ ≤ #M) :
    ∃ (N : Type w) (s : L.Structure N), letI := s
      φ.realize (M := N) Fin.elim0 ∧ #N = κ ∧ ¬WellFounded (orderRelation (M := N) r) := by
  classical
  obtain ⟨⟨x,hx⟩⟩ := not_isEmpty_iff.mp (mt wellFounded_iff_isEmpty_descending_chain.mpr hbad)
  have : Nonempty M := ⟨x 0⟩
  obtain ⟨b⟩ := (Cardinal.le_def κ.out M).mp ((mk_out κ).le.trans hle)
  let A := Set.range b ∪ Set.range x
  have he : #(Set.range b) = κ := (mk_range_eq _ b.injective).trans (mk_out κ)
  have hc : #(Set.range x) ≤ κ :=
    (mk_le_aleph0_iff.mpr (Set.countable_range x).to_subtype).trans hk
  have size : #A = κ := by
    refine le_antisymm ((mk_union_le _ _).trans ?_) (he.ge.trans (mk_le_mk_of_subset Set.subset_union_left))
    exact (add_le_add he.le hc).trans (Cardinal.add_eq_self hk).le
  have : Infinite A := aleph0_le_mk_iff.mp (hk.trans size.ge)
  obtain ⟨C,_,hc'⟩ := hull φ hφ r
  let y (n : ℕ) : A := ⟨x n, Or.inr ⟨n,rfl⟩⟩
  rw [← size]
  refine hc' A M (Ultrafilter.of (pure (x 0))) (fun _ => Subtype.val) ?_ ?_ ?_
  · exact fun c _ a => ⟨_, Eventually.of_forall fun _ => rfl⟩
  · exact fun a b h => Eventually.of_forall fun _ => fun heq => h (Subtype.ext heq)
  · exact ⟨y, fun n => Eventually.of_forall fun _ => hx n⟩

/-- Put each test in its own arity, ignoring surplus coordinates. -/
lemma one_per_arity {M : Type w} (C : Set (Σ k : ℕ, (Fin k → M) → ℕ)) (h : C.Countable) :
    ∃ c : ∀ k : ℕ, (Fin k → M) → ℕ,
      ∀ t ∈ C, ∃ k : ℕ, ∃ p : Fin t.1 → Fin k, Function.Injective p ∧
        ∀ x : Fin k → M, c k x = t.2 (x ∘ p) := by
  classical
  let := h.to_subtype
  obtain ⟨tag,hi⟩ := Countable.exists_injective_nat C
  let n (t : C) := Nat.pair t.1.1 (tag t)
  have hinj : Function.Injective n := fun _ _ e => hi (Nat.pair_eq_pair.mp e).2
  have hn (t : C) : t.1.1 ≤ n t := Nat.left_le_pair _ _
  let c (k : ℕ) (x : Fin k → M) : ℕ :=
    if h' : ∃ t, n t = k then
      h'.choose.1.2 (x ∘ Fin.castLE ((hn h'.choose).trans h'.choose_spec.le))
    else 0
  refine ⟨c, ?_⟩
  intro u hu
  let t : C := ⟨u,hu⟩
  refine ⟨n t, Fin.castLE (hn t), Fin.castLE_injective _, ?_⟩
  intro x
  have ht : ∃ t', n t' = n t := ⟨t,rfl⟩
  unfold c
  rw [dif_pos ht]
  have eq (t' : C) (h' : n t' = n t) :
      t'.1.2 (x ∘ Fin.castLE ((hn t').trans h'.le)) = u.2 (x ∘ Fin.castLE (hn t)) := by
    obtain rfl : t' = t := hinj h'
    rfl
  exact eq ht.choose ht.choose_spec

/-- A finite stage is required to respect every tuple of bounded arity
from its finite set. Taking a limit at increasing stages makes each color
eventually constant without any completeness assumption on the ultrafilter. -/
lemma finite_transfer {L : FirstOrder.Language.{u,v}} {M : Type w} [sM : L.Structure M] [Infinite M]
    (φ : InfFormula L 0) (hφ : φ.realize (M := M) Fin.elim0) (r : L.Relations 2)
    (h : ∀ c : ∀ k : ℕ, (Fin k → M) → ℕ,
      ∃ (d : ∀ k : ℕ, (Fin k → M) → ℕ) (a : ℕ → M), ∀ (s : Finset M) (n : ℕ),
        ∃ f : M → M, Set.InjOn f (↑s) ∧
          (∀ i < n, orderRelation r (f (a (i+1))) (f (a i))) ∧
          (∀ k ≤ n, ∀ x : Fin k → M, (∀ j, x j ∈ s) → c k (f ∘ x) = d k x)) :
    ∃ (N : Type w) (s : L.Structure N), letI := s
      φ.realize (M := N) Fin.elim0 ∧ #N = #M ∧ ¬WellFounded (orderRelation (M := N) r) := by
  classical
  obtain ⟨C,hC,hullC⟩ := hull φ hφ r
  obtain ⟨c,hc⟩ := one_per_arity C hC
  obtain ⟨d,a,ha⟩ := h c
  choose f hf using ha
  let I := Finset M × ℕ
  let U := Ultrafilter.of (atTop : Filter I)
  let g (i : I) := f i.1 i.2
  have large (s : Finset M) (n : ℕ) : ∀ᶠ i in U, (s,n) ≤ i :=
    (eventually_ge_atTop (s,n)).filter_mono (Ultrafilter.of_le _)
  refine hullC M I U g ?_ ?_ ?_
  · intro t ht x
    obtain ⟨k,p,hp,he⟩ := hc t ht
    let b := Function.extend p x (fun _ => a 0)
    have e : b ∘ p = x := funext (hp.extend_apply x (fun _ => a 0))
    refine ⟨d k b, ?_⟩
    filter_upwards [large (Finset.univ.image b) k] with i hi
    have hv := (hf i.1 i.2).2.2 k hi.2 b
      (fun j => hi.1 (Finset.mem_image.mpr ⟨j,Finset.mem_univ j,rfl⟩))
    rw [he, Function.comp_assoc, e] at hv
    exact hv
  · intro a b hab
    filter_upwards [large {a,b} 0] with i hi
    exact fun he => hab ((hf i.1 i.2).1 (hi.1 (by simp : a ∈ ({a,b} : Finset M)))
      (hi.1 (by simp : b ∈ ({a,b} : Finset M))) he)
  · refine ⟨a, fun n => ?_⟩
    filter_upwards [large ∅ (n+1)] with i hi
    exact (hf i.1 i.2).2.1 n hi.2

lemma infinite_ascending {X : Type w} [LinearOrder X] [Infinite X]
    (h : WellFounded ((· < ·) : X → X → Prop)) :
    ∃ a : ℕ → X, ∀ n, a n < a (n+1) := by
  let f := Infinite.natEmbedding X
  obtain ⟨g,hg | hg⟩ := exists_increasing_or_nonincreasing_subseq (· < ·) f
  · exact ⟨f ∘ g, fun n => hg n (n+1) (Nat.lt_succ_self n)⟩
  · refine (chain_bad (r := (· < ·)) (f ∘ g) ?_ h).elim
    intro n
    apply lt_of_le_of_ne (le_of_not_gt (hg n _ (Nat.lt_succ_self n)))
    exact fun e => Nat.succ_ne_self n (g.injective (f.injective e))

lemma finite_reverse {M : Type w} [LinearOrder M] {X : Type z} [LinearOrder X] [Nonempty X]
    (s : Finset M) (u : Finset X) (he : u.card = s.card) :
    ∃ f : M → X, (∀ a ∈ s, f a ∈ u) ∧ ∀ a ∈ s, ∀ b ∈ s, f a < f b ↔ b < a := by
  classical
  let e := (s.orderIsoOfFin rfl).symm
  let g := u.orderIsoOfFin he
  let f (a : M) := if h : a ∈ s then (g (Fin.rev (e ⟨a,h⟩))).1 else Classical.arbitrary X
  refine ⟨f, ?_, ?_⟩
  · intro a ha
    simp only [f, dif_pos ha]
    exact (g _).2
  · intro a ha b hb
    simp only [f, dif_pos ha, dif_pos hb]
    change g (e ⟨a,ha⟩).rev < g (e ⟨b,hb⟩).rev ↔ b < a
    rw [g.lt_iff_lt, Fin.rev_lt_rev, e.lt_iff_lt]
    rfl

/-- Stretch finite order patterns by reversing any prescribed finite
part of the generator order. The pattern source can be much smaller. -/
lemma stretch {M : Type w} [LinearOrder M] [Infinite M]
    (hw : WellFounded ((· < ·) : M → M → Prop))
    {X : Type} [LinearOrder X] [Nonempty X] (e : X → M) (he : StrictMono e)
    (c : ∀ k : ℕ, (Fin k → M) → ℕ)
    (h : ∃ q : ∀ k : ℕ, (Fin k → Fin k → Prop) → ℕ,
      ∀ n m : ℕ, ∃ u : Finset X, u.card = m ∧
        ∀ k ≤ n, ∀ x : Fin k → X, (∀ i, x i ∈ u) → c k (e ∘ x) = q k (fun i j => x i < x j)) :
    ∃ (d : ∀ k : ℕ, (Fin k → M) → ℕ) (a : ℕ → M), ∀ (s : Finset M) (n : ℕ),
        ∃ f : M → M, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → M, (∀ j, x j ∈ s) → c k (f ∘ x) = d k x) := by
  classical
  obtain ⟨a,ha⟩ := infinite_ascending hw
  obtain ⟨q,hq⟩ := h
  refine ⟨fun k x => q k (fun i j => x j < x i), a, ?_⟩
  intro s n
  let t := s ∪ (Finset.range (n+1)).image a
  have hs : s ⊆ t := Finset.subset_union_left
  have ht (i : ℕ) (hi : i ≤ n) : a i ∈ t :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)
  obtain ⟨u,hu,hpat⟩ := hq n t.card
  obtain ⟨f,hf,hrev⟩ := finite_reverse t u hu
  refine ⟨e ∘ f, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have h' : f x = f y := he.injective hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact (ne_of_lt ((hrev y (hs hy) x (hs hx)).mpr hlt) h'.symm).elim
    · exact heq
    · exact (ne_of_lt ((hrev x (hs hx) y (hs hy)).mpr hgt) h').elim
  · intro i hi
    exact he ((hrev _ (ht (i+1) hi) _ (ht i hi.le)).mpr (ha i))
  · intro k hk x hx
    refine (hpat k hk (f ∘ x) (fun j => hf _ (hs (hx j)))).trans ?_
    exact congrArg (q k) (funext fun i => funext fun j =>
      propext (hrev _ (hs (hx i)) _ (hs (hx j))))

lemma pattern_bound (I : Type) [Infinite I] (k : ℕ) :
    #(Set I × ((Fin k → Option I) → ℕ)) ≤ 2 ^ #I := by
  have hi := aleph0_le_mk I
  have key : #(Fin k → Option I) ≤ #I := by
    rw [mk_arrow, lift_id, lift_id, mk_fin, mk_option, Cardinal.add_eq_left hi (one_le_aleph0.trans hi)]
    exact power_nat_le hi
  rw [mk_prod, lift_id, lift_id, mk_set, mk_arrow, lift_id, lift_id, mk_nat]
  have h : ℵ₀ ^ #(Fin k → Option I) ≤ 2 ^ #I := by
    refine (power_le_power_right hi).trans ?_
    rw [← power_self_eq hi]
    exact power_le_power_left (ne_of_gt ((zero_lt_one.trans_le one_le_aleph0).trans_le hi)) key
  exact (mul_le_mul_right h _).trans (Cardinal.mul_eq_self (hi.trans (Cardinal.cantor _).le)).le

/- Ramification argument. For each target choose at each step the least
point agreeing with it over the earlier choices. The complete record has
only continuum-many possibilities relative to the index cardinal. -/
set_option maxHeartbeats 900000 in
lemma ramify {X : Type} [LinearOrder X] (hw : WellFounded ((· < ·) : X → X → Prop))
    (s : Set X) (I : Type) [LinearOrder I] [Infinite I]
    (wi : WellFounded ((· < ·) : I → I → Prop))
    (large : 2 ^ #I < #s) (k : ℕ) (g : (Fin k → Option X) → X → ℕ) :
    ∃ (b : X) (t : Set X), t ⊆ s ∧ #I ≤ #t ∧
      ∀ y ∈ t, ∀ x : Fin k → Option X,
        (∀ j a, x j = some a → a ∈ t ∧ a < y) → g x y = g x b := by
  classical
  let pat (J : Type) (v : J → X) (b : X) : Set J × ((Fin k → Option J) → ℕ) :=
    ({j | v j < b}, fun p => g (fun j => (p j).map v) b)
  let pool (b : s) (i : I) (v : Set.Iio i → X) :=
    {a : X | a ∈ s ∧ pat _ v a = pat _ v b.val}
  have self (b : s) (i : I) (v : Set.Iio i → X) : b.val ∈ pool b i v := ⟨b.property,rfl⟩
  let next (b : s) (i : I) (v : ∀ j, j < i → X) :=
    hw.min (pool b i (fun j => v j.1 j.2)) ⟨_,self b i _⟩
  let f (b : s) : I → X := wi.fix (C := fun _ => X) (next b)
  let prev (b : s) (i : I) (j : Set.Iio i) := f b j.1
  have eqn (b : s) (i : I) :
      f b i = hw.min (pool b i (prev b i)) ⟨_,self b i _⟩ := by
    exact wi.fix_eq (C := fun _ => X) (next b) i
  have mem (b : s) (i : I) : f b i ∈ pool b i (prev b i) := by
    rw [eqn]
    exact hw.min_mem _ _
  have le (b : s) (i : I) : f b i ≤ b.val := by
    rw [eqn]
    exact hw.min_le (self _ _ _)
  let record (b : s) := pat I (f b) b.val
  have eqseq (b d : s) (hd : record b = record d) : f b = f d := by
    funext i
    induction i using wi.induction with
    | h i ih =>
      have he : prev b i = prev d i := funext fun j => ih j.1 j.2
      have hpat : pat _ (prev b i) b.val = pat _ (prev d i) d.val := by
        apply Prod.ext
        · apply Set.ext
          intro j
          exact Set.ext_iff.mp (congrArg Prod.fst hd) j.1
        · funext x
          have hh := congrFun (congrArg Prod.snd hd)
            (fun j => (x j).map (fun a : Set.Iio i => a.val))
          simpa only [record, pat, Option.map_map, prev, Function.comp_def] using hh
      have hpool : pool b i (prev b i) = pool d i (prev d i) := by
        unfold pool
        rw [hpat, he]
      apply le_antisymm
      · rw [eqn b i]
        apply hw.min_le
        rw [hpool]
        exact mem d i
      · rw [eqn d i]
        apply hw.min_le
        rw [← hpool]
        exact mem b i
  have miss : ∃ b : s, ∀ i, f b i < b.val := by
    by_contra! hh
    have inj : Function.Injective record := by
      intro b d hd
      obtain ⟨i,hi⟩ := hh b
      have hn : ¬f d i < d.val := fun hl =>
        not_lt_of_ge hi ((Set.ext_iff.mp (congrArg Prod.fst hd) i).mpr hl)
      apply Subtype.ext
      exact (le_antisymm hi (le b i)).trans
        ((congrFun (eqseq b d hd) i).trans (le_antisymm (le d i) (le_of_not_gt hn)))
    exact large.not_ge ((mk_le_of_injective inj).trans (pattern_bound I k))
  obtain ⟨b,hb⟩ := miss
  have inc : StrictMono (f b) := by
    intro i j hij
    have he := (mem b j).2
    exact (Set.ext_iff.mp (congrArg Prod.fst he) ⟨i,hij⟩).mpr (hb i)
  refine ⟨b.val, Set.range (f b), ?_, (mk_range_eq _ inc.injective).ge, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (mem b i).1
  · rintro _ ⟨i,rfl⟩ x hx
    have val (j : Fin k) : ∃ a : Option (Set.Iio i), a.map (prev b i) = x j := by
      cases he : x j with
      | none => exact ⟨none,rfl⟩
      | some y =>
        obtain ⟨⟨l,rfl⟩,hl⟩ := hx j y he
        exact ⟨some ⟨l,inc.lt_iff_lt.mp hl⟩,rfl⟩
    choose a ha using val
    have he := congrFun (congrArg Prod.snd (mem b i).2) a
    change g (fun j => (a j).map (prev b i)) (f b i) = g (fun j => (a j).map (prev b i)) b.val at he
    rwa [show (fun j => (a j).map (prev b i)) = x from funext ha] at he

/-- Finite-arity partition bound for natural colors on well-orders.
Mark all occurrences of the largest entry before deleting one coordinate.
This treats repeated entries and arbitrary permutations at the same time. -/
lemma thinning : ∀ (k : ℕ) (α : Ordinal.{0}), α < Ordinal.omega 1 →
    ∃ β : Ordinal.{0}, β < Ordinal.omega 1 ∧
      ∀ (X : Type) [LinearOrder X], WellFounded ((· < ·) : X → X → Prop) → ∀ s : Set X, beth β ≤ #s →
      ∀ c : (Fin k → X) → ℕ, ∃ t : Set X, t ⊆ s ∧ beth α ≤ #t ∧
        ∃ q : (Fin k → Fin k → Prop) → ℕ,
          ∀ x : Fin k → X, (∀ i, x i ∈ t) → c x = q (fun i j => x i < x j) := by
  classical
  intro k
  induction k with
  | zero =>
    intro α hα
    refine ⟨α,hα,?_⟩
    intro X inst hw s hs c
    refine ⟨s,Subset.rfl,hs,fun _ => c Fin.elim0,?_⟩
    exact fun x _ => congrArg c (Subsingleton.elim _ _)
  | succ k ih =>
    intro α hα
    obtain ⟨β,hβ,thin⟩ := ih α hα
    have lim := Cardinal.isSuccLimit_omega (1 : Ordinal.{0})
    refine ⟨Order.succ (Order.succ β),lim.succ_lt (lim.succ_lt hβ),?_⟩
    intro X inst hw s hs c
    let I := (beth β).out
    have hI : #I = beth β := mk_out _
    have : Infinite I := aleph0_le_mk_iff.mp ((aleph0_le_beth _).trans hI.ge)
    let : LinearOrder I := linearOrderOfSTO WellOrderingRel
    have wi : WellFounded ((· < ·) : I → I → Prop) :=
      IsWellFounded.wf (α := I) (r := WellOrderingRel)
    have large : 2 ^ #I < #s := by
      rw [hI, ← beth_succ]
      exact (beth_lt_beth.mpr (Order.lt_succ _)).trans_le hs
    let g (v : Fin (k+1) → Option X) (z : X) := c (fun j => (v j).getD z)
    obtain ⟨b,t,ht,htb,st⟩ := ramify hw s I wi large (k+1) g
    let Mask := Fin (k+1) → Option (Fin k)
    let row (y : Fin k → X) (m : Mask) := g (fun j => (m j).map y) b
    obtain ⟨code,ic⟩ := Countable.exists_injective_nat (Mask → ℕ)
    obtain ⟨u,hu,hus,q,hq⟩ := thin X hw t (hI.ge.trans htb) (fun y => code (row y))
    let pat (x : Fin (k+1) → X) := fun i j => x i < x j
    have same (x y : Fin (k+1) → X) (hx : ∀ i, x i ∈ u) (hy : ∀ i, y i ∈ u)
        (he : pat x = pat y) : c x = c y := by
      obtain ⟨a,_,ha⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
      have hxy (i j) : (x i < x j) ↔ (y i < y j) :=
        Iff.of_eq (congrFun (congrFun he i) j)
      have ha' (i) : y i ≤ y a :=
        le_of_not_gt fun h => (ha i (Finset.mem_univ i)).not_gt ((hxy a i).mpr h)
      let m : Mask := fun i => if h : x i < x a then
        some (Fin.exists_succAbove_eq (ne_of_apply_ne x h.ne)).choose else none
      have low (i) (hi : x i < x a) : ∃ j, m i = some j ∧ a.succAbove j = i := by
        have h := Fin.exists_succAbove_eq (ne_of_apply_ne x hi.ne)
        exact ⟨h.choose, dif_pos hi, h.choose_spec⟩
      have value (z : Fin (k+1) → X) (hz : ∀ i, z i ∈ u) (hmax : ∀ i, z i ≤ z a)
          (hl : ∀ i, x i < x a ↔ z i < z a) :
          c z = row (z ∘ a.succAbove) m := by
        let v (i) := (m i).map (z ∘ a.succAbove)
        have heval : (fun i => (v i).getD (z a)) = z := by
          funext i
          by_cases h : x i < x a
          · obtain ⟨j,hj,hj'⟩ := low i h
            simp only [v,hj,Option.map_some,Option.getD_some,Function.comp_apply,hj']
          · have hi := le_antisymm (hmax i) (le_of_not_gt (mt (hl i).mpr h))
            simpa only [v,m,dif_neg h,Option.map_none,Option.getD_none] using hi.symm
        refine (congrArg c heval).symm.trans (st (z a) (hu (hz a)) v ?_)
        intro i d hd
        by_cases h : x i < x a
        · obtain ⟨j,hj,hj'⟩ := low i h
          simp only [v,hj,Option.map_some,Function.comp_apply,hj',Option.some.injEq] at hd
          exact hd ▸ And.intro (hu (hz i)) ((hl i).mp h)
        · simp [v,m,h] at hd
      have eq : row (x ∘ a.succAbove) = row (y ∘ a.succAbove) := by
        apply ic
        refine (hq _ (fun i => hx (a.succAbove i))).trans ?_
        refine Eq.trans ?_ (hq _ (fun i => hy (a.succAbove i))).symm
        exact congrArg q (funext fun i => funext fun j => propext (hxy _ _))
      rw [value x hx (fun i => ha i (Finset.mem_univ _)) (fun _ => Iff.rfl),
        value y hy ha' (fun i => hxy i a),eq]
    let R (p : Fin (k+1) → Fin (k+1) → Prop) (v : ℕ) :=
      ∃ x : Fin (k+1) → X, (∀ i, x i ∈ u) ∧ pat x = p ∧ c x = v
    refine ⟨u,hu.trans ht,hus,fun p => Classical.epsilon (R p),?_⟩
    intro x hx
    have hr : ∃ v, R (pat x) v := ⟨_,x,hx,rfl,rfl⟩
    obtain ⟨y,hy,he,hc⟩ := Classical.epsilon_spec hr
    exact (same x y hx hy he.symm).trans hc

/-- Thin one arity at a time. The possible tables for one arity are
countable, so one of them occurs at unboundedly many countable levels. -/
lemma tables {X : Type} [LinearOrder X] (hw : WellFounded ((· < ·) : X → X → Prop))
    (big : beth (Ordinal.omega 1) ≤ #X) (c : ∀ k : ℕ, (Fin k → X) → ℕ) :
    ∃ q : ∀ k : ℕ, (Fin k → Fin k → Prop) → ℕ,
      ∀ n m : ℕ, ∃ u : Finset X, u.card = m ∧
        ∀ k ≤ n, ∀ x : Fin k → X, (∀ i, x i ∈ u) → c k x = q k (fun i j => x i < x j) := by
  classical
  let Tab (k : ℕ) := (Fin k → Fin k → Prop) → ℕ
  let Fits (k : ℕ) (q : Tab k) (s : Set X) :=
    ∀ x : Fin k → X, (∀ i, x i ∈ s) → c k x = q (fun i j => x i < x j)
  let Rich (A : Set (Set X)) := ∀ α : Ordinal.{0}, α < Ordinal.omega 1 →
    ∃ s ∈ A, beth α ≤ #s
  let P := {A : Set (Set X) // Rich A}
  let narrow (A : P) (k : ℕ) (q : Tab k) : Set (Set X) :=
    {t | (∃ s ∈ A.1, t ⊆ s) ∧ Fits k q t}
  have step (k : ℕ) (A : P) : ∃ q, Rich (narrow A k q) := by
    by_contra! h
    have h' (q : Tab k) : ∃ α : Ordinal.{0}, α < Ordinal.omega 1 ∧
        ∀ t ∈ narrow A k q, ¬beth α ≤ #t := by
      have hh := h q
      unfold Rich at hh
      push Not at hh
      obtain ⟨α,hα,hh⟩ := hh
      exact ⟨α,hα,fun t ht => not_le.mpr (hh t ht)⟩
    choose a ha bad using h'
    obtain ⟨β,hβ,hb⟩ := thinning k (⨆ q, a q) (Ordinal.iSup_lt_omega_one ha)
    obtain ⟨s,hs,hsz⟩ := A.2 β hβ
    obtain ⟨t,ht,htsz,q,hq⟩ := hb X hw s hsz (c k)
    exact bad q t ⟨⟨s,hs,ht⟩,hq⟩ ((beth_mono (Ordinal.le_iSup a q)).trans htsz)
  choose pick hp using step
  have init : Rich Set.univ := by
    intro α hα
    refine ⟨Set.univ,Set.mem_univ _,?_⟩
    rw [Cardinal.mk_univ]
    exact (beth_mono hα.le).trans big
  let seq : ℕ → P := Nat.rec (motive := fun _ => P) ⟨_,init⟩
    (fun k A => ⟨_,hp k A⟩)
  let q (k : ℕ) := pick k (seq k)
  have holds (n : ℕ) : ∀ s ∈ (seq n).1, ∀ k < n, Fits k (q k) s := by
    induction n with
    | zero => intro s hs k hk; omega
    | succ n ih =>
      intro s hs k hk
      change (∃ t ∈ (seq n).1, s ⊆ t) ∧ Fits n (q n) s at hs
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
      · obtain ⟨t,ht,st⟩ := hs.1
        exact fun x hx => ih t ht k h x (fun i => st (hx i))
      · exact hs.2
  refine ⟨q, ?_⟩
  intro n m
  obtain ⟨s,hs,large⟩ := (seq (n+1)).2 _ Ordinal.omega0_lt_omega_one
  have hi : s.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp ((aleph0_le_beth _).trans large))
  obtain ⟨u,hu,hu'⟩ := hi.exists_subset_card_eq m
  exact ⟨u,hu',fun k hk x hx => holds (n+1) s hs k (by omega) x (fun i => hu (hx i))⟩

/-- Any well-ordered source of at least the threshold size supplies
coherent finite patterns in the base universe. -/
lemma above {M : Type w} [LinearOrder M]
    (hw : WellFounded ((· < ·) : M → M → Prop)) (hu : ℵ₀ < #M)
    (h : Cardinal.lift.{w} (beth (Ordinal.omega 1) : Cardinal.{0}) ≤ #M)
    (c : ∀ k : ℕ, (Fin k → M) → ℕ) :
    ∃ (d : ∀ k : ℕ, (Fin k → M) → ℕ) (a : ℕ → M), ∀ (s : Finset M) (n : ℕ),
        ∃ f : M → M, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → M, (∀ j, x j ∈ s) → c k (f ∘ x) = d k x) := by
  classical
  have : Infinite M := aleph0_le_mk_iff.mp hu.le
  let θ : Cardinal.{0} := beth (Ordinal.omega 1)
  let Y := θ.out
  have hY : #Y = θ := mk_out θ
  have hi : Nonempty (Y ↪ M) := by
    apply Cardinal.lift_mk_le'.mp
    rwa [hY, Cardinal.lift_id'.{0,w}]
  obtain ⟨i⟩ := hi
  let : LinearOrder Y := LinearOrder.lift' i i.injective
  have : Infinite Y := aleph0_le_mk_iff.mp ((aleph0_le_beth _).trans hY.ge)
  exact stretch hw i (fun _ _ hh => hh) c
    (tables (InvImage.wf i hw) hY.ge (fun k x => c k (i ∘ x)))

lemma large_case {L : FirstOrder.Language.{u,v}} {M : Type w} [sM : L.Structure M]
    (φ : InfFormula L 0) (hφ : φ.realize (M := M) Fin.elim0) (r : L.Relations 2)
    (hord : IsStrictTotalOrder M (orderRelation (M := M) r)) (hu : ℵ₀ < #M)
    (big : Cardinal.lift.{w} (beth (Ordinal.omega 1) : Cardinal.{0}) ≤ #M) :
    ∃ (N : Type w) (s : L.Structure N), letI := s
      φ.realize (M := N) Fin.elim0 ∧ #N = #M ∧ ¬WellFounded (orderRelation (M := N) r) := by
  classical
  by_cases hw : WellFounded (orderRelation (M := M) r)
  · have : Infinite M := aleph0_le_mk_iff.mp hu.le
    let := linearOrderOfSTO (orderRelation (M := M) r)
    exact finite_transfer φ hφ r (above hw hu big)
  · exact ⟨M,sM,hφ,rfl,hw⟩

/-- Meet countably many discrete requirements while retaining a
specified supply of possible solutions after each finite stage. -/
lemma settle {Z Q : Type} [Countable Q] (test : Q → Z → ℕ) (R : Set Z → Prop)
    (start : R Set.univ)
    (step : ∀ q T, R T → ∃ m, R (T ∩ {z | test q z = m})) :
    ∃ S : ℕ → Set Z, (∀ n, R (S n)) ∧
      ∀ q, ∃ m, ∀ᶠ n in atTop, ∀ z ∈ S n, test q z = m := by
  classical
  cases isEmpty_or_nonempty Q with
  | inl h => exact ⟨fun _ => Set.univ, fun _ => start, fun q => (h.false q).elim⟩
  | inr h =>
    obtain ⟨p,hp⟩ := exists_surjective_nat Q
    let A := {T : Set Z // R T}
    choose v hv using fun n (T : A) => step (p n) T.val T.property
    let a : ℕ → A := Nat.rec (motive := fun _ => A) ⟨_,start⟩ (fun n T => ⟨_,hv n T⟩)
    let S (n) := (a n).val
    have dec : Antitone S := antitone_nat_of_succ_le fun n => Set.inter_subset_left
    refine ⟨S, fun n => (a n).property, ?_⟩
    intro q
    obtain ⟨n,rfl⟩ := hp q
    refine ⟨v n (a n), ?_⟩
    filter_upwards [eventually_ge_atTop (n+1)] with i hi z hz
    exact (show z ∈ S (n+1) from dec hi hz).2

lemma uncountable_piece {X : Type} (A : ℕ → Set X)
    (h : ¬(⋃ n, A n).Countable) : ∃ n, ¬(A n).Countable := by
  by_contra! hh
  exact h (Set.countable_iUnion hh)

/- A countable sequence can be required to descend while all of a
countable collection of tuple tests acquire definite values. -/
set_option maxHeartbeats 1000000 in
lemma seed {X : Type} [LinearOrder X] [Uncountable X]
    (C : ∀ k : ℕ, Set ((Fin k → X) → ℕ)) (hc : ∀ k, (C k).Countable) :
    ∃ F : Filter (ℕ → X), F.NeBot ∧
      (∀ i j : ℕ, i < j → ∀ᶠ f in F, f j < f i) ∧
      ∀ k, ∀ c ∈ C k, ∀ a : Fin k → ℕ, ∃ m, ∀ᶠ f in F, c (f ∘ a) = m := by
  classical
  have : ∀ k, Countable (C k) := fun k => (hc k).to_subtype
  let Q := Σ k, C k × (Fin k → ℕ)
  let test (q : Q) (f : ℕ → X) := q.2.1.1 (f ∘ q.2.2)
  let desc (n : ℕ) (f : ℕ → X) := ∀ i j, i < j → j ≤ n → f j < f i
  let ends (n : ℕ) (T : Set (ℕ → X)) := {x | ∃ f ∈ T, desc n f ∧ f n = x}
  let localAt (n : ℕ) (T : Set (ℕ → X)) :=
    ∀ f ∈ T, ∀ g : ℕ → X, (∀ i ≤ n, g i = f i) → g ∈ T
  let ok (n : ℕ) (T : Set (ℕ → X)) := localAt n T ∧ ¬(ends n T).Countable
  have grow (n : ℕ) (T : Set (ℕ → X)) (h : ok n T) : ok (n+1) T := by
    refine ⟨fun f hf g he => h.1 f hf g (fun i hi => he i (by omega)), ?_⟩
    intro hct
    have down (x y : X) (hy : y ∈ ends n T) (hlt : x < y) : x ∈ ends (n+1) T := by
      obtain ⟨f,hf,hd,rfl⟩ := hy
      let g := Function.update f (n+1) x
      have he (i : ℕ) (hi : i ≤ n) : g i = f i := Function.update_of_ne (by omega) _ _
      have he' : g (n+1) = x := Function.update_self _ _ _
      refine ⟨g,h.1 f hf g he,?_,he'⟩
      intro i j hij hj
      rw [he i (by omega)]
      by_cases h' : j = n+1
      · rw [h',he']
        rcases lt_or_eq_of_le (show i ≤ n by omega) with hi | rfl
        · exact hlt.trans (hd _ _ hi le_rfl)
        · exact hlt
      · rw [he j (by omega)]
        exact hd _ _ hij (by omega)
    by_cases ex : ∃ a ∈ ends n T, a ∉ ends (n+1) T
    · obtain ⟨a,ha,hna⟩ := ex
      apply h.2
      refine (hct.insert a).mono ?_
      intro y hy
      rcases lt_trichotomy y a with hl | rfl | hg
      · exact Or.inr (down y a ha hl)
      · exact Or.inl rfl
      · exact (hna (down a y hy hg)).elim
    · exact h.2 (hct.mono fun x hx => Classical.byContradiction fun hn => ex ⟨x,hx,hn⟩)
  have advance {n T} (h : ok n T) {m : ℕ} (hm : n ≤ m) : ok m T := by
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m _ ih => exact grow m T ih
  let R (T : Set (ℕ → X)) := ∃ n, ok n T
  have top : R Set.univ := by
    refine ⟨0,fun _ _ _ _ => trivial,fun h => Set.not_countable_univ (h.mono ?_)⟩
    intro x _
    exact ⟨fun _ => x,trivial,by intro i j hij hj; omega,rfl⟩
  have split (q : Q) (T) (h : R T) : ∃ v, R (T ∩ {f | test q f = v}) := by
    obtain ⟨n,hn⟩ := h
    let m := max n (Finset.univ.sup q.2.2)
    have hm : ok m T := advance hn (le_max_left _ _)
    let B (v) := T ∩ {f | test q f = v}
    have sub : ends m T ⊆ ⋃ v, ends m (B v) := by
      rintro _ ⟨f,hf,hd,rfl⟩
      exact Set.mem_iUnion.mpr ⟨test q f,f,⟨hf,rfl⟩,hd,rfl⟩
    obtain ⟨v,hv⟩ := uncountable_piece _ (fun hc => hm.2 (hc.mono sub))
    refine ⟨v,m,?_,hv⟩
    intro f hf g he
    refine ⟨hm.1 f hf.1 g he,?_⟩
    have eq : g ∘ q.2.2 = f ∘ q.2.2 := funext fun i =>
      he _ (le_max_of_le_right (Finset.le_sup (f := q.2.2) (Finset.mem_univ i)))
    exact (congrArg q.2.1.1 eq).trans hf.2
  obtain ⟨S,hS,hs⟩ := settle test R top split
  have good (n) : ∃ f ∈ S n, desc n f := by
    obtain ⟨m,hm⟩ := hS n
    have hh := advance hm (le_max_left m n)
    have hn : (ends (max m n) (S n)).Nonempty := by
      by_contra he
      exact hh.2 (by rw [Set.not_nonempty_iff_eq_empty.mp he]; exact Set.countable_empty)
    obtain ⟨_,f,hf,hd,_⟩ := hn
    exact ⟨f,hf,fun i j hij hj => hd _ _ hij (le_max_of_le_right hj)⟩
  choose f hf hd using good
  refine ⟨Filter.map f atTop, inferInstance, ?_, ?_⟩
  · intro i j hij
    exact eventually_map.mpr ((eventually_ge_atTop j).mono fun n hn => hd n i j hij hn)
  · intro k c hc' a
    obtain ⟨v,hv⟩ := hs ⟨k,⟨c,hc'⟩,a⟩
    exact ⟨v,eventually_map.mpr (hv.mono fun n hn => hn _ (hf n))⟩

/-- Expand the tests to choose a color with uncountably many witnesses
whenever a finite conjunction of earlier requirements has that many. -/
lemma enrich {X : Type} (c : ∀ k : ℕ, (Fin k → X) → ℕ) :
    ∃ C : ∀ k : ℕ, Set ((Fin k → X) → ℕ),
      (∀ k, (C k).Countable) ∧ (∀ k, c k ∈ C k) ∧
      (∀ k, (fun _ => 0) ∈ C k) ∧
      (∀ k l (f : C k) (p : Fin k → Fin l), (fun x => f.1 (x ∘ p)) ∈ C l) ∧
      (∀ k (f g : C k) (m : ℕ),
        (fun x => if f.1 x = 0 ∧ g.1 x = m then 0 else 1) ∈ C k) ∧
      ∀ k (f g : C (k+1)), ∃ h ∈ C k, ∀ x,
        ¬{z | f.1 (Fin.snoc x z) = 0}.Countable →
        ¬{z | f.1 (Fin.snoc x z) = 0 ∧ g.1 (Fin.snoc x z) = h x}.Countable := by
  classical
  let Op (k : ℕ) := (Fin k → X) → ℕ
  have chooseColor (k : ℕ) (f g : Op (k+1)) (x : Fin k → X) : ∃ m : ℕ,
      ¬{z | f (Fin.snoc x z) = 0}.Countable →
      ¬{z | f (Fin.snoc x z) = 0 ∧ g (Fin.snoc x z) = m}.Countable := by
    by_cases h : {z | f (Fin.snoc x z) = 0}.Countable
    · exact ⟨0,fun h' => (h' h).elim⟩
    let B (m : ℕ) := {z | f (Fin.snoc x z) = 0 ∧ g (Fin.snoc x z) = m}
    have sub : {z | f (Fin.snoc x z) = 0} ⊆ ⋃ m, B m :=
      fun _ hz => Set.mem_iUnion.mpr ⟨_,hz,rfl⟩
    obtain ⟨m,hm⟩ := uncountable_piece B (fun h' => h (h'.mono sub))
    exact ⟨m,fun _ => hm⟩
  choose select hs using chooseColor
  let Fam := ∀ k, Set (Op k)
  let step (P : Fam) : Fam := fun k =>
    P k ∪ (Set.range (fun a : Σ l, P l × (Fin l → Fin k) => fun x => a.2.1.1 (x ∘ a.2.2)) ∪
    (Set.range (fun a : P k × P k × ℕ => fun x =>
      if a.1.1 x = 0 ∧ a.2.1.1 x = a.2.2 then 0 else 1) ∪
    Set.range (fun a : P (k+1) × P (k+1) => select k a.1.1 a.2.1)))
  let S : ℕ → Fam := Nat.rec (motive := fun _ => Fam)
    (fun k => {c k, fun _ => 0}) (fun _ => step)
  have cnt (m : ℕ) : ∀ k, (S m k).Countable := by
    induction m with
    | zero => exact fun k => (Set.countable_singleton _).insert _
    | succ m ih =>
      have : ∀ k : ℕ, Countable ↥(S m k) := fun k => (ih k).to_subtype
      exact fun k => (ih k).union ((Set.countable_range _).union
        ((Set.countable_range _).union (Set.countable_range _)))
  have mono (k : ℕ) : Monotone (fun m => S m k) :=
    monotone_nat_of_le_succ fun _ => Set.subset_union_left
  let C : Fam := fun k => ⋃ m, S m k
  have pair (k) (f g : C k) : ∃ n, f.val ∈ S n k ∧ g.val ∈ S n k := by
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp f.2
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp g.2
    exact ⟨max m n, mono k (le_max_left _ _) hm, mono k (le_max_right _ _) hn⟩
  refine ⟨C, fun k => Set.countable_iUnion fun m => cnt m k, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact Set.mem_iUnion.mpr ⟨0,Or.inl rfl⟩
  · intro k
    exact Set.mem_iUnion.mpr ⟨0,Or.inr rfl⟩
  · intro k l f p
    obtain ⟨m,hm⟩ := Set.mem_iUnion.mp f.2
    exact Set.mem_iUnion.mpr ⟨m+1, Or.inr (Or.inl ⟨⟨k,⟨_,hm⟩,p⟩,rfl⟩)⟩
  · intro k f g a
    obtain ⟨m,hf,hg⟩ := pair k f g
    exact Set.mem_iUnion.mpr ⟨m+1,Or.inr (Or.inr (Or.inl ⟨⟨⟨_,hf⟩,⟨_,hg⟩,a⟩,rfl⟩))⟩
  · intro k f g
    obtain ⟨m,hf,hg⟩ := pair _ f g
    exact ⟨select k f.1 g.1,
      Set.mem_iUnion.mpr ⟨m+1,Or.inr (Or.inr (Or.inr ⟨⟨⟨_,hf⟩,⟨_,hg⟩⟩,rfl⟩))⟩, hs _ _ _⟩

/-- Express any finite tuple using the new point as the last
variable and the old points as parameters. -/
lemma index_tuple {X : Type} [DecidableEq X] (b : X) {k m : ℕ}
    (a : Fin k → X) (d : Fin m → X)
    (h : ∀ j, a j = b ∨ a j ∈ Set.range d) :
    ∃ p : Fin k → Fin (m+1), ∀ (f : X → X) (z : X),
      Function.update f b z ∘ a = (Fin.snoc (f ∘ d) z : Fin (m+1) → X) ∘ p := by
  have point (j) : ∃ i : Fin (m+1), ∀ (f : X → X) (z : X),
      Function.update f b z (a j) = (Fin.snoc (f ∘ d) z : Fin (m+1) → X) i := by
    by_cases he : a j = b
    · exact ⟨Fin.last _, fun f z => by simp [he]⟩
    obtain ⟨i,hi⟩ := (h j).resolve_left he
    exact ⟨i.castSucc, fun f z => by simp [Function.update_of_ne he,hi]⟩
  choose p hp using point
  exact ⟨p,fun f z => funext fun j => hp j f z⟩

set_option maxHeartbeats 1000000 in
lemma add_point {X : Type} [Uncountable X]
    (C : ∀ k : ℕ, Set ((Fin k → X) → ℕ))
    (hc : ∀ k, (C k).Countable)
    (hz : ∀ k, (fun _ => 0) ∈ C k)
    (hre : ∀ k l (f : C k) (p : Fin k → Fin l), (fun x => f.1 (x ∘ p)) ∈ C l)
    (hand : ∀ k (f g : C k) (m : ℕ),
        (fun x => if f.1 x = 0 ∧ g.1 x = m then 0 else 1) ∈ C k)
    (hsel : ∀ k (f g : C (k+1)), ∃ h ∈ C k, ∀ x,
        ¬{z | f.1 (Fin.snoc x z) = 0}.Countable →
        ¬{z | f.1 (Fin.snoc x z) = 0 ∧ g.1 (Fin.snoc x z) = h x}.Countable)
    (A : Set X) (hA : A.Countable) (b : X) (hb : b ∉ A)
    (F : Filter (X → X)) (hF : F.NeBot)
    (hs : ∀ k (c : C k) (a : Fin k → X), (∀ i, a i ∈ A) → ∃ m, ∀ᶠ f in F, c.val (f ∘ a) = m) :
    ∃ G : Filter (X → X), G.NeBot ∧
      (∀ p : (X → X) → Prop, (∀ᶠ f in F, ∀ g, Set.EqOn f g A → p g) → ∀ᶠ g in G, p g) ∧
      (∀ a ∈ A, ∀ᶠ g in G, g b ≠ g a) ∧
      (∀ k (c : C k) (a : Fin k → X), (∀ i, a i ∈ insert b A) →
        ∃ m, ∀ᶠ f in G, c.val (f ∘ a) = m) := by
  classical
  have : ∀ k : ℕ, Countable ↥(C k) := fun k => (hc k).to_subtype
  let B := insert b A
  have : Countable B := (hA.insert b).to_subtype
  let Z := (X → X) × X
  let Q := Σ k, C k × (Fin k → B)
  let eval (q : Q) (p : Z) := q.2.1.1 (Function.update p.1 b p.2 ∘ (fun j => (q.2.2 j).1))
  let R (T : Set Z) :=
    (∀ᶠ f in F, ¬{z | (f,z) ∈ T}.Countable) ∧
    ∃ k : ℕ, ∃ (a : Fin k → X) (c : C k), (∀ i, a i ∈ B) ∧
      ∀ (f : X → X) (z : X), (f,z) ∈ T ↔ c.1 (Function.update f b z ∘ a) = 0
  have htop : R Set.univ := by
    refine ⟨Eventually.of_forall fun _ => Set.not_countable_univ,0,Fin.elim0,⟨_,hz 0⟩,
      fun i => Fin.elim0 i,fun _ _ => iff_of_true trivial rfl⟩
  have step (q : Q) (T) (h : R T) : ∃ m, R (T ∩ {p | eval q p = m}) := by
    obtain ⟨hbig,k,a,c,ha,he⟩ := h
    let x (i) := (q.2.2 i).val
    let S := (Set.range a ∪ Set.range x) \ {b}
    have fin : S.Finite := ((Set.finite_range a).union (Set.finite_range x)).sdiff
    let := fin.fintype
    let m := Fintype.card S
    let e := Fintype.equivFin S
    let d (j : Fin m) := (e.symm j).val
    have hd (j) : d j ∈ A := by
      have h' := (e.symm j).property
      have hB : (e.symm j).val ∈ B := by
        rcases h'.1 with ⟨i,hi⟩ | ⟨i,hi⟩
        · exact hi ▸ ha i
        · exact hi ▸ (q.2.2 i).property
      exact (Set.mem_insert_iff.mp hB).resolve_left h'.2
    have ref (u) (hu : u ∈ Set.range a ∪ Set.range x) : u = b ∨ u ∈ Set.range d := by
      by_cases h : u = b
      · exact Or.inl h
      let v : S := ⟨u,hu,h⟩
      exact Or.inr ⟨e v,congrArg Subtype.val (e.symm_apply_apply v)⟩
    obtain ⟨p,hp⟩ := index_tuple b a d (fun i => ref _ (Or.inl ⟨i,rfl⟩))
    obtain ⟨r,hr⟩ := index_tuple b x d (fun i => ref _ (Or.inr ⟨i,rfl⟩))
    let c' : C (m+1) := ⟨_,hre _ _ c p⟩
    let g' : C (m+1) := ⟨_,hre _ _ q.2.1 r⟩
    have left (f : X → X) (z : X) :
        (f,z) ∈ T ↔ c'.1 (Fin.snoc (f ∘ d) z) = 0 := by
      rw [he,hp]
    have right (f : X → X) (z : X) :
        eval q (f,z) = g'.1 (Fin.snoc (f ∘ d) z) :=
      congrArg q.2.1.1 (hr f z)
    obtain ⟨u,hu,hgood⟩ := hsel m c' g'
    obtain ⟨v,hv⟩ := hs m ⟨u,hu⟩ d hd
    refine ⟨v,?_,m+1,Fin.snoc d b,⟨_,hand _ c' g' v⟩,?_,?_⟩
    · filter_upwards [hbig,hv] with f hf eq
      change u (f ∘ d) = v at eq
      change ¬{z | (f,z) ∈ T ∧ eval q (f,z) = v}.Countable
      simp only [left,right,← eq]
      apply hgood
      simpa only [left] using hf
    · intro i
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (Set.mem_insert b A)
      | cast j => simpa only [Fin.snoc_castSucc] using (Set.mem_insert_of_mem b (hd j))
    · intro f z
      have hsn : Function.update f b z ∘ Fin.snoc d b = Fin.snoc (f ∘ d) z := by
        rw [Fin.comp_snoc, Function.update_self]
        have hdo : Function.update f b z ∘ d = f ∘ d :=
          funext fun i => Function.update_of_ne (show d i ≠ b from fun e => hb (e ▸ hd i)) _ _
        rw [hdo]
      have hj : (f,z) ∈ {p : Z | eval q p = v} ↔ g'.1 (Fin.snoc (f ∘ d) z) = v :=
        iff_of_eq (congrArg (· = v) (right f z))
      simp only [Set.mem_inter_iff,left,hj,hsn]
      simp
  obtain ⟨S,hS,hq⟩ := settle eval R htop step
  have possible (n : ℕ) (f : X → X) :
      ∃ z, ¬{y | (f,y) ∈ S n}.Countable → (f,z) ∈ S n ∧ z ∉ f '' A := by
    by_cases h : {y | (f,y) ∈ S n}.Countable
    · exact ⟨b,fun h' => (h' h).elim⟩
    by_contra! hn
    exact h ((hA.image f).mono fun y hy => (hn y).2 hy)
  choose z hz' using possible
  let D := (atTop : Filter ℕ).curry F
  have : D.NeBot := by
    constructor
    intro he
    have hbot : ∀ᶠ _ : ℕ × (X → X) in D, False := by rw [he]; simp
    obtain ⟨n,hn⟩ := (eventually_curry_iff.mp hbot).exists
    exact hn.exists.choose_spec
  let g (p : ℕ × (X → X)) := Function.update p.2 b (z p.1 p.2)
  have old (n) (f) : Set.EqOn f (g (n,f)) A := by
    intro a ha
    exact (Function.update_of_ne (show a ≠ b from fun h => hb (h ▸ ha)) _ _).symm
  refine ⟨Filter.map g D,Filter.map_neBot,?_,?_,?_⟩
  · intro p hp
    exact eventually_map.mpr (eventually_curry_iff.mpr
      (Eventually.of_forall fun n => hp.mono fun f hf => hf _ (old n f)))
  · intro a ha
    refine eventually_map.mpr (eventually_curry_iff.mpr (Eventually.of_forall fun n => ?_))
    filter_upwards [(hS n).1] with f hf
    rw [← old n f ha]
    have he : g (n,f) b = z n f := Function.update_self _ _ _
    rw [he]
    exact fun h => (hz' n f hf).2 ⟨a,ha,h.symm⟩
  · intro k c a ha
    obtain ⟨v,hv⟩ := hq ⟨k,c,fun i => ⟨a i, ha i⟩⟩
    refine ⟨v,eventually_map.mpr (eventually_curry_iff.mpr ?_)⟩
    filter_upwards [hv] with n hn
    filter_upwards [(hS n).1] with f hf
    exact hn (f,z n f) (hz' n f hf).1

/-- Forget all conditions on points outside A. -/
lemma forget {X : Type} (A : Set X) (F : Filter (X → X)) (hF : F.NeBot) :
    ∃ G : Filter (X → X), G.NeBot ∧
      (∀ p : (X → X) → Prop, (∀ᶠ f in G, p f) → ∀ᶠ f in G, ∀ g, Set.EqOn f g A → p g) ∧
      (∀ p : (X → X) → Prop, (∀ᶠ f in F, ∀ g, Set.EqOn f g A → p g) → ∀ᶠ g in G, p g) := by
  let r (f : X → X) (a : A) := f a
  let G := Filter.comap r (Filter.map r F)
  have eq (f g : X → X) : r f = r g ↔ Set.EqOn f g A :=
    ⟨fun he _ ha => congrFun he ⟨_,ha⟩, fun he => funext fun a => he a.2⟩
  refine ⟨G, hF.mono Filter.le_comap_map, ?_, ?_⟩
  · intro p h
    obtain ⟨s,hs,ht⟩ := Filter.mem_comap.mp h
    apply Filter.mem_comap.mpr
    refine ⟨s,hs,?_⟩
    intro f hf g he
    exact ht (show r g ∈ s by rw [← (eq f g).mpr he]; exact hf)
  · intro p h
    apply Filter.mem_comap.mpr
    refine ⟨{u | ∀ g, u = r g → p g}, ?_, fun f hf => hf f rfl⟩
    exact h.mono fun f hf g hg => hf g ((eq f g).mp hg)

/- A maximal partial system has uncountable domain. At a limit every
tuple constraint already belongs to a single earlier stage. -/
set_option maxHeartbeats 1200000 in
lemma enlarge {X : Type} [LinearOrder X] [Uncountable X]
    (c : ∀ k : ℕ, (Fin k → X) → ℕ) :
    ∃ (A : Set X) (F : Filter (X → X)) (a : ℕ → X), ¬A.Countable ∧ F.NeBot ∧
      (∀ n, a n ∈ A) ∧ (∀ n, ∀ᶠ f in F, f (a (n+1)) < f (a n)) ∧
      (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ᶠ f in F, f x ≠ f y) ∧
      ∀ k (x : Fin k → X), (∀ i, x i ∈ A) → ∃ v, ∀ᶠ f in F, c k (f ∘ x) = v := by
  classical
  obtain ⟨C,hc,hc₀,hz,hre,hand,hsel⟩ := enrich c
  let Z := X → X
  let P := Set X × OrderDual (Filter Z)
  let Adm (A : Set X) (F : Filter Z) :=
    F.NeBot ∧
    (∀ p : Z → Prop, (∀ᶠ f in F, p f) → ∀ᶠ f in F, ∀ g, Set.EqOn f g A → p g) ∧
    (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∀ᶠ f in F, f x ≠ f y) ∧
    ∀ k (t : C k) (x : Fin k → X), (∀ i, x i ∈ A) → ∃ v, ∀ᶠ f in F, t.1 (f ∘ x) = v
  let D : Set P := {p | Adm p.1 (OrderDual.ofDual p.2)}
  have chain : ∀ B ⊆ D, IsChain (· ≤ ·) B → ∀ y ∈ B, ∃ ub ∈ D, ∀ z ∈ B, z ≤ ub := by
    intro B hB hch y hy
    have : Nonempty B := ⟨y,hy⟩
    let A := ⋃ p : B, p.val.1
    let F (p : B) : Filter Z := OrderDual.ofDual p.val.2
    have adm (p : B) : Adm p.val.1 (F p) := hB p.property
    have dir := hch.directedOn.directed_val
    have df : Directed (· ≥ ·) F := by
      intro i j
      obtain ⟨l,h₁,h₂⟩ := dir i j
      exact ⟨l,h₁.2,h₂.2⟩
    have sub (p : B) : p.val.1 ⊆ A := Set.subset_iUnion (fun p : B => p.val.1) p
    have incl (p : B) : iInf F ≤ F p := iInf_le F p
    refine ⟨(A,OrderDual.toDual (iInf F)),?_,fun z hz => ⟨sub ⟨z,hz⟩,incl ⟨z,hz⟩⟩⟩
    change Adm A (iInf F)
    refine ⟨Filter.iInf_neBot_of_directed df (fun p => (adm p).1),?_,?_,?_⟩
    · intro p hp
      obtain ⟨i,hi⟩ := (Filter.mem_iInf_of_directed df _).mp hp
      exact (((adm i).2.1 p hi).mono fun f hf g hg =>
        hf g (hg.mono (sub i))).filter_mono (incl i)
    · intro x hx y hy hxy
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
      obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
      obtain ⟨l,il,jl⟩ := dir i j
      exact ((adm l).2.2.1 x (il.1 hi) y (jl.1 hj) hxy).filter_mono (incl l)
    · intro k t x hx
      choose b hb using fun i => Set.mem_iUnion.mp (hx i)
      obtain ⟨l,hl⟩ := dir.finite_le b
      obtain ⟨v,hv⟩ := (adm l).2.2.2 k t x (fun i => (hl i).1 (hb i))
      exact ⟨v,hv.filter_mono (incl l)⟩
  let a := Infinite.natEmbedding X
  let A₀ := Set.range a
  obtain ⟨G,hG,hdesc,hfix⟩ := seed C hc
  let g (f : ℕ → X) := Function.extend a f (fun _ => a 0)
  have ge (f : ℕ → X) (n : ℕ) : g f (a n) = f n :=
    a.injective.extend_apply f _ n
  obtain ⟨F₀,hn,hs,hl⟩ := forget A₀ (Filter.map g G) (hG.map g)
  have hd (i j : ℕ) (h : i < j) : ∀ᶠ f in F₀, f (a j) < f (a i) := by
    refine hl _ (eventually_map.mpr ?_)
    filter_upwards [hdesc i j h] with f hf u he
    rw [← he (show a j ∈ A₀ from ⟨j,rfl⟩),← he (show a i ∈ A₀ from ⟨i,rfl⟩),ge,ge]
    exact hf
  have h₀ : Adm A₀ F₀ := by
    refine ⟨hn,hs,?_,?_⟩
    · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hij
      rcases lt_or_gt_of_ne (ne_of_apply_ne a hij) with h | h
      · exact (hd i j h).mono fun _ he => he.ne'
      · exact (hd j i h).mono fun _ he => he.ne
    · intro k t x hx
      choose b hb using hx
      obtain ⟨v,hv⟩ := hfix k t.1 t.2 b
      refine ⟨v,hl _ (eventually_map.mpr ?_)⟩
      filter_upwards [hv] with f hf u he
      have e : u ∘ x = f ∘ b := by
        funext j
        exact ((he (show x j ∈ A₀ from ⟨b j,hb j⟩)).symm.trans (congrArg (g f) (hb j).symm)).trans (ge _ _)
      rwa [e]
  obtain ⟨p,hp,hm⟩ := zorn_le_nonempty₀ D chain (A₀,OrderDual.toDual F₀) h₀
  let A := p.1
  let F := OrderDual.ofDual p.2
  have le : F ≤ F₀ := hp.2
  obtain ⟨ne,sat,sep,stable⟩ : Adm A F := hm.prop
  refine ⟨A,F,a,?_,ne,fun n => hp.1 (show a n ∈ A₀ from ⟨n,rfl⟩),
    fun n => (hd n (n+1) (Nat.lt_succ_self _)).filter_mono le,sep,
    fun k => stable k ⟨c k,hc₀ k⟩⟩
  intro count
  obtain ⟨b,hb⟩ : ∃ b, b ∉ A := by
    by_contra! h
    exact Set.not_countable_univ (count.mono fun x _ => h x)
  obtain ⟨H,nh,pres,fresh,fix⟩ := add_point C hc hz hre hand hsel A count b hb F ne stable
  let B := insert b A
  obtain ⟨J,nj,js,jl⟩ := forget B H nh
  have sub : A ⊆ B := Set.subset_insert _ _
  have jf : J ≤ F := by
    intro s hs'
    let P (f : Z) := f ∈ s
    refine jl P (pres _ ?_)
    filter_upwards [sat P hs'] with f hf g hg u hu
    exact hf u (hg.trans (hu.mono sub))
  have fr (x : X) (hx : x ∈ A) : ∀ᶠ f in J, f b ≠ f x := by
    refine jl _ ?_
    filter_upwards [fresh x hx] with f hf g hg
    rwa [← hg (Set.mem_insert b A),← hg (sub hx)]
  have valid : Adm B J := by
    refine ⟨nj,js,?_,?_⟩
    · intro x hx y hy hxy
      rcases Set.mem_insert_iff.mp hx with eqx | xA
      · subst x
        exact fr y ((Set.mem_insert_iff.mp hy).resolve_left hxy.symm)
      · rcases Set.mem_insert_iff.mp hy with eqy | yA
        · subst y
          exact (fr x xA).mono fun _ h => h.symm
        · exact (sep x xA y yA hxy).filter_mono jf
    · intro k t x hx
      obtain ⟨v,hv⟩ := fix k t x hx
      refine ⟨v,jl _ ?_⟩
      filter_upwards [hv] with f hf g hg
      have e : f ∘ x = g ∘ x := funext fun j => hg (hx j)
      rwa [← e]
  have rev := hm.le_of_ge (y := (B,OrderDual.toDual J)) valid ⟨sub,jf⟩
  exact hb (rev.1 (Set.mem_insert _ _))

lemma first_uncountable {X : Type} [LinearOrder X] (hu : #X = Cardinal.aleph 1)
    (c : ∀ k : ℕ, (Fin k → X) → ℕ) :
    ∃ (d : ∀ k : ℕ, (Fin k → X) → ℕ) (a : ℕ → X), ∀ (s : Finset X) (n : ℕ),
        ∃ f : X → X, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → X, (∀ j, x j ∈ s) → c k (f ∘ x) = d k x) := by
  classical
  have : Uncountable X := aleph0_lt_mk_iff.mp (aleph_one_le_iff.mp hu.ge)
  obtain ⟨A,F,a,hA,ne,ha,hd,sep,stable⟩ := enlarge c
  have sz : #X = #A := by
    refine le_antisymm (hu.le.trans (aleph_one_le_iff.mpr ?_)) (mk_subtype_le _)
    exact lt_of_not_ge fun h => hA (Set.countable_coe_iff.mp (mk_le_aleph0_iff.mp h))
  obtain ⟨e⟩ := Cardinal.eq.mp sz
  let x (n) := e.symm ⟨a n,ha n⟩
  let i (y) := (e y).val
  have hi (n) : i (x n) = a n := congrArg Subtype.val (e.apply_symm_apply _)
  choose d hv using fun k (y : Fin k → X) => stable k (i ∘ y) (fun j => (e (y j)).2)
  refine ⟨d,x,?_⟩
  intro s n
  have h₁ : ∀ᶠ f in F, Set.InjOn (f ∘ i) ↑s := by
    have h : ∀ᶠ f in F, ∀ u : s, ∀ v : s, u.val ≠ v.val → f (i u) ≠ f (i v) := by
      apply eventually_all.mpr
      intro u
      apply eventually_all.mpr
      intro v
      by_cases hn : u.val = v.val
      · exact Eventually.of_forall fun _ he => (he hn).elim
      exact (sep _ (e u).2 _ (e v).2 (fun h => hn (e.injective (Subtype.ext h)))).mono
        fun _ h _ => h
    filter_upwards [h] with f hf u hu v hv he
    exact Classical.byContradiction fun h => hf ⟨u,hu⟩ ⟨v,hv⟩ h he
  have h₂ : ∀ᶠ f in F, ∀ j : Fin n, f (a (j.val+1)) < f (a j.val) :=
    eventually_all.mpr fun j => hd j.val
  have h₃ : ∀ᶠ f in F, ∀ k : Fin (n+1), ∀ y : Fin k.val → s,
      c k.val (f ∘ (i ∘ (fun j => (y j).val))) = d k.val (fun j => (y j).val) :=
    eventually_all.mpr fun k => eventually_all.mpr fun y => hv k.val (fun j => (y j).val)
  obtain ⟨f,hin,hl,hc⟩ := (h₁.and (h₂.and h₃)).exists
  refine ⟨f ∘ i,hin,?_,?_⟩
  · intro j hj
    simp only [Function.comp_apply,hi]
    exact hl ⟨j,hj⟩
  · intro k hk y hy
    exact hc ⟨k,by omega⟩ (fun j => ⟨y j,hy j⟩)

/-- A uniform bound at each coordinate gives a simultaneous choice of
exact values by taking an ultrafilter limit of the finite stages. -/
lemma exact_colors {X : Type} [LinearOrder X] (c : ∀ k : ℕ, (Fin k → X) → ℕ)
    (h : ∃ (d : ∀ k : ℕ, (Fin k → X) → ℕ) (a : ℕ → X), ∀ (s : Finset X) (n : ℕ),
        ∃ f : X → X, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → X, (∀ j, x j ∈ s) → c k (f ∘ x) ≤ d k x)) :
    ∃ (d : ∀ k : ℕ, (Fin k → X) → ℕ) (a : ℕ → X), ∀ (s : Finset X) (n : ℕ),
        ∃ f : X → X, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → X, (∀ j, x j ∈ s) → c k (f ∘ x) = d k x) := by
  classical
  obtain ⟨d,a,ha⟩ := h
  choose f hf using ha
  let I := Finset X × ℕ
  let U := Ultrafilter.of (atTop : Filter I)
  let g (i : I) := f i.1 i.2
  have large (s : Finset X) (n : ℕ) : ∀ᶠ i in U, (s,n) ≤ i :=
    (eventually_ge_atTop (s,n)).filter_mono (Ultrafilter.of_le _)
  have fixed (k) (x : Fin k → X) : ∃ m, ∀ᶠ i in U, c k (g i ∘ x) = m := by
    have lim : ∀ᶠ i in U, c k (g i ∘ x) ≤ d k x := by
      filter_upwards [large (Finset.univ.image x) k] with i hi
      exact (hf i.1 i.2).2.2 k hi.2 x (fun j => hi.1 (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    by_contra h'
    have avoid (m : Fin (d k x + 1)) : ∀ᶠ i in U, c k (g i ∘ x) ≠ m.val :=
      Ultrafilter.eventually_not.mpr fun hh => h' ⟨_,hh⟩
    obtain ⟨i,hi,hno⟩ := (lim.and (eventually_all.mpr avoid)).exists
    exact hno ⟨_,Nat.lt_succ_of_le hi⟩ rfl
  choose e he using fixed
  refine ⟨e,a,?_⟩
  intro s n
  have all : ∀ᶠ i in U, ∀ k : Fin (n+1), ∀ y : Fin k.val → s,
      c k.val (g i ∘ (fun j => (y j).val)) = e k.val (fun j => (y j).val) :=
    eventually_all.mpr fun k => eventually_all.mpr fun y => he _ _
  obtain ⟨i,hi,hc⟩ := ((large s n).and all).exists
  refine ⟨g i,(hf i.1 i.2).1.mono (Finset.coe_subset.mpr hi.1), ?_, ?_⟩
  · exact fun j hj => (hf i.1 i.2).2.1 j (hj.trans_le hi.2)
  · exact fun k hk y hy => hc ⟨k,by omega⟩ (fun j => ⟨y j,hy j⟩)

/-- Restrict to the initial order type of the same cardinality. -/
lemma initial_part {X : Type} [LinearOrder X] (hw : WellFounded ((· < ·) : X → X → Prop)) :
    ∃ s : Set X, #s = #X ∧ ∀ y : s, #(Set.Iio y) < #s := by
  classical
  let S := {x : X | #X ≤ #(Set.Iio x)}
  have aux : ∃ s : Set X, #s = #X ∧ ∀ x ∈ s, #(Set.Iio x) < #X := by
    by_cases h : S.Nonempty
    · let m := hw.min S h
      exact ⟨Set.Iio m,le_antisymm (mk_subtype_le _) (hw.min_mem S h),
        fun x hx => lt_of_not_ge fun he => hw.not_lt_min S (show x ∈ S from he) hx⟩
    · exact ⟨Set.univ,Cardinal.mk_univ,fun x _ => lt_of_not_ge fun he => h ⟨x,he⟩⟩
  obtain ⟨s,he,hs⟩ := aux
  refine ⟨s,he,?_⟩
  intro y
  let f (z : Set.Iio y) : Set.Iio y.val := ⟨z.val.val,z.2⟩
  have hi : Function.Injective f := fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun a : Set.Iio y.val => a.val) e))
  exact (mk_le_of_injective hi).trans_lt ((hs _ y.2).trans_eq he.symm)

lemma transport {M : Type w} [LinearOrder M] {X : Type} [LinearOrder X]
    (u : X ≃ M) (e : X → M) (he : StrictMono e)
    (c : ∀ k : ℕ, (Fin k → M) → ℕ)
    (small : ∃ (d : ∀ k : ℕ, (Fin k → X) → ℕ) (a : ℕ → X), ∀ (s : Finset X) (n : ℕ),
        ∃ f : X → X, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → X, (∀ j, x j ∈ s) → c k (e ∘ (f ∘ x)) = d k x)) :
    ∃ (d : ∀ k : ℕ, (Fin k → M) → ℕ) (a : ℕ → M), ∀ (s : Finset M) (n : ℕ),
        ∃ f : M → M, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → M, (∀ j, x j ∈ s) → c k (f ∘ x) = d k x) := by
  classical
  obtain ⟨d,a,hda⟩ := small
  refine ⟨fun k x => d k (u.symm ∘ x), u ∘ a, ?_⟩
  intro s n
  obtain ⟨f,hf,hd,hc⟩ := hda (s.image u.symm) n
  refine ⟨e ∘ f ∘ u.symm, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    exact u.symm.injective (hf (Finset.mem_image_of_mem _ hx)
      (Finset.mem_image_of_mem _ hy) (he.injective hxy))
  · intro j hj
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    exact he (hd j hj)
  · intro k hk x hx
    exact hc k hk (u.symm ∘ x) (fun j => Finset.mem_image_of_mem _ (hx j))

/-- The first uncountable case without any extra transfer hypotheses. -/
lemma first_case {L : FirstOrder.Language.{u,v}} {M : Type w} [sM : L.Structure M]
    (φ : InfFormula L 0) (hφ : φ.realize (M := M) Fin.elim0) (r : L.Relations 2)
    (hord : IsStrictTotalOrder M (orderRelation (M := M) r)) (hu : #M = Cardinal.aleph 1) :
    ∃ (N : Type w) (s : L.Structure N), letI := s
      φ.realize (M := N) Fin.elim0 ∧ #N = #M ∧ ¬WellFounded (orderRelation (M := N) r) := by
  classical
  have : Infinite M := aleph0_le_mk_iff.mp (aleph_one_le_iff.mp hu.ge).le
  let := linearOrderOfSTO (orderRelation (M := M) r)
  let X := (Cardinal.aleph 1 : Cardinal.{0}).out
  have hx : #X = Cardinal.aleph 1 := mk_out _
  have eq : Cardinal.lift.{w} (#X) = Cardinal.lift.{0} (#M) := by
    rw [hx,hu]
    simp
  obtain ⟨e⟩ := Cardinal.lift_mk_eq'.mp eq
  let : LinearOrder X := LinearOrder.lift' e e.injective
  refine finite_transfer φ hφ r ?_
  intro c
  exact transport e e (fun _ _ h => h) c
    (first_uncountable hx (fun k a => c k (e ∘ a)))

/- Reduce the smaller cardinals using a copy in the base universe.
The map for the values preserves order. The parameter bijection needs
only to preserve distinctness. -/
set_option maxHeartbeats 1000000 in
lemma below (h₁ : H1) (h₂ : H2) {M : Type w} [LinearOrder M]
    (hw : WellFounded ((· < ·) : M → M → Prop)) (hu : Cardinal.aleph 1 < #M)
    (h : #M < Cardinal.lift.{w} (beth (Ordinal.omega 1) : Cardinal.{0}))
    (c : ∀ k : ℕ, (Fin k → M) → ℕ) :
    ∃ (d : ∀ k : ℕ, (Fin k → M) → ℕ) (a : ℕ → M), ∀ (s : Finset M) (n : ℕ),
        ∃ f : M → M, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → M, (∀ j, x j ∈ s) → c k (f ∘ x) = d k x) := by
  classical
  have : Infinite M := aleph0_le_mk_iff.mp (aleph_one_le_iff.mp hu.le).le
  let θ : Cardinal.{0} := beth (Ordinal.omega 1)
  have hi : Nonempty (M ↪ θ.out) := by
    apply Cardinal.lift_mk_le'.mp
    rw [mk_out, Cardinal.lift_id'.{0,w}]
    exact h.le
  obtain ⟨i⟩ := hi
  let Y := Set.range i
  let j : Y ≃ M := (Equiv.ofInjective i i.injective).symm
  let : LinearOrder Y := LinearOrder.lift' j j.injective
  have hy : WellFounded ((· < ·) : Y → Y → Prop) := InvImage.wf j hw
  obtain ⟨X,hX,init⟩ := initial_part hy
  let e (x : X) := j x.val
  have he : StrictMono e := fun _ _ h' => h'
  have hx : WellFounded ((· < ·) : X → X → Prop) := InvImage.wf e hw
  obtain ⟨l⟩ := Cardinal.eq.mp hX
  let u := l.trans j
  have hs : Cardinal.lift.{w} (#X) = #M := by
    have t := Cardinal.lift_mk_eq'.mpr (Nonempty.intro u)
    rwa [Cardinal.lift_id'.{0,w}] at t
  have lt : Cardinal.aleph 1 < #X := by
    apply (Cardinal.lift_lt.{0,w}).mp
    rw [hs]
    simpa using hu
  have hi' : #X < θ := by
    apply (Cardinal.lift_lt.{0,w}).mp
    rwa [hs]
  have : Nonempty X := ⟨u.symm (Classical.arbitrary M)⟩
  let b (k : ℕ) (x : Fin k → X) := c k (e ∘ x)
  by_cases hp : ∃ q : ∀ k : ℕ, (Fin k → Fin k → Prop) → ℕ,
      ∀ n m : ℕ, ∃ u : Finset X, u.card = m ∧
        ∀ k ≤ n, ∀ x : Fin k → X, (∀ i, x i ∈ u) → b k x = q k (fun i j => x i < x j)
  · exact stretch hw e he c hp
  have small : ∃ (d : ∀ k : ℕ, (Fin k → X) → ℕ) (a : ℕ → X), ∀ (s : Finset X) (n : ℕ),
        ∃ f : X → X, Set.InjOn f (↑s) ∧
          (∀ i < n, f (a (i+1)) < f (a i)) ∧
          (∀ k ≤ n, ∀ x : Fin k → X, (∀ j, x j ∈ s) → b k (f ∘ x) = d k x) := by
    apply exact_colors
    by_cases succ : ∃ μ, #X = Order.succ μ
    · exact h₁ X hx init lt hi' succ b hp
    · exact h₂ X hx init lt hi' (fun μ hμ => (Order.succ_le_iff.mpr hμ).lt_of_ne
        (fun heq => succ ⟨μ,heq.symm⟩)) b hp
  exact transport u e he c small

theorem main : H1 → H2 → type_of% @OMA.S_mo_286614.main := by
  classical
  intro h₁ h₂ L r φ ho hi κ hk hm
  obtain ⟨P,sP,hP,hbad⟩ := hi
  by_cases hle : κ ≤ #P
  · exact downward φ hP r hbad κ hk.le hle
  obtain ⟨M,sM,hM,card⟩ := hm
  have hu := hk.trans_eq card.symm
  rw [← card]
  rcases (aleph_one_le_iff.mpr hu).eq_or_lt with he | gt
  · exact first_case φ hM r (ho M hM) he.symm
  rcases lt_or_ge (#M) (Cardinal.lift (beth (Ordinal.omega 1) : Cardinal.{0})) with h | h
  · by_cases hw : WellFounded (orderRelation (M := M) r)
    · have : Infinite M := aleph0_le_mk_iff.mp hu.le
      let := ho M hM
      let := linearOrderOfSTO (orderRelation (M := M) r)
      exact finite_transfer φ hM r (below h₁ h₂ hw gt h)
    · exact ⟨M,sM,hM,rfl,hw⟩
  · exact large_case φ hM r (ho M hM) hu h

end OMA.R_mo_286614_R1
