import OMAStatements.S_mo_397092_c2

namespace OMA.S_mo_397092_c2

variable {L K : Sig} {X : Type} {A B : Alg L}

lemma map_eval {f : A.T → B.T} (hf : Hom A B f) (x : X → A.T) (t : Term L X) :
    f (eval A x t) = eval B (f ∘ x) t := by
  induction t with
  | var => rfl
  | app s t ih => exact (hf s _).trans (congrArg _ (funext ih))

lemma modelsS {E : Theory L} (h : Models E B) {f : A.T → B.T}
    (hf : Hom A B f) (hi : Function.Injective f) : Models E A := fun n t u e x =>
  hi (by rw [map_eval hf, map_eval hf, h n t u e])

lemma proj {I : Type} (F : I → Alg L) (i : I) : Hom (productAlg F) (F i) (fun a => a i) :=
  fun _ _ _ => rfl

lemma modelsP (E : Theory L) : ClosedP (Models E) := fun _ F h n t u e x => funext fun i =>
  (map_eval (proj F i) x t).trans ((h i n t u e _).trans (map_eval (proj F i) x u).symm)

/-- 每对可分的项只需一个见证，因此即使 C 是大类，所取的积仍是小积。再取项求值的像作为生成子代数。 -/
lemma present (C : Alg L → Prop) (hP : ClosedP C)
    (hS : ∀ A B, C B → ∀ f : A.T → B.T, Hom A B f → Function.Injective f → C A)
    (D : ∀ A : Alg L, (X → A.T) → Prop) :
    ∃ B, C B ∧ ∃ y : X → B.T, Function.Surjective (eval B y) ∧
      ∀ t u, eval B y t = eval B y u ↔
        ∀ A, C A → ∀ x, D A x → eval A x t = eval A x u := by
  classical
  let I := {p : Term L X × Term L X //
    ∃ A, C A ∧ ∃ x, D A x ∧ eval A x p.1 ≠ eval A x p.2}
  choose F hF z hz hn using fun i : I => i.property
  let v : X → (productAlg F).T := fun a i => z i a
  have c t i := map_eval (proj F i) v t
  let B : Alg L := ⟨Set.range (eval (productAlg F) v), fun s w =>
    ⟨(productAlg F).op s fun i => (w i).1, by
      choose t ht using fun i => (w i).2
      exact ⟨.app s t, congrArg _ (funext ht)⟩⟩⟩
  have hf : Hom B (productAlg F) Subtype.val := fun _ _ _ => rfl
  let y : X → B.T := fun i => ⟨v i, .var i, rfl⟩
  have he : ∀ t, (eval B y t).1 = eval (productAlg F) v t := map_eval hf y
  refine ⟨B, hS _ _ (hP I F hF) _ hf Subtype.val_injective, y,
    fun ⟨_, t, ht⟩ => ⟨t, Subtype.ext ((he t).trans ht)⟩, fun t u => ?_⟩
  rw [← Subtype.coe_inj, he, he]
  refine ⟨fun h A hA x hx => ?_, fun h => funext fun i =>
    (c t i).trans ((h _ (hF i) _ (hz i)).trans (c u i).symm)⟩
  by_contra hne
  let i : I := ⟨(t,u), A, hA, x, hx, hne⟩
  exact hn i ((c t i).symm.trans ((congrFun h i).trans (c u i)))

/-- 生成元上的赋值只要保持生成代数的项关系，就唯一延拓为同态。 -/
lemma extend {x : X → A.T} (hs : Function.Surjective (eval A x)) (y : X → B.T)
    (h : ∀ t u, eval A x t = eval A x u → eval B y t = eval B y u) :
    ∃! f : A.T → B.T, Hom A B f ∧ f ∘ x = y := by
  let r := Function.surjInv hs
  have hr : ∀ a, eval A x (r a) = a := Function.surjInv_eq hs
  have he (t : Term L X) : eval B y (r (eval A x t)) = eval B y t := h _ _ (hr _)
  refine ⟨eval B y ∘ r, ⟨fun n s a => ?_, funext fun i => he (.var i)⟩, ?_⟩
  · exact (congrArg (eval B y ∘ r ∘ A.op s) (funext fun i => hr (a i))).symm.trans
      (he (.app s (r ∘ a)))
  · rintro g ⟨hg, rfl⟩
    exact funext fun a => (congrArg g (hr a)).symm.trans (map_eval hg x (r a))

def laws (C : Alg L → Prop) : Theory L :=
  fun _ t u => ∀ A, C A → ∀ x, eval A x t = eval A x u

lemma support (A : Alg L) (t : Term L X) :
    ∃ d : Set X, d.Finite ∧ ∀ x y : X → A.T, d.EqOn x y → eval A x t = eval A y t := by
  induction t with
  | var i => exact ⟨{i}, Set.finite_singleton i, fun _ _ h => h rfl⟩
  | app s t ih =>
    choose d hd h using ih
    exact ⟨_, Set.finite_iUnion hd, fun x y e => congrArg (A.op s) (funext fun i =>
      h i x y (e.mono (Set.subset_iUnion d i)))⟩

variable {W : Alg L → Prop}

/-- 有限自由代数经反射后，在其生成元上求值可区分任意两个自然运算。 -/
lemma small_of_reflection {E : Theory L} (incl : ∀ A, W A → Models E A)
    (hr : Reflective (Models E) W) : SmallOps W := by
  intro n
  obtain ⟨F, hF, x, hs, he⟩ := present (Models E) (modelsP E) (fun _ _ h _ => modelsS h)
    (X := Fin n) (fun _ _ => True)
  obtain ⟨G, hG, η, _, fac⟩ := hr F hF
  apply small_of_injective (f := fun p : NatOp W n => p.act G hG (η ∘ x))
  intro p q hpq
  suffices p.act = q.act by cases p; cases q; congr
  funext A hA a
  obtain ⟨f, ⟨hf, rfl⟩, _⟩ := extend (B := A) hs a
    (fun t u e => (he t u).mp e A (incl A hA) a trivial)
  obtain ⟨g, ⟨hg, rfl⟩, _⟩ := fac A hA f hf
  exact (p.natural _ _ hG hA g hg _).symm.trans
    ((congrArg g hpq).trans (q.natural _ _ hG hA g hg _))

abbrev Extra (K : Sig) (T : Type) := ∀ n, K n → (Fin n → T) → T

def enrich (A : Alg L) (q : Extra K A.T) : Alg (joinSig L K) :=
  ⟨A.T, fun {n} s => Sum.elim (fun t => A.op t) (q n) s⟩

lemma forget {P Q : Alg (joinSig L K)} {f : P.T → Q.T} (h : Hom P Q f) :
    Hom (red P) (red Q) f := fun _ s => h (.inl s)

/-- 必要性。施加 A 的原运算表作为关系得到反射。满性使每个新符号在 W 上给出一个自然运算。 -/
lemma necessity (V : Alg L → Prop) (hF : FullExpansion W) : Reflective V W ∧ Closure W := by
  obtain ⟨K, E, image, full⟩ := hF
  have mem {B} (h : Models E B) : W (red B) := (image _).mpr ⟨B, h, rfl⟩
  have ex (A) (hA : W A) : ∃ q : Extra K A.T, Models E (enrich A q) := by
    obtain ⟨B, hB, rfl⟩ := (image A).mp hA
    have : enrich (red B) (fun _ s => B.op (.inr s)) = B :=
      congrArg (Alg.mk B.T) (by funext n s; cases s <;> rfl)
    exact ⟨_, this.symm ▸ hB⟩
  choose q hq using ex
  let p (n : ℕ) (s : K n) : NatOp W n :=
    ⟨fun A hA => q A hA n s, fun A B hA hB f hf x => full _ _ (hq A hA) (hq B hB) f hf (.inr s) x⟩
  refine ⟨fun A _ => ?_, ?_, ?_, fun I F h => ?_⟩
  · obtain ⟨B, hB, η, hs, he⟩ := present (Models E) (modelsP E) (fun _ _ h _ => modelsS h)
      (X := A.T) (fun D x => Hom A (red D) x)
    refine ⟨red B, mem hB, η, fun n s x => ?_, fun C hC f hf => ?_⟩
    · exact (he (.var (A.op s x)) (.app (.inl s) fun i => .var (x i))).mpr fun _ _ _ hf => hf s x
    · obtain ⟨D, hD, rfl⟩ := (image C).mp hC
      obtain ⟨g, ⟨hg, hgη⟩, hu⟩ := extend (B := D) hs f (fun t u e => (he t u).mp e D hD f hf)
      exact ⟨g, ⟨forget hg, hgη⟩, fun k hk => hu k ⟨full B D hB hD k hk.1, hk.2⟩⟩
  · intro A B hA f hf hs stable
    let r := Function.surjInv hs
    let b : Extra K B.T := fun n s x => f (q A hA n s (r ∘ x))
    have hg : Hom (enrich A (q A hA)) (enrich B b) f := by
      intro n s x
      cases s with
      | inl t => exact hf t x
      | inr t =>
        exact stable n (p n t) x (r ∘ (f ∘ x))
          (funext fun i => (Function.surjInv_eq hs (f (x i))).symm)
    refine mem (B := enrich B b) fun n t u e y => ?_
    obtain ⟨x, rfl⟩ := hs.comp_left y
    exact (map_eval hg x t).symm.trans
      ((congrArg f (hq A hA n t u e x)).trans (map_eval hg x u))
  · intro A B hB f hf hi stable
    choose a ha using fun n s => stable n (p n s)
    have hg : Hom (enrich A a) (enrich B (q B hB)) f := by
      intro n s x
      cases s
      exacts [hf _ x, ha n _ x]
    exact mem (modelsS (hq B hB) hg hi)
  · choose B hB hr using fun i => (image _).mp (h i)
    obtain rfl : (fun i => red (B i)) = F := funext hr
    exact mem (modelsP E I B hB)

/-- 充分性。用自然运算在每个对象上的取值给出规范扩张，再由 HSP 闭包重建有限变量等式。 -/
lemma sufficient (h : SmallOps W) (hc : Closure W) : FullExpansion W := by
  have : ∀ n, Small.{0} (NatOp W n) := h
  let K : Sig := fun n => Shrink.{0} (NatOp W n)
  let p (n : ℕ) (s : K n) : NatOp W n := (equivShrink _).symm s
  let C (B : Alg (joinSig L K)) : Prop :=
    ∃ h : W (red B), ∀ n (s : K n) x, B.op (.inr s) x = (p n s).act (red B) h x
  have bk (A) : C A ↔ Models (laws C) A := by
    refine ⟨fun h _ _ _ e => e A h, fun h => ?_⟩
    obtain ⟨B, ⟨a, ha⟩, y, hs, he⟩ := present C
      (fun I F h => by
        have w : W (red (productAlg F)) := hc.2.2 I (fun i => red (F i)) fun i => (h i).choose
        exact ⟨w, fun n s x => funext fun i => ((h i).choose_spec n s _).trans
          ((p n s).natural _ _ w (h i).choose _ (proj (fun i => red (F i)) i) x).symm⟩)
      (fun A B ⟨b, hb⟩ f hf hi => by
        have a : W (red A) := hc.2.1 _ _ b f (forget hf) hi fun n t x => by
          obtain ⟨s, rfl⟩ := (equivShrink _).symm.surjective t
          exact ⟨A.op (.inr s) x, (hf _ x).trans (hb n s _)⟩
        exact ⟨a, fun n s x => hi ((hf _ x).trans ((hb n s _).trans
          ((p n s).natural _ _ a b f (forget hf) x).symm))⟩)
      (X := A.T) (fun _ _ => True)
    obtain ⟨f, ⟨hf, hy⟩, _⟩ := extend (B := A) hs id fun t u e => by
      obtain ⟨d, hd, ht⟩ := support A t
      obtain ⟨b, hb, hu⟩ := support A u
      obtain ⟨n, r, j, hr⟩ : ∃ (n : ℕ) (r : A.T → Fin n) (j : Fin n → A.T),
          ∀ i ∈ d ∪ b, j (r i) = i := by
        cases isEmpty_or_nonempty A.T
        · exact ⟨0, isEmptyElim, Fin.elim0, isEmptyElim⟩
        · inhabit A.T
          obtain ⟨n, g, hg⟩ := ((hd.union hb).insert default).fin_embedding
          have : Nonempty (Fin n) := (hg.ge (.inl rfl)).nonempty
          exact ⟨n, Function.invFun g, g, fun i hi => Function.invFun_eq (hg.ge (.inr hi))⟩
      let q t : Term (joinSig L K) (Fin n) := eval ⟨_, Term.app⟩ (Term.var ∘ r) t
      have ev (D : Alg (joinSig L K)) (x : Fin n → D.T) t : eval D x (q t) = eval D (x ∘ r) t :=
        map_eval (A := ⟨_, Term.app⟩) (f := eval D x) (fun _ _ _ => rfl) _ t
      have a := h n (q t) (q u) (fun D hD x => by rw [ev, ev, (he t u).mp e D hD _ trivial]) j
      rw [ev, ev] at a
      exact (ht _ id fun i hi => hr i (.inl hi)).symm.trans
        (a.trans (hu _ id fun i hi => hr i (.inr hi)))
    have hs : Function.Surjective f := fun a => ⟨y a, congrFun hy a⟩
    have b : W (red A) := hc.1 _ _ a f (forget hf) hs fun n t x y e => by
      obtain ⟨s, rfl⟩ := (equivShrink _).symm.surjective t
      have eq (v : Fin n → B.T) : f ((p n s).act (red B) a v) = A.op (.inr s) (f ∘ v) :=
        (congrArg f (ha n s v).symm).trans (hf (.inr s) v)
      exact (eq x).trans ((congrArg (A.op (.inr s)) e).trans (eq y).symm)
    refine ⟨b, fun n s y => ?_⟩
    obtain ⟨x, rfl⟩ := hs.comp_left y
    exact (hf (.inr s) x).symm.trans ((congrArg f (ha n s x)).trans
      ((p n s).natural _ _ a b f (forget hf) x))
  refine ⟨K, laws C, fun A => ⟨fun h => ?_, ?_⟩, fun B D hB hD f hf n s x => ?_⟩
  · exact ⟨enrich A fun n s => (p n s).act A h, (bk _).mp ⟨h, fun _ _ _ => rfl⟩, rfl⟩
  · rintro ⟨B, hB, rfl⟩
    exact ((bk B).mpr hB).choose
  · obtain ⟨b, hb⟩ := (bk B).mpr hB
    obtain ⟨d, hd⟩ := (bk D).mpr hD
    cases s with
    | inl t => exact hf t x
    | inr t =>
      rw [hb, hd]
      exact (p n t).natural _ _ b d f hf x

def unaryOps {I : Type} (g : I → X → X) : Extra (Unary I) X
  | _, .gen i, x => g i (x 0)

lemma permutationExpansion (I : Type) : FullExpansion (Permutations (I := I)) := by
  let o (B : Alg (joinSig (Unary I) (Unary I))) s (x : B.T) := B.op s fun _ : Fin 1 => x
  let C (B) := ∀ (i : I) x, o B (.inr (.gen i)) (o B (.inl (.gen i)) x) = x ∧
    o B (.inl (.gen i)) (o B (.inr (.gen i)) x) = x
  have key B (hB : Models (laws C) B) : C B := fun i x =>
    ⟨hB 1 (.app (.inr (.gen i)) fun _ => .app (.inl (.gen i)) fun _ => .var 0) (.var 0)
        (fun _ hD y => (hD i (y 0)).1) fun _ => x,
      hB 1 (.app (.inl (.gen i)) fun _ => .app (.inr (.gen i)) fun _ => .var 0) (.var 0)
        (fun _ hD y => (hD i (y 0)).2) fun _ => x⟩
  refine ⟨Unary I, laws C, fun A => ⟨fun h => ?_, ?_⟩, fun B D hB hD f hf n s x => ?_⟩
  · let e (i : I) := Equiv.ofBijective _ (h i)
    exact ⟨enrich A (unaryOps fun i => (e i).symm), fun _ _ _ law => law _
      fun i x => ⟨(e i).left_inv x, (e i).right_inv x⟩, rfl⟩
  · rintro ⟨B, hB, rfl⟩ i
    exact Function.bijective_iff_has_inverse.mpr
      ⟨o B (.inr (.gen i)), fun x => (key B hB i x).1, fun x => (key B hB i x).2⟩
  · cases s with
    | inl t => exact hf t x
    | inr t =>
      cases t with
      | gen i =>
        rw [show x = fun _ => x 0 from funext fun j => congrArg x (Subsingleton.elim j 0)]
        exact (key D hD i _).1.symm.trans (congrArg (o D (.inr (.gen i)))
          ((hf (.gen i) fun _ => o B (.inr (.gen i)) (x 0)).symm.trans
            (congrArg f (key B hB i _).2)))

/-- 整数上的平移为双射，而它限制到自然数后不满。 -/
lemma notEquational (I : Type) [Nonempty I] :
    ¬ ∃ E : Theory (Unary I), ∀ A, Permutations A ↔ Models E A := by
  rintro ⟨E, he⟩
  let N (T) [AddMonoidWithOne T] : Alg (Unary I) := ⟨T, fun {n} => unaryOps (fun _ x => x + 1) n⟩
  have pz : Permutations (N ℤ) := fun _ => (Equiv.addRight (1 : ℤ)).bijective
  have pn := (he (N ℕ)).mpr (modelsS (f := (Nat.cast : ℕ → ℤ)) ((he _).mp pz)
    (fun _ s x => by cases s; exact Nat.cast_add_one _) Nat.cast_injective)
  obtain ⟨a, ha⟩ := (pn (Classical.arbitrary I)).2 (0 : ℕ)
  exact Nat.succ_ne_zero a ha

end OMA.S_mo_397092_c2

open OMA.S_mo_397092_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_397092_c2.main := by
  refine ⟨fun _ E W incl => ?_, fun I _ => ⟨permutationExpansion I, notEquational I⟩⟩
  have n := necessity (W := W) (Models E)
  exact ⟨⟨n, fun h => sufficient (small_of_reflection incl h.1) h.2⟩,
    fun h => ⟨small_of_reflection incl (n h).1, (n h).2⟩, fun h => sufficient h.1 h.2⟩
