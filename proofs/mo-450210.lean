import OMAStatements.S_mo_450210
-- Earlier partial proof by: gpt-6.3-astra, gpt-6.3-astra-xhigh
open OMA.S_mo_450210
open CategoryTheory Filter Opposite SimpleGraph



namespace Ends450210
variable {G : Type} [Group G]

def Quiet {A : Type} (p : G → A) : Prop :=
  ∀ s : G, ∀ᶠ x in cofinite, p (x * s) = p x

def Joined (t : G) : Prop :=
  ∀ (A : Type) (p : G → A), Quiet p → ∃ a, ∀ᶠ n : ℤ in cofinite, p (t ^ n) = a

def Apart (t : G) : Prop :=
  ∀ g : G, g ∉ Subgroup.zpowers t →
    ∃ p : G → Prop, Quiet p ∧ ∀ n : ℤ, p (t ^ n) ∧ ¬p (g * t ^ n)

def Model (G : Type) [Group G] (t : G) : Prop :=
  Group.FG G ∧ Function.Injective (fun n : ℤ => t ^ n) ∧
  (∃ g : G, g ∉ Subgroup.zpowers t) ∧ Joined t ∧ Apart t

-- The full proof will take a group with one common limit for the two tails.
-- A Cayley graph with the order-two generators replaced has a free action.
-- Every translate gives a section. Finite cuts distinguish their cosets.
-- The common limit is the only fixed end for any nonzero power.
-- Translates of a different end give infinitely many ends.
-- The integer powers form the required invariant line.

abbrev SectionOf (Γ : SimpleGraph G) :=
  (K : (Finset G)ᵒᵖ) → Γ.ComponentCompl K.unop

def Invariant (Γ : SimpleGraph G) : Prop :=
  ∀ (a x y : G), Γ.Adj (a * x) (a * y) ↔ Γ.Adj x y

def Tends (Γ : SimpleGraph G) (v : ℤ → G) (w : SectionOf Γ) : Prop :=
  ∀ K : Finset G, ∀ᶠ n : ℤ in cofinite, v n ∈ w (op K)

def Moves {Γ : SimpleGraph G} (a : G) (w u : SectionOf Γ) : Prop :=
  ∀ K : Finset G,
    (fun v => a * v) '' (w (op (K.map (MulAction.toPerm a⁻¹).toEmbedding))).supp =
      (u (op K)).supp

variable {Γ : SimpleGraph G} {t : G}
variable {w u z : SectionOf Γ}

omit [Group G] in
lemma sameComp {K : Set G} {C D : Γ.ComponentCompl K} {v : G}
    (hv : v ∈ C) (hv' : v ∈ D) : C = D :=
  hv.choose_spec.symm.trans hv'.choose_spec

omit [Group G] in
lemma constComp {K : Set G} {A : Type} (f : G → A)
    (h : ∀ x y : G, x ∉ K → y ∉ K → Γ.Adj x y → f x = f y)
    {C : Γ.ComponentCompl K} {x y : G} (hx : x ∈ C) (hy : y ∈ C) : f x = f y := by
  let F : Γ.ComponentCompl K → A :=
    ComponentCompl.lift (fun {v} _ => f v) (fun {v w} => h v w)
  exact congrArg F (hx.choose_spec.trans hy.choose_spec.symm)

lemma quietOfAdj {A : Type} (ha : Invariant Γ) (hc : Γ.Connected) (f : G → A)
    (h : ∀ᶠ x in cofinite, ∀ y, Γ.Adj x y → f x = f y) : Quiet f := by
  intro s
  have move (u v : G) (a : Γ.Adj u v) : ∀ᶠ x in cofinite, f (x * u) = f (x * v) := by
    filter_upwards [(mul_left_injective u).tendsto_cofinite.eventually h] with x hx
    exact hx (x * v) ((ha _ _ _).mpr a)
  have gen (u v : G) (p : Γ.Walk u v) : ∀ᶠ x in cofinite, f (x * v) = f (x * u) := by
    induction p with
    | nil => exact Eventually.of_forall fun _ => rfl
    | cons a _ ih =>
      filter_upwards [move _ _ a, ih] with x hx hx'
      exact hx'.trans hx.symm
  obtain ⟨p⟩ := hc.preconnected 1 s
  simpa using gen 1 s p

lemma labelQuiet (ha : Invariant Γ) (hc : Γ.Connected) (K : Finset G) [Γ.LocallyFinite]
    (f : G → Option (Γ.ComponentCompl K))
    (hf : ∀ (x : G) (hx : x ∉ (K : Set G)), f x = some (Γ.componentComplMk hx)) :
    Quiet f := by
  classical
  apply quietOfAdj ha hc
  filter_upwards [K.eventually_cofinite_notMem,
    (K.biUnion (fun v => Γ.neighborFinset v)).eventually_cofinite_notMem] with x hx hx' y a
  have hy : y ∉ (K : Set G) :=
    fun h => hx' (Finset.mem_biUnion.mpr ⟨y, h, (Γ.mem_neighborFinset y x).mpr a.symm⟩)
  rw [hf x hx, hf y hy, Γ.componentComplMk_eq_of_adj hx hy a]

lemma quietLeft {A : Type} {p : G → A} (hp : Quiet p) (a : G) :
    Quiet (fun x => p (a * x)) := by
  intro s
  filter_upwards [(mul_right_injective a).tendsto_cofinite.eventually (hp s)] with x hx
  exact (congrArg p (mul_assoc a x s).symm).trans hx

lemma allLimits [Γ.LocallyFinite] (ha : Invariant Γ) (hc : Γ.Connected)
    (hi : Function.Injective (fun n : ℤ => t ^ n)) (hj : Joined t) (a : G) :
    ∃ w : SectionOf Γ, w ∈ Γ.end ∧ Tends Γ (fun n => a * t ^ n) w := by
  classical
  have pick (K : Finset G) : ∃ C : Γ.ComponentCompl K,
      ∀ᶠ n : ℤ in cofinite, a * t ^ n ∈ C := by
    let f : G → Option (Γ.ComponentCompl K) :=
      fun x => if h : x ∉ (K : Set G) then some (Γ.componentComplMk h) else none
    have hq := labelQuiet ha hc K f (fun x hx => dif_pos hx)
    obtain ⟨c, H⟩ := hj _ _ (quietLeft hq a)
    have ev := ((mul_right_injective a).comp hi).tendsto_cofinite.eventually
      K.eventually_cofinite_notMem
    change ∀ᶠ n : ℤ in cofinite, a * t ^ n ∉ (K : Set G) at ev
    change ∀ᶠ n : ℤ in cofinite, f (a * t ^ n) = c at H
    obtain ⟨i, hi', hi''⟩ := (ev.and H).exists
    refine ⟨Γ.componentComplMk hi', ?_⟩
    filter_upwards [ev, H] with n hn hn'
    refine ⟨hn, Option.some.inj ?_⟩
    exact (dif_pos hn : f _ = _).symm.trans (hn'.trans (hi''.symm.trans (dif_pos hi')))
  choose C hC using pick
  refine ⟨fun K => C K.unop, ?_, hC⟩
  intro K L e
  change (C K.unop).hom (Finset.coe_subset.mpr (le_of_op_hom e)) = C L.unop
  obtain ⟨n, hn, hn'⟩ := ((hC K.unop).and (hC L.unop)).exists
  exact sameComp (ComponentCompl.subset_hom _ _ hn) hn'

def pull (a : G) (K : Finset G) :=
  K.map (MulAction.toPerm a⁻¹).toEmbedding

lemma mem_pull {a x : G} {K : Finset G} : x ∈ pull a K ↔ a * x ∈ K := by
  change x ∈ K.map _ ↔ _
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change a * (a⁻¹ * y) ∈ K
    simpa using hy
  · intro h
    exact ⟨_, h, inv_mul_cancel_left a x⟩

lemma pull_mul (a b : G) (K : Finset G) : pull (a * b) K = pull b (pull a K) := by
  ext x
  simp only [mem_pull, mul_assoc]

lemma moves_mul {a b : G} (h : Moves a u z) (h' : Moves b w u) : Moves (a * b) w z := by
  intro K
  change (fun v => a * b * v) '' (w (op (pull (a * b) K))).supp = _
  rw [pull_mul, ← h K]
  change _ = (fun v => a * v) '' (u (op (pull a K))).supp
  rw [← h' (pull a K), Set.image_image]
  simp only [mul_assoc, pull]

lemma moves_pow {a : G} (h : Moves a w w) (n : ℕ) : Moves (a ^ n) w w := by
  induction n with
  | zero =>
    intro K
    have H : pull (a ^ (0 : ℕ)) K = K := by ext; simp [mem_pull]
    change (fun v => a ^ (0 : ℕ) * v) '' (w (op (pull _ K))).supp = _
    rw [H]
    simp
  | succ n ih =>
    rw [pow_succ]
    exact moves_mul ih h

lemma sameOnComp (ha : Invariant Γ) {a : G} {K : Finset G}
    {C : Γ.ComponentCompl (pull a K)} {D : Γ.ComponentCompl K}
    {x : G} (hx : x ∈ C) (hx' : a * x ∈ D) :
    (fun v => a * v) '' C.supp = D.supp := by
  have fwd (u v : G) (hu : u ∉ (pull a K : Set G)) (hv : v ∉ (pull a K : Set G))
      (h : Γ.Adj u v) : (a * u ∈ D) = (a * v ∈ D) := by
    have H := (ha a u v).mpr h
    exact propext ⟨fun h1 => ComponentCompl.mem_of_adj _ _ h1 (mt mem_pull.mpr hv) H,
      fun h1 => ComponentCompl.mem_of_adj _ _ h1 (mt mem_pull.mpr hu) H.symm⟩
  have back (u v : G) (hu : u ∉ (K : Set G)) (hv : v ∉ (K : Set G))
      (h : Γ.Adj u v) : (a⁻¹ * u ∈ C) = (a⁻¹ * v ∈ C) := by
    have H := (ha a⁻¹ u v).mpr h
    have U : a⁻¹ * u ∉ pull a K := by rwa [mem_pull, mul_inv_cancel_left]
    have V : a⁻¹ * v ∉ pull a K := by rwa [mem_pull, mul_inv_cancel_left]
    exact propext ⟨fun h1 => ComponentCompl.mem_of_adj _ _ h1 V H,
      fun h1 => ComponentCompl.mem_of_adj _ _ h1 U H.symm⟩
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (constComp (fun q => a * q ∈ D) fwd hx hy).mp hx'
  · intro hv
    refine ⟨a⁻¹ * v, ?_, mul_inv_cancel_left _ _⟩
    apply (constComp (fun q => a⁻¹ * q ∈ C) back hx' hv).mp
    simpa only [inv_mul_cancel_left]

lemma moves_of_tends (ha : Invariant Γ) {a : G} {f : ℤ → G}
    (hw : Tends Γ f w) (hu : Tends Γ (fun i => a * f i) u) : Moves a w u := by
  intro K
  obtain ⟨_, h, h'⟩ := ((hw (pull a K)).and (hu K)).exists
  exact sameOnComp ha h h'

lemma moves_eq {a : G} (h : Moves a w u) (h' : Moves a w z) : u = z := by
  funext K
  exact ComponentCompl.supp_injective ((h K.unop).symm.trans (h' K.unop))

lemma moves_shift (ha : Invariant Γ) (hw : Tends Γ (fun n => t ^ n) w) (i : ℤ) :
    Moves (t ^ i) w w := by
  apply moves_of_tends ha hw
  intro K
  have hinj : Function.Injective (fun n : ℤ => i + n) := add_right_injective i
  filter_upwards [hinj.tendsto_cofinite.eventually (hw K)] with n hn
  simpa only [← zpow_add] using hn


omit [Group G] in
lemma joint (hw : w ∈ Γ.end) (K L : Finset G) :
    ∃ x, x ∈ w (op K) ∧ x ∈ w (op L) := by
  classical
  obtain ⟨x, hx⟩ := (w (op (K ∪ L))).nonempty
  have hh (M : Finset G) (h : M ⊆ K ∪ L) : x ∈ w (op M) := by
    have e : (w (op (K ∪ L))).hom (Finset.coe_subset.mpr h) = w (op M) := hw (opHomOfLE h)
    rw [← e]
    exact ComponentCompl.subset_hom _ _ hx
  exact ⟨x, hh K Finset.subset_union_left, hh L Finset.subset_union_right⟩

lemma rightlim (ha : Invariant Γ) (hc : Γ.Connected)
    (hi : Function.Injective (fun n : ℤ => t ^ n))
    (hw : Tends Γ (fun n => t ^ n) w) (K : Finset G) (s : G) :
    ∀ᶠ n : ℤ in cofinite, t ^ n * s ∈ w (op K) := by
  obtain ⟨p⟩ := (hc.preconnected 1 s).symm
  have H : ∀ᶠ n : ℤ in cofinite, t ^ n * 1 ∈ w (op K) := by simpa using hw K
  generalize (1 : G) = b at p H
  induction p with
  | nil => exact H
  | @cons x y z a p ih =>
    filter_upwards [ih H, ((mul_left_injective x).comp hi).tendsto_cofinite.eventually
      K.eventually_cofinite_notMem] with n hn hn'
    exact ComponentCompl.mem_of_adj _ _ hn hn' ((ha _ _ _).mpr a.symm)

lemma pushComp (ha : Invariant Γ) (hc : Γ.Connected) {K : Finset G} {a : G}
    {C D : Γ.ComponentCompl K} (hne : C ≠ D)
    (h1 : ∀ x ∈ K, a * x ∈ D) (h2 : ∀ x ∈ K, a⁻¹ * x ∈ D) :
    ∀ x ∈ C, a * x ∈ D := by
  have free (x : G) (hx : x ∈ C) : a * x ∉ (K : Set G) := by
    intro hk
    have := h2 (a * x) hk
    rw [inv_mul_cancel_left] at this
    exact hne (sameComp hx this)
  have hK : (K : Set G).Nonempty := by
    by_contra he
    obtain ⟨x, hx⟩ := C.nonempty
    obtain ⟨y, hy⟩ := D.nonempty
    have all (z : G) : z ∈ C := by
      obtain ⟨p⟩ := hc.preconnected z x
      induction p with
      | nil => exact hx
      | cons a _ ih => exact ComponentCompl.mem_of_adj _ _ (ih hx) (fun hk => he ⟨_, hk⟩) a.symm
    exact hne (sameComp (all y) hy)
  obtain ⟨⟨x, y⟩, hx, hy, hxy⟩ := ComponentCompl.exists_adj_boundary_pair hc.preconnected hK C
  have start : a * x ∈ D :=
    ComponentCompl.mem_of_adj _ _ (h1 y hy) (free x hx) ((ha _ _ _).mpr hxy.symm)
  let f : G → Prop := fun v => v ∈ C ∧ a * v ∈ D
  have step (r s : G) (hs : s ∉ (K : Set G)) (h : Γ.Adj r s) (hr : f r) : f s := by
    have hs' : s ∈ C := ComponentCompl.mem_of_adj _ _ hr.1 hs h
    exact ⟨hs', ComponentCompl.mem_of_adj _ _ hr.2 (free _ hs') ((ha _ _ _).mpr h)⟩
  intro v hv
  have E : f x = f v := constComp f
    (fun r s hr hs h => propext ⟨step r s hs h, step s r hr h.symm⟩) hx hv
  exact (show f v from E.mp ⟨hx, start⟩).2

lemma uniqueFixed (ha : Invariant Γ) (hc : Γ.Connected)
    (hi : Function.Injective (fun n : ℤ => t ^ n))
    (hw : Tends Γ (fun n => t ^ n) w)
    (hu : u ∈ Γ.end) {i : ℤ} (hi' : i ≠ 0) (hf : Moves (t ^ i) u u) : u = w := by
  funext L
  let K := L.unop
  change u (op K) = w (op K)
  by_contra hne
  have he : ∀ᶠ j : ℤ in cofinite, ∀ x ∈ K, t ^ j * x ∈ w (op K) :=
    (eventually_all_finset K).mpr (fun x _ => rightlim ha hc hi hw K x)
  have hm : Function.Injective (fun n : ℕ => i * (n : ℤ)) := by
    intro n m h
    exact Int.ofNat_injective (mul_left_cancel₀ hi' h)
  have hm' : Function.Injective (fun n : ℕ => -(i * (n : ℤ))) :=
    neg_injective.comp hm
  obtain ⟨n, hn, hn'⟩ := ((hm.tendsto_cofinite.eventually he).and
    (hm'.tendsto_cofinite.eventually he)).exists
  let b := (t ^ i) ^ n
  have eb : b = t ^ (i * (n : ℤ)) := by rw [zpow_mul, zpow_natCast]
  obtain ⟨x, hx, hx'⟩ := joint hu K (pull b K)
  have hb : b * x ∈ u (op K) := by
    change b * x ∈ (u (op K)).supp
    rw [← moves_pow hf n K]
    exact ⟨x, hx', rfl⟩
  have hb' : b * x ∈ w (op K) := pushComp ha hc hne
    (by rw [eb]; exact hn) (by rw [eb, ← zpow_neg]; exact hn') _ hx
  exact hne (sameComp hb hb')

end Ends450210

namespace Ends450210
namespace Walls

variable {X : Type} {R : X → X → Prop}

def bd (R : X → X → Prop) (p : Set X) : Set (X × X) :=
  {e | R e.1 e.2 ∧ ¬ (e.1 ∈ p ↔ e.2 ∈ p)}

def Tight (R : X → X → Prop) (p : Set X) : Prop :=
  ∀ q, bd R q ⊆ bd R p → bd R q = ∅ ∨ bd R q = bd R p

def Cross (p q : Set X) : Prop :=
  ∃ x y z w : X, x ∈ p ∧ x ∈ q ∧ y ∈ p ∧ y ∉ q ∧ z ∉ p ∧ z ∈ q ∧ w ∉ p ∧ w ∉ q

def Conn (R : X → X → Prop) : Prop :=
  ∀ p : Set X, bd R p = ∅ → ∀ x y, x ∈ p ↔ y ∈ p

variable {p q : Set X}

lemma cross_comm : Cross p q ↔ Cross q p := by unfold Cross; grind
lemma cross_not : Cross pᶜ q ↔ Cross p q := by
  simp only [Cross, Set.mem_compl_iff]
  grind

lemma bd_not (R : X → X → Prop) (p : Set X) : bd R pᶜ = bd R p := by
  ext
  simp only [bd, Set.mem_ofPred_eq, Set.mem_compl_iff]
  tauto

lemma bd_equal (hc : Conn R) (h : bd R p = bd R q) : p = q ∨ p = qᶜ := by
  have he : bd R {x | x ∈ p ↔ x ∈ q} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩
    have e := Set.ext_iff.mp h (x,y)
    simp only [bd, Set.mem_ofPred_eq] at *
    tauto
  by_cases t : ∃ x, x ∈ p ↔ x ∈ q
  · obtain ⟨x,hx⟩ := t
    exact .inl (Set.ext fun y => (hc _ he x y).mp hx)
  · right
    ext x
    simp only [Set.mem_compl_iff]
    push Not at t
    specialize t x
    tauto

def path (R : X → X → Prop) (E : Set (X × X)) (x y : X) :=
  ∃ F : Set (X × X), F.Finite ∧ Disjoint F E ∧
    ∀ q : Set X, x ∈ q → y ∉ q → ∃ e ∈ F, e ∈ bd R q

lemma path_refl (R : X → X → Prop) (E : Set (X × X)) (x : X) : path R E x x :=
  ⟨∅, Set.finite_empty, Set.empty_disjoint _, fun _ h h' => (h' h).elim⟩

lemma path_edge {E : Set (X × X)} {x y z : X} (h : path R E x y)
    {e : X × X} (he : e ∉ E) (hr : R e.1 e.2)
    (hy : e = (y,z) ∨ e = (z,y)) : path R E x z := by
  obtain ⟨F,hF,d,f⟩ := h
  refine ⟨insert e F, hF.insert e, Set.disjoint_left.mpr ?_, ?_⟩
  · intro a ha h'
    rcases ha with rfl | ha
    · contradiction
    · exact Set.disjoint_left.mp d ha h'
  · intro p hx hz
    by_cases hh : y ∈ p
    · refine ⟨e, Set.mem_insert _ _, hr, ?_⟩
      rcases hy with rfl | rfl <;> simp [hh, hz]
    · obtain ⟨a,ha,h'⟩ := f _ hx hh
      exact ⟨a, Set.mem_insert_of_mem _ ha, h'⟩

lemma bd_path (R : X → X → Prop) (E : Set (X × X)) (x : X) :
    bd R {y | path R E x y} ⊆ E := by
  rintro ⟨y,z⟩ ⟨h,hn⟩
  by_contra he
  exact hn ⟨fun hy => path_edge hy he h (.inl rfl), fun hz => path_edge hz he h (.inr rfl)⟩

lemma tight_path (hc : Conn R) (hp : Tight R p) {E : Set (X × X)} (h : E ⊂ bd R p)
    (x y : X) : path R E x y := by
  have s := bd_path R E x
  rcases hp _ (s.trans h.1) with he|he
  · exact (hc _ he x y).mp (path_refl _ _ _)
  · exact (h.2 (he ▸ s)).elim

lemma finite_through_aux (hc : Conn R) (E : Set (X × X)) (x y : X) (n : ℕ) :
    {p : Set X | Tight R p ∧ E ⊆ bd R p ∧ (bd R p).Finite ∧
      (bd R p \ E).ncard ≤ n ∧ x ∈ p ∧ y ∉ p}.Finite := by
  classical
  induction n using Nat.strong_induction_on generalizing E with
  | h n ih =>
    have equal : {p : Set X | bd R p = E}.Finite := by
      by_cases h : ∃ p, bd R p = E
      · obtain ⟨p,hp⟩ := h
        exact (Set.finite_singleton pᶜ |>.insert p).subset fun q hq =>
          by simpa using (bd_equal hc ((show bd R q = E from hq).trans hp.symm))
      · exact Set.finite_empty.subset fun p hp => (h ⟨p,hp⟩).elim
    by_cases h : path R E x y
    · obtain ⟨F,hF,d,f⟩ := h
      let U := fun e => {p : Set X | Tight R p ∧ insert e E ⊆ bd R p ∧ (bd R p).Finite ∧
        (bd R p \ insert e E).ncard < n ∧ x ∈ p ∧ y ∉ p}
      have hU (e : X × X) : (U e).Finite := by
        cases n with
        | zero =>
          apply Set.finite_empty.subset
          rintro p ⟨_,_,_,h,_⟩
          exact (Nat.not_lt_zero _ h).elim
        | succ m =>
          exact (ih m (Nat.lt_succ_self _) (insert e E)).subset
            fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,Nat.le_of_lt_succ hp.2.2.2.1,hp.2.2.2.2⟩
      apply (hF.biUnion (fun e _ => hU e)).subset
      rintro p ⟨hp,hs,hb,hn,hx,hy⟩
      obtain ⟨e,he,he'⟩ := f p hx hy
      have hn' : e ∉ E := Set.disjoint_left.mp d he
      have lt : bd R p \ insert e E ⊂ bd R p \ E := by
        refine ⟨Set.sdiff_subset_sdiff_right (Set.subset_insert _ _), ?_⟩
        exact fun h' => (h' ⟨he',hn'⟩).2 (Set.mem_insert _ _)
      exact Set.mem_iUnion₂.mpr ⟨e,he,hp,Set.insert_subset he' hs,hb,
        lt_of_lt_of_le (Set.ncard_lt_ncard lt (hb.subset fun _ h => h.1)) hn,hx,hy⟩
    · apply equal.subset
      rintro p ⟨hp,hs,_⟩
      exact Set.Subset.antisymm (Classical.byContradiction fun hn =>
        h (tight_path hc hp ⟨hs,hn⟩ x y)) hs

lemma finite_through (hc : Conn R) (x y : X) (n : ℕ) :
    {p : Set X | Tight R p ∧ (bd R p).Finite ∧ (bd R p).ncard ≤ n ∧ x ∈ p ∧ y ∉ p}.Finite := by
  simpa using finite_through_aux hc ∅ x y n

lemma split_bd (hc : Conn R) (hp : Tight R p) (h : Cross p q) :
    ∃ e ∈ bd R q, ∃ f ∈ bd R q, e.1 ∈ p ∧ f.1 ∉ p := by
  obtain ⟨x,y,z,w,hx,hx',hy,hy',hz,hz',hw,hw'⟩ := h
  have aux (u : Set X) (ht : Tight R u) (a b : X) (ha : a ∈ u) (hb : b ∈ u)
      (ha' : a ∈ q) (hb' : b ∉ q) : ∃ e ∈ bd R q, e.1 ∈ u := by
    by_contra! hn
    have sub : bd R (u ∩ q) ⊆ bd R u := by
      rintro ⟨v,s⟩ h
      have h' := hn (v,s)
      simp only [bd, Set.mem_ofPred_eq, Set.mem_inter_iff] at *
      tauto
    rcases ht _ sub with e | e
    · exact hb' (((hc _ e a b).mp ⟨ha,ha'⟩).2)
    · rcases bd_equal hc e with e|e
      · exact hb' ((show b ∈ u ∩ q by rw [e]; exact hb).2)
      · exact (show a ∈ uᶜ by rw [← e]; exact ⟨ha,ha'⟩) ha
  have ht : Tight R pᶜ := by unfold Tight; rw [bd_not]; exact hp
  obtain ⟨e,he,he'⟩ := aux p hp x y hx hy hx' hy'
  obtain ⟨f,hf,hf'⟩ := aux pᶜ ht z w hz hw hz' hw'
  exact ⟨e,he,f,hf,he',hf'⟩

lemma finite_cross (hc : Conn R) (hq : (bd R q).Finite) (n : ℕ) :
    {p : Set X | Tight R p ∧ (bd R p).Finite ∧ (bd R p).ncard ≤ n ∧ Cross p q}.Finite := by
  apply (hq.biUnion fun e _ => hq.biUnion fun f _ => finite_through hc e.1 f.1 n).subset
  rintro p ⟨hp,hf,hn,h⟩
  obtain ⟨a,ha,b,hb,h1,h2⟩ := split_bd hc hp h
  exact Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨b,hb,hp,hf,hn,h1,h2⟩⟩

end Walls
end Ends450210

-- BEGIN NEW

namespace Ends450210
section Necessity
open OMA.S_mo_450210
open CategoryTheory Filter Opposite SimpleGraph

variable {G V : Type} [Group G] [MulAction G V] {Γ : SimpleGraph V}

omit [Group G] [MulAction G V] in
lemma necSame {K : Set V} {C D : Γ.ComponentCompl K} {v : V}
    (hv : v ∈ C) (hv' : v ∈ D) : C = D :=
  hv.choose_spec.symm.trans hv'.choose_spec

omit [Group G] [MulAction G V] in
lemma necConst {K : Set V} {A : Type} (f : V → A)
    (h : ∀ x y : V, x ∉ K → y ∉ K → Γ.Adj x y → f x = f y)
    {C : Γ.ComponentCompl K} {x y : V} (hx : x ∈ C) (hy : y ∈ C) : f x = f y := by
  let F : Γ.ComponentCompl K → A :=
    ComponentCompl.lift (fun {v} _ => f v) (fun {v w} => h v w)
  exact congrArg F (hx.choose_spec.trans hy.choose_spec.symm)

lemma necInj (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (v : V) :
    Function.Injective (fun g : G => g • v) := by
  intro g h e
  have : (h⁻¹ * g) • v = v := by
    rw [mul_smul]
    exact inv_smul_eq_iff.mpr e
  exact (inv_mul_eq_one.mp (hfree _ _ this)).symm

lemma necSection (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) :
    ∃ σ : V → G, ∀ (g : G) (v : V), σ (g • v) = g * σ v := by
  classical
  let r : V → V := fun v => (Quotient.mk (MulAction.orbitRel G V) v).out
  have hr : ∀ v, ∃ g : G, g • r v = v := by
    intro v
    have h1 : MulAction.orbitRel G V v (r v) :=
      Setoid.symm' _ (Quotient.mk_out (s := MulAction.orbitRel G V) v)
    exact MulAction.orbitRel_apply.mp h1
  have hr' : ∀ (g : G) (v : V), r (g • v) = r v := by
    intro g v
    exact congrArg Quotient.out (Quotient.sound (s := MulAction.orbitRel G V) ⟨g, rfl⟩)
  choose σ hσ using hr
  refine ⟨σ, fun g v => necInj hfree (r v) ?_⟩
  have e1 := hσ (g • v)
  rw [hr'] at e1
  change σ (g • v) • r v = (g * σ v) • r v
  rw [e1, mul_smul, hσ v]

lemma necPairs
    (hE : ∃ E : Finset (Sym2 V), ↑E ⊆ Γ.edgeSet ∧
      ∀ e ∈ Γ.edgeSet, ∃ g : G, ∃ e₀ ∈ E, e = Sym2.map (fun v => g • v) e₀) :
    ∃ D : Set (V × V), D.Finite ∧ ∀ u v, Γ.Adj u v →
      ∃ g : G, ∃ d ∈ D, u = g • d.1 ∧ v = g • d.2 := by
  classical
  obtain ⟨E, -, hE⟩ := hE
  have hp : ∀ e : Sym2 V, ∃ a b, e = s(a, b) := fun e =>
    Sym2.ind (f := fun e => ∃ a b, e = s(a, b)) (fun a b => ⟨a, b, rfl⟩) e
  choose a b hab using hp
  refine ⟨(fun e => (a e, b e)) '' (E : Set (Sym2 V)) ∪ (fun e => (b e, a e)) '' (E : Set (Sym2 V)),
    (E.finite_toSet.image _).union (E.finite_toSet.image _), ?_⟩
  intro u v h
  obtain ⟨g, e, he, H⟩ := hE s(u, v) h
  have H' : s(u, v) = s(g • a e, g • b e) :=
    H.trans (congrArg (Sym2.map (fun v => g • v)) (hab e))
  rcases Sym2.eq_iff.mp H' with h1 | h1
  · exact ⟨g, _, .inl ⟨e, he, rfl⟩, h1⟩
  · exact ⟨g, _, .inr ⟨e, he, rfl⟩, h1⟩

lemma necFG (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hD : ∃ D : Set (V × V), D.Finite ∧ ∀ u v, Γ.Adj u v →
      ∃ g : G, ∃ d ∈ D, u = g • d.1 ∧ v = g • d.2)
    (hc : Γ.Connected) : Group.FG G := by
  obtain ⟨σ, hσ⟩ := necSection (G := G) hfree
  obtain ⟨D, hDf, hD⟩ := hD
  let S : Set G := (fun d : V × V => (σ d.1)⁻¹ * σ d.2) '' D
  let H := Subgroup.closure S
  have step : ∀ u v, Γ.Adj u v → (σ u)⁻¹ * σ v ∈ H := by
    intro u v h
    obtain ⟨g, d, hd, rfl, rfl⟩ := hD u v h
    rw [hσ, hσ, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact Subgroup.subset_closure ⟨d, hd, rfl⟩
  have all : ∀ u v, (σ u)⁻¹ * σ v ∈ H := by
    intro u v
    obtain ⟨p⟩ := hc.preconnected u v
    induction p with
    | nil => rw [inv_mul_cancel]; exact H.one_mem
    | cons a _ ih =>
      have := H.mul_mem (step _ _ a) ih
      rwa [mul_assoc, mul_inv_cancel_left] at this
  obtain ⟨v⟩ := hc.nonempty
  have h1 : ∀ x, (σ v)⁻¹ * x ∈ H := fun x => by
    have := all v ((x * (σ v)⁻¹) • v)
    rwa [hσ, inv_mul_cancel_right] at this
  have h2 : (σ v)⁻¹ ∈ H := by simpa using h1 1
  have top : ∀ x : G, x ∈ H := fun x => (H.mul_mem_cancel_left h2).mp (h1 x)
  exact Group.fg_iff.mpr ⟨S, (Subgroup.eq_top_iff' _).mpr top, hDf.image _⟩

lemma necLabel
    (hD : ∃ D : Set (V × V), D.Finite ∧ ∀ u v, Γ.Adj u v →
      ∃ g : G, ∃ d ∈ D, u = g • d.1 ∧ v = g • d.2)
    {σ : V → G} (hσ : ∀ (g : G) (v : V), σ (g • v) = g * σ v)
    {A : Type} {p : G → A} (hp : Quiet p) :
    ∃ K : Finset V, ∀ u v, u ∉ (K : Set V) → v ∉ (K : Set V) → Γ.Adj u v →
      p (σ u) = p (σ v) := by
  classical
  obtain ⟨D, hDf, hD⟩ := hD
  have bad : ∀ d : V × V, {g : G | ¬ p (g * σ d.1) = p (g * σ d.2)}.Finite := by
    intro d
    have h := (mul_left_injective (σ d.1)).tendsto_cofinite.eventually (hp ((σ d.1)⁻¹ * σ d.2))
    have h2 : ∀ᶠ g in cofinite, p (g * σ d.1) = p (g * σ d.2) := by
      filter_upwards [h] with g hg
      rw [mul_assoc, mul_inv_cancel_left] at hg
      exact hg.symm
    exact eventually_cofinite.mp h2
  have fin : (⋃ d ∈ D, (fun g : G => g • d.1) ''
      {g : G | ¬ p (g * σ d.1) = p (g * σ d.2)}).Finite :=
    hDf.biUnion (fun d _ => (bad d).image _)
  refine ⟨fin.toFinset, fun u v hu _ h => ?_⟩
  obtain ⟨g, d, hd, rfl, rfl⟩ := hD u v h
  by_contra hne
  apply hu
  rw [Set.Finite.coe_toFinset]
  rw [hσ, hσ] at hne
  exact Set.mem_biUnion hd ⟨g, hne, rfl⟩

lemma necMove (hinv : ∀ (g : G) (u v : V), Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (hc : Γ.Connected)
    {A : Type} (L : V → A) (K : Finset V)
    (hL : ∀ u v, u ∉ (K : Set V) → v ∉ (K : Set V) → Γ.Adj u v → L u = L v) (u v : V) :
    ∀ᶠ g : G in cofinite, L (g • u) = L (g • v) := by
  have off (x : V) : ∀ᶠ g : G in cofinite, g • x ∉ (K : Set V) :=
    (necInj hfree x).tendsto_cofinite.eventually K.eventually_cofinite_notMem
  obtain ⟨p⟩ := hc.preconnected u v
  induction p with
  | nil => exact Eventually.of_forall fun _ => rfl
  | @cons x y z a _ ih =>
    filter_upwards [off x, off y, ih] with g h1 h2 h3
    exact (hL _ _ h1 h2 ((hinv _ _ _).mpr a)).trans h3

lemma necMemPull {a : G} {x : V} {K : Finset V} :
    x ∈ K.map (MulAction.toPerm a⁻¹).toEmbedding ↔ a • x ∈ K := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change a • a⁻¹ • y ∈ K
    rwa [smul_inv_smul]
  · intro h
    exact ⟨_, h, inv_smul_smul a x⟩

lemma necSameOn (hinv : ∀ (g : G) (u v : V), Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v)
    {a : G} {K : Finset V}
    {C : Γ.ComponentCompl ((K.map (MulAction.toPerm a⁻¹).toEmbedding : Finset V) : Set V)}
    {D : Γ.ComponentCompl (K : Set V)} {x : V} (hx : x ∈ C) (hx' : a • x ∈ D) :
    (fun v => a • v) '' C.supp = D.supp := by
  have fwd (u v : V) (hu : u ∉ ((K.map (MulAction.toPerm a⁻¹).toEmbedding : Finset V) : Set V))
      (hv : v ∉ ((K.map (MulAction.toPerm a⁻¹).toEmbedding : Finset V) : Set V))
      (h : Γ.Adj u v) : (a • u ∈ D) = (a • v ∈ D) := by
    have H := (hinv a u v).mpr h
    exact propext ⟨fun h1 => ComponentCompl.mem_of_adj _ _ h1 (mt necMemPull.mpr hv) H,
      fun h1 => ComponentCompl.mem_of_adj _ _ h1 (mt necMemPull.mpr hu) H.symm⟩
  have back (u v : V) (hu : u ∉ (K : Set V)) (hv : v ∉ (K : Set V))
      (h : Γ.Adj u v) : (a⁻¹ • u ∈ C) = (a⁻¹ • v ∈ C) := by
    have H := (hinv a⁻¹ u v).mpr h
    have U : a⁻¹ • u ∉ K.map (MulAction.toPerm a⁻¹).toEmbedding := by
      rwa [necMemPull, smul_inv_smul]
    have W : a⁻¹ • v ∉ K.map (MulAction.toPerm a⁻¹).toEmbedding := by
      rwa [necMemPull, smul_inv_smul]
    exact propext ⟨fun h1 => ComponentCompl.mem_of_adj _ _ h1 W H,
      fun h1 => ComponentCompl.mem_of_adj _ _ h1 U H.symm⟩
  ext v
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (necConst (fun q => a • q ∈ D) fwd hx hy).mp hx'
  · intro hv
    refine ⟨a⁻¹ • v, ?_, smul_inv_smul _ _⟩
    apply (necConst (fun q => a⁻¹ • q ∈ C) back hx' hv).mp
    simpa only [inv_smul_smul]

lemma necTail (hinv : ∀ (g : G) (u v : V), Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (hc : Γ.Connected)
    {a : G} (ha : ¬ IsOfFinOrder a) (v : V)
    (ω : (K : (Finset V)ᵒᵖ) → Γ.ComponentCompl K.unop)
    (hpar : ∀ η ∈ Γ.end, FixesEnd Γ a η → η = ω) (K : Finset V) :
    ∀ᶠ n : ℕ in atTop, a ^ n • v ∈ ω (op K) := by
  classical
  have inj : Function.Injective (fun n : ℕ => a ^ n) := injective_pow_iff_not_isOfFinOrder.mpr ha
  have off (K : Finset V) : ∀ᶠ n : ℕ in atTop, a ^ n • v ∉ (K : Set V) := by
    rw [← Nat.cofinite_eq_atTop]
    exact ((necInj hfree v).comp inj).tendsto_cofinite.eventually K.eventually_cofinite_notMem
  have pick (K : Finset V) : ∃ C : Γ.ComponentCompl (K : Set V),
      ∀ᶠ n : ℕ in atTop, a ^ n • v ∈ C := by
    let f : V → Option (Γ.ComponentCompl (K : Set V)) :=
      fun x => if h : x ∉ (K : Set V) then some (Γ.componentComplMk h) else none
    have fpos (x : V) (hx : x ∉ (K : Set V)) : f x = some (Γ.componentComplMk hx) := dif_pos hx
    have h1 := necMove hinv hfree hc f K (fun x y hx hy h => by
      rw [fpos x hx, fpos y hy, Γ.componentComplMk_eq_of_adj hx hy h]) v (a • v)
    have h2 : ∀ᶠ n : ℕ in atTop, f (a ^ n • v) = f (a ^ (n + 1) • v) := by
      rw [← Nat.cofinite_eq_atTop]
      filter_upwards [inj.tendsto_cofinite.eventually h1] with n hn
      rw [pow_succ, mul_smul]
      exact hn
    obtain ⟨N, hN⟩ := eventually_atTop.mp (h2.and (off K))
    have h3 : ∀ n, N ≤ n → f (a ^ n • v) = f (a ^ N • v) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih => exact (hN n hn).1.symm.trans ih
    refine ⟨Γ.componentComplMk (hN N le_rfl).2,
      eventually_atTop.mpr ⟨N, fun n hn => ⟨(hN n hn).2, ?_⟩⟩⟩
    have h4 := h3 n hn
    rw [fpos _ (hN n hn).2, fpos _ (hN N le_rfl).2] at h4
    exact Option.some.inj h4
  choose C hC using pick
  have key : (fun K : (Finset V)ᵒᵖ => C K.unop) = ω := by
    apply hpar
    · intro K L e
      change (C K.unop).hom (Finset.coe_subset.mpr (le_of_op_hom e)) = C L.unop
      obtain ⟨n, hn, hn'⟩ := ((hC K.unop).and (hC L.unop)).exists
      exact necSame (ComponentCompl.subset_hom _ _ hn) hn'
    · intro K
      obtain ⟨n, hn, hn'⟩ := ((hC (K.map (MulAction.toPerm a⁻¹).toEmbedding)).and
        ((tendsto_add_atTop_nat 1).eventually (hC K))).exists
      rw [pow_succ', mul_smul] at hn'
      exact necSameOn hinv hn hn'
  rw [← key]
  exact hC K

lemma necBoth {t : G} {P : G → Prop} (h1 : ∀ᶠ n : ℕ in atTop, P (t ^ n))
    (h2 : ∀ᶠ n : ℕ in atTop, P (t⁻¹ ^ n)) : ∀ᶠ n : ℤ in cofinite, P (t ^ n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  obtain ⟨M, hM⟩ := eventually_atTop.mp h2
  rw [Int.cofinite_eq, eventually_sup]
  constructor
  · refine eventually_atBot.mpr ⟨-(M : ℤ), fun n hn => ?_⟩
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -n by omega)
    have h := hM k (by omega)
    have e : n = -(k : ℤ) := by omega
    rw [e, zpow_neg, ← inv_zpow, zpow_natCast]
    exact h
  · refine eventually_atTop.mpr ⟨(N : ℤ), fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ n by omega)
    rw [zpow_natCast]
    exact hN k (by omega)

lemma necLin (h : ℤ → ℤ) (c : ℤ) (H : ∀ n, h (n + 1) = h n + c) (n : ℤ) :
    h n = h 0 + n * c := by
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih => rw [H, ih]; ring
  | pred i ih =>
    have := H (-(i : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    linear_combination -this

lemma necShift (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hedge : ∀ (g : G) (u v : V), Γ.Adj u v → g • u = v → g • v = u → g = 1)
    {f : ℤ → V} (hf : Function.Injective f) (hadj : ∀ n : ℤ, Γ.Adj (f n) (f (n + 1)))
    {g : G} (hg : g ∈ lineStab (G := G) f) : ∃ a : ℤ, ∀ n, g • f n = f (n + a) := by
  have h1 : ∀ n, ∃ m, (g • f n = f m ∧ g • f (n + 1) = f (m + 1)) ∨
      (g • f n = f (m + 1) ∧ g • f (n + 1) = f m) := by
    intro n
    have hg' : Sym2.map (fun v => g • v) '' lineEdges f = lineEdges f := hg
    have hm : Sym2.map (fun v => g • v) s(f n, f (n + 1)) ∈ lineEdges f := by
      rw [← hg']
      exact ⟨_, ⟨n, rfl⟩, rfl⟩
    obtain ⟨m, hm⟩ := hm
    have hm' : s(f m, f (m + 1)) = s(g • f n, g • f (n + 1)) := hm
    rcases Sym2.eq_iff.mp hm' with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact ⟨m, .inl ⟨h.symm, h'.symm⟩⟩
    · exact ⟨m, .inr ⟨h'.symm, h.symm⟩⟩
  have h2 : ∀ n, ∃ m, g • f n = f m := by
    intro n
    obtain ⟨m, h | h⟩ := h1 n
    · exact ⟨m, h.1⟩
    · exact ⟨m + 1, h.1⟩
  choose h hh using h2
  have step : ∀ n, h (n + 1) = h n + 1 ∨ h (n + 1) = h n - 1 := by
    intro n
    obtain ⟨m, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := h1 n
    · have a1 := hf ((hh n).symm.trans e1)
      have a2 := hf ((hh (n + 1)).symm.trans e2)
      left; omega
    · have a1 := hf ((hh n).symm.trans e1)
      have a2 := hf ((hh (n + 1)).symm.trans e2)
      right; omega
  have inj : ∀ n m, h n = h m → n = m := by
    intro n m e
    apply hf
    apply MulAction.injective g
    change g • f n = g • f m
    rw [hh, hh, e]
  have step2 : ∀ n, h (n + 1 + 1) - h (n + 1) = h (n + 1) - h n := by
    intro n
    have a := step n
    have b := step (n + 1)
    have c := inj (n + 1 + 1) n
    by_contra hne
    have := c (by omega)
    omega
  have diff : ∀ n, h (n + 1) - h n = h 1 - h 0 := by
    intro n
    have := necLin (fun n => h (n + 1) - h n) 0 (fun n => by simpa using step2 n) n
    simpa using this
  have lin := necLin h (h 1 - h 0) (fun n => by linarith [diff n])
  have s0 := step 0
  rw [zero_add] at s0
  rcases s0 with s0 | s0
  · refine ⟨h 0, fun n => ?_⟩
    rw [hh, lin n, s0]
    congr 1
    ring
  · have lin' : ∀ n, h n = h 0 - n := fun n => by rw [lin n, s0]; ring
    have g1 : g = 1 := by
      rcases Int.even_or_odd' (h 0) with ⟨b, hb | hb⟩
      · apply hfree g (f b)
        rw [hh, lin' b]
        congr 1
        omega
      · apply hedge g (f b) (f (b + 1)) (hadj b)
        · rw [hh, lin' b]
          congr 1
          omega
        · rw [hh, lin' (b + 1)]
          congr 1
          omega
    exact ⟨0, fun n => by rw [g1, one_smul, add_zero]⟩

lemma necShiftMem {f : ℤ → V} {g : G} {a : ℤ} (h : ∀ n, g • f n = f (n + a)) :
    g ∈ lineStab (G := G) f := by
  change Sym2.map (fun v => g • v) '' lineEdges f = lineEdges f
  ext e
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
    refine ⟨n + a, ?_⟩
    change s(f (n + a), f (n + a + 1)) = s(g • f n, g • f (n + 1))
    rw [h, h, show n + 1 + a = n + a + 1 by ring]
  · rintro ⟨n, rfl⟩
    refine ⟨s(f (n - a), f (n - a + 1)), ⟨n - a, rfl⟩, ?_⟩
    change s(g • f (n - a), g • f (n - a + 1)) = s(f n, f (n + 1))
    rw [h, h, show n - a + a = n by ring, show n - a + 1 + a = n + 1 by ring]

lemma necLine (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hedge : ∀ (g : G) (u v : V), Γ.Adj u v → g • u = v → g • v = u → g = 1)
    {f : ℤ → V} (hf : Function.Injective f) (hadj : ∀ n : ℤ, Γ.Adj (f n) (f (n + 1)))
    (hex : ∃ g : G, ¬ IsOfFinOrder g ∧ g ∈ lineStab (G := G) f) :
    ∃ t : G, ¬ IsOfFinOrder t ∧ ∀ g, g ∈ lineStab (G := G) f ↔ g ∈ Subgroup.zpowers t := by
  let A : AddSubgroup ℤ :=
    { carrier := {a | ∃ g : G, ∀ n, g • f n = f (n + a)}
      zero_mem' := ⟨1, fun n => by rw [one_smul, add_zero]⟩
      add_mem' := by
        rintro a b ⟨g, hg⟩ ⟨k, hk⟩
        exact ⟨k * g, fun n => by rw [mul_smul, hg, hk, add_assoc]⟩
      neg_mem' := by
        rintro a ⟨g, hg⟩
        exact ⟨g⁻¹, fun n => by rw [inv_smul_eq_iff, hg, neg_add_cancel_right]⟩ }
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic A
  have hdA : d ∈ A := by
    rw [hd]
    exact AddSubgroup.subset_closure rfl
  obtain ⟨t, ht⟩ := hdA
  have ht' : ∀ n, t⁻¹ • f n = f (n - d) := fun n => by
    rw [inv_smul_eq_iff, ht, sub_add_cancel]
  have tp : ∀ k n : ℤ, t ^ k • f n = f (n + k * d) := by
    intro k
    induction k using Int.induction_on with
    | zero => intro n; simp
    | succ i ih =>
      intro n
      rw [zpow_add_one, mul_smul, ht, ih]
      congr 1
      ring
    | pred i ih =>
      intro n
      rw [zpow_sub_one, mul_smul, ht', ih]
      congr 1
      ring
  have fwd : ∀ g, g ∈ lineStab (G := G) f → g ∈ Subgroup.zpowers t := by
    intro g hg
    obtain ⟨a, ha⟩ := necShift hfree hedge hf hadj hg
    have haA : a ∈ A := ⟨g, ha⟩
    rw [hd, AddSubgroup.mem_closure_singleton] at haA
    obtain ⟨k, hk⟩ := haA
    refine ⟨k, necInj hfree (f 0) ?_⟩
    change t ^ k • f 0 = g • f 0
    rw [tp, ha, ← hk, smul_eq_mul]
  refine ⟨t, fun hfin => ?_, fun g => ⟨fwd g, ?_⟩⟩
  · obtain ⟨g, hgi, hg⟩ := hex
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (fwd g hg)
    exact hgi hfin.zpow
  · intro hg
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    exact necShiftMem (tp k)

lemma necJoined
    (hD : ∃ D : Set (V × V), D.Finite ∧ ∀ u v, Γ.Adj u v →
      ∃ g : G, ∃ d ∈ D, u = g • d.1 ∧ v = g • d.2)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (hc : Γ.Connected) {t : G}
    {ω : (K : (Finset V)ᵒᵖ) → Γ.ComponentCompl K.unop}
    (lim : ∀ (v : V) (K : Finset V), ∀ᶠ n : ℤ in cofinite, t ^ n • v ∈ ω (op K)) :
    Joined t := by
  intro A p hp
  obtain ⟨σ, hσ⟩ := necSection (G := G) hfree
  obtain ⟨K, hK⟩ := necLabel hD hσ hp
  obtain ⟨v⟩ := hc.nonempty
  have h0 : σ ((σ v)⁻¹ • v) = 1 := by rw [hσ, inv_mul_cancel]
  have hp' : ∀ g : G, p (σ (g • (σ v)⁻¹ • v)) = p g := fun g => by rw [hσ, h0, mul_one]
  have ev := lim ((σ v)⁻¹ • v) K
  obtain ⟨m, hm⟩ := ev.exists
  refine ⟨p (t ^ m), ?_⟩
  filter_upwards [ev] with n hn
  exact (hp' _).symm.trans ((necConst (fun x => p (σ x)) hK hn hm).trans (hp' _))

lemma necApart (hinv : ∀ (g : G) (u v : V), Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1) (hc : Γ.Connected) {t : G}
    {ω : (K : (Finset V)ᵒᵖ) → Γ.ComponentCompl K.unop}
    (hfix : ∀ g : G, FixesEnd Γ g ω → g ∈ Subgroup.zpowers t)
    (lim : ∀ (v : V) (K : Finset V), ∀ᶠ n : ℤ in cofinite, t ^ n • v ∈ ω (op K)) :
    Apart t := by
  intro g hg
  have hnf : ¬ FixesEnd Γ g ω := fun h => hg (hfix g h)
  obtain ⟨K, hK⟩ := not_forall.mp hnf
  obtain ⟨v⟩ := hc.nonempty
  have sep : ∀ x, x ∈ ω (op (K.map (MulAction.toPerm g⁻¹).toEmbedding)) → g • x ∉ ω (op K) :=
    fun x hx hx' => hK (necSameOn hinv hx hx')
  let q : G → Prop := fun x => x • v ∈ ω (op K)
  have hq : Quiet q := by
    intro s
    have h := necMove hinv hfree hc (fun x => x ∈ ω (op K)) K
      (fun u v hu hv h => propext ⟨fun h1 => ComponentCompl.mem_of_adj _ _ h1 hv h,
        fun h1 => ComponentCompl.mem_of_adj _ _ h1 hu h.symm⟩) (s • v) v
    filter_upwards [h] with x hx
    change ((x * s) • v ∈ ω (op K)) = (x • v ∈ ω (op K))
    rw [mul_smul]
    exact hx
  let p : G → Prop := fun x => x ∈ Subgroup.zpowers t ∨ (g⁻¹ * x ∉ Subgroup.zpowers t ∧ q x)
  have hpq : ∀ᶠ x in cofinite, p x = q x := by
    have b1 : {n : ℤ | ¬ q (t ^ n)}.Finite := eventually_cofinite.mp (lim v K)
    have b2 : {n : ℤ | ¬ ¬ q (g * t ^ n)}.Finite := by
      refine eventually_cofinite.mp
        ((lim v (K.map (MulAction.toPerm g⁻¹).toEmbedding)).mono fun n hn => ?_)
      change ¬ ((g * t ^ n) • v ∈ ω (op K))
      rw [mul_smul]
      exact sep _ hn
    have fin := (b1.image (fun n => t ^ n)).union (b2.image (fun n => g * t ^ n))
    filter_upwards [fin.compl_mem_cofinite] with x hx
    apply propext
    constructor
    · rintro (h | h)
      · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
        by_contra hh
        exact hx (.inl ⟨n, hh, rfl⟩)
      · exact h.2
    · intro h
      by_cases h1 : x ∈ Subgroup.zpowers t
      · exact .inl h1
      · refine .inr ⟨fun h2 => ?_, h⟩
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h2
        have e : g * t ^ n = x := by rw [hn, mul_inv_cancel_left]
        exact hx (.inr ⟨n, not_not.mpr (by rw [e]; exact h), e⟩)
  refine ⟨p, ?_, fun n => ⟨.inl ⟨n, rfl⟩, ?_⟩⟩
  · intro s
    filter_upwards [hpq, (mul_left_injective s).tendsto_cofinite.eventually hpq, hq s]
      with x h1 h2 h3
    exact h2.trans (h3.trans h1.symm)
  · rintro (h | h)
    · apply hg
      have h1 := mul_mem h (inv_mem (Subgroup.zpow_mem_zpowers t n))
      rwa [mul_inv_cancel_right] at h1
    · apply h.1
      rw [inv_mul_cancel_left]
      exact Subgroup.zpow_mem_zpowers t n

lemma necOutside (hV : ∃ F : Finset V, ∀ v : V, ∃ g : G, ∃ w ∈ F, v = g • w)
    (hinf : Γ.end.Infinite) {t : G}
    {ω : (K : (Finset V)ᵒᵖ) → Γ.ComponentCompl K.unop}
    (lim : ∀ (v : V) (K : Finset V), ∀ᶠ n : ℤ in cofinite, t ^ n • v ∈ ω (op K)) :
    ∃ g : G, g ∉ Subgroup.zpowers t := by
  by_contra hall
  rw [not_exists] at hall
  apply hinf
  refine (Set.finite_singleton ω).subset fun η hη => ?_
  change η = ω
  funext K
  have fin : {v : V | ¬ v ∈ ω K}.Finite := by
    obtain ⟨F, hF⟩ := hV
    refine (F.finite_toSet.biUnion
      (t := fun w => (fun n : ℤ => t ^ n • w) '' {n : ℤ | ¬ t ^ n • w ∈ ω K})
      (fun w _ => (eventually_cofinite.mp (lim w K.unop)).image _)).subset ?_
    intro v hv
    obtain ⟨g, w, hw, rfl⟩ := hF v
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (not_not.mp (hall g))
    exact Set.mem_biUnion hw ⟨n, hv, rfl⟩
  have inf := end_componentCompl_infinite Γ ⟨η, hη⟩ K
  obtain ⟨v, hv, hv'⟩ := (inf.sdiff fin).nonempty
  exact necSame hv (not_not.mp hv')

end Necessity

theorem necessary {G V : Type} [Group G] [MulAction G V] (Γ : SimpleGraph V)
    (hinv : ∀ (g : G) (u v : V), Γ.Adj (g • u) (g • v) ↔ Γ.Adj u v)
    (hfree : ∀ (g : G) (v : V), g • v = v → g = 1)
    (hedge : ∀ (g : G) (u v : V), Γ.Adj u v → g • u = v → g • v = u → g = 1)
    (hV : ∃ F : Finset V, ∀ v : V, ∃ g : G, ∃ w ∈ F, v = g • w)
    (hE : ∃ E : Finset (Sym2 V), ↑E ⊆ Γ.edgeSet ∧
      ∀ e ∈ Γ.edgeSet, ∃ g : G, ∃ e₀ ∈ E, e = Sym2.map (fun v => g • v) e₀)
    (hc : Γ.Connected) (hinf : Γ.end.Infinite)
    (ω : (K : (Finset V)ᵒᵖ) → Γ.ComponentCompl K.unop) (_hω : ω ∈ Γ.end)
    (hpar : ∀ g : G, ¬ IsOfFinOrder g → FixesEnd Γ g ω →
      ∀ η ∈ Γ.end, FixesEnd Γ g η → η = ω)
    (hex : ∃ g : G, ¬ IsOfFinOrder g ∧ FixesEnd Γ g ω)
    (f : ℤ → V) (hf : Function.Injective f) (hadj : ∀ n : ℤ, Γ.Adj (f n) (f (n + 1)))
    (hL : lineStab (G := G) f = endStab Γ ω) :
    ∃ t : G, Model G t := by
  have hmem : ∀ g : G, g ∈ lineStab (G := G) f ↔ FixesEnd Γ g ω := fun g => by
    rw [hL]
    exact Iff.rfl
  obtain ⟨g₀, hg₀, hg₀'⟩ := hex
  obtain ⟨t, hti, ht⟩ := necLine hfree hedge hf hadj ⟨g₀, hg₀, (hmem g₀).mpr hg₀'⟩
  have hfix : ∀ g : G, FixesEnd Γ g ω ↔ g ∈ Subgroup.zpowers t := fun g =>
    (hmem g).symm.trans (ht g)
  have lim : ∀ (v : V) (K : Finset V), ∀ᶠ n : ℤ in cofinite, t ^ n • v ∈ ω (op K) := by
    intro v K
    have hti' : ¬ IsOfFinOrder t⁻¹ := by rwa [isOfFinOrder_inv_iff]
    apply necBoth (P := fun g => g • v ∈ ω (op K))
    · exact necTail hinv hfree hc hti v ω
        (hpar t hti ((hfix t).mpr (Subgroup.mem_zpowers t))) K
    · exact necTail hinv hfree hc hti' v ω
        (hpar t⁻¹ hti' ((hfix _).mpr (inv_mem (Subgroup.mem_zpowers t)))) K
  have hD := necPairs hE
  exact ⟨t, necFG hfree hD hc, injective_zpow_iff_not_isOfFinOrder.mpr hti,
    necOutside hV hinf lim, necJoined hD hfree hc lim,
    necApart hinv hfree hc (fun g => (hfix g).mp) lim⟩

end Ends450210

-- State: complete. Every lemma above and the theorem necessary are proved.
-- To use: paste everything after the line BEGIN NEW behind base.lean.
-- Order: necSection (equivariant map to the group), necPairs, necFG, necLabel, necMove,
-- necSameOn, necTail, necBoth, necShift, necLine, necJoined, necApart, necOutside, necessary.
-- BEGIN NEW
namespace Ends450210
namespace Walls

section Uncross

variable {X : Type} {R : X → X → Prop} {p q r s : Set X} {a b c d : Ultrafilter X}

lemma count_le {A : Type} {P Q C D : Set A} (hC : C.Finite) (hD : D.Finite)
    (h1 : P ∪ Q ⊆ C ∪ D) (h2 : P ∩ Q ⊆ C ∩ D) :
    P.ncard + Q.ncard ≤ C.ncard + D.ncard := by
  have hP : P.Finite := (hC.union hD).subset (Set.subset_union_left.trans h1)
  have hQ : Q.Finite := (hC.union hD).subset (Set.subset_union_right.trans h1)
  rw [← Set.ncard_union_add_ncard_inter P Q hP hQ, ← Set.ncard_union_add_ncard_inter C D hC hD]
  exact Nat.add_le_add (Set.ncard_le_ncard h1 (hC.union hD))
    (Set.ncard_le_ncard h2 (hC.subset Set.inter_subset_left))

lemma count_lt {A : Type} {P Q C D : Set A} (hC : C.Finite) (hD : D.Finite)
    (h1 : P ∪ Q ⊆ C ∪ D) (h2 : P ∩ Q ⊆ C ∩ D) {e : A} (he : e ∈ C ∪ D) (he' : e ∉ P ∪ Q) :
    P.ncard + Q.ncard < C.ncard + D.ncard := by
  have hP : P.Finite := (hC.union hD).subset (Set.subset_union_left.trans h1)
  have hQ : Q.Finite := (hC.union hD).subset (Set.subset_union_right.trans h1)
  rw [← Set.ncard_union_add_ncard_inter P Q hP hQ, ← Set.ncard_union_add_ncard_inter C D hC hD]
  exact Nat.add_lt_add_of_lt_of_le
    (Set.ncard_lt_ncard ⟨h1, fun h => he' (h he)⟩ (hC.union hD))
    (Set.ncard_le_ncard h2 (hC.subset Set.inter_subset_left))

lemma bd_corner_sub : bd R (p ∩ q) ∪ bd R (p ∪ q) ⊆ bd R p ∪ bd R q := by
  rintro ⟨x,y⟩ h
  simp only [bd, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at *
  tauto

lemma bd_corner_inter : bd R (p ∩ q) ∩ bd R (p ∪ q) ⊆ bd R p ∩ bd R q := by
  rintro ⟨x,y⟩ h
  simp only [bd, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq] at *
  tauto

lemma bd_submod (hp : (bd R p).Finite) (hq : (bd R q).Finite) :
    (bd R (p ∩ q)).ncard + (bd R (p ∪ q)).ncard ≤ (bd R p).ncard + (bd R q).ncard :=
  count_le hp hq bd_corner_sub bd_corner_inter

lemma cross_not' : Cross p qᶜ ↔ Cross p q := by
  rw [cross_comm, cross_not, cross_comm]

lemma nest_iff : ¬ Cross p q ↔ (∀ x, x ∈ p → x ∈ q) ∨ (∀ x, x ∈ q → x ∈ p) ∨
    (∀ x, x ∈ p → x ∉ q) ∨ (∀ x, x ∉ p → x ∈ q) := by
  constructor
  · intro h
    by_contra! hn
    obtain ⟨⟨y,hy,hy'⟩,⟨z,hz,hz'⟩,⟨x,hx,hx'⟩,⟨w,hw,hw'⟩⟩ := hn
    exact h ⟨x,y,z,w,hx,hx',hy,hy',hz',hz,hw,hw'⟩
  · rintro h ⟨x,y,z,w,hx,hx',hy,hy',hz',hz,hw,hw'⟩
    rcases h with h | h | h | h
    · exact hy' (h _ hy)
    · exact hz' (h _ hz)
    · exact h _ hx hx'
    · exact hw' (h _ hw)

lemma nest_corners (c : Cross p q) (h : ¬ Cross s p) (h' : ¬ Cross s q) :
    ¬ Cross s (p ∩ q) ∧ ¬ Cross s (p ∪ q) := by
  obtain ⟨x,y,z,w,hx,hx',hy,hy',hz',hz,hw,hw'⟩ := c
  rw [nest_iff] at *
  rw [nest_iff]
  simp only [Set.mem_inter_iff, Set.mem_union]
  rcases h with h | h | h | h <;> rcases h' with h' | h' | h' | h' <;> grind

lemma nest_one (h : ¬ Cross s p) : ¬ Cross s (p ∩ q) ∨ ¬ Cross s (p ∪ q) := by
  rw [nest_iff] at *
  rw [nest_iff]
  simp only [Set.mem_inter_iff, Set.mem_union]
  rcases h with h | h | h | h <;> grind

lemma cross_corner (c : Cross p q) (h : Cross s (p ∩ q) ∨ Cross s (p ∪ q)) : Cross s p ∨ Cross s q := by
  by_contra! hn
  have := nest_corners c hn.1 hn.2
  tauto

lemma cross_corner_both (h : Cross s (p ∩ q)) (h' : Cross s (p ∪ q)) :
    Cross s p ∧ Cross s q := by
  constructor
  · by_contra hn
    have := nest_one (q := q) hn
    tauto
  · by_contra hn
    have := nest_one (q := p) hn
    rw [Set.inter_comm, Set.union_comm] at this
    tauto

lemma not_cross_inter : ¬ Cross p (p ∩ q) := by
  rintro ⟨x,y,z,w,hx,hx',hy,hy',hz',hz,hw,hw'⟩
  exact hz' hz.1

lemma not_cross_union : ¬ Cross p (p ∪ q) := by
  rintro ⟨x,y,z,w,hx,hx',hy,hy',hz',hz,hw,hw'⟩
  exact hy' (.inl hy)

def Over (T : Set (Set X)) (p : Set X) : Set (Set X) := {s | s ∈ T ∧ Cross s p}

lemma over_not (T : Set (Set X)) (p : Set X) : Over T pᶜ = Over T p := by
  ext s
  simp only [Over, Set.mem_ofPred_eq, cross_not']

lemma over_submod {T : Set (Set X)} (hp : (Over T p).Finite) (hq : (Over T q).Finite)
    (hT : p ∈ T) (h : Cross p q) :
    (Over T (p ∩ q)).ncard + (Over T (p ∪ q)).ncard < (Over T p).ncard + (Over T q).ncard := by
  refine count_lt hp hq ?_ ?_ (e := p) (.inr ⟨hT, h⟩) ?_
  · rintro s (⟨hs,h'⟩ | ⟨hs,h'⟩)
    · exact (cross_corner h (.inl h')).imp (fun h => ⟨hs,h⟩) (fun h => ⟨hs,h⟩)
    · exact (cross_corner h (.inr h')).imp (fun h => ⟨hs,h⟩) (fun h => ⟨hs,h⟩)
  · rintro s ⟨⟨hs,h⟩, ⟨_,h'⟩⟩
    exact ⟨⟨hs, (cross_corner_both h h').1⟩, ⟨hs, (cross_corner_both h h').2⟩⟩
  · rintro (⟨_,h⟩ | ⟨_,h⟩)
    · exact not_cross_inter h
    · exact not_cross_union h

def Sep (a b : Ultrafilter X) (p : Set X) : Prop := ¬ (p ∈ a ↔ p ∈ b)

lemma mem_cap : p ∩ q ∈ a ↔ p ∈ a ∧ q ∈ a := Filter.inter_mem_iff
lemma mem_cup : p ∪ q ∈ a ↔ p ∈ a ∨ q ∈ a := Ultrafilter.union_mem_iff
lemma mem_neg : pᶜ ∈ a ↔ p ∉ a := Ultrafilter.compl_mem_iff_notMem

lemma sep_not : Sep a b pᶜ ↔ Sep a b p := by
  simp only [Sep, mem_neg]
  tauto

def Opt (R : X → X → Prop) (a b : Ultrafilter X) (p : Set X) : Prop :=
  (bd R p).Finite ∧ Sep a b p ∧
    ∀ q, (bd R q).Finite → Sep a b q → (bd R p).ncard ≤ (bd R q).ncard

lemma opt_not (h : Opt R a b p) : Opt R a b pᶜ := by
  refine ⟨?_, sep_not.mpr h.2.1, ?_⟩
  · rw [bd_not]; exact h.1
  · rw [bd_not]; exact h.2.2

lemma opt_size (h : Opt R a b p) (h' : Opt R a b q) : (bd R p).ncard = (bd R q).ncard :=
  le_antisymm (h.2.2 _ h'.1 h'.2.1) (h'.2.2 _ h.1 h.2.1)

lemma opt_exists (hp : (bd R p).Finite) (h : Sep a b p) : ∃ q, Opt R a b q := by
  obtain ⟨m, hm, hm'⟩ := (measure fun q : Set X => (bd R q).ncard).wf.has_min
    {q | (bd R q).Finite ∧ Sep a b q} ⟨p, hp, h⟩
  exact ⟨m, hm.1, hm.2, fun q h1 h2 => not_lt.mp (hm' q ⟨h1, h2⟩)⟩

lemma opt_tight (h : Opt R a b p) : Tight R p := by
  intro q hq
  by_contra! hn
  obtain ⟨h1,h2⟩ := hn
  obtain ⟨hf, hs, hm⟩ := h
  let r : Set X := {x | x ∈ p ↔ x ∈ q}
  have hr : bd R r = bd R p \ bd R q := by
    ext ⟨x,y⟩
    have := @hq (x,y)
    simp only [bd, r, Set.mem_sdiff, Set.mem_ofPred_eq] at *
    tauto
  have lq : (bd R q).ncard < (bd R p).ncard :=
    Set.ncard_lt_ncard (lt_of_le_of_ne hq h2) hf
  have lr : (bd R r).ncard < (bd R p).ncard := by
    rw [hr]
    apply Set.ncard_lt_ncard _ hf
    refine ⟨fun _ h => h.1, fun h => ?_⟩
    obtain ⟨e, he⟩ := h1
    exact (h (hq he)).2 he
  have nq : ¬ Sep a b q := fun h => absurd (hm q (hf.subset hq) h) (not_le.mpr lq)
  have nr : ¬ Sep a b r := fun h =>
    absurd (hm r (hf.subset (hr ▸ fun _ h => h.1)) h) (not_le.mpr lr)
  have key (c : Ultrafilter X) : r ∈ c ↔ (p ∈ c ↔ q ∈ c) := by
    have e : r = (p ∩ q) ∪ (pᶜ ∩ qᶜ) := by
      ext x
      simp only [r, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
      tauto
    rw [e, mem_cup, mem_cap, mem_cap, mem_neg, mem_neg]
    tauto
  unfold Sep at *
  rw [key, key] at nr
  tauto

lemma opt_pair (hp : Opt R a b p) (hq : Opt R c d q) {x y : Set X}
    (hx : (bd R x).Finite) (hy : (bd R y).Finite)
    (h : (bd R x).ncard + (bd R y).ncard ≤ (bd R p).ncard + (bd R q).ncard)
    (sx : Sep a b x) (sy : Sep c d y) : Opt R a b x ∧ Opt R c d y := by
  have h1 := hp.2.2 x hx sx
  have h2 := hq.2.2 y hy sy
  refine ⟨⟨hx, sx, fun z hz hz' => ?_⟩, ⟨hy, sy, fun z hz hz' => ?_⟩⟩
  · have := hp.2.2 z hz hz'
    omega
  · have := hq.2.2 z hz hz'
    omega

lemma bd_corner_fin (hp : (bd R p).Finite) (hq : (bd R q).Finite) :
    (bd R (p ∩ q)).Finite ∧ (bd R (p ∪ q)).Finite :=
  ⟨(hp.union hq).subset (Set.subset_union_left.trans bd_corner_sub),
    (hp.union hq).subset (Set.subset_union_right.trans bd_corner_sub)⟩

lemma opt_cap_cup (hp : Opt R a b p) (hq : Opt R c d q)
    (sx : Sep a b (p ∩ q)) (sy : Sep c d (p ∪ q)) :
    Opt R a b (p ∩ q) ∧ Opt R c d (p ∪ q) :=
  opt_pair hp hq (bd_corner_fin hp.1 hq.1).1 (bd_corner_fin hp.1 hq.1).2
    (bd_submod hp.1 hq.1) sx sy

lemma opt_cup_cap (hp : Opt R a b p) (hq : Opt R c d q)
    (sx : Sep a b (p ∪ q)) (sy : Sep c d (p ∩ q)) :
    Opt R a b (p ∪ q) ∧ Opt R c d (p ∩ q) :=
  opt_pair hp hq (bd_corner_fin hp.1 hq.1).2 (bd_corner_fin hp.1 hq.1).1
    (by rw [add_comm]; exact bd_submod hp.1 hq.1) sx sy

lemma sep_small (hp : Sep a b p) (hr : ¬ Sep a b r) (hr' : Sep c d r) :
    (Sep a b (p ∩ r) ∧ Sep c d (p ∪ r)) ∨ (Sep a b (p ∪ r) ∧ Sep c d (p ∩ r)) ∨
    (Sep a b (p ∩ rᶜ) ∧ Sep c d (p ∪ rᶜ)) ∨ (Sep a b (p ∪ rᶜ) ∧ Sep c d (p ∩ rᶜ)) := by
  simp only [Sep, mem_cap, mem_cup, mem_neg] at *
  grind

lemma sep_cases (hp : Sep a b p) (hq : Sep c d q) :
    (Sep a b (p ∩ q) ∧ Sep c d (p ∪ q)) ∨ (Sep a b (p ∪ q) ∧ Sep c d (p ∩ q)) ∨
    (Sep a b (p ∩ qᶜ) ∧ Sep c d (p ∪ qᶜ)) ∨ (Sep a b (p ∪ qᶜ) ∧ Sep c d (p ∩ qᶜ)) ∨
    (Sep a b (p ∩ q) ∧ Sep a b (p ∪ q) ∧ Sep c d (p ∩ qᶜ) ∧ Sep c d (p ∪ qᶜ)) ∨
    (Sep c d (p ∩ q) ∧ Sep c d (p ∪ q) ∧ Sep a b (p ∩ qᶜ) ∧ Sep a b (p ∪ qᶜ)) := by
  simp only [Sep, mem_cap, mem_cup, mem_neg] at *
  grind (splits := 40)

end Uncross

section Level

variable {X : Type} (R : X → X → Prop) (E : Set (Ultrafilter X))

def Good (N : Set (Set X)) (k : ℕ) (a b : Ultrafilter X) : Set (Set X) :=
  {p | Opt R a b p ∧ (bd R p).ncard = k ∧ ∀ r ∈ N, ¬ Cross r p}

def Pool (N : Set (Set X)) (k : ℕ) : Set (Set X) :=
  {p | ∃ a ∈ E, ∃ b ∈ E, p ∈ Good R N k a b}

def Next (N : Set (Set X)) (k : ℕ) : Set (Set X) :=
  {p | ∃ a ∈ E, ∃ b ∈ E, p ∈ Good R N k a b ∧
    ∀ q ∈ Good R N k a b, (Over (Pool R E N k) p).ncard ≤ (Over (Pool R E N k) q).ncard}

def Fam : ℕ → Set (Set X)
  | 0 => ∅
  | k + 1 => Fam k ∪ Next R E (Fam k) k

variable {R E} {N : Set (Set X)} {k : ℕ} {p q : Set X} {a b c d : Ultrafilter X}

lemma over_fin (hc : Conn R) {T : Set (Set X)}
    (hT : ∀ s ∈ T, Tight R s ∧ (bd R s).Finite ∧ (bd R s).ncard ≤ k) (hp : (bd R p).Finite) :
    (Over T p).Finite :=
  (finite_cross hc hp k).subset fun s hs =>
    ⟨(hT s hs.1).1, (hT s hs.1).2.1, (hT s hs.1).2.2, hs.2⟩

lemma pool_fin (hc : Conn R) (hp : (bd R p).Finite) : (Over (Pool R E N k) p).Finite := by
  apply over_fin (k := k) hc _ hp
  rintro s ⟨a, _, b, _, h, h', _⟩
  exact ⟨opt_tight h, h.1, h'.le⟩

lemma good_not (h : p ∈ Good R N k a b) : pᶜ ∈ Good R N k a b := by
  refine ⟨opt_not h.1, ?_, fun r hr => ?_⟩
  · rw [bd_not]; exact h.2.1
  · rw [cross_not']; exact h.2.2 r hr

lemma good_corner {x : Set X} (hp : p ∈ Good R N k a b) (hq : ∀ r ∈ N, ¬ Cross r q)
    (c : Cross p q) (hx : Opt R a b x) (h : x = p ∩ q ∨ x = p ∪ q) : x ∈ Good R N k a b := by
  refine ⟨hx, (opt_size hx hp.1).trans hp.2.1, fun r hr => ?_⟩
  have := nest_corners c (hp.2.2 r hr) (hq r hr)
  rcases h with rfl | rfl
  · exact this.1
  · exact this.2

lemma next_nested (hc : Conn R) (hp : p ∈ Next R E N k) (hq : q ∈ Next R E N k) :
    ¬ Cross p q := by
  intro h
  obtain ⟨a, ha, b, hb, hp, mp⟩ := hp
  obtain ⟨c, hc', d, hd, hq, mq⟩ := hq
  have h' : Cross p qᶜ := cross_not'.mpr h
  have hq' := good_not hq
  have tp : p ∈ Pool R E N k := ⟨a, ha, b, hb, hp⟩
  have fp := pool_fin (E := E) (N := N) (k := k) hc hp.1.1
  have fq := pool_fin (E := E) (N := N) (k := k) hc hq.1.1
  have i1 := over_submod fp fq tp h
  have i2 := over_submod fp (q := qᶜ) (by rw [over_not]; exact fq) tp h'
  rw [over_not] at i2
  have g1 (u v : Ultrafilter X) (x : Set X) (hx : x = p ∩ q ∨ x = p ∪ q)
      (o : Opt R u v x) (hu : p ∈ Good R N k u v) := good_corner hu hq.2.2 h o hx
  have swap (x : Set X) (hx : x = p ∩ q ∨ x = p ∪ q) (o : Opt R c d x) :
      x ∈ Good R N k c d := by
    refine good_corner hq hp.2.2 (cross_comm.mp h) o ?_
    rwa [Set.inter_comm, Set.union_comm]
  have swap' (x : Set X) (hx : x = p ∩ qᶜ ∨ x = p ∪ qᶜ) (o : Opt R c d x) :
      x ∈ Good R N k c d := by
    refine good_corner hq' hp.2.2 (cross_comm.mp h') o ?_
    rwa [Set.inter_comm, Set.union_comm]
  have keep (x : Set X) (hx : x = p ∩ q ∨ x = p ∪ q) (o : Opt R a b x) :
      x ∈ Good R N k a b := good_corner hp hq.2.2 h o hx
  have keep' (x : Set X) (hx : x = p ∩ qᶜ ∨ x = p ∪ qᶜ) (o : Opt R a b x) :
      x ∈ Good R N k a b := good_corner hp hq'.2.2 h' o hx
  have f1 := bd_corner_fin hp.1.1 hq.1.1
  have f2 := bd_corner_fin hp.1.1 hq'.1.1
  have n1 := bd_submod hp.1.1 hq.1.1
  have n2 := bd_submod hp.1.1 hq'.1.1
  have ep := hp.2.1
  have eq := hq.2.1
  have eq' := hq'.2.1
  rcases sep_cases hp.1.2.1 hq.1.2.1 with s | s | s | s | s | s
  · obtain ⟨o, o'⟩ := opt_cap_cup hp.1 hq.1 s.1 s.2
    have := mp _ (keep _ (.inl rfl) o)
    have := mq _ (swap _ (.inr rfl) o')
    omega
  · obtain ⟨o, o'⟩ := opt_cup_cap hp.1 hq.1 s.1 s.2
    have := mp _ (keep _ (.inr rfl) o)
    have := mq _ (swap _ (.inl rfl) o')
    omega
  · obtain ⟨o, o'⟩ := opt_cap_cup hp.1 hq'.1 s.1 s.2
    have := mp _ (keep' _ (.inl rfl) o)
    have := mq _ (swap' _ (.inr rfl) o')
    omega
  · obtain ⟨o, o'⟩ := opt_cup_cap hp.1 hq'.1 s.1 s.2
    have := mp _ (keep' _ (.inr rfl) o)
    have := mq _ (swap' _ (.inl rfl) o')
    omega
  · obtain ⟨s1, s2, s3, s4⟩ := s
    obtain ⟨o1, o2⟩ := opt_pair hp.1 hp.1 f1.1 f1.2 (by omega) s1 s2
    obtain ⟨o3, o4⟩ := opt_pair hq.1 hq.1 f2.1 f2.2 (by omega) s3 s4
    have := mp _ (keep _ (.inl rfl) o1)
    have := mp _ (keep _ (.inr rfl) o2)
    have := mq _ (swap' _ (.inl rfl) o3)
    have := mq _ (swap' _ (.inr rfl) o4)
    omega
  · obtain ⟨s1, s2, s3, s4⟩ := s
    obtain ⟨o1, o2⟩ := opt_pair hq.1 hq.1 f1.1 f1.2 (by omega) s1 s2
    obtain ⟨o3, o4⟩ := opt_pair hp.1 hp.1 f2.1 f2.2 (by omega) s3 s4
    have := mq _ (swap _ (.inl rfl) o1)
    have := mq _ (swap _ (.inr rfl) o2)
    have := mp _ (keep' _ (.inl rfl) o3)
    have := mp _ (keep' _ (.inr rfl) o4)
    omega

lemma next_not (h : p ∈ Next R E N k) : pᶜ ∈ Next R E N k := by
  obtain ⟨a, ha, b, hb, hp, mp⟩ := h
  refine ⟨a, ha, b, hb, good_not hp, ?_⟩
  rw [over_not]
  exact mp

lemma over_drop {x r : Set X} (hp : (Over N p).Finite) (hN : ∀ s ∈ N, ¬ Cross s r)
    (hr : r ∈ N) (h : Cross r p) (hx : x = p ∩ r ∨ x = p ∪ r) :
    (Over N x).ncard < (Over N p).ncard := by
  have h' := cross_comm.mp h
  apply Set.ncard_lt_ncard _ hp
  refine ⟨?_, fun hh => ?_⟩
  · rintro s ⟨hs, hs'⟩
    refine ⟨hs, ?_⟩
    have : Cross s p ∨ Cross s r := by
      apply cross_corner h'
      rcases hx with rfl | rfl
      · exact .inl hs'
      · exact .inr hs'
    exact this.resolve_right (hN s hs)
  · have := (hh (⟨hr, h⟩ : r ∈ Over N p)).2
    rcases hx with rfl | rfl
    · rw [Set.inter_comm] at this
      exact not_cross_inter this
    · rw [Set.union_comm] at this
      exact not_cross_union this

lemma good_exists (hc : Conn R) (hN : ∀ s ∈ N, ∀ r ∈ N, ¬ Cross s r)
    (hN' : ∀ r ∈ N, (bd R r).ncard < k ∧ ∃ c d, Opt R c d r)
    (hp : Opt R a b p) (hk : (bd R p).ncard = k) : ∃ q, q ∈ Good R N k a b := by
  obtain ⟨m, hm, hm'⟩ := (measure fun q : Set X => (Over N q).ncard).wf.has_min
    {q | Opt R a b q} ⟨p, hp⟩
  have hm : Opt R a b m := hm
  refine ⟨m, hm, (opt_size hm hp).trans hk, fun r hr h => ?_⟩
  obtain ⟨hlt, c, d, ho⟩ := hN' r hr
  have fin : (Over N m).Finite := by
    apply over_fin (k := k) hc _ hm.1
    intro s hs
    obtain ⟨h1, c, d, h2⟩ := hN' s hs
    exact ⟨opt_tight h2, h2.1, h1.le⟩
  have em := (opt_size hm hp).trans hk
  have ns : ¬ Sep a b r := fun hs => by
    have := hm.2.2 r ho.1 hs
    omega
  have done (x : Set X) (o : Opt R a b x) (l : (Over N x).ncard < (Over N m).ncard) : False :=
    hm' x o l
  have hr' : ∀ s ∈ N, ¬ Cross s rᶜ := fun s hs => by rw [cross_not']; exact hN s hs r hr
  have dropc (x : Set X) (hx : x = m ∩ rᶜ ∨ x = m ∪ rᶜ) :
      (Over N x).ncard < (Over N m).ncard := by
    have e : (Over N xᶜ).ncard = (Over N x).ncard := by rw [over_not]
    have e' : (Over N mᶜ).ncard = (Over N m).ncard := by rw [over_not]
    rw [← e, ← e']
    apply over_drop (r := r) (by rw [over_not]; exact fin) (fun s hs => hN s hs r hr) hr
      (cross_not'.mpr h)
    rcases hx with rfl | rfl
    · right
      rw [Set.compl_inter, compl_compl]
    · left
      rw [Set.compl_union, compl_compl]
  have drop (x : Set X) (hx : x = m ∩ r ∨ x = m ∪ r) :
      (Over N x).ncard < (Over N m).ncard :=
    over_drop fin (fun s hs => hN s hs r hr) hr h hx
  rcases sep_small hm.2.1 ns ho.2.1 with s | s | s | s
  · exact done _ (opt_cap_cup hm ho s.1 s.2).1 (drop _ (.inl rfl))
  · exact done _ (opt_cup_cap hm ho s.1 s.2).1 (drop _ (.inr rfl))
  · exact done _ (opt_cap_cup hm (opt_not ho) s.1 s.2).1 (dropc _ (.inl rfl))
  · exact done _ (opt_cup_cap hm (opt_not ho) s.1 s.2).1 (dropc _ (.inr rfl))

lemma next_exists (ha : a ∈ E) (hb : b ∈ E) (h : ∃ q, q ∈ Good R N k a b) :
    ∃ q ∈ Next R E N k, Opt R a b q := by
  obtain ⟨m, hm, hm'⟩ := (measure fun q : Set X => (Over (Pool R E N k) q).ncard).wf.has_min
    (Good R N k a b) h
  exact ⟨m, ⟨a, ha, b, hb, hm, fun q hq => not_lt.mp (hm' q hq)⟩, hm.1⟩

lemma fam_opt (n : ℕ) : ∀ p ∈ Fam R E n,
    (bd R p).ncard < n ∧ ∃ a ∈ E, ∃ b ∈ E, Opt R a b p := by
  induction n with
  | zero => intro p hp; exact hp.elim
  | succ n ih =>
    rintro p (hp | ⟨a, ha, b, hb, hp, _⟩)
    · exact ⟨(ih p hp).1.trans (Nat.lt_succ_self n), (ih p hp).2⟩
    · exact ⟨hp.2.1 ▸ Nat.lt_succ_self n, a, ha, b, hb, hp.1⟩

lemma fam_nested (hc : Conn R) (n : ℕ) : ∀ p ∈ Fam R E n, ∀ q ∈ Fam R E n, ¬ Cross p q := by
  induction n with
  | zero => intro p hp; exact hp.elim
  | succ n ih =>
    rintro p (hp | hp) q (hq | hq)
    · exact ih p hp q hq
    · obtain ⟨_, _, _, _, hq, _⟩ := hq
      exact hq.2.2 p hp
    · obtain ⟨_, _, _, _, hp, _⟩ := hp
      exact fun h => hp.2.2 q hq (cross_comm.mp h)
    · exact next_nested hc hp hq

lemma fam_mono : Monotone (Fam R E) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

lemma fam_not (n : ℕ) : ∀ p ∈ Fam R E n, pᶜ ∈ Fam R E n := by
  induction n with
  | zero => intro p hp; exact hp.elim
  | succ n ih =>
    rintro p (hp | hp)
    · exact .inl (ih p hp)
    · exact .inr (next_not hp)

lemma fam_sep (hc : Conn R) (ha : a ∈ E) (hb : b ∈ E) (hp : (bd R p).Finite) (h : Sep a b p) :
    ∃ n, ∃ q ∈ Fam R E n, Opt R a b q := by
  obtain ⟨m, hm⟩ := opt_exists hp h
  have g : ∃ q, q ∈ Good R (Fam R E (bd R m).ncard) (bd R m).ncard a b := by
    refine good_exists hc (fam_nested hc _) (fun r hr => ?_) hm rfl
    obtain ⟨h1, c, _, d, _, h2⟩ := fam_opt _ r hr
    exact ⟨h1, c, d, h2⟩
  obtain ⟨q, hq, hq'⟩ := next_exists ha hb g
  exact ⟨(bd R m).ncard + 1, q, .inr hq, hq'⟩

end Level

section Move

variable {X : Type} {R : X → X → Prop} {E : Set (Ultrafilter X)} {f : X ≃ X}
variable {N : Set (Set X)} {k : ℕ} {p q : Set X} {a b : Ultrafilter X}

lemma bd_pre (hf : ∀ x y, R (f x) (f y) ↔ R x y) (p : Set X) :
    (fun e : X × X => (f e.1, f e.2)) '' bd R (f ⁻¹' p) = bd R p := by
  ext ⟨x,y⟩
  constructor
  · rintro ⟨⟨u,v⟩, ⟨h,h'⟩, e⟩
    cases e
    exact ⟨(hf _ _).mpr h, h'⟩
  · rintro ⟨h,h'⟩
    refine ⟨(f.symm x, f.symm y), ⟨(hf _ _).mp ?_, ?_⟩, ?_⟩
    · simpa using h
    · simpa using h'
    · simp

lemma pair_inj (f : X ≃ X) : Function.Injective (fun e : X × X => (f e.1, f e.2)) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  simpa using h

lemma card_pre (hf : ∀ x y, R (f x) (f y) ↔ R x y) (p : Set X) :
    (bd R (f ⁻¹' p)).ncard = (bd R p).ncard := by
  rw [← bd_pre hf p]
  exact (Set.ncard_image_of_injective _ (pair_inj f)).symm

lemma fin_pre (hf : ∀ x y, R (f x) (f y) ↔ R x y) (p : Set X) :
    (bd R (f ⁻¹' p)).Finite ↔ (bd R p).Finite := by
  rw [← bd_pre hf p]
  exact (Set.finite_image_iff (pair_inj f).injOn).symm

lemma pre_surj (f : X ≃ X) : Function.Surjective (fun p : Set X => f ⁻¹' p) :=
  fun p => ⟨f.symm ⁻¹' p, by ext; simp⟩

lemma map_surj (f : X ≃ X) : Function.Surjective (fun a : Ultrafilter X => a.map f) :=
  fun a => ⟨a.map f.symm, by
    ext p
    change f.symm ⁻¹' (f ⁻¹' p) ∈ a ↔ _
    rw [← Set.preimage_comp, Equiv.self_comp_symm, Set.preimage_id]⟩

lemma cross_pre : Cross (f ⁻¹' p) (f ⁻¹' q) ↔ Cross p q := by
  constructor
  · rintro ⟨x,y,z,w,h⟩
    exact ⟨f x, f y, f z, f w, h⟩
  · rintro ⟨x,y,z,w,h⟩
    exact ⟨f.symm x, f.symm y, f.symm z, f.symm w, by simpa using h⟩

lemma opt_pre (hf : ∀ x y, R (f x) (f y) ↔ R x y) :
    Opt R a b (f ⁻¹' p) ↔ Opt R (a.map f) (b.map f) p := by
  unfold Opt
  rw [fin_pre hf, card_pre hf, (pre_surj f).forall]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun q => ?_))
  rw [fin_pre hf, card_pre hf]
  exact Iff.rfl

lemma good_pre (hf : ∀ x y, R (f x) (f y) ↔ R x y) (hN : ∀ r, f ⁻¹' r ∈ N ↔ r ∈ N) :
    f ⁻¹' p ∈ Good R N k a b ↔ p ∈ Good R N k (a.map f) (b.map f) := by
  refine and_congr (opt_pre hf) (and_congr (by rw [card_pre hf]) ?_)
  rw [(pre_surj f).forall]
  exact forall_congr' fun q => by rw [hN, cross_pre]

lemma pool_pre (hf : ∀ x y, R (f x) (f y) ↔ R x y) (hN : ∀ r, f ⁻¹' r ∈ N ↔ r ∈ N)
    (hE : ∀ a : Ultrafilter X, a.map f ∈ E ↔ a ∈ E) (p : Set X) :
    f ⁻¹' p ∈ Pool R E N k ↔ p ∈ Pool R E N k := by
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a.map f, (hE a).mpr ha, b.map f, (hE b).mpr hb, (good_pre hf hN).mp h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨a, rfl⟩ := map_surj f a
    obtain ⟨b, rfl⟩ := map_surj f b
    exact ⟨a, (hE a).mp ha, b, (hE b).mp hb, (good_pre hf hN).mpr h⟩

lemma over_pre {T : Set (Set X)} (hT : ∀ r, f ⁻¹' r ∈ T ↔ r ∈ T) (p : Set X) :
    (Over T (f ⁻¹' p)).ncard = (Over T p).ncard := by
  have e : Over T (f ⁻¹' p) = (fun q : Set X => f ⁻¹' q) '' Over T p := by
    ext r
    obtain ⟨r, rfl⟩ := pre_surj f r
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨r, ⟨(hT r).mp h, cross_pre.mp h'⟩, rfl⟩
    · rintro ⟨s, ⟨h, h'⟩, e⟩
      change f ⁻¹' s = f ⁻¹' r at e
      change f ⁻¹' r ∈ Over T (f ⁻¹' p)
      rw [← e]
      exact ⟨(hT s).mpr h, cross_pre.mpr h'⟩
  rw [e]
  exact Set.ncard_image_of_injective _ f.surjective.preimage_injective

lemma next_pre (hf : ∀ x y, R (f x) (f y) ↔ R x y) (hN : ∀ r, f ⁻¹' r ∈ N ↔ r ∈ N)
    (hE : ∀ a : Ultrafilter X, a.map f ∈ E ↔ a ∈ E) (p : Set X) :
    f ⁻¹' p ∈ Next R E N k ↔ p ∈ Next R E N k := by
  have key (a b : Ultrafilter X) :
      (f ⁻¹' p ∈ Good R N k a b ∧ ∀ q ∈ Good R N k a b,
        (Over (Pool R E N k) (f ⁻¹' p)).ncard ≤ (Over (Pool R E N k) q).ncard) ↔
      (p ∈ Good R N k (a.map f) (b.map f) ∧ ∀ q ∈ Good R N k (a.map f) (b.map f),
        (Over (Pool R E N k) p).ncard ≤ (Over (Pool R E N k) q).ncard) := by
    refine and_congr (good_pre hf hN) ?_
    rw [(pre_surj f).forall]
    refine forall_congr' fun q => ?_
    rw [good_pre hf hN, over_pre (pool_pre hf hN hE), over_pre (pool_pre hf hN hE)]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a.map f, (hE a).mpr ha, b.map f, (hE b).mpr hb, (key a b).mp h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    obtain ⟨a, rfl⟩ := map_surj f a
    obtain ⟨b, rfl⟩ := map_surj f b
    exact ⟨a, (hE a).mp ha, b, (hE b).mp hb, (key a b).mpr h⟩

lemma fam_pre (hf : ∀ x y, R (f x) (f y) ↔ R x y)
    (hE : ∀ a : Ultrafilter X, a.map f ∈ E ↔ a ∈ E) (n : ℕ) :
    ∀ p : Set X, f ⁻¹' p ∈ Fam R E n ↔ p ∈ Fam R E n := by
  induction n with
  | zero => exact fun p => Iff.rfl
  | succ n ih => exact fun p => or_congr (ih p) (next_pre hf ih hE p)

end Move

end Walls

section Final

variable {G : Type} [Group G]

def gen (S : Set G) (x y : G) : Prop := ∃ s ∈ S, y = x * s

lemma gen_conn {S : Set G} (hS : Subgroup.closure S = ⊤) : Walls.Conn (gen S) := by
  intro p hp x y
  have h (s : G) (hs : s ∈ Subgroup.closure S) : ∀ x, x ∈ p ↔ x * s ∈ p := by
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      intro x
      by_contra h
      exact Set.eq_empty_iff_forall_notMem.mp hp (x, x * s) ⟨⟨s, hs, rfl⟩, h⟩
    | one => simp
    | mul s t _ _ h h' =>
      intro x
      rw [← mul_assoc, ← h', ← h]
    | inv s _ h =>
      intro x
      have := h (x * s⁻¹)
      rw [inv_mul_cancel_right] at this
      exact this.symm
  have := h (x⁻¹ * y) (by rw [hS]; trivial) x
  rwa [mul_inv_cancel_left] at this

lemma quiet_iff {S : Set G} (hf : S.Finite) (hS : Subgroup.closure S = ⊤) (p : Set G) :
    Quiet (fun x => x ∈ p) ↔ (Walls.bd (gen S) p).Finite := by
  constructor
  · intro h
    apply (hf.biUnion fun s _ =>
      ((eventually_cofinite.mp (h s)).image fun x => (x, x * s))).subset
    rintro ⟨x,y⟩ ⟨⟨s, hs, e⟩, hn⟩
    change y = x * s at e
    subst e
    exact Set.mem_iUnion₂.mpr ⟨s, hs, x, fun h' => hn (iff_of_eq h'.symm), rfl⟩
  · intro h s
    have hs : s ∈ Subgroup.closure S := by rw [hS]; trivial
    induction hs using Subgroup.closure_induction with
    | mem s hs =>
      apply eventually_cofinite.mpr
      apply (h.image Prod.fst).subset
      intro x hx
      exact ⟨(x, x * s), ⟨⟨s, hs, rfl⟩, fun h => hx (propext h.symm)⟩, rfl⟩
    | one => simp
    | mul s t _ _ h1 h2 =>
      filter_upwards [h1, (mul_left_injective s).tendsto_cofinite.eventually h2] with x a b
      rw [← mul_assoc]
      exact b.trans a
    | inv s _ h1 =>
      filter_upwards [(mul_left_injective s⁻¹).tendsto_cofinite.eventually h1] with x a
      simp only [inv_mul_cancel_right] at a
      exact a.symm

lemma quiet_point (g : G) : Quiet (fun x => x ∈ ({g} : Set G)) := by
  intro s
  filter_upwards [eventually_cofinite_ne g,
    (mul_left_injective s).tendsto_cofinite.eventually (eventually_cofinite_ne g)] with x h h'
  simp only [Set.mem_singleton_iff]
  exact propext ⟨fun e => (h' e).elim, fun e => (h e).elim⟩

-- The form with ends as free ultrafilters. Both sides of each cut are infinite,
-- each cut is tight for one fixed finite generating set, and level n has sizes below n.
theorem nested_strong (hfg : Group.FG G) :
    ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧ ∃ 𝓔 : ℕ → Set (Set G),
      Monotone 𝓔 ∧
      (∀ n, ∀ p ∈ 𝓔 n, pᶜ ∈ 𝓔 n) ∧
      (∀ n (g : G), ∀ p ∈ 𝓔 n, (fun x => g * x) '' p ∈ 𝓔 n) ∧
      (∀ n, ∀ p ∈ 𝓔 n, Quiet (fun x => x ∈ p)) ∧
      (∀ n m, ∀ p ∈ 𝓔 n, ∀ q ∈ 𝓔 m, ¬ Walls.Cross p q) ∧
      (∀ n (x y : G), {p | p ∈ 𝓔 n ∧ x ∈ p ∧ y ∉ p}.Finite) ∧
      (∀ n, ∀ p ∈ 𝓔 n, p.Infinite ∧ pᶜ.Infinite ∧ Walls.Tight (gen S) p ∧
        (Walls.bd (gen S) p).ncard < n) ∧
      (∀ a b : Ultrafilter G, (a : Filter G) ≤ cofinite → (b : Filter G) ≤ cofinite →
        (∃ p : Set G, Quiet (fun x => x ∈ p) ∧ p ∈ a ∧ p ∉ b) →
        ∃ n, ∃ p ∈ 𝓔 n, p ∈ a ∧ p ∉ b) := by
  obtain ⟨T, hT⟩ := Group.fg_def.mp hfg
  have hf : (T : Set G).Finite := T.finite_toSet
  have hc := gen_conn hT
  let E : Set (Ultrafilter G) := {a | (a : Filter G) ≤ cofinite}
  have inf (a : Ultrafilter G) (ha : a ∈ E) (p : Set G) (hp : p ∈ a) : p.Infinite := by
    intro h
    exact Walls.mem_neg.mp (ha h.compl_mem_cofinite) hp
  have infs (n : ℕ) (p : Set G) (hp : p ∈ Walls.Fam (gen (T : Set G)) E n) : p.Infinite := by
    obtain ⟨_, a, ha, b, hb, h⟩ := Walls.fam_opt n p hp
    by_cases h' : p ∈ a
    · exact inf a ha p h'
    · exact inf b hb p (by_contra fun h'' => h.2.1 (iff_of_false h' h''))
  refine ⟨T, hf, hT, Walls.Fam (gen (T : Set G)) E, Walls.fam_mono, Walls.fam_not,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n g p hp
    have e : (fun x => g * x) '' p = (Equiv.mulLeft g⁻¹) ⁻¹' p := Set.image_mul_left
    rw [e]
    refine (Walls.fam_pre (fun x y => ?_) (fun a => ?_) n p).mpr hp
    · simp only [gen, Equiv.coe_mulLeft, mul_assoc, mul_right_inj]
    · constructor
      · intro h
        have h2 : (a : Filter G).map (Equiv.mulLeft g⁻¹) ≤ cofinite := h
        have h3 := (tendsto_iff_comap.mp h2).trans
          (Equiv.mulLeft g⁻¹).injective.comap_cofinite_eq.le
        exact h3
      · intro h
        exact (map_mono h).trans (Equiv.mulLeft g⁻¹).injective.tendsto_cofinite
  · intro n p hp
    obtain ⟨_, _, _, _, _, h⟩ := Walls.fam_opt n p hp
    exact (quiet_iff hf hT p).mpr h.1
  · intro n m p hp q hq
    exact Walls.fam_nested hc (max n m) p (Walls.fam_mono (le_max_left n m) hp) q
      (Walls.fam_mono (le_max_right n m) hq)
  · intro n x y
    apply (Walls.finite_through hc x y n).subset
    rintro p ⟨hp, hx, hy⟩
    obtain ⟨h, _, _, _, _, h'⟩ := Walls.fam_opt n p hp
    exact ⟨Walls.opt_tight h', h'.1, h.le, hx, hy⟩
  · intro n p hp
    obtain ⟨h, _, _, _, _, h'⟩ := Walls.fam_opt n p hp
    exact ⟨infs n p hp, infs n _ (Walls.fam_not n p hp), Walls.opt_tight h', h⟩
  · rintro a b ha hb ⟨p, hp, h, h'⟩
    obtain ⟨n, q, hq, o⟩ := Walls.fam_sep (E := E) hc ha hb ((quiet_iff hf hT p).mp hp)
      (fun e => h' (e.mp h))
    have s := o.2.1
    by_cases hh : q ∈ a
    · exact ⟨n, q, hq, hh, fun h'' => s (iff_of_true hh h'')⟩
    · refine ⟨n, qᶜ, Walls.fam_not n q hq, Walls.mem_neg.mpr hh, fun h'' => ?_⟩
      exact s (iff_of_false hh (Walls.mem_neg.mp h''))

lemma seq_free {u : ℕ → G} {s : G} (hs : s ≠ 1)
    (h : ∀ p : Set G, Quiet (fun x => x ∈ p) → ∀ᶠ i in atTop, (u i * s ∈ p ↔ u i ∈ p)) :
    map u atTop ≤ cofinite := by
  apply le_cofinite_iff_eventually_ne.mpr
  intro g
  apply eventually_map.mpr
  filter_upwards [h {g} (quiet_point g)] with i hi e
  simp only [Set.mem_singleton_iff, e, iff_true] at hi
  exact hs (mul_eq_left.mp hi)

theorem nested (hfg : Group.FG G) :
  ∃ 𝓔 : ℕ → Set (Set G),
    Monotone 𝓔 ∧
    (∀ n, ∀ p ∈ 𝓔 n, pᶜ ∈ 𝓔 n) ∧
    (∀ n (g : G), ∀ p ∈ 𝓔 n, (fun x => g * x) '' p ∈ 𝓔 n) ∧
    (∀ n, ∀ p ∈ 𝓔 n, Quiet (fun x => x ∈ p)) ∧
    (∀ n m, ∀ p ∈ 𝓔 n, ∀ q ∈ 𝓔 m, ¬ Walls.Cross p q) ∧
    (∀ n (x y : G), {p | p ∈ 𝓔 n ∧ x ∈ p ∧ y ∉ p}.Finite) ∧
    (∀ (u v : ℕ → G), (∀ s : G, ∀ p : Set G, Quiet (fun x => x ∈ p) → ∀ᶠ i in Filter.atTop, (u i * s ∈ p ↔ u i ∈ p)) → (∀ s : G, ∀ p : Set G, Quiet (fun x => x ∈ p) → ∀ᶠ i in Filter.atTop, (v i * s ∈ p ↔ v i ∈ p)) →
       (∀ p : Set G, Quiet (fun x => x ∈ p) → (∀ᶠ i in Filter.atTop, u i ∈ p) ∨ (∀ᶠ i in Filter.atTop, u i ∉ p)) →
       (∀ p : Set G, Quiet (fun x => x ∈ p) → (∀ᶠ i in Filter.atTop, v i ∈ p) ∨ (∀ᶠ i in Filter.atTop, v i ∉ p)) →
       (∃ p : Set G, Quiet (fun x => x ∈ p) ∧ (∀ᶠ i in Filter.atTop, u i ∈ p) ∧ (∀ᶠ i in Filter.atTop, v i ∉ p)) →
       ∃ n, ∃ p ∈ 𝓔 n, (∀ᶠ i in Filter.atTop, u i ∈ p) ∧ (∀ᶠ i in Filter.atTop, v i ∉ p)) := by
  obtain ⟨S, _, _, 𝓔, h1, h2, h3, h4, h5, h6, _, h7⟩ := nested_strong hfg
  refine ⟨𝓔, h1, h2, h3, h4, h5, h6, ?_⟩
  rintro u v hu hv du dv ⟨p, hp, pu, pv⟩
  obtain ⟨i, hi, hi'⟩ := (pu.and pv).exists
  have hs : (u i)⁻¹ * v i ≠ 1 := by
    intro e
    have e' : u i = v i := inv_mul_eq_one.mp e
    exact hi' (e' ▸ hi)
  let a := Ultrafilter.of (map u atTop)
  let b := Ultrafilter.of (map v atTop)
  have la : (a : Filter G) ≤ map u atTop := Ultrafilter.of_le _
  have lb : (b : Filter G) ≤ map v atTop := Ultrafilter.of_le _
  obtain ⟨n, q, hq, qa, qb⟩ := h7 a b (la.trans (seq_free hs (hu _)))
    (lb.trans (seq_free hs (hv _)))
    ⟨p, hp, la (mem_map.mpr pu), Walls.mem_neg.mp (lb (mem_map.mpr pv))⟩
  refine ⟨n, q, hq, ?_, ?_⟩
  · refine (du q (h4 n q hq)).resolve_right fun h => ?_
    exact Walls.mem_neg.mp (la (mem_map.mpr h)) qa
  · refine (dv q (h4 n q hq)).resolve_left fun h => ?_
    exact qb (lb (mem_map.mpr h))

end Final

end Ends450210

-- State: complete, nothing left open here. Ends450210.nested is the requested sequence form.
-- Ends450210.nested_strong is the same family with ends as free ultrafilters, and it also gives
-- infinite sides, tightness for one finite generating set, and boundary size below n at level n.
-- Three proofs in the copied prefix (bd_not, path_refl, finite_through_aux) differ from base.lean,
-- whose versions do not compile with the current checker. Their statements are unchanged.

namespace Ends450210
namespace Fld
open MulAction

-- A tree with an action of P, trivial edge stabilisers and finitely many orbits.
structure Tr (P : Type) [Group P] where
  X : Type
  [act : MulAction P X]
  I : Type
  J : Type
  [finI : Fintype I]
  [finJ : Fintype J]
  a : I → X
  b : I → X
  v : J → X
  conn : ∀ S : Set X, S.Nonempty →
    (∀ (g : P) (i : I), g • a i ∈ S ↔ g • b i ∈ S) → ∀ x, x ∈ S
  pot : ∀ κ : P → I → ZMod 2, ∃ φ : X → ZMod 2,
    ∀ (g : P) (i : I), φ (g • b i) = φ (g • a i) + κ g i
  orb : ∀ x : X, ∃ (g : P) (j : J), x = g • v j
  inj : ∀ (g : P) (j j' : J), v j = g • v j' → j = j'
  fg : ∀ x : X, (stabilizer P x).FG

section Basic
variable {P : Type} [Group P]

instance trAct (Y : Tr P) : MulAction P Y.X := Y.act
instance trFinI (Y : Tr P) : Fintype Y.I := Y.finI
instance trFinJ (Y : Tr P) : Fintype Y.J := Y.finJ

open Classical in
noncomputable def wt (R : Subgroup P) (Y : Tr P) (j : Y.J) : ℤ :=
  if stabilizer P (Y.v j) ≤ R then 2 else 1

noncomputable def psi (R : Subgroup P) (Y : Tr P) : ℤ :=
  2 * (Fintype.card Y.I : ℤ) - ∑ j : Y.J, wt R Y j

def Nn (R : Subgroup P) (Y : Tr P) : Subgroup P :=
  Subgroup.normalClosure {g | g ∈ R ∧ ∃ x : Y.X, g • x = x}

-- Equivariant labels of oriented edges: D labels, V vertex labels, ρ reversal, s source.
structure Lab (Y : Tr P) (D V : Type) [MulAction P D] [MulAction P V]
    (ρ : D → D) (s : D → V) where
  lam : Y.I → D
  f : Y.X → V
  hf : ∀ (g : P) (x : Y.X), f (g • x) = g • f x
  ha : ∀ i, f (Y.a i) = s (lam i)
  hb : ∀ i, f (Y.b i) = s (ρ (lam i))

variable {D V : Type} [MulAction P D] [MulAction P V] {ρ : D → D} {s : D → V}

def Lab.step {Y : Tr P} (L : Lab Y D V ρ s) (x y : Y.X) (d : D) : Prop :=
  ∃ (g : P) (i : Y.I), (x = g • Y.a i ∧ y = g • Y.b i ∧ d = g • L.lam i) ∨
    (x = g • Y.b i ∧ y = g • Y.a i ∧ d = ρ (g • L.lam i))

inductive Lab.Path {Y : Tr P} (L : Lab Y D V ρ s) : Y.X → List D → Y.X → Prop
  | nil (x : Y.X) : Lab.Path L x [] x
  | cons {x y z : Y.X} {d : D} {l : List D} : L.step x y d → Lab.Path L y l z →
      Lab.Path L x (d :: l) z

-- Labels have stabiliser inside M and no element reverses one.
def Lab.Good {Y : Tr P} (L : Lab Y D V ρ s) (M : Subgroup P) : Prop :=
  (∀ (i : Y.I) (g : P), g • L.lam i = L.lam i → g ∈ M) ∧
  (∀ (i : Y.I) (g : P), g • L.lam i ≠ ρ (L.lam i))

def Lab.Folded {Y : Tr P} (L : Lab Y D V ρ s) (M : Subgroup P) : Prop :=
  ∀ (x y y' : Y.X) (d : D), L.step x y d → L.step x y' d → ∃ p ∈ M, p • x = x ∧ p • y = y'

end Basic

-- The quotient of a tree by a normal subgroup.
section Target
variable {P : Type} [Group P]

def tSetoid (Y : Tr P) (N : Subgroup P) : Setoid Y.X where
  r x y := ∃ n ∈ N, y = n • x
  iseqv := ⟨fun x => ⟨1, N.one_mem, (one_smul P x).symm⟩,
    fun {x y} ⟨n, hn, h⟩ => ⟨n⁻¹, N.inv_mem hn, by rw [h, inv_smul_smul]⟩,
    fun {x y z} ⟨n, hn, h⟩ ⟨m, hm, h'⟩ => ⟨m * n, N.mul_mem hm hn, by rw [h', h, mul_smul]⟩⟩

def Tq (Y : Tr P) (N : Subgroup P) : Type := Quotient (tSetoid Y N)

def tmk (Y : Tr P) (N : Subgroup P) (x : Y.X) : Tq Y N := Quotient.mk (tSetoid Y N) x

instance tAct (Y : Tr P) (N : Subgroup P) [hN : N.Normal] : MulAction P (Tq Y N) where
  smul g := Quotient.map (sa := tSetoid Y N) (sb := tSetoid Y N) (fun x => g • x)
    (fun x y ⟨n, hn, h⟩ => ⟨g * n * g⁻¹, hN.conj_mem n hn g, by
      subst h
      simp only [mul_smul, inv_smul_smul]⟩)
  one_smul u := by
    induction u using Quotient.inductionOn with
    | h x => exact congrArg (tmk Y N) (one_smul P x)
  mul_smul g h u := by
    induction u using Quotient.inductionOn with
    | h x => exact congrArg (tmk Y N) (mul_smul g h x)

lemma tmk_smul (Y : Tr P) (N : Subgroup P) [N.Normal] (g : P) (x : Y.X) :
    g • tmk Y N x = tmk Y N (g • x) := rfl

lemma tmk_eq {Y : Tr P} {N : Subgroup P} {x y : Y.X} :
    tmk Y N x = tmk Y N y ↔ ∃ n ∈ N, y = n • x := Quotient.eq (r := tSetoid Y N)

def tadj (Y : Tr P) (N : Subgroup P) (u v : Tq Y N) : Prop :=
  ∃ (g : P) (i : Y.I), (u = tmk Y N (g • Y.a i) ∧ v = tmk Y N (g • Y.b i)) ∨
    (u = tmk Y N (g • Y.b i) ∧ v = tmk Y N (g • Y.a i))

-- Walks in the quotient with the word of oriented edges.
inductive TW (Y : Tr P) (N : Subgroup P) : Tq Y N → List (Tq Y N × Tq Y N) → Tq Y N → Prop
  | nil (u : Tq Y N) : TW Y N u [] u
  | cons {u v w : Tq Y N} {l : List (Tq Y N × Tq Y N)} : tadj Y N u v → TW Y N v l w →
      TW Y N u ((u, v) :: l) w

-- N is generated by elements that fix a vertex.
def Elliptic (Y : Tr P) (N : Subgroup P) : Prop :=
  N ≤ Subgroup.normalClosure {g | g ∈ N ∧ ∃ x : Y.X, g • x = x}

end Target

-- The pretree on V = G/<t>, given by cuts with levels.
structure Pre (G V : Type) [Group G] [MulAction G V] (A : ℕ → Set (Set V)) : Prop where
  mono : Monotone A
  compl : ∀ n, ∀ p ∈ A n, pᶜ ∈ A n
  smul : ∀ n (g : G), ∀ p ∈ A n, {x | g⁻¹ • x ∈ p} ∈ A n
  nest : ∀ n m, ∀ p ∈ A n, ∀ q ∈ A m, p ⊆ q ∨ q ⊆ p ∨ (∀ x ∈ p, x ∉ q) ∨ (∀ x, x ∈ p ∨ x ∈ q)
  fin : ∀ n (x y : V), {p | p ∈ A n ∧ x ∈ p ∧ y ∉ p}.Finite
  sep : ∀ x y : V, x ≠ y → ∃ n, ∃ p ∈ A n, x ∈ p ∧ y ∉ p
  free : ∀ (g : G) (v x : V) (n : ℕ), ∀ p ∈ A n, g • v = v → v ∉ p → x ∈ p → g • x ∈ p → g = 1

-- z lies strictly between x and y.
def Btw {V : Type} (A : ℕ → Set (Set V)) (z x y : V) : Prop :=
  z ≠ x ∧ z ≠ y ∧ ∀ n, ∀ p ∈ A n, x ∈ p → y ∈ p → z ∈ p

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

section Fold
variable {P : Type} [Group P]

-- S is the stabiliser of the class of y after y and y' are identified.
structure FD (Y : Tr P) (y y' : Y.X) (S : Subgroup P) : Prop where
  hy : ∀ g : P, g • y = y → g ∈ S
  hy' : ∀ g : P, g • y' = y' → g ∈ S
  hyy : ∀ g : P, g • y = y' → g ∈ S
  min : ∀ K : Subgroup P, (∀ g : P, g • y = y → g ∈ K) → (∀ g : P, g • y' = y' → g ∈ K) →
    (∀ g : P, g • y = y' → g ∈ K) → S ≤ K
  fg : S.FG

lemma fold_exists (Y : Tr P) (y y' : Y.X) : ∃ S, FD Y y y' S := by
  by_cases h : ∃ k : P, k • y = y'
  · obtain ⟨k, hk⟩ := h
    refine ⟨stabilizer P y ⊔ stabilizer P y' ⊔ Subgroup.zpowers k, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun g hg => Subgroup.mem_sup_left (Subgroup.mem_sup_left hg)
    · exact fun g hg => Subgroup.mem_sup_left (Subgroup.mem_sup_right hg)
    · intro g hg
      have h1 : k⁻¹ * g ∈ stabilizer P y := by
        rw [mem_stabilizer_iff, mul_smul, hg, ← hk, inv_smul_smul]
      have h2 := Subgroup.mul_mem (stabilizer P y ⊔ stabilizer P y' ⊔ Subgroup.zpowers k)
        (Subgroup.mem_sup_right (Subgroup.mem_zpowers k))
        (Subgroup.mem_sup_left (Subgroup.mem_sup_left h1))
      rwa [mul_inv_cancel_left] at h2
    · intro K h1 h2 h3
      exact sup_le (sup_le h1 h2) ((Subgroup.zpowers_le).mpr (h3 k hk))
    · exact ((Y.fg y).sup (Y.fg y')).sup ((Subgroup.fg_iff _).mpr
        ⟨{k}, by rw [Subgroup.zpowers_eq_closure], Set.finite_singleton k⟩)
  · refine ⟨stabilizer P y ⊔ stabilizer P y', ?_, ?_, ?_, ?_, ?_⟩
    · exact fun g hg => Subgroup.mem_sup_left hg
    · exact fun g hg => Subgroup.mem_sup_right hg
    · exact fun g hg => (h ⟨g, hg⟩).elim
    · exact fun K h1 h2 _ => sup_le h1 h2
    · exact (Y.fg y).sup (Y.fg y')

def FIn {Y : Tr P} (y y' : Y.X) (g : P) (u : Y.X) : Prop := u = g • y ∨ u = g • y'

lemma FD.key {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) {g k : P} {u : Y.X}
    (h1 : FIn y y' g u) (h2 : FIn y y' k u) : g⁻¹ * k ∈ S := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · apply h.hy
    rw [mul_smul, ← h2, h1, inv_smul_smul]
  · have h3 : k⁻¹ * g ∈ S := by
      apply h.hyy
      rw [mul_smul, ← h1, h2, inv_smul_smul]
    have := S.inv_mem h3
    rwa [mul_inv_rev, inv_inv] at this
  · apply h.hyy
    rw [mul_smul, ← h2, h1, inv_smul_smul]
  · apply h.hy'
    rw [mul_smul, ← h2, h1, inv_smul_smul]

lemma FIn.smul {Y : Tr P} {y y' : Y.X} {g : P} {u : Y.X} (h : FIn y y' g u) (k : P) :
    FIn y y' (k * g) (k • u) := by
  rcases h with h | h
  · exact Or.inl (by rw [h, mul_smul])
  · exact Or.inr (by rw [h, mul_smul])

def fs {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) : Setoid Y.X where
  r u u' := u = u' ∨ ∃ g g' : P, g⁻¹ * g' ∈ S ∧ FIn y y' g u ∧ FIn y y' g' u'
  iseqv := by
    refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
    · rintro u u' (e | ⟨g, g', h1, h2, h3⟩)
      · exact Or.inl e.symm
      · refine Or.inr ⟨g', g, ?_, h3, h2⟩
        have := S.inv_mem h1
        rwa [mul_inv_rev, inv_inv] at this
    · rintro u u' u'' (e | ⟨g, g', h1, h2, h3⟩) (e' | ⟨k, k', h1', h2', h3'⟩)
      · exact Or.inl (e.trans e')
      · subst e
        exact Or.inr ⟨k, k', h1', h2', h3'⟩
      · subst e'
        exact Or.inr ⟨g, g', h1, h2, h3⟩
      · refine Or.inr ⟨g, k', ?_, h2, h3'⟩
        have := S.mul_mem (S.mul_mem h1 (h.key h3 h2')) h1'
        have e : g⁻¹ * g' * (g'⁻¹ * k) * (k⁻¹ * k') = g⁻¹ * k' := by group
        rwa [e] at this

-- A function that agrees on all translates of y and y' descends.
lemma FD.desc {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) {T : Type*}
    (φ : Y.X → T) (hφ : ∀ g : P, φ (g • y) = φ (g • y')) {u u' : Y.X} (hr : (fs h).r u u') :
    φ u = φ u' := by
  rcases hr with e | ⟨g, g', h1, h2, h3⟩
  · rw [e]
  · let K : Subgroup P :=
      { carrier := {s | ∀ k : P, φ (k • s • y) = φ (k • y)}
        one_mem' := fun k => by rw [one_smul]
        mul_mem' := by
          intro a b ha hb k
          have h1 := hb (k * a)
          have h2 := ha k
          simp only [mul_smul] at h1 ⊢
          exact h1.trans h2
        inv_mem' := by
          intro a ha k
          have h1 := ha (k * a⁻¹)
          simp only [mul_smul, inv_smul_smul] at h1
          exact h1.symm }
    have hK : S ≤ K := by
      apply h.min
      · intro s hs k
        rw [hs]
      · intro s hs k
        have h1 := hφ (k * s)
        rw [mul_smul, mul_smul, hs] at h1
        exact h1.trans (hφ k).symm
      · intro s hs k
        rw [hs]
        exact (hφ k).symm
    have a1 : φ u = φ (g • y) := by
      rcases h2 with e | e
      · rw [e]
      · rw [e, hφ]
    have a2 : φ u' = φ (g' • y) := by
      rcases h3 with e | e
      · rw [e]
      · rw [e, hφ]
    have a3 := hK h1 g
    rw [smul_smul, mul_inv_cancel_left] at a3
    rw [a1, a2, a3]

def FQ {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) : Type := Quotient (fs h)

def fq {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) (u : Y.X) : FQ h :=
  Quotient.mk (fs h) u

instance fqAct {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) :
    MulAction P (FQ h) where
  smul g := Quotient.map (sa := fs h) (sb := fs h) (fun u => g • u) (by
    rintro u u' (e | ⟨k, k', h1, h2, h3⟩)
    · exact Or.inl (by rw [e])
    · refine Or.inr ⟨g * k, g * k', ?_, h2.smul g, h3.smul g⟩
      have e : (g * k)⁻¹ * (g * k') = k⁻¹ * k' := by group
      rwa [e])
  one_smul u := by
    induction u using Quotient.inductionOn with
    | h x => exact congrArg (fq h) (one_smul P x)
  mul_smul g k u := by
    induction u using Quotient.inductionOn with
    | h x => exact congrArg (fq h) (mul_smul g k x)

lemma fq_smul {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) (g : P) (u : Y.X) :
    g • fq h u = fq h (g • u) := rfl

lemma fq_eq {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) {u u' : Y.X} :
    fq h u = fq h u' ↔ (fs h).r u u' := Quotient.eq (r := fs h)

lemma fq_surj {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) (u : FQ h) :
    ∃ x, u = fq h x := by
  induction u using Quotient.inductionOn with
  | h x => exact ⟨x, rfl⟩

lemma FD.one_mem {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (_h : FD Y y y' S) : (1 : P) ∈ S :=
  S.one_mem

lemma fq_yy {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) (g : P) :
    fq h (g • y) = fq h (g • y') := by
  rw [fq_eq]
  exact Or.inr ⟨g, g, by rw [inv_mul_cancel]; exact S.one_mem, Or.inl rfl, Or.inr rfl⟩

lemma fq_stab_out {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) {u : Y.X}
    (hu : ∀ g : P, ¬ FIn y y' g u) : stabilizer P (fq h u) = stabilizer P u := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, fq_smul, fq_eq]
  constructor
  · rintro (e | ⟨k, k', _, _, h3⟩)
    · exact e
    · exact (hu k' h3).elim
  · exact Or.inl

lemma fq_stab_in {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) {u : Y.X} {g : P}
    (hu : FIn y y' g u) (k : P) : k ∈ stabilizer P (fq h u) ↔ g⁻¹ * k * g ∈ S := by
  rw [mem_stabilizer_iff, fq_smul, fq_eq]
  constructor
  · rintro (e | ⟨a, b, h1, h2, h3⟩)
    · have := h.key hu (by simpa only [e] using hu.smul k)
      rwa [← mul_assoc] at this
    · have a1 := h.key (hu.smul k) h2
      have a2 := h.key h3 hu
      have a3 := S.inv_mem (S.mul_mem (S.mul_mem a1 h1) a2)
      have e : ((k * g)⁻¹ * a * (a⁻¹ * b) * (b⁻¹ * g))⁻¹ = g⁻¹ * k * g := by group
      rwa [e] at a3
  · intro hk
    refine Or.inr ⟨k * g, g, ?_, hu.smul k, hu⟩
    have e : (k * g)⁻¹ * g = (g⁻¹ * k * g)⁻¹ := by group
    rw [e]
    exact S.inv_mem hk

lemma fq_fg {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S) (u : FQ h) :
    (stabilizer P u).FG := by
  obtain ⟨x, rfl⟩ := fq_surj h u
  by_cases hx : ∃ g : P, FIn y y' g x
  · obtain ⟨g, hg⟩ := hx
    have e : stabilizer P (fq h x) = S.map (MulAut.conj g).toMonoidHom := by
      ext k
      rw [fq_stab_in h hg, Subgroup.mem_map]
      constructor
      · intro hk
        refine ⟨_, hk, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        group
      · rintro ⟨s, hs, rfl⟩
        have e : g⁻¹ * (MulAut.conj g).toMonoidHom s * g = s := by
          simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
          group
        rwa [e]
    rw [e]
    obtain ⟨T, hT⟩ := h.fg
    exact (Subgroup.fg_iff _).mpr ⟨(MulAut.conj g).toMonoidHom '' (T : Set P),
      by rw [← MonoidHom.map_closure, hT], T.finite_toSet.image _⟩
  · rw [fq_stab_out h (fun g hg => hx ⟨g, hg⟩)]
    exact Y.fg x

variable {D V : Type} [MulAction P D] [MulAction P V] {ρ : D → D} {s : D → V}

lemma step_smul (hρ : ∀ (g : P) d, ρ (g • d) = g • ρ d) {Y : Tr P} (L : Lab Y D V ρ s)
    {x y : Y.X} {d : D} (h : L.step x y d) (k : P) : L.step (k • x) (k • y) (k • d) := by
  obtain ⟨g, i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := h
  · exact ⟨k * g, i, Or.inl ⟨by rw [h1, mul_smul], by rw [h2, mul_smul], by rw [h3, mul_smul]⟩⟩
  · exact ⟨k * g, i, Or.inr ⟨by rw [h1, mul_smul], by rw [h2, mul_smul],
      by rw [h3, mul_smul, hρ k]⟩⟩

lemma step_rev (hρ2 : ∀ d, ρ (ρ d) = d) {Y : Tr P} (L : Lab Y D V ρ s)
    {x y : Y.X} {d : D} (h : L.step x y d) : L.step y x (ρ d) := by
  obtain ⟨g, i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := h
  · exact ⟨g, i, Or.inr ⟨h2, h1, by rw [h3]⟩⟩
  · exact ⟨g, i, Or.inl ⟨h2, h1, by rw [h3, hρ2]⟩⟩

lemma step_f (hρ : ∀ (g : P) d, ρ (g • d) = g • ρ d) (hρ2 : ∀ d, ρ (ρ d) = d)
    (hs : ∀ (g : P) d, s (g • d) = g • s d) {Y : Tr P} (L : Lab Y D V ρ s)
    {x y : Y.X} {d : D} (h : L.step x y d) : L.f y = s (ρ d) := by
  obtain ⟨g, i, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩ := h
  · rw [h2, h3, L.hf, L.hb, hρ, hs]
  · rw [h2, h3, L.hf, L.ha, hρ2, hs]

-- Potential along a step.
lemma step_pot {Y : Tr P} {κ : P → Y.I → ZMod 2} {φ : Y.X → ZMod 2}
    (hφ : ∀ (g : P) (i : Y.I), φ (g • Y.b i) = φ (g • Y.a i) + κ g i) {x y : Y.X} {g : P} {i : Y.I}
    (h : (x = g • Y.a i ∧ y = g • Y.b i) ∨ (x = g • Y.b i ∧ y = g • Y.a i)) (k : P) :
    φ (k • y) = φ (k • x) + κ (k * g) i := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2, smul_smul, smul_smul, hφ]
  · rw [h1, h2, smul_smul, smul_smul, hφ, add_assoc, CharTwo.add_self_eq_zero, add_zero]

abbrev FE (Y : Tr P) (x y : Y.X) (g : P) (i : Y.I) : Prop :=
  (x = g • Y.a i ∧ y = g • Y.b i) ∨ (x = g • Y.b i ∧ y = g • Y.a i)

open Classical in
noncomputable def foldTr {Y : Tr P} {y y' : Y.X} {S : Subgroup P} (h : FD Y y y' S)
    {x : Y.X} {g0 g1 : P} {i0 i1 : Y.I} (hne : i0 ≠ i1)
    (E0 : FE Y x y g0 i0) (E1 : FE Y x y' g1 i1)
    (J' : Type) [Fintype J'] (v' : J' → FQ h)
    (orb' : ∀ u : FQ h, ∃ (g : P) (j : J'), u = g • v' j)
    (inj' : ∀ (g : P) (j j' : J'), v' j = g • v' j' → j = j') : Tr P where
  X := FQ h
  I := {i : Y.I // i ≠ i1}
  J := J'
  a i := fq h (Y.a i.1)
  b i := fq h (Y.b i.1)
  v := v'
  orb := orb'
  inj := inj'
  fg := fq_fg h
  conn := by
    intro T ⟨u0, hu0⟩ hT u
    obtain ⟨z0, rfl⟩ := fq_surj h u0
    obtain ⟨z, rfl⟩ := fq_surj h u
    have s0 : ∀ k : P, fq h (k • x) ∈ T ↔ fq h (k • y) ∈ T := by
      intro k
      rcases E0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have a1 : fq h (k • x) = fq h ((k * g0) • Y.a i0) := congrArg (fq h) (by rw [h1, smul_smul])
        have a2 : fq h (k • y) = fq h ((k * g0) • Y.b i0) :=
          congrArg (fq h) ((congrArg (fun z => k • z) h2).trans (smul_smul _ _ _))
        rw [a1, a2]
        exact hT (k * g0) ⟨i0, hne⟩
      · have a1 : fq h (k • x) = fq h ((k * g0) • Y.b i0) := congrArg (fq h) (by rw [h1, smul_smul])
        have a2 : fq h (k • y) = fq h ((k * g0) • Y.a i0) :=
          congrArg (fq h) ((congrArg (fun z => k • z) h2).trans (smul_smul _ _ _))
        rw [a1, a2]
        exact (hT (k * g0) ⟨i0, hne⟩).symm
    refine Y.conn {z | fq h z ∈ T} ⟨z0, hu0⟩ ?_ z
    intro g i
    by_cases hi : i = i1
    · subst hi
      have s1 := s0 (g * g1⁻¹)
      rw [fq_yy h] at s1
      have e : ∀ z w : Y.X, z = g1 • w → (g * g1⁻¹) • z = g • w := by
        intro z w hz
        rw [hz, smul_smul, inv_mul_cancel_right]
      rcases E1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [congrArg (fq h) (e _ _ h1), congrArg (fq h) (e _ _ h2)] at s1
        exact s1
      · rw [congrArg (fq h) (e _ _ h1), congrArg (fq h) (e _ _ h2)] at s1
        exact s1.symm
    · exact hT g ⟨i, hi⟩
  pot := by
    intro κ
    let κ' : P → Y.I → ZMod 2 := fun g i =>
      if hi : i ≠ i1 then κ g ⟨i, hi⟩ else κ (g * g1⁻¹ * g0) ⟨i0, hne⟩
    obtain ⟨φ, hφ⟩ := Y.pot κ'
    have hyy : ∀ g : P, φ (g • y) = φ (g • y') := by
      intro g
      rw [step_pot hφ E0 g, step_pot hφ E1 g]
      congr 1
      have e1 : κ' (g * g0) i0 = κ (g * g0) ⟨i0, hne⟩ := dif_pos hne
      have e2 : κ' (g * g1) i1 = κ (g * g1 * g1⁻¹ * g0) ⟨i0, hne⟩ := dif_neg (fun h => h rfl)
      rw [e1, e2, mul_inv_cancel_right]
    refine ⟨Quotient.lift φ (fun u u' hr => h.desc φ hyy hr), ?_⟩
    intro g i
    have e1 : κ' g i.1 = κ g i := dif_pos i.2
    rw [← e1]
    exact hφ g i.1


lemma fold_sum {ι : Type} [Fintype ι] (f g : ι → ℤ) (a : ι) (h : ∀ i, i ≠ a → f i = g i) :
    ∑ i, f i + g a = ∑ i, g i + f a := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
    Finset.sum_congr rfl (fun i hi => h i (Finset.ne_of_mem_erase hi))]
  ring

lemma wt_le (R : Subgroup P) (Y : Tr P) (j : Y.J) : 1 ≤ wt R Y j ∧ wt R Y j ≤ 2 := by
  unfold wt
  split_ifs <;> norm_num

lemma wt_two {R : Subgroup P} {Y : Tr P} {j : Y.J} : wt R Y j = 2 ↔ stabilizer P (Y.v j) ≤ R := by
  unfold wt
  split_ifs with h
  · simp [h]
  · simp [h]

lemma stab_smul_le (R : Subgroup P) [hR : R.Normal] {X : Type} [MulAction P X] (g : P) (x : X) :
    stabilizer P (g • x) ≤ R ↔ stabilizer P x ≤ R := by
  have key : ∀ (k : P) (z : X), stabilizer P z ≤ R → stabilizer P (k • z) ≤ R := by
    intro k z hz u hu
    have h1 : k⁻¹ * u * k ∈ stabilizer P z := by
      rw [mem_stabilizer_iff] at hu ⊢
      rw [mul_smul, mul_smul, hu, inv_smul_smul]
    have h2 := hR.conj_mem _ (hz h1) k
    have e : k * (k⁻¹ * u * k) * k⁻¹ = u := by group
    rwa [e] at h2
  constructor
  · intro h
    have := key g⁻¹ _ h
    rwa [inv_smul_smul] at this
  · exact key g x

-- The data that do not depend on the choice of vertex representatives.
lemma fold_common (R M : Subgroup P) [R.Normal]
    (hρ : ∀ (g : P) d, ρ (g • d) = g • ρ d) (hρ2 : ∀ d, ρ (ρ d) = d)
    (hs : ∀ (g : P) d, s (g • d) = g • s d)
    (Y : Tr P) (L : Lab Y D V ρ s) (hL : L.Good M) {x y y' : Y.X} {d : D}
    (st : L.step x y d) (st' : L.step x y' d) {S : Subgroup P} (h : FD Y y y' S)
    {g0 g1 : P} {i0 i1 : Y.I} (hne : i0 ≠ i1)
    (E0 : FE Y x y g0 i0) (E1 : FE Y x y' g1 i1)
    (hd1 : (x = g1 • Y.a i1 ∧ y' = g1 • Y.b i1 ∧ d = g1 • L.lam i1) ∨
      (x = g1 • Y.b i1 ∧ y' = g1 • Y.a i1 ∧ d = ρ (g1 • L.lam i1)))
    (hd0 : (x = g0 • Y.a i0 ∧ y = g0 • Y.b i0 ∧ d = g0 • L.lam i0) ∨
      (x = g0 • Y.b i0 ∧ y = g0 • Y.a i0 ∧ d = ρ (g0 • L.lam i0)))
    (J' : Type) [Fintype J'] (v' : J' → FQ h)
    (orb' : ∀ u : FQ h, ∃ (g : P) (j : J'), u = g • v' j)
    (inj' : ∀ (g : P) (j j' : J'), v' j = g • v' j' → j = j') :
    ∃ (L' : Lab (foldTr h hne E0 E1 J' v' orb' inj') D V ρ s),
      (∀ x, L'.f (fq h x) = L.f x) ∧
      (∀ x y d, L.step x y d → L'.step (fq h x) (fq h y) d) ∧ L'.Good M ∧
      ∀ i, ∃ i0, L'.lam i = L.lam i0 := by
  have hf : ∀ g : P, L.f (g • y) = L.f (g • y') := by
    intro g
    rw [L.hf, L.hf, step_f hρ hρ2 hs L st, step_f hρ hρ2 hs L st']
  let L' : Lab (foldTr h hne E0 E1 J' v' orb' inj') D V ρ s :=
    { lam := fun i => L.lam i.1
      f := Quotient.lift L.f (fun u u' hr => h.desc L.f hf hr)
      hf := by
        intro g u
        obtain ⟨z, rfl⟩ := fq_surj h u
        exact L.hf g z
      ha := fun i => L.ha i.1
      hb := fun i => L.hb i.1 }
  have k0 : L'.step (fq h x) (fq h y) d := by
    rcases hd0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨g0, ⟨i0, hne⟩, Or.inl ⟨congrArg (fq h) h1, congrArg (fq h) h2, h3⟩⟩
    · exact ⟨g0, ⟨i0, hne⟩, Or.inr ⟨congrArg (fq h) h1, congrArg (fq h) h2, h3⟩⟩
  have k1 : L'.step (fq h x) (fq h y') d := by
    have := fq_yy h 1
    rw [one_smul, one_smul] at this
    rwa [this] at k0
  refine ⟨L', fun _ => rfl, ?_, ⟨fun i g => hL.1 i.1 g, fun i g => hL.2 i.1 g⟩,
    fun i => ⟨i.1, rfl⟩⟩
  have main : ∀ (g : P) (i : Y.I),
      L'.step (fq h (g • Y.a i)) (fq h (g • Y.b i)) (g • L.lam i) := by
    intro g i
    by_cases hi : i = i1
    · subst hi
      have k2 := step_smul hρ L' k1 (g * g1⁻¹)
      have e : ∀ z w : Y.X, z = g1 • w → (g * g1⁻¹) • fq h z = fq h (g • w) := by
        intro z w hz
        rw [hz, fq_smul, smul_smul, inv_mul_cancel_right]
      have e' : (g * g1⁻¹) • g1 • L.lam i = g • L.lam i := by
        rw [smul_smul, inv_mul_cancel_right]
      rcases hd1 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · have k3 : L'.step ((g * g1⁻¹) • fq h x) ((g * g1⁻¹) • fq h y') ((g * g1⁻¹) • d) := k2
        rw [e _ _ h1, e _ _ h2, h3, e'] at k3
        exact k3
      · have k3 : L'.step ((g * g1⁻¹) • fq h y') ((g * g1⁻¹) • fq h x) (ρ ((g * g1⁻¹) • d)) :=
          step_rev hρ2 L' k2
        rw [e _ _ h1, e _ _ h2, h3, ← hρ, hρ2, e'] at k3
        exact k3
    · exact ⟨g, ⟨i, hi⟩, Or.inl ⟨rfl, rfl, rfl⟩⟩
  rintro u z e ⟨g, i, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · exact main g i
  · exact step_rev hρ2 L' (main g i)

lemma fold_card (Y : Tr P) (i1 : Y.I) [Fintype {i : Y.I // i ≠ i1}] :
    (Fintype.card {i : Y.I // i ≠ i1} : ℤ) + 1 = Fintype.card Y.I := by
  classical
  have h1 : Fintype.card {i : Y.I // i ≠ i1} = Fintype.card Y.I - 1 := by
    rw [Fintype.card_subtype_compl (fun i => i = i1), Fintype.card_subtype_eq]
  have h2 : 0 < Fintype.card Y.I := Fintype.card_pos_iff.mpr ⟨i1⟩
  omega

-- Elements of R that fix a class are products of elements of Nn.
lemma fold_Nn (R : Subgroup P) [hRn : R.Normal] (Y : Tr P) {y y' : Y.X} {S : Subgroup P}
    (h : FD Y y y' S) (hyy : ∀ g : P, g • y ≠ y')
    (ht : stabilizer P y ≤ R ∨ stabilizer P y' ≤ R) (u : FQ h) (g : P) (hg : g ∈ R)
    (hu : g • u = u) : g ∈ Nn R Y := by
  have inN : ∀ (z : Y.X) (k : P), k ∈ R → k • z = z → k ∈ Nn R Y :=
    fun z k hk hz => Subgroup.subset_normalClosure ⟨hk, z, hz⟩
  have hNR : Nn R Y ≤ R := Subgroup.normalClosure_le_normal (fun k hk => hk.1)
  haveI : (Nn R Y).Normal := Subgroup.normalClosure_normal
  have hS : ∀ k ∈ S, k ∈ R → k ∈ Nn R Y := by
    intro k hk hkR
    rcases ht with ht | ht
    · have h1 : S ≤ Nn R Y ⊔ stabilizer P y' := by
        apply h.min
        · exact fun g hg => Subgroup.mem_sup_left (inN y g (ht hg) hg)
        · exact fun g hg => Subgroup.mem_sup_right hg
        · exact fun g hg => (hyy g hg).elim
      obtain ⟨n, hn, m, hm, e⟩ := Subgroup.mem_sup_of_normal_left.mp (h1 hk)
      subst e
      refine (Nn R Y).mul_mem hn (inN y' m ?_ hm)
      have := R.mul_mem (R.inv_mem (hNR hn)) hkR
      rwa [inv_mul_cancel_left] at this
    · have h1 : S ≤ Nn R Y ⊔ stabilizer P y := by
        apply h.min
        · exact fun g hg => Subgroup.mem_sup_right hg
        · exact fun g hg => Subgroup.mem_sup_left (inN y' g (ht hg) hg)
        · exact fun g hg => (hyy g hg).elim
      obtain ⟨n, hn, m, hm, e⟩ := Subgroup.mem_sup_of_normal_left.mp (h1 hk)
      subst e
      refine (Nn R Y).mul_mem hn (inN y m ?_ hm)
      have := R.mul_mem (R.inv_mem (hNR hn)) hkR
      rwa [inv_mul_cancel_left] at this
  obtain ⟨z, rfl⟩ := fq_surj h u
  by_cases hz : ∃ k : P, FIn y y' k z
  · obtain ⟨k, hk⟩ := hz
    have h1 := (fq_stab_in h hk g).mp hu
    have h2 := hRn.conj_mem g hg k⁻¹
    rw [inv_inv] at h2
    have h3 := Subgroup.Normal.conj_mem inferInstance _ (hS _ h1 h2) k
    have e : k * (k⁻¹ * g * k) * k⁻¹ = g := by group
    rwa [e] at h3
  · have h1 : g ∈ stabilizer P (fq h z) := hu
    rw [fq_stab_out h (fun k hk => hz ⟨k, hk⟩)] at h1
    exact inN z g hg h1

theorem fold_one (R M : Subgroup P) [R.Normal] [hMn : M.Normal]
    (hρ : ∀ (g : P) d, ρ (g • d) = g • ρ d) (hρ2 : ∀ d, ρ (ρ d) = d)
    (hs : ∀ (g : P) d, s (g • d) = g • s d)
    (Y : Tr P) (L : Lab Y D V ρ s) (hL : L.Good M) {x y y' : Y.X} {d : D}
    (st : L.step x y d) (st' : L.step x y' d) (hno : ¬ ∃ p ∈ M, p • x = x ∧ p • y = y') :
    ∃ (Y' : Tr P) (L' : Lab Y' D V ρ s) (q : Y.X → Y'.X),
      (∀ (g : P) x, q (g • x) = g • q x) ∧ (∀ x, L'.f (q x) = L.f x) ∧
      (∀ x y d, L.step x y d → L'.step (q x) (q y) d) ∧
      psi R Y' ≤ psi R Y ∧ (psi R Y' = psi R Y → Nn R Y' ≤ Nn R Y) ∧
      L'.Good M ∧ Fintype.card Y'.I < Fintype.card Y.I ∧ ∀ i, ∃ i0, L'.lam i = L.lam i0 := by
  classical
  obtain ⟨g0, i0, hd0⟩ := id st
  obtain ⟨g1, i1, hd1⟩ := id st'
  have hne : i0 ≠ i1 := by
    rintro rfl
    have conj : ∀ p : P, g0⁻¹ * p * g0 ∈ M → p ∈ M := by
      intro p hp
      have := hMn.conj_mem _ hp g0
      have e : g0 * (g0⁻¹ * p * g0) * g0⁻¹ = p := by group
      rwa [e] at this
    rcases hd0 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
      rcases hd1 with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩
    · refine hno ⟨g1 * g0⁻¹, conj _ ?_, ?_, ?_⟩
      · have e : g0⁻¹ * (g1 * g0⁻¹) * g0 = g0⁻¹ * g1 := by group
        rw [e]
        apply hL.1 i0
        rw [mul_smul, ← k3, h3, inv_smul_smul]
      · rw [h1, smul_smul, inv_mul_cancel_right, ← k1, h1]
      · rw [h2, smul_smul, inv_mul_cancel_right, ← k2]
    · apply hL.2 i0 (g1⁻¹ * g0)
      rw [mul_smul, ← h3, k3, hρ, inv_smul_smul]
    · apply hL.2 i0 (g0⁻¹ * g1)
      rw [mul_smul, ← k3, h3, hρ, inv_smul_smul]
    · refine hno ⟨g1 * g0⁻¹, conj _ ?_, ?_, ?_⟩
      · have e : g0⁻¹ * (g1 * g0⁻¹) * g0 = g0⁻¹ * g1 := by group
        rw [e]
        apply hL.1 i0
        have e2 : g0 • L.lam i0 = g1 • L.lam i0 := by
          rw [← hρ2 (g0 • L.lam i0), ← h3, k3, hρ2]
        rw [mul_smul, ← e2, inv_smul_smul]
      · rw [h1, smul_smul, inv_mul_cancel_right, ← k1, h1]
      · rw [h2, smul_smul, inv_mul_cancel_right, ← k2]
  have E0 : FE Y x y g0 i0 := by
    rcases hd0 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have E1 : FE Y x y' g1 i1 := by
    rcases hd1 with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  obtain ⟨S, h⟩ := fold_exists Y y y'
  obtain ⟨k0, j0, e0⟩ := Y.orb y
  obtain ⟨k1, j1, e1⟩ := Y.orb y'
  have cI := fold_card Y i1
  have cI' : Fintype.card {i : Y.I // i ≠ i1} < Fintype.card Y.I := by omega
  have out : ∀ j, j ≠ j0 → j ≠ j1 → stabilizer P (fq h (Y.v j)) = stabilizer P (Y.v j) := by
    intro j h1 h2
    apply fq_stab_out
    rintro g (e | e)
    · rw [e0, smul_smul] at e
      exact h1 (Y.inj _ _ _ e)
    · rw [e1, smul_smul] at e
      exact h2 (Y.inj _ _ _ e)
  by_cases hj : j0 = j1
  · subst hj
    have orb' : ∀ u : FQ h, ∃ (g : P) (j : Y.J), u = g • fq h (Y.v j) := by
      intro u
      obtain ⟨z, rfl⟩ := fq_surj h u
      obtain ⟨g, j, rfl⟩ := Y.orb z
      exact ⟨g, j, rfl⟩
    have inj' : ∀ (g : P) (j j' : Y.J), fq h (Y.v j) = g • fq h (Y.v j') → j = j' := by
      intro g j j' e
      rw [fq_smul, fq_eq] at e
      have aux : ∀ (k : P) (z : Y.X) (c : P) (i : Y.J), FIn y y' k z → z = c • Y.v i → i = j0 := by
        rintro k z c i (h1 | h1) h2
        · rw [h2, e0, smul_smul] at h1
          apply Y.inj (c⁻¹ * (k * k0))
          rw [mul_smul, ← h1, inv_smul_smul]
        · rw [h2, e1, smul_smul] at h1
          apply Y.inj (c⁻¹ * (k * k1))
          rw [mul_smul, ← h1, inv_smul_smul]
      rcases e with e | ⟨a, b, _, h2, h3⟩
      · exact Y.inj _ _ _ e
      · rw [aux a _ 1 j h2 (one_smul _ _).symm, aux b _ g j' h3 rfl]
    obtain ⟨L', hf', hs', hG', hl'⟩ := fold_common R M hρ hρ2 hs Y L hL st st' h hne E0 E1 hd1 hd0
      Y.J (fun j => fq h (Y.v j)) orb' inj'
    let Y' := foldTr h hne E0 E1 Y.J (fun j => fq h (Y.v j)) orb' inj'
    have w0 : ∀ j, j ≠ j0 → wt R Y j = wt R Y' j := by
      intro j hj
      have := out j hj hj
      unfold wt
      change _ = if stabilizer P (fq h (Y.v j)) ≤ R then (2 : ℤ) else 1
      rw [this]
    have w1 := fold_sum (fun j : Y.J => wt R Y j) (fun j : Y.J => wt R Y' j) j0 w0
    have w2 := wt_le R Y j0
    have w3 := wt_le R Y' j0
    have lt : psi R Y' < psi R Y := by
      have c1 : psi R Y' = 2 * (Fintype.card {i : Y.I // i ≠ i1} : ℤ) - ∑ j : Y.J, wt R Y' j := rfl
      have c2 : psi R Y = 2 * (Fintype.card Y.I : ℤ) - ∑ j : Y.J, wt R Y j := rfl
      rw [c1, c2]
      linarith [w2.1, w2.2, w3.1, w3.2]
    exact ⟨Y', L', fq h, fun _ _ => rfl, hf', hs', lt.le, fun e => (lt.ne e).elim, hG', cI', hl'⟩
  · have hyy : ∀ g : P, g • y ≠ y' := by
      intro g e
      rw [e0, e1, smul_smul] at e
      apply hj
      symm
      apply Y.inj (k1⁻¹ * (g * k0))
      rw [mul_smul, e, inv_smul_smul]
    let v' : {j : Y.J // j ≠ j1} → FQ h := fun j => fq h (Y.v j.1)
    have hv1 : ∀ g : P, fq h (g • Y.v j1) = (g * k1⁻¹ * k0) • fq h (Y.v j0) := by
      intro g
      have h1 := fq_yy h (g * k1⁻¹)
      have a1 : (g * k1⁻¹) • y = (g * k1⁻¹ * k0) • Y.v j0 :=
        (congrArg (fun z => (g * k1⁻¹) • z) e0).trans (smul_smul _ _ _)
      have a2 : (g * k1⁻¹) • y' = g • Y.v j1 :=
        (congrArg (fun z => (g * k1⁻¹) • z) e1).trans (by rw [smul_smul, inv_mul_cancel_right])
      have h2 := (congrArg (fq h) a1).symm.trans (h1.trans (congrArg (fq h) a2))
      exact h2.symm
    have orb' : ∀ u : FQ h, ∃ (g : P) (j : {j : Y.J // j ≠ j1}), u = g • v' j := by
      intro u
      obtain ⟨z, rfl⟩ := fq_surj h u
      obtain ⟨g, j, rfl⟩ := Y.orb z
      by_cases hjj : j = j1
      · subst hjj
        exact ⟨_, ⟨j0, hj⟩, hv1 g⟩
      · exact ⟨g, ⟨j, hjj⟩, rfl⟩
    have inj' : ∀ (g : P) (j j' : {j : Y.J // j ≠ j1}), v' j = g • v' j' → j = j' := by
      intro g j j' e
      change fq h (Y.v j.1) = g • fq h (Y.v j'.1) at e
      rw [fq_smul, fq_eq] at e
      have aux : ∀ (k : P) (z : Y.X) (c : P) (i : {j : Y.J // j ≠ j1}), FIn y y' k z →
          z = c • Y.v i.1 → i.1 = j0 := by
        rintro k z c i (h1 | h1) h2
        · rw [h2, e0, smul_smul] at h1
          apply Y.inj (c⁻¹ * (k * k0))
          rw [mul_smul, ← h1, inv_smul_smul]
        · rw [h2, e1, smul_smul] at h1
          refine (i.2 (Y.inj (c⁻¹ * (k * k1)) _ _ ?_)).elim
          rw [mul_smul, ← h1, inv_smul_smul]
      apply Subtype.ext
      rcases e with e | ⟨a, b, _, h2, h3⟩
      · exact Y.inj _ _ _ e
      · rw [aux a _ 1 j h2 (one_smul _ _).symm, aux b _ g j' h3 rfl]
    obtain ⟨L', hf', hs', hG', hl'⟩ := fold_common R M hρ hρ2 hs Y L hL st st' h hne E0 E1 hd1 hd0
      {j : Y.J // j ≠ j1} v' orb' inj'
    let Y' := foldTr h hne E0 E1 {j : Y.J // j ≠ j1} v' orb' inj'
    let j0' : {j : Y.J // j ≠ j1} := ⟨j0, hj⟩
    have w0 : ∀ j : {j : Y.J // j ≠ j1}, j ≠ j0' → wt R Y j.1 = wt R Y' j := by
      intro j hjj
      have := out j.1 (fun e => hjj (Subtype.ext e)) j.2
      unfold wt
      change _ = if stabilizer P (fq h (Y.v j.1)) ≤ R then (2 : ℤ) else 1
      rw [this]
    have w1 := fold_sum (fun j : {j : Y.J // j ≠ j1} => wt R Y j.1)
      (fun j : {j : Y.J // j ≠ j1} => wt R Y' j) j0' w0
    have w2 := wt_le R Y j0
    have w3 := wt_le R Y' j0'
    have w4 := wt_le R Y j1
    have w5 : ∑ j : Y.J, wt R Y j = wt R Y j1 + ∑ j : {j : Y.J // j ≠ j1}, wt R Y j.1 :=
      Fintype.sum_eq_add_sum_subtype_ne _ _
    have t0 : stabilizer P y ≤ R ↔ wt R Y j0 = 2 := by rw [wt_two, e0, stab_smul_le]
    have t1 : stabilizer P y' ≤ R ↔ wt R Y j1 = 2 := by rw [wt_two, e1, stab_smul_le]
    have t2 : wt R Y j0 = 2 → wt R Y j1 = 2 → wt R Y' j0' = 2 := by
      intro h1 h2
      refine wt_two.mpr ?_
      change stabilizer P (fq h (Y.v j0)) ≤ R
      have a1 : S ≤ R := h.min R (fun g hg => t0.mpr h1 hg) (fun g hg => t1.mpr h2 hg)
        (fun g hg => (hyy g hg).elim)
      have a2 : stabilizer P (fq h y) ≤ R := by
        intro g hg
        have := (fq_stab_in h (g := 1) (Or.inl (one_smul P y).symm) g).mp hg
        rw [inv_one, one_mul, mul_one] at this
        exact a1 this
      have a3 : fq h y = k0 • fq h (Y.v j0) := congrArg (fq h) e0
      rw [a3, stab_smul_le] at a2
      exact a2
    have c1 : psi R Y' = 2 * (Fintype.card {i : Y.I // i ≠ i1} : ℤ) -
      ∑ j : {j : Y.J // j ≠ j1}, wt R Y' j := rfl
    have c2 : psi R Y = 2 * (Fintype.card Y.I : ℤ) - ∑ j : Y.J, wt R Y j := rfl
    have le : psi R Y' ≤ psi R Y := by
      rw [c1, c2, w5]
      change _ + wt R Y' j0' = _ + wt R Y j0 at w1
      have : wt R Y j0 + wt R Y j1 ≤ wt R Y' j0' + 2 := by
        by_cases q0 : wt R Y j0 = 2
        · by_cases q1 : wt R Y j1 = 2
          · linarith [t2 q0 q1]
          · have : wt R Y j1 ≤ 1 := by
              have := w4.2
              omega
            linarith [w3.1]
        · have : wt R Y j0 ≤ 1 := by
            have := w2.2
            omega
          linarith [w3.1, w4.2]
      linarith
    refine ⟨Y', L', fq h, fun _ _ => rfl, hf', hs', le, ?_, hG', cI', hl'⟩
    intro e
    have ht : stabilizer P y ≤ R ∨ stabilizer P y' ≤ R := by
      rw [t0, t1]
      by_contra hcon
      push_neg at hcon
      rw [c1, c2, w5] at e
      change _ + wt R Y' j0' = _ + wt R Y j0 at w1
      have a1 : wt R Y j0 ≤ 1 := by
        have := w2.2
        have := hcon.1
        omega
      have a2 : wt R Y j1 ≤ 1 := by
        have := w4.2
        have := hcon.2
        omega
      linarith [w3.1]
    haveI : (Nn R Y).Normal := Subgroup.normalClosure_normal
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨hg, u, hu⟩
    exact fold_Nn R Y h hyy ht u g hg hu

theorem fold_all (R M : Subgroup P) [R.Normal] [M.Normal]
    (hρ : ∀ (g : P) d, ρ (g • d) = g • ρ d) (hρ2 : ∀ d, ρ (ρ d) = d)
    (hs : ∀ (g : P) d, s (g • d) = g • s d)
    (Y : Tr P) (L : Lab Y D V ρ s) (hL : L.Good M) :
    ∃ (Y' : Tr P) (L' : Lab Y' D V ρ s) (q : Y.X → Y'.X),
      (∀ (g : P) x, q (g • x) = g • q x) ∧ (∀ x, L'.f (q x) = L.f x) ∧
      (∀ x y d, L.step x y d → L'.step (q x) (q y) d) ∧
      psi R Y' ≤ psi R Y ∧ (psi R Y' = psi R Y → Nn R Y' ≤ Nn R Y) ∧
      L'.Good M ∧ L'.Folded M ∧ ∀ i, ∃ i0, L'.lam i = L.lam i0 := by
  induction hn : Fintype.card Y.I using Nat.strong_induction_on generalizing Y with
  | _ n ih =>
    by_cases hF : L.Folded M
    · exact ⟨Y, L, id, fun _ _ => rfl, fun _ => rfl, fun _ _ _ h => h, le_rfl, fun _ => le_rfl,
        hL, hF, fun i => ⟨i, rfl⟩⟩
    · unfold Lab.Folded at hF
      push_neg at hF
      obtain ⟨x, y, y', d, st, st', hno⟩ := hF
      obtain ⟨Y1, L1, q1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := fold_one R M hρ hρ2 hs Y L hL st st'
        (by rintro ⟨p, h1, h2, h3⟩; exact hno p h1 h2 h3)
      obtain ⟨Y2, L2, q2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := ih _ (hn ▸ a7) Y1 L1 a6 rfl
      refine ⟨Y2, L2, q2 ∘ q1, ?_, ?_, ?_, b4.trans a4, ?_, b6, b7, ?_⟩
      · intro g z
        simp only [Function.comp_apply, a1, b1]
      · intro z
        simp only [Function.comp_apply, a2, b2]
      · exact fun u z e h => b3 _ _ _ (a3 _ _ _ h)
      · intro e
        have e1 : psi R Y1 = psi R Y := le_antisymm a4 (e ▸ b4)
        exact (b5 (e.trans e1.symm)).trans (a5 e1)
      · intro i
        obtain ⟨i1, h1⟩ := b8 i
        obtain ⟨i2, h2⟩ := a8 i1
        exact ⟨i2, h1.trans h2⟩

end Fold
end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

section LI
variable {P : Type} [Group P] {D V : Type} [MulAction P D] [MulAction P V] {ρ : D → D} {s : D → V}
variable {Y : Tr P}

lemma li_split (L : Lab Y D V ρ s) (l1 l2 : List D) (x y : Y.X) :
    L.Path x (l1 ++ l2) y ↔ ∃ z, L.Path x l1 z ∧ L.Path z l2 y := by
  induction l1 generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨x, .nil x, h⟩
    · rintro ⟨z, h, h'⟩
      cases h
      exact h'
  | cons d l ih =>
    constructor
    · intro h
      cases h with
      | cons h1 h2 =>
        obtain ⟨z, h3, h4⟩ := (ih _).mp h2
        exact ⟨z, .cons h1 h3, h4⟩
    · rintro ⟨z, h, h'⟩
      cases h with
      | cons h1 h2 => exact .cons h1 ((ih _).mpr ⟨z, h2, h'⟩)

lemma li_step_smul (hρ : ∀ (g : P) d, ρ (g • d) = g • ρ d) (L : Lab Y D V ρ s) (p : P)
    {x y : Y.X} {d : D} (h : L.step x y d) : L.step (p • x) (p • y) (p • d) := by
  obtain ⟨g, i, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨p * g, i, Or.inl ⟨(mul_smul _ _ _).symm, (mul_smul _ _ _).symm, (mul_smul _ _ _).symm⟩⟩
  · exact ⟨p * g, i, Or.inr ⟨(mul_smul _ _ _).symm, (mul_smul _ _ _).symm, by
      rw [mul_smul, hρ p]⟩⟩

lemma li_step_rev (hρ2 : ∀ d, ρ (ρ d) = d) (L : Lab Y D V ρ s)
    {x y : Y.X} {d : D} (h : L.step x y d) : L.step y x (ρ d) := by
  obtain ⟨g, i, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ := h
  · exact ⟨g, i, Or.inr ⟨rfl, rfl, rfl⟩⟩
  · exact ⟨g, i, Or.inl ⟨rfl, rfl, hρ2 _⟩⟩

lemma li_path_smul (hρ : ∀ (g : P) d, ρ (g • d) = g • ρ d) (L : Lab Y D V ρ s) (p : P)
    (hp : ∀ d : D, p • d = d) {x y : Y.X} {l : List D} (h : L.Path x l y) :
    L.Path (p • x) l (p • y) := by
  induction h with
  | nil x => exact .nil _
  | @cons x y z d l h1 h2 ih =>
    have h3 := li_step_smul hρ L p h1
    rw [hp] at h3
    exact .cons h3 ih

end LI

theorem li {P : Type} [Group P] (M : Subgroup P) [M.Normal]
    {D V : Type} [MulAction P D] [MulAction P V] {ρ : D → D} {s : D → V}
    (hρ : ∀ (g : P) d, ρ (g • d) = g • ρ d) (hρ2 : ∀ d, ρ (ρ d) = d)
    (hMD : ∀ p ∈ M, ∀ d : D, p • d = d)
    (Y : Tr P) (L : Lab Y D V ρ s) (hF : L.Folded M)
    (Red : List D → Prop)
    (hRed : ∀ l, Red l → l = [] ∨ ∃ l1 d l2, l = l1 ++ d :: ρ d :: l2 ∧ Red (l1 ++ l2))
    (x y : Y.X) (l : List D) (hp : L.Path x l y) (hl : Red l) :
    ∃ n ∈ Subgroup.normalClosure {p | p ∈ M ∧ ∃ x : Y.X, p • x = x}, y = n • x := by
  induction hk : l.length using Nat.strong_induction_on generalizing l y with
  | _ k ih =>
    obtain rfl | ⟨l1, d, l2, rfl, hr⟩ := hRed l hl
    · cases hp
      exact ⟨1, one_mem _, (one_smul P x).symm⟩
    · obtain ⟨z, h1, h2⟩ := (li_split L _ _ _ _).mp hp
      cases h2 with
      | @cons _ u _ _ _ h3 h4 =>
        cases h4 with
        | @cons _ z' _ _ _ h5 h6 =>
          obtain ⟨p, hpM, hpu, hpz⟩ := hF u z z' (ρ d) (li_step_rev hρ2 L h3) h5
          have h7 := li_path_smul hρ L p⁻¹ (hMD _ (M.inv_mem hpM)) h6
          rw [← hpz, inv_smul_smul] at h7
          have h8 := (li_split L _ _ _ _).mpr ⟨z, h1, h7⟩
          obtain ⟨n, hn, hn'⟩ := ih (l1 ++ l2).length (by
            subst hk
            simp only [List.length_append, List.length_cons]
            omega) (p⁻¹ • y) (l1 ++ l2) h8 hr rfl
          refine ⟨p * n, mul_mem (Subgroup.subset_normalClosure ⟨hpM, u, hpu⟩) hn, ?_⟩
          rw [mul_smul, ← hn', smul_inv_smul]

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

lemma ell_grow {P : Type} [Group P] (Y : Tr P) (j0 : Y.J) (n : ℕ)
    (hn : n + 1 ≤ Fintype.card Y.J) :
    ∃ (A : Finset Y.J) (E : Finset Y.I) (h : Y.J → P), A.card = n + 1 ∧ E.card = n ∧
      ∀ i ∈ E, ∃ g : P, ∃ j ∈ A, ∃ j' ∈ A, g • Y.a i = h j • Y.v j ∧ g • Y.b i = h j' • Y.v j' := by
  classical
  induction n with
  | zero =>
    exact ⟨{j0}, ∅, fun _ => 1, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨A, E, h, hA, hE, H⟩ := ih (by omega)
    let S : Set Y.X := {x | ∃ g : P, ∃ j ∈ A, x = g • Y.v j}
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      exact ⟨Y.v j, 1, j, hj, (one_smul _ _).symm⟩
    obtain ⟨j1, hj1⟩ : ∃ j1, j1 ∉ A := by
      by_contra hc
      push Not at hc
      have := Finset.card_le_card (fun x _ => hc x : Finset.univ ⊆ A)
      rw [Finset.card_univ] at this
      omega
    have hnot : ¬ ∀ (g : P) (i : Y.I), g • Y.a i ∈ S ↔ g • Y.b i ∈ S := by
      intro hc
      obtain ⟨g, j, hj, e⟩ := Y.conn S hS hc (Y.v j1)
      exact hj1 (Y.inj g j1 j e ▸ hj)
    have hSi : ∀ i ∈ E, ∀ g : P, g • Y.a i ∈ S ∧ g • Y.b i ∈ S := by
      intro i hi g
      obtain ⟨g', j, hj, j', hj', e, e'⟩ := H i hi
      constructor
      · refine ⟨g * g'⁻¹ * h j, j, hj, ?_⟩
        rw [mul_smul, ← e, mul_smul, inv_smul_smul]
      · refine ⟨g * g'⁻¹ * h j', j', hj', ?_⟩
        rw [mul_smul, ← e', mul_smul, inv_smul_smul]
    -- a general extension step
    have ext : ∀ (i : Y.I) (g : P) (c c' : Y.X), g • c ∈ S → g • c' ∉ S →
        (c = Y.a i ∧ c' = Y.b i ∨ c = Y.b i ∧ c' = Y.a i) →
        ∃ (A : Finset Y.J) (E : Finset Y.I) (h : Y.J → P), A.card = n + 1 + 1 ∧ E.card = n + 1 ∧
          ∀ i ∈ E, ∃ g : P, ∃ j ∈ A, ∃ j' ∈ A,
            g • Y.a i = h j • Y.v j ∧ g • Y.b i = h j' • Y.v j' := by
      rintro i g c c' ⟨g1, j, hj, e⟩ hc' hcc
      have hiE : i ∉ E := by
        intro hi
        obtain ⟨_, rfl⟩ | ⟨_, rfl⟩ := hcc
        · exact hc' (hSi i hi g).2
        · exact hc' (hSi i hi g).1
      let g0 : P := h j * g1⁻¹ * g
      have e0 : g0 • c = h j • Y.v j := by
        simp only [g0, mul_smul, e, inv_smul_smul]
      obtain ⟨k, j2, e2⟩ := Y.orb (g0 • c')
      have hj2 : j2 ∉ A := by
        intro hj2
        apply hc'
        refine ⟨g1 * (h j)⁻¹ * k, j2, hj2, ?_⟩
        rw [mul_smul, ← e2]
        simp only [g0, mul_smul, inv_smul_smul, smul_inv_smul]
      have hjj : j ≠ j2 := fun h' => hj2 (h' ▸ hj)
      refine ⟨insert j2 A, insert i E, Function.update h j2 k, ?_, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hj2, hA]
      · rw [Finset.card_insert_of_notMem hiE, hE]
      · intro i' hi'
        rw [Finset.mem_insert] at hi'
        obtain rfl | hi' := hi'
        · have u1 : Function.update h j2 k j = h j := Function.update_of_ne hjj _ _
          have u2 : Function.update h j2 k j2 = k := Function.update_self _ _ _
          obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hcc
          · exact ⟨g0, j, Finset.mem_insert_of_mem hj, j2, Finset.mem_insert_self _ _, by
              rw [u1, e0], by rw [u2, e2]⟩
          · exact ⟨g0, j2, Finset.mem_insert_self _ _, j, Finset.mem_insert_of_mem hj, by
              rw [u2, e2], by rw [u1, e0]⟩
        · obtain ⟨g', j', hj', j'', hj'', e', e''⟩ := H i' hi'
          have n1 : j' ≠ j2 := fun h' => hj2 (h' ▸ hj')
          have n2 : j'' ≠ j2 := fun h' => hj2 (h' ▸ hj'')
          exact ⟨g', j', Finset.mem_insert_of_mem hj', j'', Finset.mem_insert_of_mem hj'', by
            rw [Function.update_of_ne n1, e'], by rw [Function.update_of_ne n2, e'']⟩
    push Not at hnot
    obtain ⟨g, i, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hnot
    · exact ext i g _ _ h1 h2 (Or.inl ⟨rfl, rfl⟩)
    · exact ext i g _ _ h2 h1 (Or.inr ⟨rfl, rfl⟩)

theorem treeq {P : Type} [Group P] (Y : Tr P) (hne : Nonempty Y.X) :
    Fintype.card Y.J ≤ Fintype.card Y.I + 1 ∧
    (Fintype.card Y.J = Fintype.card Y.I + 1 → ∃ h : Y.J → P, ∀ K : Subgroup P,
      (∀ j, stabilizer P (h j • Y.v j) ≤ K) → K = ⊤) := by
  classical
  obtain ⟨x0⟩ := hne
  obtain ⟨_, j0, _⟩ := Y.orb x0
  have hpos : 0 < Fintype.card Y.J := Fintype.card_pos_iff.mpr ⟨j0⟩
  obtain ⟨A, E, h, hA, hE, H⟩ := ell_grow Y j0 (Fintype.card Y.J - 1) (by omega)
  have hE' := Finset.card_le_univ E
  refine ⟨by omega, fun heq => ⟨h, fun K hK => ?_⟩⟩
  have uE : ∀ i, i ∈ E := by
    have : E = Finset.univ := Finset.eq_univ_of_card E (by omega)
    intro i
    rw [this]
    exact Finset.mem_univ i
  have key : ∀ (j : Y.J) (k g : P), g • h j • Y.v j = k • h j • Y.v j → k ∈ K → g ∈ K := by
    intro j k g e hk
    have : k⁻¹ * g ∈ stabilizer P (h j • Y.v j) := by
      rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
    have h2 := K.mul_mem hk (hK j this)
    rwa [mul_inv_cancel_left] at h2
  have same : ∀ (j j' : Y.J) (k g : P), g • h j • Y.v j = k • h j' • Y.v j' → j = j' := by
    intro j j' k g e
    apply Y.inj ((h j)⁻¹ * g⁻¹ * k * h j') j j'
    rw [mul_smul, mul_smul, ← e, mul_smul, inv_smul_smul, inv_smul_smul]
  let S : Set Y.X := {x | ∃ k ∈ K, ∃ j, x = k • h j • Y.v j}
  have hS := Y.conn S ⟨h j0 • Y.v j0, 1, K.one_mem, j0, (one_smul _ _).symm⟩ (by
    intro g i
    obtain ⟨g0, j, _, j', _, e, e'⟩ := H i (uE i)
    have ea : Y.a i = g0⁻¹ • h j • Y.v j := by rw [← e, inv_smul_smul]
    have eb : Y.b i = g0⁻¹ • h j' • Y.v j' := by rw [← e', inv_smul_smul]
    constructor
    · rintro ⟨k, hk, j1, e1⟩
      rw [ea, ← mul_smul] at e1
      obtain rfl := same _ _ _ _ e1
      exact ⟨g * g0⁻¹, key _ _ _ e1 hk, j', by rw [eb, ← mul_smul]⟩
    · rintro ⟨k, hk, j1, e1⟩
      rw [eb, ← mul_smul] at e1
      obtain rfl := same _ _ _ _ e1
      exact ⟨g * g0⁻¹, key _ _ _ e1 hk, j, by rw [ea, ← mul_smul]⟩)
  refine (Subgroup.eq_top_iff' K).mpr fun g => ?_
  obtain ⟨k, hk, j, e⟩ := hS (g • h j0 • Y.v j0)
  obtain rfl := same _ _ _ _ e
  exact key _ _ _ e hk

lemma ell_wt_le {P : Type} [Group P] (R : Subgroup P) (Y : Tr P) (j : Y.J) : wt R Y j ≤ 2 := by
  unfold wt
  split <;> norm_num

theorem psi_lower {P : Type} [Group P] (R : Subgroup P) (Y : Tr P) (hne : Nonempty Y.X) :
    -2 ≤ psi R Y := by
  have h1 := (treeq Y hne).1
  have h2 : ∑ j : Y.J, wt R Y j ≤ ∑ _j : Y.J, (2 : ℤ) := Finset.sum_le_sum fun j _ => ell_wt_le R Y j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  unfold psi
  have h3 : (Fintype.card Y.J : ℤ) ≤ Fintype.card Y.I + 1 := by exact_mod_cast h1
  linarith

lemma ell_conj {P : Type} [Group P] {X : Type} [MulAction P X] (R : Subgroup P) [hn : R.Normal]
    (g : P) (x : X) (h : stabilizer P x ≤ R) : stabilizer P (g • x) ≤ R := by
  intro k hk
  rw [mem_stabilizer_iff] at hk
  have h1 : g⁻¹ * k * g ∈ stabilizer P x := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, hk, inv_smul_smul]
  have h2 := hn.conj_mem _ (h h1) g
  have e : g * (g⁻¹ * k * g) * g⁻¹ = k := by group
  rwa [e] at h2

theorem ell {P : Type} [Group P] (R M : Subgroup P) [R.Normal] (Y : Tr P) (hne : Nonempty Y.X)
    (hR : R ≠ ⊤) (hM : ∀ x : Y.X, stabilizer P x ≤ R → stabilizer P x ≤ M)
    (hneg : psi R Y < 0) : ∃ x : Y.X, stabilizer P x ⊔ M = ⊤ := by
  classical
  obtain ⟨h1, h2⟩ := treeq Y hne
  have h3 : (Fintype.card Y.J : ℤ) ≤ Fintype.card Y.I + 1 := by exact_mod_cast h1
  have hw : ∀ j, wt R Y j = 2 - (if stabilizer P (Y.v j) ≤ R then 0 else 1) := by
    intro j
    unfold wt
    split <;> norm_num
  have hs : ∑ j : Y.J, wt R Y j = 2 * (Fintype.card Y.J : ℤ) -
      ((Finset.univ.filter fun j => ¬ stabilizer P (Y.v j) ≤ R).card : ℤ) := by
    rw [Finset.sum_congr rfl fun j _ => hw j, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Finset.card_filter]
    push_cast
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : stabilizer P (Y.v j) ≤ R <;> simp [hj]
  unfold psi at hneg
  rw [hs] at hneg
  have hcard : Fintype.card Y.J = Fintype.card Y.I + 1 := by
    have : (0 : ℤ) ≤ ((Finset.univ.filter fun j => ¬ stabilizer P (Y.v j) ≤ R).card : ℤ) := by
      positivity
    have : (Fintype.card Y.I : ℤ) < Fintype.card Y.J := by linarith
    have : Fintype.card Y.I < Fintype.card Y.J := by exact_mod_cast this
    omega
  have hle : (Finset.univ.filter fun j => ¬ stabilizer P (Y.v j) ≤ R).card ≤ 1 := by
    have : ((Finset.univ.filter fun j => ¬ stabilizer P (Y.v j) ≤ R).card : ℤ) < 2 := by linarith
    have : (Finset.univ.filter fun j => ¬ stabilizer P (Y.v j) ≤ R).card < 2 := by exact_mod_cast this
    omega
  obtain ⟨h, hh⟩ := h2 hcard
  by_cases hex : ∃ j1, ¬ stabilizer P (Y.v j1) ≤ R
  · obtain ⟨j1, hj1⟩ := hex
    refine ⟨h j1 • Y.v j1, hh _ fun j => ?_⟩
    by_cases hj : stabilizer P (Y.v j) ≤ R
    · exact (hM _ (ell_conj R _ _ hj)).trans le_sup_right
    · have : j = j1 := Finset.card_le_one.mp hle j (by simp [hj]) j1 (by simp [hj1])
      subst this
      exact le_sup_left
  · push Not at hex
    exact absurd (hh R fun j => ell_conj R _ _ (hex j)) hR

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

section SubOne
variable {P : Type} [Group P]

lemma sub_stab_inl {X : Type} [MulAction P X] (x : X) :
    stabilizer P (Sum.inl x : X ⊕ P) = stabilizer P x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff, Sum.smul_inl]
  exact Sum.inl_injective.eq_iff

lemma sub_stab_inr {X : Type} [MulAction P X] (h : P) :
    stabilizer P (Sum.inr h : X ⊕ P) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [mem_stabilizer_iff, Sum.smul_inr] at hg
  exact Subgroup.mem_bot.mpr (mul_eq_right.mp (Sum.inr_injective hg))

open Classical in
noncomputable def sub_one (Y : Tr P) (i0 : Y.I) : Tr P where
  X := Y.X ⊕ P
  I := Option Y.I
  J := Option Y.J
  a := fun o => o.elim (Sum.inr 1) (fun i => Sum.inl (Y.a i))
  b := fun o => o.elim (Sum.inl (Y.b i0)) (fun i => if i = i0 then Sum.inr 1 else Sum.inl (Y.b i))
  v := fun o => o.elim (Sum.inr 1) (fun j => Sum.inl (Y.v j))
  conn := by
    intro S hS h
    have e1 : ∀ g : P, (Sum.inl (g • Y.a i0) : Y.X ⊕ P) ∈ S ↔ (Sum.inr g : Y.X ⊕ P) ∈ S := by
      intro g
      have := h g (some i0)
      simpa using this
    have e2 : ∀ g : P, (Sum.inr g : Y.X ⊕ P) ∈ S ↔ (Sum.inl (g • Y.b i0) : Y.X ⊕ P) ∈ S := by
      intro g
      have := h g none
      simpa using this
    have h0 : ∀ x, x ∈ {x : Y.X | (Sum.inl x : Y.X ⊕ P) ∈ S} := by
      apply Y.conn
      · obtain ⟨z, hz⟩ := hS
        rcases z with x | g
        · exact ⟨x, hz⟩
        · exact ⟨g • Y.a i0, (e1 g).mpr hz⟩
      · intro g i
        by_cases hi : i = i0
        · subst hi
          exact (e1 g).trans (e2 g)
        · have := h g (some i)
          simpa [hi] using this
    intro z
    rcases z with x | g
    · exact h0 x
    · exact (e1 g).mp (h0 _)
  pot := by
    intro κ
    obtain ⟨φ, hφ⟩ := Y.pot (fun g i => if i = i0 then κ g (some i0) + κ g none else κ g (some i))
    refine ⟨Sum.elim φ (fun g => φ (g • Y.a i0) + κ g (some i0)), ?_⟩
    intro g o
    rcases o with _ | i
    · have := hφ g i0
      simp only [if_true] at this
      simp [this, add_assoc]
    · by_cases hi : i = i0
      · subst hi
        simp
      · have := hφ g i
        simp only [hi, if_false] at this
        simp [hi, this]
  orb := by
    intro z
    rcases z with x | g
    · obtain ⟨g, j, h⟩ := Y.orb x
      exact ⟨g, some j, by simp [h]⟩
    · exact ⟨g, none, by simp⟩
  inj := by
    intro g o o' h
    rcases o with _ | j <;> rcases o' with _ | j'
    · rfl
    · simp at h
    · simp at h
    · simp only [Option.elim_some, Sum.smul_inl] at h
      exact congrArg some (Y.inj g j j' (Sum.inl_injective h))
  fg := by
    intro z
    rcases z with x | g
    · rw [sub_stab_inl]
      exact Y.fg x
    · rw [sub_stab_inr]
      exact ⟨∅, by simp⟩

lemma sub_one_psi (R : Subgroup P) (Y : Tr P) (i0 : Y.I) :
    psi R (sub_one Y i0) = psi R Y := by
  have hI : Fintype.card (sub_one Y i0).I = Fintype.card Y.I + 1 := Fintype.card_option
  have hJ : ∑ j : (sub_one Y i0).J, wt R (sub_one Y i0) j = 2 + ∑ j : Y.J, wt R Y j := by
    have h1 : ∑ j : (sub_one Y i0).J, wt R (sub_one Y i0) j =
        wt R (sub_one Y i0) none + ∑ j : Y.J, wt R (sub_one Y i0) (some j) :=
      Fintype.sum_option (fun j : Option Y.J => wt R (sub_one Y i0) j)
    rw [h1]
    congr 1
    · have : stabilizer P ((sub_one Y i0).v none) ≤ R := by
        have h2 : stabilizer P ((sub_one Y i0).v none) = ⊥ := sub_stab_inr (X := Y.X) 1
        rw [h2]
        exact bot_le
      unfold wt
      rw [if_pos this]
    · apply Finset.sum_congr rfl
      intro j _
      have h2 : stabilizer P ((sub_one Y i0).v (some j)) = stabilizer P (Y.v j) :=
        sub_stab_inl (Y.v j)
      unfold wt
      rw [h2]
  unfold psi
  rw [hI, hJ]
  push_cast
  ring

lemma sub_one_Nn (R : Subgroup P) (Y : Tr P) (i0 : Y.I) :
    Nn R (sub_one Y i0) = Nn R Y := by
  unfold Nn
  congr 1
  ext g
  constructor
  · rintro ⟨hg, z, hz⟩
    refine ⟨hg, ?_⟩
    have hz' : g ∈ stabilizer P z := hz
    rcases z with x | h
    · exact ⟨x, (sub_stab_inl x).le hz'⟩
    · have h1 : g ∈ (⊥ : Subgroup P) := (sub_stab_inr (X := Y.X) h).le hz'
      rw [Subgroup.mem_bot.mp h1]
      exact ⟨Y.a i0, one_smul _ _⟩
  · rintro ⟨hg, x, hx⟩
    exact ⟨hg, Sum.inl x, (sub_stab_inl x).ge hx⟩

end SubOne

def sub_Ch {V : Type} (adj : V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => adj u v
  | k + 1, u, v => ∃ w, adj u w ∧ sub_Ch adj k w v

lemma sub_ch_exists {V : Type} {adj : V → V → Prop} {u v : V} (h : Relation.TransGen adj u v) :
    ∃ k, sub_Ch adj k u v := by
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact ⟨0, h⟩
  | head h _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, _, h, hk⟩

theorem sub_iter {P : Type} [Group P] (R : Subgroup P) {V : Type} [MulAction P V]
    (adj : V → V → Prop) : ∀ (n : ℕ) (Y : Tr P) (f0 : Y.X → V)
    (_ : ∀ (g : P) x, f0 (g • x) = g • f0 x) (len : Y.I → ℕ)
    (_ : ∀ i, sub_Ch adj (len i) (f0 (Y.a i)) (f0 (Y.b i))) (_ : ∑ i, len i = n),
    ∃ (Y' : Tr P) (f' : Y'.X → V) (q : Y.X → Y'.X),
      (∀ (g : P) x, f' (g • x) = g • f' x) ∧
      (∀ (g : P) x, q (g • x) = g • q x) ∧ (∀ x, f' (q x) = f0 x) ∧
      (∀ i, adj (f' (Y'.a i)) (f' (Y'.b i))) ∧
      psi R Y' = psi R Y ∧ Nn R Y' = Nn R Y := by
  classical
  intro n
  induction n with
  | zero =>
    intro Y f0 hf0 len hlen hsum
    refine ⟨Y, f0, id, hf0, fun _ _ => rfl, fun _ => rfl, fun i => ?_, rfl, rfl⟩
    have h0 : len i = 0 := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
    have := hlen i
    rw [h0] at this
    exact this
  | succ n ih =>
    intro Y f0 hf0 len hlen hsum
    obtain ⟨i0, hi0⟩ : ∃ i0, len i0 ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero (fun i _ => hcon i)] at hsum
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi0
    have h1 := hlen i0
    rw [hk] at h1
    obtain ⟨w, hw, hw'⟩ := h1
    let f1 : (sub_one Y i0).X → V := Sum.elim f0 (fun g : P => g • w)
    have hf1 : ∀ (g : P) (x : (sub_one Y i0).X), f1 (g • x) = g • f1 x := by
      intro g x
      rcases x with x | h
      · exact hf0 g x
      · exact mul_smul g h w
    let len1 : (sub_one Y i0).I → ℕ :=
      fun o : Option Y.I => o.elim k (fun i => if i = i0 then 0 else len i)
    have hs1 : ∑ i, len1 i = n := by
      have e1 : ∑ i, len1 i = k + ∑ i : Y.I, (if i = i0 then 0 else len i) :=
        Fintype.sum_option (fun o : Option Y.I => o.elim k (fun i => if i = i0 then 0 else len i))
      have e2 : ∑ i, len i = ∑ i : Y.I, (if i = i0 then 0 else len i) + (k + 1) := by
        have : ∀ i : Y.I, len i = (if i = i0 then 0 else len i) + (if i = i0 then k + 1 else 0) := by
          intro i
          by_cases hi : i = i0
          · subst hi
            simp [hk]
          · simp [hi]
        rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_add_distrib]
        simp
      omega
    obtain ⟨Y', f', q, c1, c2, c3, c4, c5, c6⟩ := ih (sub_one Y i0) f1 hf1 len1 (by
      intro o
      rcases o with _ | i
      · have e : f1 ((sub_one Y i0).a none) = w := one_smul P w
        rw [e]
        exact hw'
      · by_cases hi : i = i0
        · subst hi
          have e : (sub_one Y i).b (some i) = (Sum.inr 1 : Y.X ⊕ P) := if_pos rfl
          have e' : len1 (some i) = 0 := if_pos rfl
          have e2 : f1 (Sum.inr 1 : Y.X ⊕ P) = w := one_smul P w
          rw [e, e', e2]
          exact hw
        · have e : (sub_one Y i0).b (some i) = (Sum.inl (Y.b i) : Y.X ⊕ P) := if_neg hi
          have e' : len1 (some i) = len i := if_neg hi
          rw [e, e']
          exact hlen i) hs1
    refine ⟨Y', f', fun x => q (Sum.inl x : Y.X ⊕ P), c1, fun g x => c2 g (Sum.inl x : Y.X ⊕ P),
      fun x => c3 (Sum.inl x : Y.X ⊕ P), c4, c5.trans (sub_one_psi R Y i0),
      c6.trans (sub_one_Nn R Y i0)⟩

theorem sub_all {P : Type} [Group P] (R : Subgroup P) [R.Normal] (Y : Tr P)
    {V : Type} [MulAction P V] (adj : V → V → Prop)
    (hadj : ∀ (g : P) u v, adj u v → adj (g • u) (g • v)) (hsym : ∀ u v, adj u v → adj v u)
    (hpath : ∀ u v, Relation.TransGen adj u v)
    (f0 : Y.X → V) (hf0 : ∀ (g : P) x, f0 (g • x) = g • f0 x) :
    ∃ (Y' : Tr P) (L : Lab Y' (V × V) V Prod.swap Prod.fst) (q : Y.X → Y'.X),
      (∀ (g : P) x, q (g • x) = g • q x) ∧ (∀ x, L.f (q x) = f0 x) ∧
      (∀ i, adj (L.lam i).1 (L.lam i).2) ∧
      psi R Y' = psi R Y ∧ Nn R Y' = Nn R Y := by
  choose len hlen using fun i => sub_ch_exists (hpath (f0 (Y.a i)) (f0 (Y.b i)))
  obtain ⟨Y', f', q, c1, c2, c3, c4, c5, c6⟩ := sub_iter R adj _ Y f0 hf0 len hlen rfl
  exact ⟨Y', ⟨fun i => (f' (Y'.a i), f' (Y'.b i)), f', c1, fun _ => rfl, fun _ => rfl⟩, q,
    c2, c3, c4, c5, c6⟩

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

lemma cay_finite (P : Type) [Group P] [IsFreeGroup P] [hfg : Group.FG P] :
    Finite (IsFreeGroup.Generators P) := by
  obtain ⟨T, hT⟩ := Group.fg_def.mp hfg
  have h1 : Finite (P →* Multiplicative (ZMod 2)) := by
    apply Finite.of_injective (fun (f : P →* Multiplicative (ZMod 2)) (x : T) => f x)
    intro f g h
    apply MonoidHom.eq_of_eqOn_dense hT
    intro x hx
    exact congrFun h ⟨x, hx⟩
  have h2 : Finite (IsFreeGroup.Generators P → Multiplicative (ZMod 2)) :=
    Finite.of_injective (fun f => IsFreeGroup.lift (G := P) f) (Equiv.injective _)
  classical
  apply Finite.of_injective
    (fun (x : IsFreeGroup.Generators P) (y : IsFreeGroup.Generators P) =>
      if x = y then Multiplicative.ofAdd (1 : ZMod 2) else 1)
  intro x y h
  by_contra hne
  have h3 := congrFun h y
  simp only [hne, if_false, if_true] at h3
  exact absurd h3 (by decide)

section CayPot
variable {P B : Type} [Group P] (e : B → P) (κ : P → B → ZMod 2)

def cay_T (u : B) : Equiv.Perm (P × ZMod 2) where
  toFun z := (z.1 * (e u)⁻¹, z.2 - κ (z.1 * (e u)⁻¹) u)
  invFun z := (z.1 * e u, z.2 + κ z.1 u)
  left_inv z := by
    ext1
    · simp
    · simp
  right_inv z := by
    ext1
    · simp
    · simp

lemma cay_fst (w : FreeGroup B) : ∀ z : P × ZMod 2,
    (FreeGroup.lift (cay_T e κ) w z).1 = z.1 * (FreeGroup.lift e w)⁻¹ := by
  induction w using FreeGroup.induction_on with
  | C1 => intro z; simp
  | of x => intro z; simp [cay_T]
  | inv_of x h =>
    intro z
    rw [map_inv, map_inv, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, inv_inv]
    rfl
  | mul x y hx hy =>
    intro z
    rw [map_mul, Equiv.Perm.mul_apply, hx, hy, map_mul, mul_inv_rev, mul_assoc]

end CayPot

theorem cay (P : Type) [Group P] [IsFreeGroup P] [hfg : Group.FG P] :
    ∃ (Z : Tr P) (x0 : Z.X), stabilizer P x0 = ⊥ ∧ ∀ x, ∃ g : P, x = g • x0 := by
  classical
  have := cay_finite P
  have := Fintype.ofFinite (IsFreeGroup.Generators P)
  let B := IsFreeGroup.Generators P
  let e : B → P := IsFreeGroup.of
  have hlift : ∀ g : P, ∃ w : FreeGroup B, FreeGroup.lift e w = g := by
    intro g
    refine ⟨IsFreeGroup.toFreeGroup P g, ?_⟩
    have h : (FreeGroup.lift e).comp (IsFreeGroup.toFreeGroup P).toMonoidHom = MonoidHom.id P := by
      apply IsFreeGroup.ext_hom
      intro a
      have h1 : IsFreeGroup.toFreeGroup P (IsFreeGroup.of a) = FreeGroup.of a := by
        simp [IsFreeGroup.toFreeGroup, IsFreeGroup.of]
      simp [h1, e]
    exact DFunLike.congr_fun h g
  have hst : ∀ x : P, stabilizer P x = ⊥ := by
    intro x
    rw [eq_bot_iff]
    intro g hg
    have h : g * x = x := hg
    exact Subgroup.mem_bot.mpr (mul_eq_right.mp h)
  let Z : Tr P :=
    { X := P
      I := B
      J := Unit
      a := fun _ => 1
      b := fun u => e u
      v := fun _ => 1
      conn := by
        intro S hS h x
        have key : ∀ w : FreeGroup B, ∀ g : P, g ∈ S ↔ g * FreeGroup.lift e w ∈ S := by
          intro w
          induction w using FreeGroup.induction_on with
          | C1 => intro g; simp
          | of x =>
            intro g
            have := h g x
            simpa using this
          | inv_of x _ =>
            intro g
            have := h (g * (e x)⁻¹) x
            simp only [smul_eq_mul, mul_one, inv_mul_cancel_right] at this
            simpa using this.symm
          | mul x y hx hy =>
            intro g
            rw [map_mul, ← mul_assoc]
            exact (hx g).trans (hy _)
        obtain ⟨y, hy⟩ := hS
        obtain ⟨w, hw⟩ := hlift (y⁻¹ * x)
        have := (key w y).mp hy
        rwa [hw, mul_inv_cancel_left] at this
      pot := by
        intro κ
        have hw : ∀ g : P, ∃ w : FreeGroup B, FreeGroup.lift e w = g := hlift
        let sec : P → FreeGroup B := fun g => IsFreeGroup.toFreeGroup P g
        let Θ : P →* Equiv.Perm (P × ZMod 2) := IsFreeGroup.lift (cay_T e κ)
        have hΘ : ∀ w : FreeGroup B, FreeGroup.lift (cay_T e κ) w = Θ (FreeGroup.lift e w) := by
          intro w
          have : FreeGroup.lift (cay_T e κ) = Θ.comp (FreeGroup.lift e) := by
            ext1 a
            simp [Θ, e]
          exact DFunLike.congr_fun this w
        have hf : ∀ (g : P) z, (Θ g z).1 = z.1 * g⁻¹ := by
          intro g z
          obtain ⟨w, rfl⟩ := hw g
          rw [← hΘ]
          exact cay_fst e κ w z
        refine ⟨fun g => (Θ g⁻¹ (1, 0)).2, ?_⟩
        intro g u
        have h1 : Θ (g * e u)⁻¹ (1, 0) = (cay_T e κ u)⁻¹ (Θ g⁻¹ (1, 0)) := by
          rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, map_inv]
          simp [Θ, e]
        have h2 : (Θ g⁻¹ (1, 0)).1 = g := by rw [hf]; simp
        change (Θ (g * e u)⁻¹ (1, 0)).2 = (Θ (g * 1)⁻¹ (1, 0)).2 + κ g u
        rw [h1, mul_one]
        change (Θ g⁻¹ (1, 0)).2 + κ (Θ g⁻¹ (1, 0)).1 u = _
        rw [h2]
      orb := fun x => ⟨x, (), (mul_one x).symm⟩
      inj := fun _ _ _ _ => rfl
      fg := by
        intro x
        rw [hst x]
        exact ⟨∅, by simp⟩ }
  exact ⟨Z, (1 : P), hst 1, fun x => ⟨x, (mul_one x).symm⟩⟩

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

section Blow
variable {P : Type} [Group P] (Y : Tr P) (j0 : Y.J) (Z : Tr (stabilizer P (Y.v j0)))

def blow_set : Setoid (P × Z.X) where
  r p q := ∃ b : stabilizer P (Y.v j0), p.1 = q.1 * (b : P) ∧ q.2 = b • p.2
  iseqv := ⟨fun p => ⟨1, by simp, by simp⟩,
    fun {p q} ⟨b, h, h'⟩ => ⟨b⁻¹, by simp [h], by rw [h', inv_smul_smul]⟩,
    fun {p q r} ⟨b, h, h'⟩ ⟨c, k, k'⟩ =>
      ⟨c * b, by rw [h, k, mul_assoc]; rfl, by rw [k', h', mul_smul]⟩⟩

def BInd : Type := Quotient (blow_set Y j0 Z)

def blow_mk (g : P) (z : Z.X) : BInd Y j0 Z := Quotient.mk (blow_set Y j0 Z) (g, z)

lemma blow_mk_eq {g g' : P} {z z' : Z.X} : blow_mk Y j0 Z g z = blow_mk Y j0 Z g' z' ↔
    ∃ b : stabilizer P (Y.v j0), g = g' * (b : P) ∧ z' = b • z :=
  Quotient.eq (r := blow_set Y j0 Z)

lemma blow_mk_mul (g : P) (b : stabilizer P (Y.v j0)) (z : Z.X) :
    blow_mk Y j0 Z g (b • z) = blow_mk Y j0 Z (g * b) z :=
  ((blow_mk_eq Y j0 Z).mpr ⟨b, rfl, rfl⟩).symm

lemma blow_ind {C : BInd Y j0 Z → Prop} (h : ∀ g z, C (blow_mk Y j0 Z g z)) (u) : C u := by
  induction u using Quotient.inductionOn with
  | h p => exact h p.1 p.2

instance blow_act : MulAction P (BInd Y j0 Z) where
  smul g := Quotient.map (sa := blow_set Y j0 Z) (sb := blow_set Y j0 Z)
    (fun p => (g * p.1, p.2)) (fun p q ⟨b, h, h'⟩ => ⟨b, by simp only [h, mul_assoc], h'⟩)
  one_smul u := by
    induction u using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk (blow_set Y j0 Z)) (Prod.ext (one_mul _) rfl)
  mul_smul g h u := by
    induction u using Quotient.inductionOn with
    | h p => exact congrArg (Quotient.mk (blow_set Y j0 Z)) (Prod.ext (mul_assoc _ _ _) rfl)

lemma blow_smul (g h : P) (z : Z.X) :
    g • blow_mk Y j0 Z h z = blow_mk Y j0 Z (g * h) z := rfl

def BOut : Type := {x : Y.X // ∀ g : P, x ≠ g • Y.v j0}

instance blow_actO : MulAction P (BOut Y j0) where
  smul g x := ⟨g • x.1, fun k h => x.2 (g⁻¹ * k) (by rw [mul_smul, ← h, inv_smul_smul])⟩
  one_smul x := Subtype.ext (one_smul P x.1)
  mul_smul g h x := Subtype.ext (mul_smul g h x.1)

lemma blow_smulO (g : P) (x : BOut Y j0) : (g • x).1 = g • x.1 := rfl

def BX : Type := BOut Y j0 ⊕ BInd Y j0 Z

instance blow_actX : MulAction P (BX Y j0 Z) where
  smul g := Sum.map (fun x => g • x) (fun q => g • q)
  one_smul u := by
    rcases u with x | q
    · exact congrArg Sum.inl (one_smul P x)
    · exact congrArg Sum.inr (one_smul P q)
  mul_smul g h u := by
    rcases u with x | q
    · exact congrArg Sum.inl (mul_smul g h x)
    · exact congrArg Sum.inr (mul_smul g h q)

def blow_l (x : BOut Y j0) : BX Y j0 Z := Sum.inl x
def blow_r (q : BInd Y j0 Z) : BX Y j0 Z := Sum.inr q

lemma blow_sl (g : P) (x : BOut Y j0) : g • blow_l Y j0 Z x = blow_l Y j0 Z (g • x) := rfl
lemma blow_sr (g : P) (q : BInd Y j0 Z) : g • blow_r Y j0 Z q = blow_r Y j0 Z (g • q) := rfl

lemma blow_indX {C : BX Y j0 Z → Prop} (h : ∀ x, C (blow_l Y j0 Z x))
    (h' : ∀ g z, C (blow_r Y j0 Z (blow_mk Y j0 Z g z))) (u) : C u := by
  rcases u with x | q
  · exact h x
  · exact blow_ind Y j0 Z (C := fun q => C (Sum.inr q)) h' q

def blow_p : BX Y j0 Z → Y.X :=
  Sum.elim (fun x => x.1) (Quotient.lift (fun p : P × Z.X => p.1 • Y.v j0) (by
    rintro p q ⟨b, h, _⟩
    rw [h, mul_smul, b.2]))

lemma blow_pl (x : BOut Y j0) : blow_p Y j0 Z (blow_l Y j0 Z x) = x.1 := rfl
lemma blow_pr (g : P) (z : Z.X) :
    blow_p Y j0 Z (blow_r Y j0 Z (blow_mk Y j0 Z g z)) = g • Y.v j0 := rfl

lemma blow_p_smul (g : P) (u : BX Y j0 Z) : blow_p Y j0 Z (g • u) = g • blow_p Y j0 Z u := by
  induction u using blow_indX Y j0 Z with
  | h x => rfl
  | h' h z => exact mul_smul g h (Y.v j0)

open Classical in
noncomputable def blow_att (z0 : Z.X) (x : Y.X) : BX Y j0 Z :=
  if h : ∃ g : P, x = g • Y.v j0 then blow_r Y j0 Z (blow_mk Y j0 Z h.choose z0)
  else blow_l Y j0 Z ⟨x, fun g hg => h ⟨g, hg⟩⟩

lemma blow_p_att (z0 : Z.X) (x : Y.X) : blow_p Y j0 Z (blow_att Y j0 Z z0 x) = x := by
  unfold blow_att
  split_ifs with h
  · exact h.choose_spec.symm
  · rfl

noncomputable def blow_a (z0 : Z.X) : Y.I ⊕ Z.I → BX Y j0 Z :=
  Sum.elim (fun i => blow_att Y j0 Z z0 (Y.a i))
    (fun i => blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.a i)))

noncomputable def blow_b (z0 : Z.X) : Y.I ⊕ Z.I → BX Y j0 Z :=
  Sum.elim (fun i => blow_att Y j0 Z z0 (Y.b i))
    (fun i => blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.b i)))

def blow_v : {j : Y.J // j ≠ j0} ⊕ Z.J → BX Y j0 Z :=
  Sum.elim (fun j => blow_l Y j0 Z ⟨Y.v j.1, fun g h => j.2 (Y.inj g j.1 j0 h)⟩)
    (fun k => blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.v k)))

-- Saturated sets contain whole fibres.
lemma blow_fib (S : Set (BX Y j0 Z))
    (hS : ∀ (g : P) (i : Z.I), g • blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.a i)) ∈ S ↔
      g • blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.b i)) ∈ S)
    (u u' : BX Y j0 Z) (h : blow_p Y j0 Z u = blow_p Y j0 Z u') (hu : u ∈ S) : u' ∈ S := by
  induction u using blow_indX Y j0 Z with
  | h x =>
    induction u' using blow_indX Y j0 Z with
    | h x' =>
      have e : x = x' := Subtype.ext h
      exact e ▸ hu
    | h' g z => exact (x.2 g h).elim
  | h' g z =>
    induction u' using blow_indX Y j0 Z with
    | h x' => exact (x'.2 g h.symm).elim
    | h' g' z' =>
      have hb : g⁻¹ * g' ∈ stabilizer P (Y.v j0) := by
        rw [mem_stabilizer_iff, mul_smul, ← show g • Y.v j0 = g' • Y.v j0 from h, inv_smul_smul]
      let b : stabilizer P (Y.v j0) := ⟨g⁻¹ * g', hb⟩
      have key := Z.conn {z | blow_r Y j0 Z (blow_mk Y j0 Z g z) ∈ S} ⟨z, hu⟩ (fun c i => by
        have := hS (g * c) i
        simp only [blow_sr, blow_smul, mul_one] at this
        simp only [Set.mem_ofPred_eq, blow_mk_mul]
        exact this) (b • z')
      simp only [Set.mem_ofPred_eq, blow_mk_mul] at key
      have e : g * (b : P) = g' := mul_inv_cancel_left g g'
      rwa [e] at key

-- A potential on the induced part.
lemma blow_pot_r (κ : P → Z.I → ZMod 2) : ∃ ψ : BInd Y j0 Z → ZMod 2, ∀ (g : P) (i : Z.I),
    ψ (blow_mk Y j0 Z g (Z.b i)) = ψ (blow_mk Y j0 Z g (Z.a i)) + κ g i := by
  choose φ hφ using fun c : P ⧸ stabilizer P (Y.v j0) =>
    Z.pot (fun b i => κ (Quotient.out c * (b : P)) i)
  have hm (g : P) : (Quotient.out (QuotientGroup.mk g : P ⧸ stabilizer P (Y.v j0)))⁻¹ * g ∈
      stabilizer P (Y.v j0) := by
    rw [← QuotientGroup.eq]
    exact QuotientGroup.out_eq' _
  refine ⟨Quotient.lift (fun p : P × Z.X => φ (QuotientGroup.mk p.1)
    ((⟨_, hm p.1⟩ : stabilizer P (Y.v j0)) • p.2)) ?_, ?_⟩
  · rintro ⟨g, z⟩ ⟨g', z'⟩ ⟨b, h, h'⟩
    simp only at h h'
    have hc : (QuotientGroup.mk g : P ⧸ stabilizer P (Y.v j0)) = QuotientGroup.mk g' := by
      rw [h]
      exact QuotientGroup.mk_mul_of_mem g' b.2
    change φ (QuotientGroup.mk g) ((⟨_, hm g⟩ : stabilizer P (Y.v j0)) • z) =
      φ (QuotientGroup.mk g') ((⟨_, hm g'⟩ : stabilizer P (Y.v j0)) • z')
    rw [h', smul_smul]
    have e : (⟨_, hm g⟩ : stabilizer P (Y.v j0)) = ⟨_, hm g'⟩ * b := by
      apply Subtype.ext
      change (Quotient.out (QuotientGroup.mk g : P ⧸ stabilizer P (Y.v j0)))⁻¹ * g =
        (Quotient.out (QuotientGroup.mk g' : P ⧸ stabilizer P (Y.v j0)))⁻¹ * g' * (b : P)
      rw [hc, mul_assoc, ← h]
    rw [e, hc]
  · intro g i
    have := hφ (QuotientGroup.mk g) ⟨_, hm g⟩ i
    rw [mul_inv_cancel_left] at this
    exact this

lemma blow_stab_l (x : BOut Y j0) :
    stabilizer P (blow_l Y j0 Z x) = stabilizer P x.1 := by
  ext g
  simp only [mem_stabilizer_iff, blow_sl]
  constructor
  · intro h
    exact congrArg (blow_p Y j0 Z) h
  · intro h
    exact congrArg (blow_l Y j0 Z) (Subtype.ext h)

lemma blow_stab_r (z : Z.X) : stabilizer P (blow_r Y j0 Z (blow_mk Y j0 Z 1 z)) =
    (stabilizer (stabilizer P (Y.v j0)) z).map (stabilizer P (Y.v j0)).subtype := by
  ext g
  simp only [mem_stabilizer_iff, blow_sr, blow_smul, mul_one, Subgroup.mem_map]
  constructor
  · intro h
    have h' : blow_mk Y j0 Z g z = blow_mk Y j0 Z 1 z := Sum.inr_injective h
    obtain ⟨b, hb, hz⟩ := (blow_mk_eq Y j0 Z).mp h'
    exact ⟨b, hz.symm, by rw [hb, one_mul]; rfl⟩
  · rintro ⟨b, hb, rfl⟩
    refine congrArg (blow_r Y j0 Z) ((blow_mk_eq Y j0 Z).mpr ⟨b, (one_mul _).symm, hb.symm⟩)

lemma blow_fgmap {G G' : Type} [Group G] [Group G'] (f : G →* G') {K : Subgroup G}
    (h : K.FG) : (K.map f).FG := by
  classical
  obtain ⟨S, rfl⟩ := h
  exact ⟨S.image f, by rw [Finset.coe_image, ← MonoidHom.map_closure]⟩

lemma blow_fg (u : BX Y j0 Z) : (stabilizer P u).FG := by
  induction u using blow_indX Y j0 Z with
  | h x =>
    rw [blow_stab_l]
    exact Y.fg x.1
  | h' g z =>
    have e : blow_r Y j0 Z (blow_mk Y j0 Z g z) =
        g • blow_r Y j0 Z (blow_mk Y j0 Z 1 z) := by
      rw [blow_sr, blow_smul, mul_one]
    rw [e, stabilizer_smul_eq_stabilizer_map_conj, blow_stab_r]
    exact blow_fgmap _ (blow_fgmap _ (Z.fg z))

noncomputable def blow_tr (z0 : Z.X) : Tr P where
  X := BX Y j0 Z
  I := Y.I ⊕ Z.I
  J := {j : Y.J // j ≠ j0} ⊕ Z.J
  finJ := by classical exact inferInstance
  a := blow_a Y j0 Z z0
  b := blow_b Y j0 Z z0
  v := blow_v Y j0 Z
  conn := by
    intro S hS h u
    have hr : ∀ (g : P) (i : Z.I), g • blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.a i)) ∈ S ↔
      g • blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.b i)) ∈ S := fun g i => h g (Sum.inr i)
    have hl : ∀ (g : P) (i : Y.I), g • blow_att Y j0 Z z0 (Y.a i) ∈ S ↔
      g • blow_att Y j0 Z z0 (Y.b i) ∈ S := fun g i => h g (Sum.inl i)
    have hf := blow_fib Y j0 Z S hr
    have pa (g : P) (x : Y.X) : blow_p Y j0 Z (g • blow_att Y j0 Z z0 x) = g • x := by
      rw [blow_p_smul, blow_p_att]
    obtain ⟨s, hs⟩ := hS
    have key := Y.conn {x | ∃ u ∈ S, blow_p Y j0 Z u = x} ⟨_, s, hs, rfl⟩ (fun g i => by
      constructor
      · rintro ⟨u, hu, e⟩
        exact ⟨_, (hl g i).mp (hf u _ (e.trans (pa g _).symm) hu), pa g _⟩
      · rintro ⟨u, hu, e⟩
        exact ⟨_, (hl g i).mpr (hf u _ (e.trans (pa g _).symm) hu), pa g _⟩)
      (blow_p Y j0 Z u)
    obtain ⟨u', hu', e⟩ := key
    exact hf u' u e hu'
  pot := by
    intro κ
    obtain ⟨ψ, hψ⟩ := blow_pot_r Y j0 Z (fun g i => κ g (Sum.inr i))
    let Ψ : BX Y j0 Z → ZMod 2 := Sum.elim (fun _ => 0) ψ
    obtain ⟨φ, hφ⟩ := Y.pot (fun g i => κ g (Sum.inl i) + Ψ (g • blow_att Y j0 Z z0 (Y.a i)) +
      Ψ (g • blow_att Y j0 Z z0 (Y.b i)))
    refine ⟨fun u => φ (blow_p Y j0 Z u) + Ψ u, ?_⟩
    have two : ∀ c : ZMod 2, c + c = 0 := by decide
    rintro g (i | i)
    · change φ (blow_p Y j0 Z (g • blow_att Y j0 Z z0 (Y.b i))) +
        Ψ (g • blow_att Y j0 Z z0 (Y.b i)) =
        φ (blow_p Y j0 Z (g • blow_att Y j0 Z z0 (Y.a i))) +
        Ψ (g • blow_att Y j0 Z z0 (Y.a i)) + κ g (Sum.inl i)
      rw [blow_p_smul, blow_p_smul, blow_p_att, blow_p_att, hφ]
      have := two (Ψ (g • blow_att Y j0 Z z0 (Y.b i)))
      linear_combination this
    · change φ (blow_p Y j0 Z (g • blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.b i)))) +
        ψ (g • blow_mk Y j0 Z 1 (Z.b i)) =
        φ (blow_p Y j0 Z (g • blow_r Y j0 Z (blow_mk Y j0 Z 1 (Z.a i)))) +
        ψ (g • blow_mk Y j0 Z 1 (Z.a i)) + κ g (Sum.inr i)
      rw [blow_p_smul, blow_p_smul, blow_pr, blow_pr, blow_smul, blow_smul, mul_one, hψ]
      ring
  orb := by
    intro u
    induction u using blow_indX Y j0 Z with
    | h x =>
      obtain ⟨g, j, h⟩ := Y.orb x.1
      have hj : j ≠ j0 := by
        rintro rfl
        exact x.2 g h
      exact ⟨g, Sum.inl ⟨j, hj⟩, congrArg (blow_l Y j0 Z) (Subtype.ext h)⟩
    | h' g z =>
      obtain ⟨b, k, h⟩ := Z.orb z
      refine ⟨g * b, Sum.inr k, congrArg (blow_r Y j0 Z) ?_⟩
      rw [h, blow_mk_mul]
      exact congrArg (fun q => blow_mk Y j0 Z q (Z.v k)) (mul_one _).symm
  inj := by
    rintro g (j | k) (j' | k') h
    · have e : j.1 = j'.1 := Y.inj g _ _ (congrArg (blow_p Y j0 Z) h)
      exact congrArg Sum.inl (Subtype.ext e)
    · cases h
    · cases h
    · have h' : blow_mk Y j0 Z 1 (Z.v k) = blow_mk Y j0 Z (g * 1) (Z.v k') := Sum.inr_injective h
      obtain ⟨b, _, hz⟩ := (blow_mk_eq Y j0 Z).mp h'
      exact congrArg Sum.inr (Z.inj b _ _ hz).symm
  fg := blow_fg Y j0 Z

lemma blow_psi (R : Subgroup P) (z0 : Z.X) : psi R (blow_tr Y j0 Z z0) =
    psi R Y + wt R Y j0 + psi (R.subgroupOf (stabilizer P (Y.v j0))) Z := by
  classical
  have hI : Fintype.card (blow_tr Y j0 Z z0).I = Fintype.card Y.I + Fintype.card Z.I :=
    Fintype.card_sum
  have hl (j : {j : Y.J // j ≠ j0}) : wt R (blow_tr Y j0 Z z0) (Sum.inl j) = wt R Y j.1 := by
    have e : stabilizer P ((blow_tr Y j0 Z z0).v (Sum.inl j)) = stabilizer P (Y.v j.1) :=
      blow_stab_l Y j0 Z _
    unfold wt
    rw [e]
  have hr (k : Z.J) : wt R (blow_tr Y j0 Z z0) (Sum.inr k) =
      wt (R.subgroupOf (stabilizer P (Y.v j0))) Z k := by
    have e : stabilizer P ((blow_tr Y j0 Z z0).v (Sum.inr k)) =
      (stabilizer (stabilizer P (Y.v j0)) (Z.v k)).map (stabilizer P (Y.v j0)).subtype :=
      blow_stab_r Y j0 Z _
    have e' : ((stabilizer (stabilizer P (Y.v j0)) (Z.v k)).map
        (stabilizer P (Y.v j0)).subtype ≤ R) =
        (stabilizer (stabilizer P (Y.v j0)) (Z.v k) ≤ R.subgroupOf (stabilizer P (Y.v j0))) :=
      propext Subgroup.map_le_iff_le_comap
    unfold wt
    simp only [e, e']
  have hJ : ∑ j, wt R (blow_tr Y j0 Z z0) j =
      ∑ j : {j : Y.J // j ≠ j0}, wt R Y j.1 +
      ∑ k, wt (R.subgroupOf (stabilizer P (Y.v j0))) Z k := by
    rw [← Finset.sum_congr rfl (fun j _ => hl j), ← Finset.sum_congr rfl (fun k _ => hr k)]
    convert Fintype.sum_sum_type (fun j => wt R (blow_tr Y j0 Z z0) j) using 1
    exact Fintype.sum_equiv (Equiv.refl _) _ _ (fun _ => rfl)
  have hs := Fintype.sum_eq_add_sum_subtype_ne (fun j => wt R Y j) j0
  unfold psi
  rw [hI, hJ, hs]
  push_cast
  ring

end Blow

theorem blow {P : Type} [Group P] (R : Subgroup P) [R.Normal] (Y : Tr P) (j0 : Y.J)
    (Z : Tr (stabilizer P (Y.v j0))) (z0 : Z.X) :
    ∃ Y2 : Tr P,
      psi R Y2 = psi R Y + wt R Y j0 + psi (R.subgroupOf (stabilizer P (Y.v j0))) Z ∧
      (∀ x : Y.X, (∀ g : P, x ≠ g • Y.v j0) → ∃ x2 : Y2.X, stabilizer P x2 = stabilizer P x) ∧
      (∀ z : Z.X, ∃ x2 : Y2.X, stabilizer P x2 =
        (stabilizer (stabilizer P (Y.v j0)) z).map (stabilizer P (Y.v j0)).subtype) :=
  ⟨blow_tr Y j0 Z z0, blow_psi Y j0 Z R z0,
    fun x hx => ⟨blow_l Y j0 Z ⟨x, hx⟩, blow_stab_l Y j0 Z ⟨x, hx⟩⟩,
    fun z => ⟨blow_r Y j0 Z (blow_mk Y j0 Z 1 z), blow_stab_r Y j0 Z z⟩⟩

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

section TgtA
variable {P : Type} [Group P]

lemma tgt_zmod (x : ZMod 2) : x + 1 ≠ x := by
  revert x; decide

lemma tgt_ell (Y : Tr P) (N : Subgroup P) [hn : N.Normal] (hN : Elliptic Y N) :
    N ≤ Subgroup.closure {g | g ∈ N ∧ ∃ x : Y.X, g • x = x} := by
  refine hN.trans ((Subgroup.closure_le _).mpr ?_)
  intro g hg
  obtain ⟨a, ⟨ha, x, hx⟩, hc⟩ := Group.mem_conjugatesOfSet_iff.mp hg
  obtain ⟨c, rfl⟩ := isConj_iff.mp hc
  refine Subgroup.subset_closure ⟨hn.conj_mem a ha c, c • x, ?_⟩
  rw [← mul_smul, inv_mul_cancel_right, mul_smul, hx]

theorem twall (Y : Tr P) (N : Subgroup P) [N.Normal] (hN : Elliptic Y N)
    (g0 : P) (i0 : Y.I) : ∃ φ : Tq Y N → ZMod 2, ∀ (g : P) (i : Y.I),
      (φ (tmk Y N (g • Y.a i)) ≠ φ (tmk Y N (g • Y.b i)) ↔ (g * g0⁻¹ ∈ N ∧ i = i0)) := by
  classical
  let κ : P → Y.I → ZMod 2 := fun g i => if g * g0⁻¹ ∈ N ∧ i = i0 then 1 else 0
  have hκ : ∀ n ∈ N, ∀ g i, κ (n * g) i = κ g i := by
    intro n hn g i
    have : (n * g * g0⁻¹ ∈ N ∧ i = i0) ↔ (g * g0⁻¹ ∈ N ∧ i = i0) := by
      rw [mul_assoc, N.mul_mem_cancel_left hn]
    exact if_congr this rfl rfl
  obtain ⟨φ, hφ⟩ := Y.pot κ
  have diff : ∀ n ∈ N, ∀ x y : Y.X, φ (n • x) - φ x = φ (n • y) - φ y := by
    intro n hn x y
    refine Y.conn {y | φ (n • x) - φ x = φ (n • y) - φ y} ⟨x, rfl⟩ ?_ y
    intro g i
    have h1 := hφ g i
    have h2 := hφ (n * g) i
    rw [hκ n hn, mul_smul, mul_smul] at h2
    have h3 : φ (n • g • Y.b i) - φ (g • Y.b i) = φ (n • g • Y.a i) - φ (g • Y.a i) := by
      rw [h1, h2]; ring
    simp only [Set.mem_ofPred_eq, h3]
  have inv : ∀ n ∈ N, ∀ x, φ (n • x) = φ x := by
    intro n hn
    have hn' := tgt_ell Y N hN hn
    induction hn' using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨hg, x0, h0⟩ := hg
      intro x
      have h := diff g hg x x0
      rw [h0, sub_self] at h
      exact sub_eq_zero.mp h
    | one => intro x; rw [one_smul]
    | mul a b ha hb iha ihb =>
      have cl : ∀ c ∈ Subgroup.closure {g | g ∈ N ∧ ∃ x : Y.X, g • x = x}, c ∈ N :=
        fun c hc => ((Subgroup.closure_le N).mpr (fun g hg => hg.1)) hc
      intro x
      rw [mul_smul, iha (cl a ha), ihb (cl b hb)]
    | inv a ha iha =>
      have cl : a ∈ N := ((Subgroup.closure_le N).mpr (fun g hg => hg.1)) ha
      intro x
      have := iha cl (a⁻¹ • x)
      rw [smul_inv_smul] at this
      exact this.symm
  refine ⟨Quotient.lift φ (fun x y h => ?_), fun g i => ?_⟩
  · obtain ⟨n, hn, rfl⟩ := h
    exact (inv n hn x).symm
  · change φ (g • Y.a i) ≠ φ (g • Y.b i) ↔ _
    rw [hφ g i]
    by_cases h : g * g0⁻¹ ∈ N ∧ i = i0
    · have : κ g i = 1 := if_pos h
      rw [this]
      exact iff_of_true (tgt_zmod _).symm h
    · have : κ g i = 0 := if_neg h
      rw [this, add_zero]
      exact iff_of_false (fun h => h rfl) h

theorem tstabv (Y : Tr P) (N : Subgroup P) [N.Normal] (x : Y.X) :
    stabilizer P (tmk Y N x) = stabilizer P x ⊔ N := by
  apply le_antisymm
  · intro g hg
    rw [mem_stabilizer_iff, tmk_smul, tmk_eq] at hg
    obtain ⟨n, hn, h⟩ := hg
    have h1 : n * g ∈ stabilizer P x := by
      rw [mem_stabilizer_iff, mul_smul]; exact h.symm
    have : g = n⁻¹ * (n * g) := (inv_mul_cancel_left n g).symm
    rw [this]
    exact Subgroup.mul_mem _ ((le_sup_right : N ≤ stabilizer P x ⊔ N) (N.inv_mem hn))
      ((le_sup_left : stabilizer P x ≤ stabilizer P x ⊔ N) h1)
  · refine sup_le (fun g hg => ?_) (fun n hn => ?_)
    · rw [mem_stabilizer_iff, tmk_smul, mem_stabilizer_iff.mp hg]
    · rw [mem_stabilizer_iff, tmk_smul, tmk_eq]
      exact ⟨n⁻¹, N.inv_mem hn, (inv_smul_smul n x).symm⟩

theorem ttriv (Y : Tr P) (N : Subgroup P) [N.Normal]
    (n : P) (hn : n ∈ N) (u : Tq Y N) : n • u = u := by
  induction u using Quotient.inductionOn with
  | h x =>
    change n • tmk Y N x = tmk Y N x
    rw [tmk_smul, tmk_eq]
    exact ⟨n⁻¹, N.inv_mem hn, (inv_smul_smul n x).symm⟩

theorem tadj_smul (Y : Tr P) (N : Subgroup P) [N.Normal]
    (g : P) (u v : Tq Y N) (h : tadj Y N u v) : tadj Y N (g • u) (g • v) := by
  obtain ⟨k, i, h⟩ := h
  refine ⟨g * k, i, ?_⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨by rw [tmk_smul, mul_smul], by rw [tmk_smul, mul_smul]⟩
  · exact Or.inr ⟨by rw [tmk_smul, mul_smul], by rw [tmk_smul, mul_smul]⟩

theorem tadj_symm (Y : Tr P) (N : Subgroup P)
    (u v : Tq Y N) (h : tadj Y N u v) : tadj Y N v u := by
  obtain ⟨k, i, h⟩ := h
  exact ⟨k, i, h.symm.imp And.symm And.symm⟩

theorem tpath (Y : Tr P) (N : Subgroup P) (hI : Nonempty Y.I)
    (u v : Tq Y N) : Relation.TransGen (tadj Y N) u v := by
  have reach : ∀ u v : Tq Y N, Relation.ReflTransGen (tadj Y N) u v := by
    intro u v
    obtain ⟨x0, rfl⟩ := Quotient.exists_rep u
    obtain ⟨y0, rfl⟩ := Quotient.exists_rep v
    refine Y.conn {y | Relation.ReflTransGen (tadj Y N) (tmk Y N x0) (tmk Y N y)}
      ⟨x0, Relation.ReflTransGen.refl⟩ ?_ y0
    intro g i
    exact ⟨fun h => h.tail ⟨g, i, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨g, i, Or.inr ⟨rfl, rfl⟩⟩⟩
  obtain ⟨i⟩ := hI
  exact Relation.TransGen.trans_right (reach u (tmk Y N ((1 : P) • Y.a i)))
    (Relation.TransGen.trans_left (Relation.TransGen.single ⟨1, i, Or.inl ⟨rfl, rfl⟩⟩) (reach _ v))

-- The wall of an oriented edge.
lemma tgt_edge (Y : Tr P) (N : Subgroup P) [N.Normal] (hN : Elliptic Y N)
    (u v : Tq Y N) (h : tadj Y N u v) : ∃ φ : Tq Y N → ZMod 2, φ u ≠ φ v ∧
      (∀ u' v', tadj Y N u' v' → φ u' ≠ φ v' → (u' = u ∧ v' = v) ∨ (u' = v ∧ v' = u)) ∧
      (∀ g : P, φ (g • u) ≠ φ (g • v) → g ∈ N) := by
  obtain ⟨g0, i0, h⟩ := h
  obtain ⟨φ, hφ⟩ := twall Y N hN g0 i0
  have base := (hφ g0 i0).mpr ⟨by rw [mul_inv_cancel]; exact N.one_mem, rfl⟩
  have same : ∀ g, g * g0⁻¹ ∈ N → ∀ x : Y.X, tmk Y N (g • x) = tmk Y N (g0 • x) := by
    intro g hg x
    refine (tmk_eq.mpr ⟨g * g0⁻¹, hg, ?_⟩).symm
    rw [← mul_smul, inv_mul_cancel_right]
  refine ⟨φ, ?_, ?_, ?_⟩
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact base
    · exact base.symm
  · rintro u' v' ⟨g, i, h'⟩ hne
    have key : g * g0⁻¹ ∈ N ∧ i = i0 := by
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (hφ g i).mp hne
      · exact (hφ g i).mp hne.symm
    obtain ⟨hg, rfl⟩ := key
    rw [same g hg, same g hg] at h'
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · intro g hne
    have key : g * g0 * g0⁻¹ ∈ N ∧ i0 = i0 := by
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [tmk_smul, tmk_smul, ← mul_smul, ← mul_smul] at hne
        exact (hφ _ _).mp hne
      · rw [tmk_smul, tmk_smul, ← mul_smul, ← mul_smul] at hne
        exact (hφ _ _).mp hne.symm
    simpa using key.1

theorem tstab (Y : Tr P) (N : Subgroup P) [N.Normal] (hN : Elliptic Y N)
    (u v : Tq Y N) (h : tadj Y N u v) (g : P) (hu : g • u = u) (hv : g • v = v) : g ∈ N := by
  obtain ⟨φ, h1, -, h3⟩ := tgt_edge Y N hN u v h
  exact h3 g (by rw [hu, hv]; exact h1)

theorem tflip (Y : Tr P) (N : Subgroup P) [N.Normal] (hN : Elliptic Y N)
    (u v : Tq Y N) (h : tadj Y N u v) (g : P) (hu : g • u = v) (hv : g • v = u) : False := by
  obtain ⟨φ, h1, -, h3⟩ := tgt_edge Y N hN u v h
  have hg := h3 g (by rw [hu, hv]; exact h1.symm)
  rw [ttriv Y N g hg] at hu
  exact h1 (congrArg φ hu)

lemma tgt_app (Y : Tr P) (N : Subgroup P) {u v w : Tq Y N} {l l' : List (Tq Y N × Tq Y N)}
    (h : TW Y N u l v) (h' : TW Y N v l' w) : TW Y N u (l ++ l') w := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact TW.cons a (ih h')

lemma tgt_split (Y : Tr P) (N : Subgroup P) (l1 : List (Tq Y N × Tq Y N)) :
    ∀ {u w : Tq Y N} {l2 : List (Tq Y N × Tq Y N)}, TW Y N u (l1 ++ l2) w →
      ∃ v, TW Y N u l1 v ∧ TW Y N v l2 w := by
  induction l1 with
  | nil => exact fun {u w l2} h => ⟨u, TW.nil u, h⟩
  | cons d l1 ih =>
    intro u w l2 h
    cases h with
    | cons a h =>
      obtain ⟨v, h1, h2⟩ := ih h
      exact ⟨v, TW.cons a h1, h2⟩

lemma tgt_cross (Y : Tr P) (N : Subgroup P) (φ : Tq Y N → ZMod 2) {u v : Tq Y N}
    {l : List (Tq Y N × Tq Y N)} (h : TW Y N v l u) (hne : φ v ≠ φ u) :
    ∃ p x y q, l = p ++ (x, y) :: q ∧ TW Y N v p x ∧ tadj Y N x y ∧ TW Y N y q u ∧
      φ x = φ v ∧ φ y ≠ φ v := by
  induction h with
  | nil => exact absurd rfl hne
  | @cons a b c l e h ih =>
    by_cases hb : φ b = φ a
    · obtain ⟨p, x, y, q, rfl, h1, h2, h3, h4, h5⟩ := ih (by rw [hb]; exact hne)
      exact ⟨(a, b) :: p, x, y, q, rfl, TW.cons e h1, h2, h3, h4.trans hb, by rw [← hb]; exact h5⟩
    · exact ⟨[], a, b, l, rfl, TW.nil a, e, h, rfl, hb⟩

lemma tgt_back (Y : Tr P) (N : Subgroup P) [N.Normal] (hN : Elliptic Y N) (n : ℕ) :
    ∀ (l : List (Tq Y N × Tq Y N)) (u : Tq Y N), l.length ≤ n → TW Y N u l u →
      l = [] ∨ ∃ l1 d l2, l = l1 ++ d :: d.swap :: l2 ∧ TW Y N u (l1 ++ l2) u := by
  induction n with
  | zero => exact fun l u hl _ => Or.inl (List.length_eq_zero_iff.mp (Nat.le_zero.mp hl))
  | succ n ih =>
    intro l u hl h
    cases h with
    | nil => exact Or.inl rfl
    | @cons _ v _ l' e h =>
      right
      obtain ⟨φ, h1, h2, -⟩ := tgt_edge Y N hN u v e
      obtain ⟨p, x, y, q, rfl, hp, a, hq, hx, hy⟩ := tgt_cross Y N φ h h1.symm
      have hxy : x = v ∧ y = u := by
        rcases h2 x y a (by rw [hx]; exact hy.symm) with ⟨rfl, rfl⟩ | h
        · exact absurd hx h1
        · exact h
      obtain ⟨rfl, rfl⟩ := hxy
      have hlen : p.length ≤ n := by
        simp only [List.length_cons, List.length_append] at hl
        omega
      rcases ih p _ hlen hp with rfl | ⟨l1, d, l2, rfl, h3⟩
      · exact ⟨[], (y, x), q, rfl, hq⟩
      · refine ⟨(y, x) :: l1, d, l2 ++ (x, y) :: q, ?_, ?_⟩
        · simp only [List.cons_append, List.append_assoc]
        · rw [List.cons_append, ← List.append_assoc]
          exact TW.cons e (tgt_app Y N h3 (TW.cons a hq))

theorem tback (Y : Tr P) (N : Subgroup P) [N.Normal] (hN : Elliptic Y N)
    (l : List (Tq Y N × Tq Y N)) (h : ∃ u, TW Y N u l u) :
    l = [] ∨ ∃ l1 d l2, l = l1 ++ d :: d.swap :: l2 ∧ ∃ u, TW Y N u (l1 ++ l2) u := by
  obtain ⟨u, h⟩ := h
  rcases tgt_back Y N hN _ l u le_rfl h with h | ⟨l1, d, l2, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨l1, d, l2, h1, u, h2⟩

end TgtA

section TgtB
variable {P : Type} [Group P]

-- Two edges with the same far end point agree.
lemma tgt_far (Y : Tr P) (N : Subgroup P) (S : Set (Tq Y N)) (hS : S.Nonempty)
    [N.Normal] (hSg : ∀ (g : P), ∀ u ∈ S, g • u ∈ S)
    (i i' : Y.I) (u u' : Y.X) (φ φ' : Tq Y N → ZMod 2) (c c' : ZMod 2)
    (hu : u = Y.a i ∨ u = Y.b i) (hu' : u' = Y.a i' ∨ u' = Y.b i')
    (hφ : ∀ (g : P) (l : Y.I),
      (φ (tmk Y N (g • Y.a l)) ≠ φ (tmk Y N (g • Y.b l)) ↔ (g * (1 : P)⁻¹ ∈ N ∧ l = i)))
    (hφ' : ∀ (g : P) (l : Y.I),
      (φ' (tmk Y N (g • Y.a l)) ≠ φ' (tmk Y N (g • Y.b l)) ↔ (g * (1 : P)⁻¹ ∈ N ∧ l = i')))
    (hc : ∀ x ∈ S, φ x = c) (hc' : ∀ x ∈ S, φ' x = c')
    (hn : φ (tmk Y N u) ≠ c) (hn' : φ' (tmk Y N u') ≠ c')
    (g : P) (hg : tmk Y N u' = g • tmk Y N u) : g ∈ N ∧ i = i' := by
  by_contra hcon
  have nc : ∀ h : P, h ∈ N → ∀ x : Y.X, tmk Y N (h • x) = tmk Y N x :=
    fun h hh x => (tmk_eq.mpr ⟨h, hh, rfl⟩).symm
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨x0, rfl⟩ := Quotient.exists_rep s0
  have all := Y.conn {x | φ' (tmk Y N x) = c' ∧ φ (g⁻¹ • tmk Y N x) = c}
    ⟨x0, hc' _ hs0, hc _ (hSg _ _ hs0)⟩ ?_ u'
  · exact hn' all.1
  · intro h l
    simp only [Set.mem_ofPred_eq]
    have e1 := hφ' h l
    have e2 := hφ (g⁻¹ * h) l
    rw [inv_one, mul_one] at e1 e2
    rw [mul_smul, mul_smul, ← tmk_smul, ← tmk_smul] at e2
    have far : φ (g⁻¹ • tmk Y N u') ≠ c := by rw [hg, inv_smul_smul]; exact hn
    by_cases h1 : φ' (tmk Y N (h • Y.a l)) = φ' (tmk Y N (h • Y.b l))
    · by_cases h2 : φ (g⁻¹ • tmk Y N (h • Y.a l)) = φ (g⁻¹ • tmk Y N (h • Y.b l))
      · rw [h1, h2]
      · obtain ⟨hh, rfl⟩ := e2.mp h2
        have hx : ∀ x : Y.X, tmk Y N (h • x) = g • tmk Y N x := by
          intro x
          rw [← nc _ hh x, tmk_smul, ← mul_smul, mul_inv_cancel_left]
        have hmem : φ' (tmk Y N (h • Y.a l)) ≠ c' := by
          rcases hu with rfl | rfl
          · rw [hx, ← hg]; exact hn'
          · rw [h1, hx, ← hg]; exact hn'
        exact iff_of_false (fun t => hmem t.1) (fun t => hmem (h1.trans t.1))
    · obtain ⟨hh, rfl⟩ := e1.mp h1
      have h2 : φ (g⁻¹ • tmk Y N (h • Y.a l)) = φ (g⁻¹ • tmk Y N (h • Y.b l)) := by
        by_contra h2
        obtain ⟨hh', hl⟩ := e2.mp h2
        refine hcon ⟨?_, hl.symm⟩
        have := N.mul_mem hh (N.inv_mem hh')
        simpa using this
      have hmem : φ (g⁻¹ • tmk Y N (h • Y.a l)) ≠ c := by
        rcases hu' with rfl | rfl
        · rw [nc h hh]; exact far
        · rw [h2, nc h hh]; exact far
      exact iff_of_false (fun t => hmem t.2) (fun t => hmem (h2.trans t.2))

theorem count (R : Subgroup P) [hRn : R.Normal] (Y : Tr P) (N : Subgroup P)
    [N.Normal] (hN : Elliptic Y N) (hNR : N ≤ R)
    (Y' : Tr P) (hne : Nonempty Y'.X)
    (L : Lab Y' (Tq Y N × Tq Y N) (Tq Y N) Prod.swap Prod.fst)
    (hadj : ∀ i, tadj Y N (L.lam i).1 (L.lam i).2) (hF : L.Folded N)
    (hinj : ∀ x x', L.f x = L.f x' → ∃ n ∈ N, x' = n • x) :
    psi R Y ≤ psi R Y' := by
  classical
  have fa : ∀ i, L.f (Y'.a i) = (L.lam i).1 := L.ha
  have fb : ∀ i, L.f (Y'.b i) = (L.lam i).2 := L.hb
  choose gI cI hI using hadj
  have hJ : ∀ j : Y'.J, ∃ (g : P) (k : Y.J), L.f (Y'.v j) = tmk Y N (g • Y.v k) := by
    intro j
    obtain ⟨x, hx⟩ := Quotient.exists_rep (L.f (Y'.v j))
    obtain ⟨g, k, rfl⟩ := Y.orb x
    exact ⟨g, k, hx.symm⟩
  choose gJ cJ hJ using hJ
  have far : ∀ i : {i : Y.I // i ∉ Set.range cI}, ∃ (u : Y.X) (φ : Tq Y N → ZMod 2) (c : ZMod 2),
      (u = Y.a i.1 ∨ u = Y.b i.1) ∧ (∀ (g : P) (l : Y.I),
        (φ (tmk Y N (g • Y.a l)) ≠ φ (tmk Y N (g • Y.b l)) ↔ (g * (1 : P)⁻¹ ∈ N ∧ l = i.1))) ∧
      (∀ x ∈ Set.range L.f, φ x = c) ∧ φ (tmk Y N u) ≠ c := by
    rintro ⟨i, hi⟩
    obtain ⟨φ, hφ⟩ := twall Y N hN 1 i
    obtain ⟨x0⟩ := hne
    have const : ∀ x, φ (L.f x) = φ (L.f x0) := by
      refine Y'.conn {x | φ (L.f x) = φ (L.f x0)} ⟨x0, rfl⟩ ?_
      intro g k
      have : φ (L.f (g • Y'.a k)) = φ (L.f (g • Y'.b k)) := by
        rw [L.hf, L.hf, fa, fb]
        by_contra hh
        refine hi ⟨k, ?_⟩
        rcases hI k with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, tmk_smul, tmk_smul, ← mul_smul, ← mul_smul] at hh
          exact ((hφ _ _).mp hh).2
        · rw [h1, h2, tmk_smul, tmk_smul, ← mul_smul, ← mul_smul] at hh
          exact ((hφ _ _).mp (Ne.symm hh)).2
      simp only [Set.mem_ofPred_eq, this]
    have cr := (hφ 1 i).mpr ⟨by rw [inv_one, mul_one]; exact N.one_mem, rfl⟩
    rw [one_smul, one_smul] at cr
    by_cases h : φ (tmk Y N (Y.a i)) = φ (L.f x0)
    · refine ⟨Y.b i, φ, φ (L.f x0), Or.inr rfl, hφ, ?_, fun h' => cr (h.trans h'.symm)⟩
      rintro _ ⟨x, rfl⟩
      exact const x
    · refine ⟨Y.a i, φ, φ (L.f x0), Or.inl rfl, hφ, ?_, h⟩
      rintro _ ⟨x, rfl⟩
      exact const x
  choose u φ c hu hφ hc hn using far
  choose gD dJ hD using fun i => Y.orb (u i)
  have rne : (Set.range L.f).Nonempty := ⟨_, hne.some, rfl⟩
  have rg : ∀ (g : P), ∀ x ∈ Set.range L.f, g • x ∈ Set.range L.f := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, L.hf g x⟩
  -- all vertices together
  let Φ : Y'.J ⊕ {i : Y.I // i ∉ Set.range cI} → Y.J := Sum.elim cJ dJ
  have mixed : ∀ j i, cJ j ≠ dJ i := by
    intro j i h
    refine hn i (hc i _ ⟨(gD i * (gJ j)⁻¹) • Y'.v j, ?_⟩)
    rw [L.hf, hJ, tmk_smul, ← mul_smul, inv_mul_cancel_right, h, ← hD]
  have Φinj : Function.Injective Φ := by
    rintro (j | i) (j' | i') h
    · have h : cJ j = cJ j' := h
      have e : L.f ((gJ j' * (gJ j)⁻¹) • Y'.v j) = L.f (Y'.v j') := by
        rw [L.hf, hJ, hJ, tmk_smul, ← mul_smul, inv_mul_cancel_right, h]
      obtain ⟨n, -, hn⟩ := hinj _ _ e
      rw [← mul_smul] at hn
      exact congrArg Sum.inl (Y'.inj _ _ _ hn).symm
    · exact absurd h (mixed j i')
    · exact absurd h.symm (mixed j' i)
    · have h : dJ i = dJ i' := h
      have e : tmk Y N (u i') = (gD i' * (gD i)⁻¹) • tmk Y N (u i) := by
        rw [hD i, hD i', tmk_smul, ← mul_smul, inv_mul_cancel_right, h]
      have := (tgt_far Y N (Set.range L.f) rne rg i.1 i'.1 (u i) (u i') (φ i) (φ i') (c i) (c i')
        (hu i) (hu i') (hφ i) (hφ i') (hc i) (hc i') (hn i) (hn i') _ e).2
      exact congrArg Sum.inr (Subtype.ext this)
  have conjR : ∀ (g : P) (x : Y.X), stabilizer P (g • x) ≤ R ↔ stabilizer P x ≤ R := by
    intro g x
    constructor
    · intro h k hk
      have : g * k * g⁻¹ ∈ R := h (by
        rw [mem_stabilizer_iff, ← mul_smul, inv_mul_cancel_right, mul_smul,
          mem_stabilizer_iff.mp hk])
      have := hRn.conj_mem _ this g⁻¹
      simpa [mul_assoc] using this
    · intro h k hk
      have : g⁻¹ * k * g ∈ R := h (by
        rw [mem_stabilizer_iff, mul_smul, mul_smul, mem_stabilizer_iff.mp hk, inv_smul_smul])
      have := hRn.conj_mem _ this g
      simpa [mul_assoc] using this
  have w1 : ∀ j, wt R Y (cJ j) = wt R Y' j := by
    intro j
    have e1 : stabilizer P (L.f (Y'.v j)) ≤ R ↔ stabilizer P (Y'.v j) ≤ R := by
      constructor
      · intro h g hg
        exact h (by rw [mem_stabilizer_iff, ← L.hf, mem_stabilizer_iff.mp hg])
      · intro h g hg
        rw [mem_stabilizer_iff, ← L.hf] at hg
        obtain ⟨n, hn, h'⟩ := hinj _ _ hg
        have : n * g ∈ R := h (by rw [mem_stabilizer_iff, mul_smul]; exact h'.symm)
        exact (R.mul_mem_cancel_left (hNR hn)).mp this
    have e2 : stabilizer P (L.f (Y'.v j)) ≤ R ↔ stabilizer P (Y.v (cJ j)) ≤ R := by
      rw [hJ, tstabv, sup_le_iff, conjR]
      exact ⟨fun h => h.1, fun h => ⟨h, hNR⟩⟩
    unfold wt
    exact if_congr (e2.symm.trans e1) rfl rfl
  have w2 : ∀ i, wt R Y (dJ i) = 2 := by
    intro i
    refine if_pos ((conjR (gD i) _).mp ?_)
    rw [← hD]
    intro g hg
    have e : tmk Y N (u i) = g • tmk Y N (u i) := by
      rw [tmk_smul, mem_stabilizer_iff.mp hg]
    exact hNR (tgt_far Y N (Set.range L.f) rne rg i.1 i.1 (u i) (u i) (φ i) (φ i) (c i) (c i)
        (hu i) (hu i) (hφ i) (hφ i) (hc i) (hc i) (hn i) (hn i) _ e).1
  have s1 : ∑ x, wt R Y (Φ x) ≤ ∑ j, wt R Y j := by
    rw [← Finset.sum_image (s := Finset.univ) (g := Φ) (f := fun j => wt R Y j)
      (fun x _ y _ h => Φinj h)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => ?_)
    unfold wt
    split_ifs <;> norm_num
  have s2 : ∑ x, wt R Y (Φ x) = ∑ j, wt R Y' j +
      2 * (Fintype.card {i : Y.I // i ∉ Set.range cI} : ℤ) := by
    rw [Fintype.sum_sum_type]
    congr 1
    · exact Finset.sum_congr rfl (fun j _ => w1 j)
    · refine (Finset.sum_congr rfl (fun i _ => w2 i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have s3 : Fintype.card Y.I ≤ Fintype.card Y'.I + Fintype.card {i : Y.I // i ∉ Set.range cI} := by
    rw [← Fintype.card_sum]
    refine Fintype.card_le_of_surjective (Sum.elim cI Subtype.val) (fun i => ?_)
    by_cases h : i ∈ Set.range cI
    · obtain ⟨k, rfl⟩ := h
      exact ⟨Sum.inl k, rfl⟩
    · exact ⟨Sum.inr ⟨i, h⟩, rfl⟩
  unfold psi
  have s3' : (Fintype.card Y.I : ℤ) ≤ Fintype.card Y'.I +
      Fintype.card {i : Y.I // i ∉ Set.range cI} := by exact_mod_cast s3
  linarith

end TgtB

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

lemma orbmap {P : Type} [Group P] (Y : Tr P) {V : Type} [MulAction P V] (u : Y.J → V)
    (hu : ∀ j, stabilizer P (Y.v j) ≤ stabilizer P (u j)) :
    ∃ f0 : Y.X → V, ∀ (g : P) x, f0 (g • x) = g • f0 x := by
  have key : ∀ (k k' : P) (j j' : Y.J), k • Y.v j = k' • Y.v j' → k • u j = k' • u j' := by
    intro k k' j j' h
    have h1 : Y.v j = (k⁻¹ * k') • Y.v j' := by rw [mul_smul, ← h, inv_smul_smul]
    have h2 := Y.inj _ _ _ h1
    subst h2
    have h3 : (k⁻¹ * k') • u j = u j := hu j (mem_stabilizer_iff.mpr h1.symm)
    rw [mul_smul, inv_smul_eq_iff] at h3
    exact h3.symm
  choose k j hk using Y.orb
  refine ⟨fun x => k x • u (j x), fun g x => ?_⟩
  change k (g • x) • u (j (g • x)) = g • k x • u (j x)
  rw [smul_smul]
  apply key
  exact (hk (g • x)).symm.trans (by rw [mul_smul, ← hk x])

-- A free orbit maps anywhere.
lemma cay_map {P : Type} [Group P] (Z : Tr P) (x0 : Z.X) (hx0 : stabilizer P x0 = ⊥)
    (hall : ∀ x, ∃ g : P, x = g • x0) {V : Type} [MulAction P V] (u0 : V) :
    ∃ f0 : Z.X → V, ∀ (g : P) x, f0 (g • x) = g • f0 x := by
  apply orbmap Z (fun _ => u0)
  intro j' g hg
  obtain ⟨c, hc⟩ := hall (Z.v j')
  have h1 : c⁻¹ * g * c ∈ stabilizer P x0 := by
    rw [mem_stabilizer_iff, mul_smul, mul_smul, ← hc, mem_stabilizer_iff.mp hg, hc, inv_smul_smul]
  rw [hx0, Subgroup.mem_bot] at h1
  have h2 : g = 1 := by
    have h3 : g = c * (c⁻¹ * g * c) * c⁻¹ := by group
    rw [h3, h1]
    group
  rw [h2]
  exact Subgroup.one_mem _

lemma path_exists {P : Type} [Group P] {Y : Tr P} {D V : Type} [MulAction P D] [MulAction P V]
    {ρ : D → D} {s : D → V} (L : Lab Y D V ρ s) (x y : Y.X) : ∃ l, L.Path x l y := by
  have app : ∀ (a b c : Y.X) (l : List D) (d : D), L.Path a l b → L.step b c d →
      L.Path a (l ++ [d]) c := by
    intro a b c l d h
    induction h with
    | nil z => exact fun hs => Lab.Path.cons hs (Lab.Path.nil _)
    | cons h1 _ ih => exact fun hs => Lab.Path.cons h1 (ih hs)
  refine Y.conn {z | ∃ l, L.Path x l z} ⟨x, [], Lab.Path.nil x⟩ ?_ y
  intro g i
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨_, app _ _ _ _ (g • L.lam i) hl ⟨g, i, Or.inl ⟨rfl, rfl, rfl⟩⟩⟩
  · rintro ⟨l, hl⟩
    exact ⟨_, app _ _ _ _ (ρ (g • L.lam i)) hl ⟨g, i, Or.inr ⟨rfl, rfl, rfl⟩⟩⟩

-- Folding an equivariant map to a tree-like target.
theorem onto {P : Type} [Group P] (Rp Mp : Subgroup P) [Rp.Normal] [Mp.Normal]
    (Z : Tr P) (hne : Nonempty Z.X) {V : Type} [MulAction P V] (adj : V → V → Prop)
    (hadj : ∀ (g : P) u v, adj u v → adj (g • u) (g • v)) (hsym : ∀ u v, adj u v → adj v u)
    (hpath : ∀ u v, Relation.TransGen adj u v)
    (hst : ∀ u v, adj u v → ∀ g : P, g • u = u → g • v = v → g ∈ Mp)
    (hfl : ∀ u v, adj u v → ∀ g : P, g • u = v → g • v = u → False)
    (htr : ∀ p ∈ Mp, ∀ u : V, p • u = u)
    (W : V → List (V × V) → V → Prop) (hWnil : ∀ u, W u [] u)
    (hWcons : ∀ u v w l, adj u v → W v l w → W u ((u, v) :: l) w)
    (hback : ∀ l, (∃ u, W u l u) →
      l = [] ∨ ∃ l1 d l2, l = l1 ++ d :: d.swap :: l2 ∧ ∃ u, W u (l1 ++ l2) u)
    (f0 : Z.X → V) (hf0 : ∀ (g : P) x, f0 (g • x) = g • f0 x) :
    ∃ (Z' : Tr P) (L : Lab Z' (V × V) V Prod.swap Prod.fst), Nonempty Z'.X ∧
      (∀ i, adj (L.lam i).1 (L.lam i).2) ∧
      psi Rp Z' ≤ psi Rp Z ∧ (psi Rp Z' = psi Rp Z → Nn Rp Z' ≤ Nn Rp Z) ∧ L.Folded Mp ∧
      (∀ x x', L.f x = L.f x' → ∃ n ∈ Mp, x' = n • x) ∧
      Mp ≤ Subgroup.normalClosure {p | p ∈ Mp ∧ ∃ x : Z'.X, p • x = x} := by
  obtain ⟨Z1, L1, q1, a1, a2, a3, a4, a5⟩ := sub_all Rp Z adj hadj hsym hpath f0 hf0
  have hG : L1.Good Mp := by
    constructor
    · intro i g hg
      exact hst _ _ (a3 i) g (congrArg Prod.fst hg) (congrArg Prod.snd hg)
    · intro i g hg
      exact hfl _ _ (a3 i) g (congrArg Prod.fst hg) (congrArg Prod.snd hg)
  obtain ⟨Z2, L2, q2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := fold_all Rp Mp
    (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) Z1 L1 hG
  have hA : ∀ i, adj (L2.lam i).1 (L2.lam i).2 := by
    intro i
    obtain ⟨i0, e⟩ := b8 i
    rw [e]
    exact a3 i0
  have stepd : ∀ x y d, L2.step x y d → d = (L2.f x, L2.f y) ∧ adj (L2.f x) (L2.f y) := by
    rintro x y d ⟨g, i, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · rw [L2.hf, L2.hf, L2.ha, L2.hb]
      exact ⟨rfl, hadj g _ _ (hA i)⟩
    · rw [L2.hf, L2.hf, L2.ha, L2.hb]
      exact ⟨rfl, hadj g _ _ (hsym _ _ (hA i))⟩
  have walk : ∀ x y l, L2.Path x l y → W (L2.f x) l (L2.f y) := by
    intro x y l h
    induction h with
    | nil z => exact hWnil _
    | cons h1 _ ih =>
      obtain ⟨e, h2⟩ := stepd _ _ _ h1
      subst e
      exact hWcons _ _ _ _ h2 ih
  have join : ∀ x x', L2.f x = L2.f x' →
      ∃ n ∈ Subgroup.normalClosure {p | p ∈ Mp ∧ ∃ x : Z2.X, p • x = x}, x' = n • x := by
    intro x x' e
    obtain ⟨l, hl⟩ := path_exists L2 x x'
    refine li Mp (fun _ _ => rfl) (fun _ => rfl)
      (fun p hp d => Prod.ext (htr p hp _) (htr p hp _)) Z2 L2 b7 (fun l => ∃ u, W u l u) hback
      x x' l hl ⟨L2.f x, ?_⟩
    have h1 := walk _ _ _ hl
    rwa [← e] at h1
  refine ⟨Z2, L2, hne.map (q2 ∘ q1), hA, b4.trans_eq a4, ?_, b7, ?_, ?_⟩
  · intro e
    rw [← a5]
    exact b5 (e.trans a4.symm)
  · intro x x' e
    obtain ⟨n, hn, h⟩ := join x x' e
    exact ⟨n, Subgroup.normalClosure_le_normal (fun p hp => hp.1) hn, h⟩
  · intro p hp
    obtain ⟨z⟩ := hne
    obtain ⟨n, hn, h⟩ := join (q2 (q1 z)) (p • q2 (q1 z)) (by rw [L2.hf, htr p hp])
    have h1 : (n⁻¹ * p) • q2 (q1 z) = q2 (q1 z) := by rw [mul_smul, h, inv_smul_smul]
    have h2 : n ∈ Mp := Subgroup.normalClosure_le_normal (fun p hp => hp.1) hn
    have h3 : n⁻¹ * p ∈ Subgroup.normalClosure {p | p ∈ Mp ∧ ∃ x : Z2.X, p • x = x} :=
      Subgroup.subset_normalClosure ⟨Mp.mul_mem (Mp.inv_mem h2) hp, q2 (q1 z), h1⟩
    have h4 := Subgroup.mul_mem _ hn h3
    rwa [mul_inv_cancel_left] at h4

instance nnNormal {P : Type} [Group P] (R : Subgroup P) (Y : Tr P) : (Nn R Y).Normal :=
  Subgroup.normalClosure_normal

lemma nn_le {P : Type} [Group P] (R : Subgroup P) [R.Normal] (Y : Tr P) : Nn R Y ≤ R :=
  Subgroup.normalClosure_le_normal (fun _ hk => hk.1)

lemma nn_ell {P : Type} [Group P] (R : Subgroup P) (Y : Tr P) : Elliptic Y (Nn R Y) := by
  refine Subgroup.normalClosure_mono ?_
  rintro g ⟨hg, x, hx⟩
  exact ⟨Subgroup.subset_normalClosure ⟨hg, x, hx⟩, x, hx⟩

lemma stab_in {P : Type} [Group P] (R : Subgroup P) [R.Normal] (Y : Tr P) (u : Tq Y (Nn R Y))
    (g : P) (hg : g ∈ R) (hu : g • u = u) : g ∈ Nn R Y := by
  induction u using Quotient.inductionOn with
  | h y =>
    have h1 : g ∈ stabilizer P (tmk Y (Nn R Y) y) := hu
    rw [tstabv] at h1
    obtain ⟨s, hs, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.mp h1
    subst e
    refine (Nn R Y).mul_mem (Subgroup.subset_normalClosure ⟨?_, y, hs⟩) hn
    have h2 := R.mul_mem hg (R.inv_mem (nn_le R Y hn))
    rwa [mul_inv_cancel_right] at h2

-- A vertex group either fixes a point of the quotient or can be blown up.
lemma blow_case {F : Type} [Group F] [IsFreeGroup F] (R : Subgroup F) [R.Normal] (Y0 Y1 : Tr F)
    (hI : Nonempty Y1.I) (j : Y0.J) (hj : ¬ stabilizer F (Y0.v j) ≤ R) :
    (∃ u : Tq Y1 (Nn R Y1), stabilizer F (Y0.v j) ≤ stabilizer F u) ∨
    ∃ Y2 : Tr F, psi R Y0 + 1 ≤ psi R Y2 ∧
      (∀ x : Y0.X, (∀ g : F, x ≠ g • Y0.v j) →
        ∃ x2 : Y2.X, stabilizer F x2 = stabilizer F x) ∧
      ∀ g ∈ Nn R Y1, g • Y0.v j = Y0.v j → g ∈ Nn R Y2 := by
  have hell := nn_ell R Y1
  haveI : Group.FG (stabilizer F (Y0.v j)) := (Group.fg_iff_subgroup_fg _).mpr (Y0.fg _)
  obtain ⟨Z, x0, hx0, hall⟩ := cay (stabilizer F (Y0.v j))
  obtain ⟨i1⟩ := id hI
  obtain ⟨f0, hf0⟩ := cay_map Z x0 hx0 hall (tmk Y1 (Nn R Y1) (Y1.a i1))
  obtain ⟨Z', L, hne', hA, -, -, hF, hinj, hres⟩ := onto (R.subgroupOf (stabilizer F (Y0.v j)))
    ((Nn R Y1).subgroupOf (stabilizer F (Y0.v j))) Z ⟨x0⟩ (tadj Y1 (Nn R Y1))
    (fun g u v h => tadj_smul Y1 _ (g : F) u v h) (tadj_symm Y1 _) (tpath Y1 _ hI)
    (fun u v h g hu hv => Subgroup.mem_subgroupOf.mpr (tstab Y1 _ hell u v h g hu hv))
    (fun u v h g hu hv => tflip Y1 _ hell u v h g hu hv)
    (fun p hp u => ttriv Y1 _ (p : F) (Subgroup.mem_subgroupOf.mp hp) u)
    (TW Y1 _) TW.nil (fun _ _ _ _ => TW.cons) (tback Y1 _ hell) f0 hf0
  obtain ⟨z0⟩ := id hne'
  by_cases hneg : psi (R.subgroupOf (stabilizer F (Y0.v j))) Z' < 0
  · left
    obtain ⟨x, hx⟩ := ell (R.subgroupOf (stabilizer F (Y0.v j)))
      ((Nn R Y1).subgroupOf (stabilizer F (Y0.v j))) Z' hne'
      (fun h => hj (Subgroup.subgroupOf_eq_top.mp h)) (by
        intro x hx g hg
        refine Subgroup.mem_subgroupOf.mpr
          (stab_in R Y1 (L.f x) g (Subgroup.mem_subgroupOf.mp (hx hg)) ?_)
        have h1 := L.hf g x
        rw [mem_stabilizer_iff.mp hg] at h1
        exact h1.symm) hneg
    refine ⟨L.f x, fun g hg => ?_⟩
    have h1 : stabilizer (stabilizer F (Y0.v j)) x ⊔
        (Nn R Y1).subgroupOf (stabilizer F (Y0.v j)) ≤
        stabilizer (stabilizer F (Y0.v j)) (L.f x) := by
      refine sup_le (fun g hg => ?_) (fun g hg => ?_)
      · have h1 := L.hf g x
        rw [mem_stabilizer_iff.mp hg] at h1
        exact h1.symm
      · exact ttriv Y1 _ (g : F) (Subgroup.mem_subgroupOf.mp hg) _
    rw [hx] at h1
    exact h1 (Subgroup.mem_top (⟨g, hg⟩ : stabilizer F (Y0.v j)))
  · right
    obtain ⟨Y2, e, h1, h2⟩ := blow R Y0 j Z' z0
    refine ⟨Y2, ?_, h1, ?_⟩
    · have hw : wt R Y0 j = 1 := by
        unfold wt
        rw [if_neg hj]
      rw [e, hw]
      have h3 := not_lt.mp hneg
      linarith
    · intro g hg hgj
      have h3 := hres (show (⟨g, hgj⟩ : stabilizer F (Y0.v j)) ∈ _ from
        Subgroup.mem_subgroupOf.mpr hg)
      have h4 : Subgroup.normalClosure {p | p ∈ (Nn R Y1).subgroupOf (stabilizer F (Y0.v j)) ∧
          ∃ x : Z'.X, p • x = x} ≤ (Nn R Y2).comap (stabilizer F (Y0.v j)).subtype := by
        apply Subgroup.normalClosure_le_normal
        rintro q ⟨hq, x, hx⟩
        obtain ⟨x2, hx2⟩ := h2 x
        have h5 : (q : F) ∈ stabilizer F x2 := by
          rw [hx2]
          exact ⟨q, hx, rfl⟩
        exact Subgroup.subset_normalClosure
          ⟨nn_le R Y1 (Subgroup.mem_subgroupOf.mp hq), x2, h5⟩
      exact h4 h3

-- Membership in a normal closure uses finitely many generators.
lemma nc_fin {P : Type} [Group P] (S : Set P) (g : P) (hg : g ∈ Subgroup.normalClosure S) :
    ∃ T : Finset P, (∀ x ∈ T, x ∈ S) ∧ g ∈ Subgroup.normalClosure (T : Set P) := by
  classical
  let K : Subgroup P :=
    { carrier := {g | ∃ T : Finset P, (∀ x ∈ T, x ∈ S) ∧ g ∈ Subgroup.normalClosure (T : Set P)}
      one_mem' := ⟨∅, by simp, Subgroup.one_mem _⟩
      mul_mem' := by
        rintro a b ⟨T, hT, ha⟩ ⟨U, hU, hb⟩
        refine ⟨T ∪ U, ?_, Subgroup.mul_mem _ (Subgroup.normalClosure_mono ?_ ha)
          (Subgroup.normalClosure_mono ?_ hb)⟩
        · intro x hx
          rcases Finset.mem_union.mp hx with h | h
          · exact hT x h
          · exact hU x h
        · exact fun x hx => Finset.mem_coe.mpr (Finset.mem_union_left _ hx)
        · exact fun x hx => Finset.mem_coe.mpr (Finset.mem_union_right _ hx)
      inv_mem' := by
        rintro a ⟨T, hT, ha⟩
        exact ⟨T, hT, Subgroup.inv_mem _ ha⟩ }
  have hK : K.Normal := ⟨by
    rintro a ⟨T, hT, ha⟩ c
    exact ⟨T, hT, Subgroup.normalClosure_normal.conj_mem a ha c⟩⟩
  have h1 : Subgroup.normalClosure S ≤ K := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    exact ⟨{x}, fun y hy => by rwa [Finset.mem_singleton.mp hy],
      Subgroup.subset_normalClosure (Finset.mem_coe.mpr (Finset.mem_singleton_self x))⟩
  exact h1 hg

lemma fin_b {P : Type} [Group P] (R : Subgroup P) (Y : Tr P) (W : Finset P)
    (hW : ∀ g ∈ W, g ∈ Nn R Y) : ∃ E : Finset P, (∀ e ∈ E, e ∈ R ∧ ∃ x : Y.X, e • x = x) ∧
      ∀ g ∈ W, g ∈ Subgroup.normalClosure (E : Set P) := by
  classical
  have h1 : ∀ g, ∃ T : Finset P, g ∈ W → (∀ x ∈ T, x ∈ R ∧ ∃ z : Y.X, x • z = z) ∧
      g ∈ Subgroup.normalClosure (T : Set P) := by
    intro g
    by_cases hg : g ∈ W
    · obtain ⟨T, h1, h2⟩ := nc_fin _ g (hW g hg)
      exact ⟨T, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => (hg h).elim⟩
  choose T hT using h1
  refine ⟨W.biUnion T, ?_, ?_⟩
  · intro e he
    obtain ⟨g, hg, h⟩ := Finset.mem_biUnion.mp he
    exact (hT g hg).1 e h
  · intro g hg
    refine Subgroup.normalClosure_mono ?_ (hT g hg).2
    exact fun x hx => Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨g, hg, hx⟩)

lemma fin_c {P : Type} [Group P] (R : Subgroup P) (Y : Tr P) :
    ∃ C : Finset P, (∀ g ∈ C, g ∈ R) ∧ ∀ N : Subgroup P, (∀ g ∈ C, g ∈ N) →
      ∀ j, stabilizer P (Y.v j) ≤ R → stabilizer P (Y.v j) ≤ N := by
  classical
  choose T hT using fun j => Y.fg (Y.v j)
  refine ⟨(Finset.univ.filter (fun j => stabilizer P (Y.v j) ≤ R)).biUnion T, ?_, ?_⟩
  · intro g hg
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hg
    apply (Finset.mem_filter.mp hj).2
    rw [← hT j]
    exact Subgroup.subset_closure h
  · intro N hN j hj
    rw [← hT j, Subgroup.closure_le]
    intro g hg
    exact hN g (Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, hg⟩)

lemma fin_d {P : Type} [Group P] (H R S : Subgroup P) [R.Normal] (hS : S.FG) (hSR : S ≤ H ⊔ R) :
    ∃ C : Finset P, (∀ g ∈ C, g ∈ R) ∧ ∀ N : Subgroup P, (∀ g ∈ C, g ∈ N) → S ≤ H ⊔ N := by
  classical
  obtain ⟨T, hT⟩ := hS
  have h1 : ∀ g, ∃ r, g ∈ S → r ∈ R ∧ ∃ h ∈ H, h * r = g := by
    intro g
    by_cases hg : g ∈ S
    · obtain ⟨h, hh, r, hr, e⟩ := Subgroup.mem_sup_of_normal_right.mp (hSR hg)
      exact ⟨r, fun _ => ⟨hr, h, hh, e⟩⟩
    · exact ⟨1, fun h => (hg h).elim⟩
  choose r hr using h1
  have hTS : ∀ g ∈ T, g ∈ S := fun g hg => by
    rw [← hT]
    exact Subgroup.subset_closure hg
  refine ⟨T.image r, ?_, ?_⟩
  · intro g hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hg
    exact (hr t (hTS t ht)).1
  · intro N hN
    rw [← hT, Subgroup.closure_le]
    intro t ht
    obtain ⟨_, h, hh, e⟩ := hr t (hTS t ht)
    rw [← e]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hh)
      (Subgroup.mem_sup_right (hN _ (Finset.mem_image_of_mem r ht)))

theorem main_comb {F : Type} [Group F] [IsFreeGroup F] [Group.FG F] (R H : Subgroup F)
    [R.Normal] (hne : H ⊔ R ≠ ⊤)
    (hL1 : ∀ W : Finset F, (∀ g ∈ W, g ∈ R) → ∃ (Y : Tr F) (w : Y.X),
      H ≤ stabilizer F w ∧ stabilizer F w ≤ H ⊔ R ∧ ∀ g ∈ W, g ∈ Nn R Y) :
    ∃ (Y : Tr F) (w : Y.X), H ≤ stabilizer F w ∧ stabilizer F w ≤ H ⊔ R ∧ R ≤ Nn R Y := by
  classical
  have I_ne : ∀ (Y : Tr F) (w : Y.X), stabilizer F w ≤ H ⊔ R → Nonempty Y.I := by
    intro Y w hw
    by_contra hI
    rw [not_nonempty_iff] at hI
    apply hne
    rw [eq_top_iff]
    refine le_trans (fun g _ => ?_) hw
    exact Y.conn {w} ⟨w, rfl⟩ (fun _ i => (hI.false i).elim) (g • w)
  obtain ⟨Zc, xc, hxc, hcall⟩ := cay F
  have ub : ∀ Y : Tr F, Nonempty Y.I → psi R Y ≤ psi R Zc := by
    intro Y hI
    have hell : Elliptic Y (⊥ : Subgroup F) := by
      unfold Elliptic
      exact bot_le
    obtain ⟨i1⟩ := id hI
    obtain ⟨f0, hf0⟩ := cay_map Zc xc hxc hcall (tmk Y (⊥ : Subgroup F) (Y.a i1))
    obtain ⟨Z', L, hne', hA, p1, -, hF, hinj, -⟩ := onto R (⊥ : Subgroup F) Zc ⟨xc⟩
      (tadj Y ⊥) (tadj_smul Y _) (tadj_symm Y _) (tpath Y _ hI) (tstab Y _ hell) (tflip Y _ hell)
      (ttriv Y _) (TW Y _) TW.nil (fun _ _ _ _ => TW.cons) (tback Y _ hell) f0 hf0
    exact (count R Y ⊥ hell bot_le Z' hne' L hA hF hinj).trans p1
  let Q : ℤ → Prop := fun m => ∀ W : Finset F, (∀ g ∈ W, g ∈ R) → ∃ (Y : Tr F) (w : Y.X),
    H ≤ stabilizer F w ∧ stabilizer F w ≤ H ⊔ R ∧ (∀ g ∈ W, g ∈ Nn R Y) ∧ m ≤ psi R Y
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := Q)
    ⟨psi R Zc, fun z hz => by
      obtain ⟨Y, w, _, h2, _, h4⟩ := hz ∅ (by simp)
      exact h4.trans (ub Y (I_ne Y w h2))⟩
    ⟨-2, fun W hW => by
      obtain ⟨Y, w, h1, h2, h3⟩ := hL1 W hW
      exact ⟨Y, w, h1, h2, h3, psi_lower R Y ⟨w⟩⟩⟩
  have hnot : ¬ Q (m + 1) := fun h => by
    have := hmax _ h
    omega
  have hW0 : ∃ W0 : Finset F, (∀ g ∈ W0, g ∈ R) ∧ ∀ (Y : Tr F) (w : Y.X), H ≤ stabilizer F w →
      stabilizer F w ≤ H ⊔ R → (∀ g ∈ W0, g ∈ Nn R Y) → psi R Y ≤ m := by
    by_contra hcon
    apply hnot
    intro W hW
    by_contra h2
    apply hcon
    refine ⟨W, hW, fun Y w h3 h4 h5 => ?_⟩
    by_contra h6
    exact h2 ⟨Y, w, h3, h4, h5, by omega⟩
  obtain ⟨W0, hW0, hW0m⟩ := hW0
  obtain ⟨Y0, w0, hw1, hw2, hw3, hw4⟩ := hm W0 hW0
  have hpsi0 : psi R Y0 = m := le_antisymm (hW0m Y0 w0 hw1 hw2 hw3) hw4
  refine ⟨Y0, w0, hw1, hw2, fun ρ hρ => ?_⟩
  obtain ⟨E, hE1, hE2⟩ := fin_b R Y0 W0 hw3
  obtain ⟨C, hC1, hC2⟩ := fin_c R Y0
  obtain ⟨D, hD1, hD2⟩ := fin_d H R (stabilizer F w0) (Y0.fg w0) hw2
  obtain ⟨Y1, w1, hv1, hv2, hv3, hv4⟩ := hm ({ρ} ∪ (E ∪ (C ∪ D))) (by
    intro g hg
    simp only [Finset.mem_union, Finset.mem_singleton] at hg
    rcases hg with rfl | hg | hg | hg
    exacts [hρ, (hE1 g hg).1, hC1 g hg, hD1 g hg])
  have hI1 := I_ne Y1 w1 hv2
  have mem : ∀ g, g = ρ ∨ g ∈ E ∨ g ∈ C ∨ g ∈ D → g ∈ Nn R Y1 := fun g hg =>
    hv3 g (by simpa only [Finset.mem_union, Finset.mem_singleton] using hg)
  have hell := nn_ell R Y1
  have fixes : ∀ j : Y0.J, ∃ u : Tq Y1 (Nn R Y1), stabilizer F (Y0.v j) ≤ stabilizer F u := by
    intro j
    by_cases hjR : stabilizer F (Y0.v j) ≤ R
    · refine ⟨tmk Y1 _ w1, fun g hg => ?_⟩
      exact ttriv Y1 _ g (hC2 (Nn R Y1) (fun g hg => mem g (Or.inr (Or.inr (Or.inl hg))))
        j hjR hg) _
    by_cases hjw : ∃ g : F, w0 = g • Y0.v j
    · obtain ⟨c, hc⟩ := hjw
      have h1 : stabilizer F w0 ≤ stabilizer F (tmk Y1 (Nn R Y1) w1) := by
        rw [tstabv]
        exact (hD2 (Nn R Y1) (fun g hg => mem g (Or.inr (Or.inr (Or.inr hg))))).trans
          (sup_le_sup_right hv1 _)
      refine ⟨c⁻¹ • tmk Y1 _ w1, fun g hg => ?_⟩
      have h2 : c * g * c⁻¹ ∈ stabilizer F w0 := by
        rw [mem_stabilizer_iff, hc, smul_smul, inv_mul_cancel_right, mul_smul,
          mem_stabilizer_iff.mp hg]
      have h3 := mem_stabilizer_iff.mp (h1 h2)
      rw [mul_smul, mul_smul] at h3
      rw [mem_stabilizer_iff]
      exact eq_inv_smul_iff.mpr h3
    · rcases blow_case R Y0 Y1 hI1 j hjR with h | ⟨Y2, h1, h2, h3⟩
      · exact h
      · exfalso
        obtain ⟨x2, hx2⟩ := h2 w0 (fun g e => hjw ⟨g, e⟩)
        have h6 : Subgroup.normalClosure (E : Set F) ≤ Nn R Y2 := by
          apply Subgroup.normalClosure_le_normal
          intro e he
          obtain ⟨heR, x, hx⟩ := hE1 e he
          by_cases hxj : ∃ c : F, x = c • Y0.v j
          · obtain ⟨c, rfl⟩ := hxj
            have h7 : c⁻¹ * e * c ∈ Nn R Y2 := by
              apply h3
              · have h8 := (nnNormal R Y1).conj_mem e (mem e (Or.inr (Or.inl he))) c⁻¹
                rwa [inv_inv] at h8
              · rw [mul_smul, mul_smul, hx, inv_smul_smul]
            have h8 := (nnNormal R Y2).conj_mem _ h7 c
            have h9 : c * (c⁻¹ * e * c) * c⁻¹ = e := by group
            rwa [h9] at h8
          · obtain ⟨y2, hy2⟩ := h2 x (fun c e => hxj ⟨c, e⟩)
            have h7 : e ∈ stabilizer F y2 := by
              rw [hy2]
              exact hx
            exact Subgroup.subset_normalClosure ⟨heR, y2, h7⟩
        have h4 := hW0m Y2 x2 (by rw [hx2]; exact hw1) (by rw [hx2]; exact hw2)
          (fun g hg => h6 (hE2 g hg))
        omega
  choose u hu using fixes
  obtain ⟨f0, hf0⟩ := orbmap Y0 u hu
  obtain ⟨Z', L, hne', hA, p1, p2, hF, hinj, hres⟩ := onto R (Nn R Y1) Y0 ⟨w0⟩
    (tadj Y1 _) (tadj_smul Y1 _) (tadj_symm Y1 _) (tpath Y1 _ hI1) (tstab Y1 _ hell)
    (tflip Y1 _ hell) (ttriv Y1 _) (TW Y1 _) TW.nil (fun _ _ _ _ => TW.cons) (tback Y1 _ hell)
    f0 hf0
  have c1 := count R Y1 (Nn R Y1) hell (nn_le R Y1) Z' hne' L hA hF hinj
  have c2 : psi R Z' = psi R Y0 := by omega
  apply p2 c2
  refine Subgroup.normalClosure_mono ?_ (hres (mem ρ (Or.inl rfl)))
  rintro g ⟨hg, hx⟩
  exact ⟨nn_le R Y1 hg, hx⟩

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

section FIN
variable {F G : Type} [Group F] [Group G]

def fin_end (Y : Tr F) (i : Y.I) (c : Bool) : Y.X := cond c (Y.b i) (Y.a i)

lemma fin_mem {t0 : F} {N : Subgroup F} [N.Normal] {g : F}
    (h : g ∈ Subgroup.zpowers t0 ⊔ N) : ∃ k : ℤ, ∃ n ∈ N, g = t0 ^ k * n := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp h
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
  exact ⟨k, z, hz, rfl⟩

-- Data at the base vertex u0 of the quotient tree.
structure FinData (π : F →* G) (t0 : F) (Y : Tr F) where
  u0 : Tq Y π.ker
  st : ∀ g : F, g • u0 = u0 → ∃ k : ℤ, π g = π t0 ^ k
  fx : ∀ k : ℤ, t0 ^ k • u0 = u0
  γ : Y.I → Bool → F
  hγ : ∀ i c (g : F), g • tmk Y π.ker (fin_end Y i c) = u0 → γ i c • tmk Y π.ker (fin_end Y i c) = u0
  φ : Y.I → Bool → Tq Y π.ker → ZMod 2
  hφ : ∀ i c (g : F) (i' : Y.I),
    (φ i c (tmk Y π.ker (g • Y.a i')) ≠ φ i c (tmk Y π.ker (g • Y.b i')) ↔
      (g * (γ i c)⁻¹ ∈ π.ker ∧ i' = i))
  ne : ∀ (g : F) (i : Y.I), tmk Y π.ker (g • Y.a i) ≠ tmk Y π.ker (g • Y.b i)

variable {π : F →* G} {t0 : F} {Y : Tr F}

def FinData.Q (E : FinData π t0 Y) (u : Tq Y π.ker) : Prop :=
  ∃ (i : Y.I) (c : Bool) (m : ℕ), (∃ g : F, g • tmk Y π.ker (fin_end Y i c) = E.u0) ∧
    E.φ i c (t0 ^ (-(m : ℤ)) • u) ≠ E.φ i c E.u0

def FinData.q (E : FinData π t0 Y) (g : F) (i : Y.I) : Prop :=
  E.Q (tmk Y π.ker (g • Y.a i)) ∨ E.Q (tmk Y π.ker (g • Y.b i))

lemma FinData.Q0 (E : FinData π t0 Y) : ¬ E.Q E.u0 := by
  rintro ⟨i, c, m, _, h⟩
  rw [E.fx] at h
  exact h rfl

-- both vertices of an edge that misses u0 lie on the same side
lemma FinData.same (E : FinData π t0 Y) (g : F) (i : Y.I)
    (h : ∀ c, tmk Y π.ker (g • fin_end Y i c) ≠ E.u0) :
    E.Q (tmk Y π.ker (g • Y.a i)) ↔ E.Q (tmk Y π.ker (g • Y.b i)) := by
  have key : ∀ i' c (m : ℕ), (∃ g : F, g • tmk Y π.ker (fin_end Y i' c) = E.u0) →
      E.φ i' c (t0 ^ (-(m : ℤ)) • tmk Y π.ker (g • Y.a i)) =
      E.φ i' c (t0 ^ (-(m : ℤ)) • tmk Y π.ker (g • Y.b i)) := by
    rintro i' c m ⟨g', hg'⟩
    by_contra hne
    rw [tmk_smul, tmk_smul, ← mul_smul, ← mul_smul] at hne
    obtain ⟨h1, rfl⟩ := (E.hφ _ _ _ _).mp hne
    have h2 := E.hγ _ _ _ hg'
    apply h c
    have h3 : (t0 ^ (-(m : ℤ)) * g * (E.γ i c)⁻¹) • E.u0 = E.u0 := by
      conv_lhs => rw [← h2, ← mul_smul, inv_mul_cancel_right]
      have := ttriv Y π.ker _ h1 (E.γ i c • tmk Y π.ker (fin_end Y i c))
      rw [← mul_smul, inv_mul_cancel_right] at this
      rw [this, h2]
    have h4 : g = t0 ^ (m : ℤ) * (t0 ^ (-(m : ℤ)) * g * (E.γ i c)⁻¹) * E.γ i c := by group
    rw [← tmk_smul, h4, mul_smul, h2, mul_smul, h3, E.fx]
  constructor
  · rintro ⟨i', c, m, hg, hh⟩
    exact ⟨i', c, m, hg, by rwa [← key i' c m hg]⟩
  · rintro ⟨i', c, m, hg, hh⟩
    exact ⟨i', c, m, hg, by rwa [key i' c m hg]⟩

lemma FinData.far (E : FinData π t0 Y) (g : F) (i : Y.I) (c : Bool)
    (h : tmk Y π.ker (g • fin_end Y i c) ≠ E.u0) :
    E.q g i ↔ E.Q (tmk Y π.ker (g • fin_end Y i c)) := by
  by_cases h' : tmk Y π.ker (g • fin_end Y i (!c)) = E.u0
  · have h0 := E.Q0
    rw [← h'] at h0
    cases c
    · exact ⟨fun hh => hh.resolve_right h0, Or.inl⟩
    · exact ⟨fun hh => hh.resolve_left h0, Or.inr⟩
  · have hs := E.same g i (by
      intro c'
      by_cases hc : c' = c
      · rwa [hc]
      · rwa [(Bool.eq_not_of_ne hc : c' = !c)])
    cases c
    · exact ⟨fun hh => hh.elim id hs.mpr, Or.inl⟩
    · exact ⟨fun hh => hh.elim hs.mp id, Or.inr⟩

lemma FinData.near (E : FinData π t0 Y) (hi : Function.Injective (fun n : ℤ => π t0 ^ n))
    (g : F) (i : Y.I) (c : Bool)
    (h : tmk Y π.ker (g • fin_end Y i c) = E.u0) (k : ℤ) (hk : π g = π t0 ^ k * π (E.γ i c)) :
    E.q g i ↔ 0 ≤ k := by
  have h0 := E.Q0
  -- value on the far end
  have hfar : E.q g i ↔ E.Q (tmk Y π.ker (g • fin_end Y i (!c))) := by
    rw [← h] at h0
    cases c
    · exact ⟨fun hh => hh.resolve_left h0, Or.inr⟩
    · exact ⟨fun hh => hh.resolve_right h0, Or.inl⟩
  have hcross : ∀ i' c' (m : ℕ),
      (E.φ i' c' (t0 ^ (-(m : ℤ)) • tmk Y π.ker (g • fin_end Y i (!c))) ≠ E.φ i' c' E.u0 ↔
        (t0 ^ (-(m : ℤ)) * g * (E.γ i' c')⁻¹ ∈ π.ker ∧ i = i')) := by
    intro i' c' m
    rw [← E.hφ]
    conv_lhs => rw [← E.fx (-(m : ℤ)), ← h]
    rw [tmk_smul, tmk_smul, ← mul_smul, ← mul_smul]
    cases c
    · exact ne_comm
    · exact Iff.rfl
  rw [hfar]
  constructor
  · rintro ⟨i', c', m, ⟨g', hg'⟩, hh⟩
    obtain ⟨h1, rfl⟩ := (hcross _ _ _).mp hh
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_zpow, map_inv, hk] at h1
    by_cases hc : c' = c
    · subst hc
      have h2 : π t0 ^ k = π t0 ^ (m : ℤ) := by
        have h3 : π t0 ^ (-(m : ℤ)) * π t0 ^ k = 1 := by
          calc π t0 ^ (-(m : ℤ)) * π t0 ^ k
              = π t0 ^ (-(m : ℤ)) * (π t0 ^ k * π (E.γ i c')) * (π (E.γ i c'))⁻¹ := by group
            _ = 1 := h1
        rw [zpow_neg, inv_mul_eq_one] at h3
        exact h3.symm
      have := hi h2
      omega
    · obtain rfl : c' = !c := Bool.eq_not_of_ne hc
      exfalso
      have h2 := E.hγ _ _ _ hg'
      have h3 : π g = π t0 ^ (m : ℤ) * π (E.γ i (!c)) := by
        rw [← hk] at h1
        calc π g = π t0 ^ (m : ℤ) * (π t0 ^ (-(m : ℤ)) * π g * (π (E.γ i (!c)))⁻¹) *
              π (E.γ i (!c)) := by group
          _ = _ := by rw [h1, mul_one]
      have h4 : g * (t0 ^ (m : ℤ) * E.γ i (!c))⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_zpow, ← h3, mul_inv_cancel]
      have h5 := ttriv Y π.ker _ h4 ((t0 ^ (m : ℤ) * E.γ i (!c)) • tmk Y π.ker (fin_end Y i (!c)))
      rw [← mul_smul, inv_mul_cancel_right, mul_smul, h2, E.fx, tmk_smul] at h5
      have h6 := h.trans h5.symm
      have h7 := E.ne g i
      cases c
      · exact h7 h6
      · exact h7 h6.symm
  · intro hk0
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    refine ⟨i, c, m, ⟨g, by rwa [tmk_smul]⟩, (hcross _ _ _).mpr ⟨?_, rfl⟩⟩
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_zpow, map_inv, hk]
    group

lemma FinData.ref (E : FinData π t0 Y) (g : F) (i : Y.I) (c : Bool)
    (h : tmk Y π.ker (g • fin_end Y i c) = E.u0) : ∃ k : ℤ, π g = π t0 ^ k * π (E.γ i c) := by
  have h1 := E.hγ i c g (by rwa [tmk_smul])
  obtain ⟨k, hk⟩ := E.st (g * (E.γ i c)⁻¹) (by
    conv_lhs => rw [← h1, ← mul_smul, inv_mul_cancel_right, tmk_smul, h])
  refine ⟨k, ?_⟩
  rw [← hk, map_mul, map_inv, inv_mul_cancel_right]

def FinData.Cl (E : FinData π t0 Y) (e e' : F × Y.I) : Prop :=
  (π '' {h : F | ¬ (E.q (h * e.1) e.2 ↔ E.q (h * e'.1) e'.2)}).Finite

lemma FinData.cl_trans (E : FinData π t0 Y) {e e' e'' : F × Y.I} (h : E.Cl e e')
    (h' : E.Cl e' e'') : E.Cl e e'' := by
  refine (h.union h').subset ?_
  rintro _ ⟨x, hx, rfl⟩
  by_cases h1 : E.q (x * e.1) e.2 ↔ E.q (x * e'.1) e'.2
  · exact Or.inr ⟨x, fun h2 => hx (h1.trans h2), rfl⟩
  · exact Or.inl ⟨x, h1, rfl⟩

lemma fin_sign (k k' : ℤ) : {n : ℤ | ¬ (0 ≤ n + k ↔ 0 ≤ n + k')}.Finite := by
  refine (Set.finite_Icc (min (-k) (-k')) (max (-k) (-k'))).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_Icc]
  omega

lemma FinData.cl_share (E : FinData π t0 Y) (hi : Function.Injective (fun n : ℤ => π t0 ^ n))
    (g g' : F) (i i' : Y.I) (c c' : Bool) (hz : g • fin_end Y i c = g' • fin_end Y i' c') :
    E.Cl (g, i) (g', i') := by
  unfold FinData.Cl
  simp only
  have hB : ∀ h : F, ¬ (E.q (h * g) i ↔ E.q (h * g') i') →
      tmk Y π.ker ((h * g) • fin_end Y i c) = E.u0 := by
    intro h hh
    by_contra hne
    apply hh
    have e : (h * g) • fin_end Y i c = (h * g') • fin_end Y i' c' := by
      rw [mul_smul, hz, mul_smul]
    rw [E.far _ _ _ hne, E.far (h * g') i' c' (by rwa [← e]), e]
  by_cases hex : ∃ h0 : F, tmk Y π.ker ((h0 * g) • fin_end Y i c) = E.u0
  · obtain ⟨h0, hh0⟩ := hex
    have e : ∀ h : F, (h * g) • fin_end Y i c = (h * g') • fin_end Y i' c' := fun h => by
      rw [mul_smul, hz, mul_smul]
    obtain ⟨k, hk⟩ := E.ref _ _ _ hh0
    obtain ⟨k', hk'⟩ := E.ref (h0 * g') i' c' (by rwa [← e])
    refine ((fin_sign k k').image fun n => π t0 ^ n * π h0).subset ?_
    rintro _ ⟨h, hh, rfl⟩
    have h1 := hB h hh
    obtain ⟨n, hn⟩ := E.st (h * h0⁻¹) (by
      conv_lhs => rw [← hh0, tmk_smul, ← mul_smul, mul_assoc, inv_mul_cancel_left, h1])
    have hn' : π h = π t0 ^ n * π h0 := by
      rw [← hn, map_mul, map_inv, inv_mul_cancel_right]
    refine ⟨n, ?_, hn'.symm⟩
    intro hiff
    apply hh
    have r1 := E.near hi (h * g) i c h1 (n + k) (by
      rw [map_mul, hn', mul_assoc, ← map_mul, hk, zpow_add, mul_assoc])
    have r2 := E.near hi (h * g') i' c' (by rwa [← e]) (n + k') (by
      rw [map_mul, hn', mul_assoc, ← map_mul, hk', zpow_add, mul_assoc])
    rw [r1, r2]
    exact hiff
  · push Not at hex
    have : {h : F | ¬ (E.q (h * g) i ↔ E.q (h * g') i')} = ∅ := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hh => hex h (hB h hh)
    rw [this, Set.image_empty]
    exact Set.finite_empty

lemma FinData.cl_all (E : FinData π t0 Y) (hi : Function.Injective (fun n : ℤ => π t0 ^ n))
    (g g' : F) (i i' : Y.I) : E.Cl (g, i) (g', i') := by
  let S : Set Y.X := {x | ∀ h j c, h • fin_end Y j c = x → E.Cl (g, i) (h, j)}
  have hS := Y.conn S ⟨g • Y.a i, fun h j c e => E.cl_share hi g h i j false c e.symm⟩ (by
    intro h j
    constructor
    · intro hx h' j' c' e
      exact E.cl_trans (hx h j false rfl) (E.cl_share hi h h' j j' true c' e.symm)
    · intro hx h' j' c' e
      exact E.cl_trans (hx h j true rfl) (E.cl_share hi h h' j j' false c' e.symm))
  exact hS (g' • Y.a i') g' i' false rfl

lemma FinData.q_ker (E : FinData π t0 Y) {g g' : F} (h : π g = π g') (i : Y.I) :
    E.q g i ↔ E.q g' i := by
  have hr : g' * g⁻¹ ∈ π.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]
  have : ∀ x : Y.X, tmk Y π.ker (g • x) = tmk Y π.ker (g' • x) := fun x =>
    tmk_eq.mpr ⟨g' * g⁻¹, hr, by rw [← mul_smul, inv_mul_cancel_right]⟩
  unfold FinData.q
  rw [this, this]

end FIN

theorem not_joined {F G : Type} [Group F] [Group G] (π : F →* G) (hπ : Function.Surjective π)
    (t0 : F) (hi : Function.Injective (fun n : ℤ => π t0 ^ n))
    (hne : Subgroup.zpowers t0 ⊔ π.ker ≠ ⊤)
    (Y : Tr F) (w : Y.X) (h1 : Subgroup.zpowers t0 ≤ stabilizer F w)
    (h2 : stabilizer F w ≤ Subgroup.zpowers t0 ⊔ π.ker) (hR : π.ker ≤ Nn π.ker Y) :
    ¬ Joined (π t0) := by
  classical
  have hell : Elliptic Y π.ker := hR
  have hst : stabilizer F (tmk Y π.ker w) = stabilizer F w ⊔ π.ker := tstabv Y π.ker w
  have hst' : stabilizer F (tmk Y π.ker w) ≤ Subgroup.zpowers t0 ⊔ π.ker := by
    rw [hst]
    exact sup_le h2 le_sup_right
  let γ : Y.I → Bool → F := fun i c =>
    if h : ∃ g : F, g • tmk Y π.ker (fin_end Y i c) = tmk Y π.ker w then h.choose else 1
  choose φ hφ using fun (i : Y.I) (c : Bool) => twall Y π.ker hell (γ i c) i
  let E : FinData π t0 Y :=
    { u0 := tmk Y π.ker w
      st := fun g hg => by
        obtain ⟨k, n, hn, rfl⟩ := fin_mem (hst' hg)
        exact ⟨k, by rw [map_mul, map_zpow, MonoidHom.mem_ker.mp hn, mul_one]⟩
      fx := fun k => by
        rw [tmk_smul]
        congr 1
        exact h1 (Subgroup.zpow_mem _ (Subgroup.mem_zpowers t0) k)
      γ := γ
      hγ := fun i c g hg => by
        have h : ∃ g : F, g • tmk Y π.ker (fin_end Y i c) = tmk Y π.ker w := ⟨g, hg⟩
        simp only [γ, dif_pos h]
        exact h.choose_spec
      φ := φ
      hφ := hφ
      ne := fun g i e => by
        obtain ⟨ψ, hψ⟩ := twall Y π.ker hell g i
        exact (hψ g i).mpr ⟨by rw [mul_inv_cancel]; exact one_mem _, rfl⟩ (congrArg ψ e) }
  -- an edge at the base vertex
  obtain ⟨g1, i1, c1, he⟩ : ∃ g1 i1 c1, tmk Y π.ker (g1 • fin_end Y i1 c1) = E.u0 := by
    by_contra hno
    push Not at hno
    have hall := Y.conn {x | tmk Y π.ker x = E.u0} ⟨w, rfl⟩ (fun g i =>
      ⟨fun h => (hno g i false h).elim, fun h => (hno g i true h).elim⟩)
    apply hne
    refine (Subgroup.eq_top_iff' _).mpr fun g => hst' ?_
    rw [mem_stabilizer_iff, tmk_smul]
    exact hall (g • w)
  intro hJ
  let p : G → Prop := fun x => ∃ h : F, π h = x ∧ E.q (h * g1) i1
  have hp : ∀ h : F, p (π h) ↔ E.q (h * g1) i1 := by
    intro h
    constructor
    · rintro ⟨h', e, hh⟩
      exact (E.q_ker (by rw [map_mul, map_mul, e]) i1).mp hh
    · exact fun hh => ⟨h, rfl, hh⟩
  have hq : Quiet p := by
    intro s
    obtain ⟨σ, rfl⟩ := hπ s
    have hf : {x : G | ¬ (p (x * π σ) = p x)}.Finite := by
      refine (E.cl_all hi g1 (σ * g1) i1 i1).subset ?_
      intro x hx
      obtain ⟨h, rfl⟩ := hπ x
      refine ⟨h, fun hh => hx (propext ?_), rfl⟩
      simp only at hh
      rw [← map_mul, hp, hp, mul_assoc]
      exact hh.symm
    exact Filter.eventually_cofinite.mpr hf
  obtain ⟨k1, hk1⟩ := E.ref g1 i1 c1 he
  have hpn : ∀ n : ℤ, p (π t0 ^ n) ↔ 0 ≤ n + k1 := by
    intro n
    rw [← map_zpow, hp]
    exact E.near hi _ i1 c1 (by rw [mul_smul, ← tmk_smul, he, E.fx]) _ (by
      rw [map_mul, hk1, map_zpow, zpow_add, mul_assoc])
  obtain ⟨a, ha⟩ := hJ Prop p hq
  have hf := Filter.eventually_cofinite.mp ha
  by_cases h : a
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => -k1 - 1 - (m : ℤ))
      (fun m m' e => by simpa using e) (fun m => ?_) hf
    intro e
    have := (hpn _).mp (e ▸ h)
    omega
  · refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => -k1 + (m : ℤ))
      (fun m m' e => by simpa using e) (fun m => ?_) hf
    intro e
    exact h (e ▸ (hpn _).mpr (by omega))

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

section PreMod
variable {G : Type} [Group G] {t : G}

def pre_At (t : G) (p : Set G) (g : G) : Prop := ∀ᶠ n : ℤ in cofinite, g * t ^ n ∈ p

lemma pre_quietLeft {A : Type} {p : G → A} (hp : Quiet p) (a : G) :
    Quiet (fun x => p (a * x)) := by
  intro s
  filter_upwards [(mul_right_injective a).tendsto_cofinite.eventually (hp s)] with x hx
  exact (congrArg p (mul_assoc a x s).symm).trans hx

lemma pre_not_both {p : Set G} {g : G} (h : pre_At t p g) (h' : pre_At t pᶜ g) : False := by
  obtain ⟨n, hn, hn'⟩ := (h.and h').exists
  exact hn' hn

lemma pre_dec (hj : Joined t) {p : Set G} (hp : Quiet (fun x => x ∈ p)) (g : G) :
    pre_At t p g ∨ pre_At t pᶜ g := by
  obtain ⟨a, ha⟩ := hj Prop _ (pre_quietLeft hp g)
  by_cases h : a
  · left
    filter_upwards [ha] with n hn
    exact hn ▸ h
  · right
    filter_upwards [ha] with n hn hn'
    exact h (hn ▸ hn')

lemma pre_compl (hj : Joined t) {p : Set G} (hp : Quiet (fun x => x ∈ p)) (g : G) :
    pre_At t pᶜ g ↔ ¬ pre_At t p g :=
  ⟨fun h h' => pre_not_both h' h, fun h => (pre_dec hj hp g).resolve_left h⟩

lemma pre_qcompl {p : Set G} (hp : Quiet (fun x => x ∈ p)) : Quiet (fun x => x ∈ pᶜ) := by
  intro s
  filter_upwards [hp s] with x hx
  simp only [Set.mem_compl_iff]
  exact congrArg Not hx

lemma pre_shift {p : Set G} {g : G} (h : pre_At t p g) (k : ℤ) : pre_At t p (g * t ^ k) := by
  have := (add_right_injective k).tendsto_cofinite.eventually h
  filter_upwards [this] with n hn
  rw [mul_assoc, ← zpow_add]
  exact hn

lemma pre_shift_iff {p : Set G} {g g' : G} (h : g⁻¹ * g' ∈ Subgroup.zpowers t) :
    pre_At t p g ↔ pre_At t p g' := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h
  have e : g' = g * t ^ k := by rw [hk, mul_inv_cancel_left]
  subst e
  refine ⟨fun h => pre_shift h k, fun h => ?_⟩
  have := pre_shift h (-k)
  rwa [mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, mul_one] at this

lemma pre_image {p : Set G} {g h : G} :
    pre_At t ((fun x => g * x) '' p) h ↔ pre_At t p (g⁻¹ * h) := by
  have e : ∀ n : ℤ, h * t ^ n ∈ (fun x => g * x) '' p ↔ g⁻¹ * h * t ^ n ∈ p := by
    intro n
    constructor
    · rintro ⟨x, hx, e⟩
      have e' : g * x = h * t ^ n := e
      rw [mul_assoc, ← e', inv_mul_cancel_left]
      exact hx
    · intro hx
      exact ⟨_, hx, by simp only [mul_assoc, mul_inv_cancel_left]⟩
  exact eventually_congr (Eventually.of_forall e)

-- The normaliser condition: t^k moves no other coset into itself.
lemma pre_mal (hi : Function.Injective (fun n : ℤ => t ^ n)) (ha : Apart t) {g : G}
    (hg : g ∉ Subgroup.zpowers t) {k l : ℤ} (h : g * t ^ l = t ^ k * g) : k = 0 := by
  by_contra hk
  obtain ⟨p, hp, hp'⟩ := ha g hg
  have inj : Function.Injective (fun i : ℤ => t ^ (k * i)) := fun i j e =>
    mul_left_cancel₀ hk (hi e)
  obtain ⟨i, hi'⟩ := (inj.tendsto_cofinite.eventually (hp g)).exists
  have s : SemiconjBy g (t ^ l) (t ^ k) := h
  have s' := (s.zpow_right i).eq
  rw [← zpow_mul, ← zpow_mul] at s'
  have h1 : p (t ^ (k * i) * g) = p (t ^ (k * i)) := hi'
  rw [← s'] at h1
  exact (hp' (l * i)).2 (h1 ▸ (hp' (k * i)).1)

lemma pre_cross {p : Set G} {g : G} {n : ℤ} (h : ¬ (g * t ^ n ∈ p ↔ g ∈ p)) :
    ∃ k : ℤ, ¬ (g * t ^ k * t ∈ p ↔ g * t ^ k ∈ p) := by
  by_contra H
  push Not at H
  apply h
  have H' : ∀ k : ℤ, g * t ^ (k + 1) ∈ p ↔ g * t ^ k ∈ p := by
    intro k
    rw [zpow_add_one, ← mul_assoc]
    exact H k
  clear h
  induction n using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [H']
    exact ih
  | pred i ih =>
    have := H' (-(i : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← this]
    exact ih

-- Only finitely many translates of another coset along the line lie in p.
lemma pre_fin2 (hi : Function.Injective (fun n : ℤ => t ^ n)) (hj : Joined t) (ha : Apart t)
    {p : Set G} (hp : Quiet (fun x => x ∈ p)) {a b : G} (hab : a⁻¹ * b ∉ Subgroup.zpowers t)
    (h : ¬ pre_At t p a) : {m : ℤ | pre_At t p (a * t ^ m * (a⁻¹ * b))}.Finite := by
  set g := a⁻¹ * b with hg
  have inj : Function.Injective (fun m : ℤ => a * t ^ m) := (mul_right_injective a).comp hi
  have hB : {m : ℤ | a * t ^ m * g ∈ p}.Finite := by
    have h1 := (pre_dec hj hp a).resolve_left h
    have h2 := inj.tendsto_cofinite.eventually (hp g)
    have h3 : ∀ᶠ m : ℤ in cofinite, a * t ^ m * g ∉ p := by
      filter_upwards [h1, h2] with m hm hm' hx
      exact hm (hm' ▸ hx)
    have h4 := eventually_cofinite.mp h3
    simpa only [not_not] using h4
  have hD : {x : G | ¬ (x * t ∈ p ↔ x ∈ p)}.Finite := by
    have h4 := eventually_cofinite.mp (hp t)
    refine h4.subset fun x hx e => hx ?_
    exact iff_of_eq e
  have key : ∀ m : ℤ, ∃ k : ℤ, a * t ^ m * g ∉ p → pre_At t p (a * t ^ m * g) →
      ¬ (a * t ^ m * g * t ^ k * t ∈ p ↔ a * t ^ m * g * t ^ k ∈ p) := by
    intro m
    by_cases h1 : a * t ^ m * g ∉ p ∧ pre_At t p (a * t ^ m * g)
    · obtain ⟨n, hn⟩ := h1.2.exists
      obtain ⟨k, hk⟩ := pre_cross (t := t) (p := p) (g := a * t ^ m * g) (n := n)
        (fun e => h1.1 (e.mp hn))
      exact ⟨k, fun _ _ => hk⟩
    · exact ⟨0, fun h2 h3 => (h1 ⟨h2, h3⟩).elim⟩
  choose k hk using key
  have hC : {m : ℤ | a * t ^ m * g ∉ p ∧ pre_At t p (a * t ^ m * g)}.Finite := by
    refine Set.Finite.of_injOn (f := fun m => a * t ^ m * g * t ^ k m)
      (t := {x : G | ¬ (x * t ∈ p ↔ x ∈ p)}) (fun m hm => hk m hm.1 hm.2) ?_ hD
    intro m _ m' _ e
    have e1 : a * t ^ m * g * t ^ k m = a * t ^ m' * g * t ^ k m' := e
    have e2 : t ^ m * g * t ^ k m = t ^ m' * g * t ^ k m' := by
      have := congrArg (fun x => a⁻¹ * x) e1
      simpa only [mul_assoc, inv_mul_cancel_left] using this
    have e3 : g * t ^ (k m - k m') = t ^ (m' - m) * g := by
      have h1 : g * t ^ k m = t ^ (m' - m) * (g * t ^ k m') := by
        have := congrArg (fun x => t ^ (-m) * x) e2
        simp only [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul] at this
        rw [this, neg_add_eq_sub, mul_assoc]
      rw [sub_eq_add_neg, zpow_add, ← mul_assoc, h1, mul_assoc, mul_assoc, ← zpow_add,
        add_neg_cancel, zpow_zero, mul_one]
    have := pre_mal hi ha hab e3
    omega
  refine (hB.union hC).subset fun m hm => ?_
  by_cases h1 : a * t ^ m * g ∈ p
  · exact Or.inl h1
  · exact Or.inr ⟨h1, hm⟩

lemma pre_fin3 (hi : Function.Injective (fun n : ℤ => t ^ n)) (hj : Joined t) (ha : Apart t)
    {E : Set (Set G)} (hE : ∀ p ∈ E, Quiet (fun x => x ∈ p))
    (hg : ∀ g : G, ∀ p ∈ E, (fun x => g * x) '' p ∈ E)
    (hf : ∀ x y : G, {p | p ∈ E ∧ x ∈ p ∧ y ∉ p}.Finite)
    {a b : G} (hab : a⁻¹ * b ∉ Subgroup.zpowers t) :
    {p | p ∈ E ∧ ¬ pre_At t p a ∧ pre_At t p b ∧ a ∈ p}.Finite := by
  have hC : {q | q ∈ E ∧ ¬ (a * t ∈ q ↔ a ∈ q) ∧ ¬ pre_At t q a}.Finite := by
    refine ((hf (a * t) a).union (hf a (a * t))).subset ?_
    rintro q ⟨h1, h2, -⟩
    by_cases h3 : a ∈ q
    · exact Or.inr ⟨h1, h3, fun h4 => h2 (iff_of_true h4 h3)⟩
    · refine Or.inl ⟨h1, by_contra fun h4 => h2 (iff_of_false h4 h3), h3⟩
  have hU : (⋃ q ∈ {q | q ∈ E ∧ ¬ (a * t ∈ q ↔ a ∈ q) ∧ ¬ pre_At t q a},
      (fun m : ℤ => (fun x => a * t ^ (-m) * a⁻¹ * x) '' q) ''
        {m : ℤ | pre_At t q (a * t ^ m * (a⁻¹ * b))}).Finite := by
    refine hC.biUnion fun q hq => ?_
    exact (pre_fin2 hi hj ha (hE q hq.1) hab hq.2.2).image _
  refine hU.subset ?_
  rintro p ⟨h1, h2, h3, h4⟩
  have h5 := (pre_dec hj (hE p h1) a).resolve_left h2
  obtain ⟨n, hn⟩ := h5.exists
  obtain ⟨k, hk⟩ := pre_cross (t := t) (p := p) (g := a) (n := n) (fun e => hn (e.mpr h4))
  have mem : ∀ x, x ∈ (fun x => a * t ^ (-k) * a⁻¹ * x) '' p ↔ a * t ^ k * a⁻¹ * x ∈ p := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      have : a * t ^ k * a⁻¹ * (a * t ^ (-k) * a⁻¹ * y) = y := by
        simp only [mul_assoc, inv_mul_cancel_left, zpow_neg, mul_inv_cancel_left]
      rw [this]
      exact hy
    · intro hy
      refine ⟨_, hy, ?_⟩
      simp only [mul_assoc, inv_mul_cancel_left, zpow_neg, mul_inv_cancel_left]
  have at' : ∀ x, pre_At t ((fun x => a * t ^ (-k) * a⁻¹ * x) '' p) x ↔
      pre_At t p (a * t ^ k * a⁻¹ * x) := by
    intro x
    rw [pre_image]
    have : (a * t ^ (-k) * a⁻¹)⁻¹ * x = a * t ^ k * a⁻¹ * x := by
      simp only [mul_inv_rev, inv_inv, zpow_neg, mul_assoc]
    rw [this]
  refine Set.mem_biUnion (x := (fun x => a * t ^ (-k) * a⁻¹ * x) '' p) ⟨hg _ p h1, ?_, ?_⟩ ?_
  · rw [mem, mem]
    have e1 : a * t ^ k * a⁻¹ * (a * t) = a * t ^ k * t := by
      simp only [mul_assoc, inv_mul_cancel_left]
    have e2 : a * t ^ k * a⁻¹ * a = a * t ^ k := by
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    rw [e1, e2]
    exact hk
  · rw [at']
    have e2 : a * t ^ k * a⁻¹ * a = a * t ^ k := by
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    rw [e2]
    intro h6
    refine h2 ((pre_shift_iff ?_).mp h6)
    have : (a * t ^ k)⁻¹ * a = t ^ (-k) := by
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, zpow_neg]
    rw [this]
    exact zpow_mem (Subgroup.mem_zpowers t) _
  · refine ⟨-k, ?_, ?_⟩
    · change pre_At t _ _
      rw [at']
      have : a * t ^ k * a⁻¹ * (a * t ^ (-k) * (a⁻¹ * b)) = b := by
        simp only [mul_assoc, inv_mul_cancel_left, zpow_neg, mul_inv_cancel_left]
      rw [this]
      exact h3
    · ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [mem] at hy
        simpa only [neg_neg] using hy
      · intro hx
        refine ⟨(a * t ^ k * a⁻¹)⁻¹ * x, ?_, ?_⟩
        · rw [mem, mul_inv_cancel_left]
          exact hx
        · change a * t ^ (- -k) * a⁻¹ * _ = x
          rw [neg_neg, mul_inv_cancel_left]

def pre_hat (t : G) (p : Set G) : Set (G ⧸ Subgroup.zpowers t) := {x | pre_At t p x.out}

lemma pre_hat_mem {p : Set G} {g : G} :
    (QuotientGroup.mk g : G ⧸ Subgroup.zpowers t) ∈ pre_hat t p ↔ pre_At t p g := by
  refine pre_shift_iff ?_
  apply QuotientGroup.eq.mp
  exact Quotient.out_eq _

end PreMod

theorem pretree {G : Type} [Group G] (t : G) (hM : Model G t) :
    ∃ A : ℕ → Set (Set (G ⧸ Subgroup.zpowers t)), Pre G (G ⧸ Subgroup.zpowers t) A := by
  obtain ⟨hfg, hi, -, hj, ha⟩ := hM
  obtain ⟨E, hmono, hc, hg, hq, hx, hf, hs⟩ := nested hfg
  have hne : ∀ a b : G, (QuotientGroup.mk a : G ⧸ Subgroup.zpowers t) ≠ QuotientGroup.mk b →
      a⁻¹ * b ∉ Subgroup.zpowers t := fun a b h h' => h (QuotientGroup.eq.mpr h')
  have smulhat : ∀ (g : G) (p : Set G), {x | g⁻¹ • x ∈ pre_hat t p} =
      pre_hat t ((fun x => g * x) '' p) := by
    intro g p
    ext x
    induction x using QuotientGroup.induction_on with
    | H a =>
      rw [pre_hat_mem, pre_image]
      exact pre_hat_mem (p := p) (g := g⁻¹ * a)
  have nesthat : ∀ n m, ∀ p ∈ E n, ∀ q ∈ E m, pre_hat t p ⊆ pre_hat t q ∨
      pre_hat t q ⊆ pre_hat t p ∨ (∀ x ∈ pre_hat t p, x ∉ pre_hat t q) ∨
      (∀ x, x ∈ pre_hat t p ∨ x ∈ pre_hat t q) := by
    intro n m p hp q hq'
    by_contra H
    simp only [not_or, Set.not_subset, not_forall, not_not] at H
    obtain ⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩, ⟨x, hx1, hx2⟩, w, hw, hw'⟩ := H
    have neg : ∀ {p : Set G} {n : ℕ} {x}, p ∈ E n → x ∉ pre_hat t p →
        pre_At t pᶜ (Quotient.out x) := fun hp h => (pre_dec hj (hq _ _ hp) _).resolve_left h
    have pos : ∀ {p : Set G} {x}, x ∈ pre_hat t p →
        ∀ᶠ n : ℤ in cofinite, Quotient.out x * t ^ n ∈ p := fun h => h
    obtain ⟨n1, h1, h1'⟩ := (Eventually.and (pos hx1) (pos hx2)).exists
    obtain ⟨n2, h2, h2'⟩ := (Eventually.and (pos hy) (neg hq' hy')).exists
    obtain ⟨n3, h3, h3'⟩ := (Eventually.and (neg hp hz') (pos hz)).exists
    obtain ⟨n4, h4, h4'⟩ := (Eventually.and (neg hp hw) (neg hq' hw')).exists
    exact hx n m p hp q hq' ⟨_, _, _, _, h1, h1', h2, h2', h3, h3', h4, h4'⟩
  refine ⟨fun n => {P | ∃ p ∈ E n, P = pre_hat t p}, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro n m h _ ⟨p, hp, rfl⟩
    exact ⟨p, hmono h hp, rfl⟩
  · rintro n _ ⟨p, hp, rfl⟩
    refine ⟨pᶜ, hc n p hp, ?_⟩
    ext x
    exact (pre_compl hj (hq n p hp) _).symm
  · rintro n g _ ⟨p, hp, rfl⟩
    exact ⟨_, hg n g p hp, smulhat g p⟩
  · rintro n m _ ⟨p, hp, rfl⟩ _ ⟨q, hq', rfl⟩
    exact nesthat n m p hp q hq'
  · intro n x y
    induction x using QuotientGroup.induction_on with
    | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
    by_cases hab : (QuotientGroup.mk a : G ⧸ Subgroup.zpowers t) = QuotientGroup.mk b
    · refine Set.finite_empty.subset ?_
      rintro P ⟨-, h1, h2⟩
      exact h2 (hab ▸ h1)
    · have f1 := pre_fin3 hi hj ha (hq n) (hg n) (hf n) (hne _ _ hab)
      have f2 := pre_fin3 hi hj ha (hq n) (hg n) (hf n) (hne _ _ (Ne.symm hab))
      refine ((((hf n a b).union f2).union (f1.image compl)).image (pre_hat t)).subset ?_
      rintro _ ⟨⟨p, hp, rfl⟩, h1, h2⟩
      rw [pre_hat_mem] at h1 h2
      refine ⟨p, ?_, rfl⟩
      by_cases ca : a ∈ p
      · by_cases cb : b ∈ p
        · exact Or.inl (Or.inr ⟨hp, h2, h1, cb⟩)
        · exact Or.inl (Or.inl ⟨hp, ca, cb⟩)
      · refine Or.inr ⟨pᶜ, ⟨hc n p hp, ?_, ?_, ca⟩, compl_compl p⟩
        · rw [pre_compl hj (hq n p hp)]
          exact not_not.mpr h1
        · rw [pre_compl hj (hq n p hp)]
          exact h2
  · intro x y
    induction x using QuotientGroup.induction_on with
    | H a =>
    induction y using QuotientGroup.induction_on with
    | H b =>
    intro hab
    have toNat : ∀ (c : G) (P : G → Prop), (∀ᶠ m : ℤ in cofinite, P (c * t ^ m)) →
        ∀ᶠ i : ℕ in atTop, P (c * t ^ (i : ℤ)) := by
      intro c P h
      rw [← Nat.cofinite_eq_atTop]
      exact (Nat.cast_injective (R := ℤ)).tendsto_cofinite.eventually h
    have qs : ∀ c s : G, ∀ p : Set G, Quiet (fun x => x ∈ p) →
        ∀ᶠ i : ℕ in atTop, (c * t ^ (i : ℤ) * s ∈ p ↔ c * t ^ (i : ℤ) ∈ p) := by
      intro c s p hp
      refine toNat c (fun x => x * s ∈ p ↔ x ∈ p) ?_
      have inj : Function.Injective (fun m : ℤ => c * t ^ m) := (mul_right_injective c).comp hi
      filter_upwards [inj.tendsto_cofinite.eventually (hp s)] with m hm
      exact iff_of_eq hm
    have ds : ∀ c : G, ∀ p : Set G, Quiet (fun x => x ∈ p) →
        (∀ᶠ i : ℕ in atTop, c * t ^ (i : ℤ) ∈ p) ∨ (∀ᶠ i : ℕ in atTop, c * t ^ (i : ℤ) ∉ p) := by
      intro c p hp
      rcases pre_dec hj hp c with h | h
      · exact Or.inl (toNat c (fun x => x ∈ p) h)
      · exact Or.inr (toNat c (fun x => x ∉ p) h)
    obtain ⟨p, hp, hp'⟩ := ha _ (hne _ _ hab)
    obtain ⟨n, q, hqn, h1, h2⟩ := hs (fun i => a * t ^ (i : ℤ)) (fun i => b * t ^ (i : ℤ))
      (fun s p hp => qs a s p hp) (fun s p hp => qs b s p hp) (fun p hp => ds a p hp)
      (fun p hp => ds b p hp)
      ⟨{x | p (a⁻¹ * x)}, pre_quietLeft hp a⁻¹, Eventually.of_forall fun i => by
        change p (a⁻¹ * (a * t ^ (i : ℤ)))
        rw [inv_mul_cancel_left]
        exact (hp' _).1, Eventually.of_forall fun i => by
        change ¬ p (a⁻¹ * (b * t ^ (i : ℤ)))
        rw [← mul_assoc]
        exact (hp' _).2⟩
    refine ⟨n, pre_hat t q, ⟨q, hqn, rfl⟩, ?_, ?_⟩
    · rw [pre_hat_mem]
      refine (pre_dec hj (hq n q hqn) a).resolve_right fun h => ?_
      obtain ⟨i, hi1, hi2⟩ := (h1.and (toNat a (fun x => x ∉ q) h)).exists
      exact hi2 hi1
    · rw [pre_hat_mem]
      intro h
      obtain ⟨i, hi1, hi2⟩ := (h2.and (toNat b (fun x => x ∈ q) h)).exists
      exact hi1 hi2
  · rintro g v x n _ ⟨p, hp, rfl⟩ hv hv' hx1 hx2
    induction x using QuotientGroup.induction_on with
    | H b =>
    induction v using QuotientGroup.induction_on with
    | H a =>
    have hab : (QuotientGroup.mk a : G ⧸ Subgroup.zpowers t) ≠ QuotientGroup.mk b :=
      fun e => hv' (e ▸ hx1)
    have hga : a⁻¹ * (g * a) ∈ Subgroup.zpowers t := by
      apply QuotientGroup.eq.mp
      exact hv.symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hga
    have hgk : g = a * t ^ k * a⁻¹ := by
      rw [hk]
      group
    have hpow : ∀ i : ℤ, g ^ i = a * t ^ (k * i) * a⁻¹ := by
      intro i
      rw [hgk, conj_zpow, zpow_mul]
    by_contra h1
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact h1 (by rw [hgk, zpow_zero, mul_one, mul_inv_cancel])
    have fin := pre_fin2 hi hj ha (hq n p hp) (hne _ _ hab) (fun h => hv' (pre_hat_mem.mpr h))
    have key : ∀ e : ℤ, e ≠ 0 → ¬ ∀ i : ℕ, (g ^ (e * i)) • (QuotientGroup.mk b :
        G ⧸ Subgroup.zpowers t) ∈ pre_hat t p := by
      intro e he H
      have inj : Function.Injective (fun i : ℕ => k * (e * (i : ℤ))) := by
        intro i j h
        have h' := mul_left_cancel₀ he (mul_left_cancel₀ hk0 h)
        exact_mod_cast h'
      refine (Set.infinite_range_of_injective inj) (fin.subset ?_)
      rintro _ ⟨i, rfl⟩
      have h2 := pre_hat_mem.mp (H i)
      change pre_At t p (g ^ (e * (i : ℤ)) * b) at h2
      rw [hpow, mul_assoc] at h2
      exact h2
    -- p and its translate are comparable
    have hT := nesthat n n p hp _ (hg n g p hp)
    rw [← smulhat] at hT
    rcases hT with h | h | h | h
    · refine key (-1) (by norm_num) fun i => ?_
      induction i with
      | zero => simpa using hx1
      | succ i ih =>
        have : g⁻¹ • ((g ^ ((-1 : ℤ) * (i : ℤ))) • (QuotientGroup.mk b :
            G ⧸ Subgroup.zpowers t)) ∈ pre_hat t p := h ih
        rw [smul_smul, ← zpow_neg_one, ← zpow_add] at this
        have e : (-1 : ℤ) * ((i + 1 : ℕ) : ℤ) = -1 + -1 * (i : ℤ) := by
          push_cast
          ring
        rw [e]
        exact this
    · refine key 1 one_ne_zero fun i => ?_
      induction i with
      | zero => simpa using hx1
      | succ i ih =>
        have e : (1 : ℤ) * ((i + 1 : ℕ) : ℤ) = 1 + 1 * (i : ℤ) := by
          push_cast
          ring
        rw [e, zpow_add, zpow_one, mul_smul]
        apply h
        have e2 : g⁻¹ • g • ((g ^ ((1 : ℤ) * (i : ℤ))) • (QuotientGroup.mk b :
            G ⧸ Subgroup.zpowers t)) ∈ pre_hat t p := by
          rw [inv_smul_smul]
          exact ih
        exact e2
    · have e2 : g⁻¹ • g • (QuotientGroup.mk b : G ⧸ Subgroup.zpowers t) ∈ pre_hat t p := by
        rw [inv_smul_smul]
        exact hx1
      exact h _ hx2 e2
    · rcases h (QuotientGroup.mk a) with h2 | h2
      · exact hv' h2
      · apply hv'
        have h3 : g⁻¹ • (QuotientGroup.mk a : G ⧸ Subgroup.zpowers t) ∈ pre_hat t p := h2
        rwa [inv_smul_eq_iff.mpr hv.symm] at h3

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

-- Plan. C is the smallest family closed under the moves. Special points of segment j: its ends, the
-- initial points, and the ends of the other segments pulled back by a move. A cut E crossing segment j
-- is isolated at level N when a point of C separates it from every crossing cut of level N.
-- Isolated cuts are not next to a special point once N is large. The isolated cuts of one level are
-- finite in number and closed under moves. A point of C near one of them is never an initial point.
section Orb
variable {G V : Type} [Group G] [MulAction G V] {A : ℕ → Set (Set V)}

def orbSeg (a b : V) (E : Set V) : Prop := (a ∈ E ∧ b ∉ E) ∨ (a ∉ E ∧ b ∈ E)

def orbTr (g : G) (E : Set V) : Set V := {x | g⁻¹ • x ∈ E}

lemma orb_symm {z x y : V} (h : Btw A z x y) : Btw A z y x :=
  ⟨h.2.1, h.1, fun n p hp hx hy => h.2.2 n p hp hy hx⟩

lemma orbSeg_compl {a b : V} {E : Set V} : orbSeg a b Eᶜ ↔ orbSeg a b E := by
  unfold orbSeg
  simp only [Set.mem_compl_iff, not_not]
  tauto

lemma orb_or (A : ℕ → Set (Set V)) {a b : V} {E : Set V} (h : orbSeg a b E) :
    ∃ a' b', a' ∈ E ∧ b' ∉ E ∧ (∀ p : Set V, p ⊆ E → orbSeg a b p → a' ∈ p) ∧
      (∀ p : Set V, a' ∈ p → b' ∉ p → orbSeg a b p) ∧
      (∀ u, Btw A u a b ↔ Btw A u a' b') ∧ ((a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a)) := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨a, b, h1, h2, ?_, fun p x y => Or.inl ⟨x, y⟩, fun u => Iff.rfl, Or.inl ⟨rfl, rfl⟩⟩
    rintro p hp (h | h)
    · exact h.1
    · exact (h2 (hp h.2)).elim
  · refine ⟨b, a, h2, h1, ?_, fun p x y => Or.inr ⟨y, x⟩, fun u => ⟨orb_symm, orb_symm⟩,
      Or.inr ⟨rfl, rfl⟩⟩
    rintro p hp (h | h)
    · exact (h1 (hp h.1)).elim
    · exact h.2

lemma orb_chain (hA : Pre G V A) {n m : ℕ} {p q : Set V} {a b : V} (hp : p ∈ A n) (hq : q ∈ A m)
    (h1 : a ∈ p) (h2 : a ∈ q) (h3 : b ∉ p) (h4 : b ∉ q) : p ⊆ q ∨ q ⊆ p := by
  rcases hA.nest n m p hp q hq with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact (h a h1 h2).elim
  · exact ((h b).elim h3 h4).elim

lemma orb_tr (hA : Pre G V A) {n m : ℕ} {p f : Set V} (hp : p ∈ A n) (hf : f ∈ A m)
    (hd : ∀ x ∈ p, x ∉ f) {u a b a' b' : V} (hup : u ∉ p) (huf : u ∉ f) (ha : a ∈ p)
    (ha' : a' ∈ p) (hb : b ∈ f) (hb' : b' ∈ f) (h : Btw A u a b) : Btw A u a' b' := by
  refine ⟨fun e => hup (e ▸ ha'), fun e => huf (e ▸ hb'), fun k q hq hx hy => ?_⟩
  by_contra hu
  have h1 : p ⊆ q := by
    rcases hA.nest n k p hp q hq with h | h | h | h
    · exact h
    · exact (hd _ (h hy) hb').elim
    · exact (h a' ha' hx).elim
    · exact ((h u).elim hup hu).elim
  have h2 : f ⊆ q := by
    rcases hA.nest m k f hf q hq with h | h | h | h
    · exact h
    · exact (hd _ ha' (h hx)).elim
    · exact (h b' hb' hy).elim
    · exact ((h u).elim huf hu).elim
  exact hu (h.2.2 k q hq (h1 ha) (h2 hb))

lemma orb_btw_smul (hA : Pre G V A) (g : G) (z x y : V) :
    Btw A (g • z) x y ↔ Btw A z (g⁻¹ • x) (g⁻¹ • y) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 (by rw [h, smul_inv_smul]), fun h => h2 (by rw [h, smul_inv_smul]),
      fun n p hp hx hy => ?_⟩
    have h := h3 n _ (hA.smul n g p hp) hx hy
    simpa only [Set.mem_setOf_eq, inv_smul_smul] using h
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun h => h1 (by rw [← h, inv_smul_smul]), fun h => h2 (by rw [← h, inv_smul_smul]),
      fun n p hp hx hy => ?_⟩
    have h := h3 n _ (hA.smul n g⁻¹ p hp) (by simpa using hx) (by simpa using hy)
    simpa using h

variable {S : Type} (o e : S → V) (C : S → Set V)

def orbPH (A : ℕ → Set (Set V)) (N : ℕ) (j : S) (E : Set V) : Prop :=
  ∀ p ∈ A N, orbSeg (o j) (e j) p → p ⊆ E → ∃ z ∈ C j, z ∈ E ∧ z ∉ p

def orbNS (A : ℕ → Set (Set V)) (X : Set V) (M : ℕ) (j : S) (E : Set V) : Prop :=
  ∀ x ∈ X, x ∈ E → ∃ p ∈ A M, orbSeg (o j) (e j) p ∧ p ⊆ E ∧ x ∈ p ∧ ∃ z ∈ C j, z ∈ E ∧ z ∉ p

def orbCl (A : ℕ → Set (Set V)) (M : ℕ) (j : S) (E : Set V) (z : V) : Prop :=
  z ∈ E ∧ ∀ p ∈ A M, orbSeg (o j) (e j) p → p ⊆ E → z ∈ p → ∀ z' ∈ C j, z' ∈ E → z' ∈ p

lemma orb_mq (hA : Pre G V A) (hC1 : ∀ j, ∀ z ∈ C j, Btw A z (o j) (e j)) {j j' : S} {g : G}
    (hC2 : ∀ z ∈ C j, Btw A (g • z) (o j') (e j') → g • z ∈ C j') {X : Set V} {n N M : ℕ}
    {E : Set V} (hE : E ∈ A n) (hs : orbSeg (o j) (e j) E)
    (hs' : orbSeg (o j') (e j') (orbTr g E)) (hPH : orbPH o e C A N j E)
    (hNS : orbNS o e C A X M j E) (hX1 : g⁻¹ • o j' ∈ X) (hX2 : g⁻¹ • e j' ∈ X) :
    orbPH o e C A N j' (orbTr g E) := by
  intro p' hp' hps hsub
  obtain ⟨a, b, ha, hb, ha1, ha2, hab, _⟩ := orb_or A hs
  obtain ⟨x1, x2, hx1, hx2, hx3, _, hxx, hx5⟩ := orb_or A hs'
  have hx1p := hx3 p' hsub hps
  have X1 : g⁻¹ • x1 ∈ X := by rcases hx5 with h | h <;> rw [h.1] <;> assumption
  obtain ⟨p1, hp1, hp1s, hp1E, hx1p1, z1, hz1C, hz1E, hz1p⟩ := hNS _ X1 hx1
  have ap1 := ha1 p1 hp1E hp1s
  have hp : orbTr g⁻¹ p' ∈ A N := hA.smul N g⁻¹ p' hp'
  have mem : ∀ x, x ∈ orbTr g⁻¹ p' ↔ g • x ∈ p' := fun x => by simp [orbTr]
  have hpE : orbTr g⁻¹ p' ⊆ E := fun x hx => by
    have h : g⁻¹ • g • x ∈ E := hsub ((mem x).mp hx)
    rwa [inv_smul_smul] at h
  have hxp : g⁻¹ • x1 ∈ orbTr g⁻¹ p' := (mem _).mpr (by rwa [smul_inv_smul])
  have help : ∀ z ∈ C j, z ∈ E → ∀ (k : ℕ) (q : Set V), q ∈ A k → q ⊆ E → a ∈ q →
      g⁻¹ • x1 ∈ q → z ∉ q → g • z ∈ C j' := by
    intro z hz hzE k q hq hqE haq hxq hzq
    apply hC2 z hz
    rw [hxx, orb_btw_smul hA]
    exact orb_tr hA hq (hA.compl n E hE) (fun x h h' => h' (hqE h)) hzq (fun h => h hzE) haq hxq
      hb hx2 ((hab z).mp (hC1 j z hz))
  have tr : ∀ z ∈ E, g • z ∈ orbTr g E := fun z hz => by
    change g⁻¹ • g • z ∈ E
    rwa [inv_smul_smul]
  rcases orb_chain hA hp hp1 hxp hx1p1 (fun h => hx2 (hpE h)) (fun h => hx2 (hp1E h)) with h | h
  · exact ⟨g • z1, help z1 hz1C hz1E M p1 hp1 hp1E ap1 hx1p1 hz1p, tr _ hz1E,
      fun hh => hz1p (h ((mem z1).mpr hh))⟩
  · obtain ⟨z, hz, hzE, hzp⟩ := hPH _ hp (ha2 _ (h ap1) (fun h => hb (hpE h))) hpE
    exact ⟨g • z, help z hz hzE N _ hp hpE (h ap1) hxp hzp, tr _ hzE,
      fun hh => hzp ((mem z).mpr hh)⟩

lemma orb_mv (hA : Pre G V A) {j j' : S} {g : G}
    (hC2 : ∀ z ∈ C j', Btw A (g⁻¹ • z) (o j) (e j) → g⁻¹ • z ∈ C j)
    (hC1 : ∀ z ∈ C j', Btw A z (o j') (e j')) {X : Set V} {n M : ℕ}
    {E : Set V} (hE : E ∈ A n) (hs : orbSeg (o j) (e j) E)
    (hNS : orbNS o e C A X M j E) (hX1 : g⁻¹ • o j' ∈ X) (hX2 : g⁻¹ • e j' ∈ X)
    {z : V} (hz : orbCl o e C A M j E z) (hb : Btw A (g • z) (o j') (e j')) :
    orbSeg (o j') (e j') (orbTr g E) ∧ orbCl o e C A M j' (orbTr g E) (g • z) := by
  obtain ⟨a, b, ha, hb', ha1, ha2, hab, _⟩ := orb_or A hs
  have hbz := (orb_btw_smul hA g z _ _).mp hb
  have key : ∀ x ∈ X, x ∈ E → ∃ p ∈ A M, p ⊆ E ∧ x ∈ p ∧ a ∈ p ∧ z ∉ p := by
    intro x hx hxE
    obtain ⟨p, hp, hps, hpE, hxp, z', h1, h2, h3⟩ := hNS x hx hxE
    exact ⟨p, hp, hpE, hxp, ha1 p hpE hps, fun h => h3 (hz.2 p hp hps hpE h z' h1 h2)⟩
  have seg : orbSeg (o j') (e j') (orbTr g E) := by
    change (g⁻¹ • o j' ∈ E ∧ g⁻¹ • e j' ∉ E) ∨ (g⁻¹ • o j' ∉ E ∧ g⁻¹ • e j' ∈ E)
    by_cases h1 : g⁻¹ • o j' ∈ E
    · by_cases h2 : g⁻¹ • e j' ∈ E
      · exfalso
        obtain ⟨p1, hp1, hpE1, hxp1, hap1, hzp1⟩ := key _ hX1 h1
        obtain ⟨p2, hp2, hpE2, hxp2, hap2, hzp2⟩ := key _ hX2 h2
        rcases orb_chain hA hp1 hp2 hap1 hap2 (fun h => hb' (hpE1 h)) (fun h => hb' (hpE2 h))
          with h | h
        · exact hzp2 (hbz.2.2 M p2 hp2 (h hxp1) hxp2)
        · exact hzp1 (hbz.2.2 M p1 hp1 hxp1 (h hxp2))
      · exact Or.inl ⟨h1, h2⟩
    · by_cases h2 : g⁻¹ • e j' ∈ E
      · exact Or.inr ⟨h1, h2⟩
      · exact (hbz.2.2 n Eᶜ (hA.compl n E hE) h1 h2 hz.1).elim
  refine ⟨seg, ?_, ?_⟩
  · change g⁻¹ • g • z ∈ E
    rw [inv_smul_smul]
    exact hz.1
  obtain ⟨x1, x2, hx1, hx2, hx3, _, hxx, hx5⟩ := orb_or A seg
  have X1 : g⁻¹ • x1 ∈ X := by rcases hx5 with h | h <;> rw [h.1] <;> assumption
  intro p' hp' hps hsub hzp' u' hu' huE
  have hx1p := hx3 p' hsub hps
  have hp : orbTr g⁻¹ p' ∈ A M := hA.smul M g⁻¹ p' hp'
  have mem : ∀ x, x ∈ orbTr g⁻¹ p' ↔ g • x ∈ p' := fun x => by simp [orbTr]
  have hpE : orbTr g⁻¹ p' ⊆ E := fun x hx => by
    have h : g⁻¹ • g • x ∈ E := hsub ((mem x).mp hx)
    rwa [inv_smul_smul] at h
  have hxp : g⁻¹ • x1 ∈ orbTr g⁻¹ p' := (mem _).mpr (by rwa [smul_inv_smul])
  obtain ⟨p1, hp1, hpE1, hxp1, hap1, hzp1⟩ := key _ X1 hx1
  have hap : a ∈ orbTr g⁻¹ p' := by
    rcases orb_chain hA hp1 hp hxp1 hxp (fun h => hx2 (hpE1 h)) (fun h => hx2 (hpE h)) with h | h
    · exact h hap1
    · exact (hzp1 (h ((mem z).mpr hzp'))).elim
  by_contra hup
  have hup' : g⁻¹ • u' ∉ orbTr g⁻¹ p' := fun h => hup (by
    have := (mem _).mp h
    rwa [smul_inv_smul] at this)
  have hBu : Btw A (g⁻¹ • u') (g⁻¹ • x1) (g⁻¹ • x2) := by
    rw [← orb_btw_smul hA, smul_inv_smul]
    exact (hxx u').mp (hC1 u' hu')
  have hBu' : Btw A (g⁻¹ • u') (o j) (e j) := (hab _).mpr
    (orb_tr hA hp (hA.compl n E hE) (fun x h h' => h' (hpE h)) hup' (fun h => h huE) hxp hap
      hx2 hb' hBu)
  exact hup' (hz.2 _ hp (ha2 _ hap (fun h => hb' (hpE h))) hpE ((mem z).mpr hzp') _
    (hC2 u' hu' hBu') huE)

inductive orbC (A : ℕ → Set (Set V)) (T : Set (S × S × G)) (Z0 : Set (S × V)) : S → V → Prop
  | base (j : S) (z : V) : (j, z) ∈ Z0 → Btw A z (o j) (e j) → orbC A T Z0 j z
  | step (j j' : S) (g : G) (z : V) : (j, j', g) ∈ T → orbC A T Z0 j z →
      Btw A (g • z) (o j') (e j') → orbC A T Z0 j' (g • z)

-- Cuts next to a special point.
def orbTouch (A : ℕ → Set (Set V)) (i : (S × V) × Prop) (E : Set V) : Prop :=
  orbSeg (o i.1.1) (e i.1.1) E ∧ i.1.2 ∈ E ∧ (o i.1.1 ∈ E ↔ i.2) ∧
    ∀ n, ∀ p ∈ A n, orbSeg (o i.1.1) (e i.1.1) p → p ⊆ E → i.1.2 ∈ p →
      ∀ z ∈ C i.1.1, z ∈ E → z ∈ p

lemma orb_level {ι : Type} [Finite ι] (Q : ι → ℕ → Prop) (hQ : ∀ i, Monotone (Q i)) :
    ∃ N, ∀ i, (∃ n, Q i n) → Q i N := by
  have h : ∀ i, ∃ n, (∃ m, Q i m) → Q i n := fun i => by
    by_cases h : ∃ m, Q i m
    · obtain ⟨m, hm⟩ := h
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using h
  obtain ⟨N, hN⟩ := Finite.exists_le f
  exact ⟨N, fun i hi => hQ i (hN i) (hf i hi)⟩

-- Isolated cuts are not next to special points.
lemma orb_ns (hA : Pre G V A) {PX : Set (S × V)} (hPX : PX.Finite) :
    ∃ N, ∀ (j : S) (E : Set V) (n : ℕ), E ∈ A n → orbSeg (o j) (e j) E →
      orbPH o e C A N j E → orbPH o e C A N j Eᶜ → ∀ x, (j, x) ∈ PX → x ∈ E →
      ∃ M, ∃ p ∈ A M, orbSeg (o j) (e j) p ∧ p ⊆ E ∧ x ∈ p ∧ ∃ z ∈ C j, z ∈ E ∧ z ∉ p := by
  have := hPX.to_subtype
  obtain ⟨N, hN⟩ := orb_level (ι := PX × Prop)
    (fun i n => ∃ E ∈ A n, orbTouch o e C A (i.1.1, i.2) E)
    (fun i n m h ⟨E, hE, h'⟩ => ⟨E, hA.mono h hE, h'⟩)
  refine ⟨N, fun j E n hE hs h1 h2 x hx hxE => ?_⟩
  by_contra hno
  have ht : orbTouch o e C A ((j, x), o j ∈ E) E := by
    refine ⟨hs, hxE, Iff.rfl, fun m p hp hps hpE hxp z hz hzE => ?_⟩
    by_contra hzp
    exact hno ⟨m, p, hp, hps, hpE, hxp, z, hz, hzE, hzp⟩
  obtain ⟨E', hE', hs', hxE', ho, ht'⟩ := hN (⟨(j, x), hx⟩, o j ∈ E) ⟨n, E, hE, ht⟩
  have hch : E ⊆ E' ∨ E' ⊆ E := by
    dsimp only at ho hs'
    rcases hs with h | h
    · rcases hs' with h' | h'
      · exact orb_chain hA hE hE' h.1 h'.1 h.2 h'.2
      · exact (h'.1 (ho.mpr h.1)).elim
    · rcases hs' with h' | h'
      · exact (h.1 (ho.mp h'.1)).elim
      · exact orb_chain hA hE hE' h.2 h'.2 h.1 h'.1
  rcases hch with h | h
  · obtain ⟨z, hz, hzE, hzE'⟩ := h2 E'ᶜ (hA.compl N E' hE') (orbSeg_compl.mpr hs')
      (Set.compl_subset_compl.mpr h)
    exact hzE (ht' n E hE hs h hxE z hz (not_not.mp hzE'))
  · obtain ⟨z, hz, hzE, hzE'⟩ := h1 E' hE' hs' h
    exact hzE' (ht.2.2.2 N E' hE' hs' h hxE' z hz hzE)

lemma orb_fin (hA : Pre G V A) (n : ℕ) (j : S) : {E | E ∈ A n ∧ orbSeg (o j) (e j) E}.Finite :=
  ((hA.fin n (o j) (e j)).union (hA.fin n (e j) (o j))).subset (by
    rintro E ⟨h, h' | h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'.2, h'.1⟩)

-- An infinite set of points gives an isolated cut.
lemma orb_iso (hA : Pre G V A) (hC1 : ∀ j, ∀ z ∈ C j, Btw A z (o j) (e j)) (j : S)
    (hinf : (C j).Infinite) (N : ℕ) : ∃ n, ∃ E ∈ A n, orbSeg (o j) (e j) E ∧
      orbPH o e C A N j E ∧ orbPH o e C A N j Eᶜ := by
  have hF := orb_fin o e hA N j
  obtain ⟨z, hz, z', hz', hne, heq⟩ := hinf.exists_ne_map_eq_of_mapsTo
    (f := fun z => {E | (E ∈ A N ∧ orbSeg (o j) (e j) E) ∧ z ∈ E})
    (t := 𝒫 {E | E ∈ A N ∧ orbSeg (o j) (e j) E}) (fun z _ E hE => hE.1) hF.finite_subsets
  have tr : ∀ E ∈ A N, orbSeg (o j) (e j) E → (z ∈ E ↔ z' ∈ E) := fun E h1 h2 =>
    ⟨fun h => ((Set.ext_iff.mp heq E).mp ⟨⟨h1, h2⟩, h⟩).2,
      fun h => ((Set.ext_iff.mp heq E).mpr ⟨⟨h1, h2⟩, h⟩).2⟩
  obtain ⟨n, E, hE, h1, h2⟩ := hA.sep z z' hne
  refine ⟨n, E, hE, ?_, ?_, ?_⟩
  · by_cases ho : o j ∈ E
    · by_cases he : e j ∈ E
      · exact (h2 ((hC1 j z' hz').2.2 n E hE ho he)).elim
      · exact Or.inl ⟨ho, he⟩
    · by_cases he : e j ∈ E
      · exact Or.inr ⟨ho, he⟩
      · exact ((hC1 j z hz).2.2 n Eᶜ (hA.compl n E hE) ho he h1).elim
  · exact fun p hp hps hpE => ⟨z, hz, h1, fun h => h2 (hpE ((tr p hp hps).mp h))⟩
  · exact fun p hp hps hpE => ⟨z', hz', h2, fun h => hpE ((tr p hp hps).mpr h) h1⟩

-- A point of C close to a cut that is not next to an end.
lemma orb_near (hA : Pre G V A) {j : S} {M n : ℕ} {E : Set V} (hE : E ∈ A n)
    (hs : orbSeg (o j) (e j) E) {X : Set V} (hNS : orbNS o e C A X M j E) (h1 : o j ∈ X)
    (h2 : e j ∈ X) : ∃ z ∈ C j, orbCl o e C A M j E z := by
  obtain ⟨a, b, ha, hb, ha1, _, _, h5⟩ := orb_or A hs
  have X1 : a ∈ X := by rcases h5 with h | h <;> rw [h.1] <;> assumption
  obtain ⟨p0, hp0, hps0, hpE0, _, hz0⟩ := hNS a X1 ha
  have hf : {p | (p ∈ A M ∧ orbSeg (o j) (e j) p) ∧ p ⊆ E ∧ ∃ z ∈ C j, z ∈ E ∧ z ∉ p}.Finite :=
    (orb_fin o e hA M j).subset (fun p hp => hp.1)
  obtain ⟨p, hp, hmax⟩ := hf.exists_maximal ⟨p0, ⟨hp0, hps0⟩, hpE0, hz0⟩
  obtain ⟨⟨hpM, hps⟩, hpE, z, hz, hzE, hzp⟩ := hp
  refine ⟨z, hz, hzE, fun q hq hqs hqE hzq z' hz' hzE' => ?_⟩
  by_contra hno
  rcases orb_chain hA hpM hq (ha1 p hpE hps) (ha1 q hqE hqs) (fun h => hb (hpE h))
    (fun h => hb (hqE h)) with h | h
  · exact hzp (hmax ⟨⟨hq, hqs⟩, hqE, z', hz', hzE', hno⟩ h hzq)
  · exact hzp (h hzq)

end Orb

theorem orbits {G V : Type} [Group G] [MulAction G V] {A : ℕ → Set (Set V)} (hA : Pre G V A)
    {S : Type} [Finite S] (o e : S → V) (hoe : ∀ j, o j ≠ e j)
    (T : Finset (S × S × G)) (Z0 : Finset (S × V)) :
    ∃ C : S → Set V, (∀ j, (C j).Finite) ∧ (∀ j, ∀ z ∈ C j, Btw A z (o j) (e j)) ∧
      (∀ j z, (j, z) ∈ Z0 → Btw A z (o j) (e j) → z ∈ C j) ∧
      (∀ j j' h, (j, j', h) ∈ T → ∀ z ∈ C j, Btw A (h • z) (o j') (e j') → h • z ∈ C j') := by
  let T' : Set (S × S × G) := ↑T ∪ (fun i : S × S × G => (i.2.1, i.1, i.2.2⁻¹)) '' ↑T
  have hT'f : T'.Finite := T.finite_toSet.union (T.finite_toSet.image _)
  have hT' : ∀ j j' g, (j, j', g) ∈ T' → (j', j, g⁻¹) ∈ T' := by
    rintro j j' g (h | ⟨⟨k, k', g'⟩, h, h'⟩)
    · exact Or.inr ⟨_, h, rfl⟩
    · simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl⟩ := h'
      left
      rwa [inv_inv]
  let C : S → Set V := fun j => {z | orbC o e A T' ↑Z0 j z}
  have hC1 : ∀ j, ∀ z ∈ C j, Btw A z (o j) (e j) := by
    rintro j z (⟨_, _, _, h⟩ | ⟨_, _, _, _, _, _, h⟩) <;> exact h
  have hC2 : ∀ j j' g, (j, j', g) ∈ T' → ∀ z ∈ C j, Btw A (g • z) (o j') (e j') → g • z ∈ C j' :=
    fun j j' g h z hz hb => orbC.step j j' g z h hz hb
  refine ⟨C, fun j0 => ?_, hC1, fun j z h h' => orbC.base j z h h',
    fun j j' g h => hC2 j j' g (Or.inl h)⟩
  by_contra hinf
  let PX : Set (S × V) := (Set.range (fun j => (j, o j)) ∪ Set.range (fun j => (j, e j))) ∪ ↑Z0 ∪
    ((fun i : S × S × G => (i.1, i.2.2⁻¹ • o i.2.1)) '' T' ∪
      (fun i : S × S × G => (i.1, i.2.2⁻¹ • e i.2.1)) '' T')
  have hPX : PX.Finite := (((Set.finite_range _).union (Set.finite_range _)).union
    Z0.finite_toSet).union ((hT'f.image _).union (hT'f.image _))
  have Po : ∀ j, (j, o j) ∈ PX := fun j => Or.inl (Or.inl (Or.inl ⟨j, rfl⟩))
  have Pe : ∀ j, (j, e j) ∈ PX := fun j => Or.inl (Or.inl (Or.inr ⟨j, rfl⟩))
  have PT1 : ∀ j j' g, (j, j', g) ∈ T' → (j, g⁻¹ • o j') ∈ PX :=
    fun j j' g h => Or.inr (Or.inl ⟨_, h, rfl⟩)
  have PT2 : ∀ j j' g, (j, j', g) ∈ T' → (j, g⁻¹ • e j') ∈ PX :=
    fun j j' g h => Or.inr (Or.inr ⟨_, h, rfl⟩)
  obtain ⟨N, hN⟩ := orb_ns o e C hA hPX
  obtain ⟨n1, E0, hE0, hs0, hP0, hP0'⟩ := orb_iso o e C hA hC1 j0 hinf N
  let Q : S → Set V → Prop := fun j E =>
    E ∈ A n1 ∧ orbSeg (o j) (e j) E ∧ orbPH o e C A N j E ∧ orbPH o e C A N j Eᶜ
  have hQc : ∀ j E, Q j E → Q j Eᶜ := fun j E h =>
    ⟨hA.compl n1 E h.1, orbSeg_compl.mpr h.2.1, h.2.2.2, by rw [compl_compl]; exact h.2.2.1⟩
  have hQf : {i : S × Set V | Q i.1 i.2}.Finite := by
    refine (Set.finite_iUnion (fun j => (orb_fin o e hA n1 j).image (Prod.mk j))).subset ?_
    rintro ⟨j, E⟩ h
    exact Set.mem_iUnion.mpr ⟨j, E, ⟨h.1, h.2.1⟩, rfl⟩
  have := hQf.to_subtype
  have := hPX.to_subtype
  obtain ⟨M, hM⟩ := orb_level (ι := {i : S × Set V | Q i.1 i.2} × PX)
    (fun i n => ∃ p ∈ A n, orbSeg (o i.1.1.1) (e i.1.1.1) p ∧ p ⊆ i.1.1.2 ∧ i.2.1.2 ∈ p ∧
      ∃ z ∈ C i.1.1.1, z ∈ i.1.1.2 ∧ z ∉ p)
    (fun i n m h ⟨p, hp, h'⟩ => ⟨p, hA.mono h hp, h'⟩)
  have hNS : ∀ j E, Q j E → orbNS o e C A {x | (j, x) ∈ PX} M j E := fun j E h x hx hxE =>
    hM (⟨(j, E), h⟩, ⟨(j, x), hx⟩) (hN j E n1 h.1 h.2.1 h.2.2.1 h.2.2.2 x hx hxE)
  have hQm : ∀ j j' g E, (j, j', g) ∈ T' → Q j E → orbSeg (o j') (e j') (orbTr g E) →
      Q j' (orbTr g E) := by
    intro j j' g E hT hQ hs
    refine ⟨hA.smul n1 g E hQ.1, hs, ?_, ?_⟩
    · exact orb_mq o e C hA hC1 (hC2 j j' g hT) hQ.1 hQ.2.1 hs hQ.2.2.1 (hNS j E hQ)
        (PT1 _ _ _ hT) (PT2 _ _ _ hT)
    · have hc := hQc j E hQ
      exact orb_mq o e C hA hC1 (hC2 j j' g hT) hc.1 hc.2.1
        (show orbSeg (o j') (e j') (orbTr g E)ᶜ from orbSeg_compl.mpr hs) hc.2.2.1 (hNS j _ hc)
        (PT1 _ _ _ hT) (PT2 _ _ _ hT)
  have hQ0 : Q j0 E0 := ⟨hE0, hs0, hP0, hP0'⟩
  obtain ⟨z0, hz0, hcl0⟩ := orb_near o e C hA hE0 hs0 (hNS j0 E0 hQ0) (Po j0) (Pe j0)
  have claim : ∀ j z, orbC o e A T' ↑Z0 j z → ∀ E, Q j E → ¬ orbCl o e C A M j E z := by
    intro j z h
    induction h with
    | base j z hz hb =>
      intro E hQ hcl
      obtain ⟨p, hp, hps, hpE, hzp, z', h1, h2, h3⟩ :=
        hNS j E hQ z (Or.inl (Or.inr hz)) hcl.1
      exact h3 (hcl.2 p hp hps hpE hzp z' h1 h2)
    | step j j' g z hT hz hb ih =>
      intro E hQ hcl
      have hT2 := hT' _ _ _ hT
      have h := orb_mv o e C hA (j := j') (j' := j) (g := g⁻¹)
        (fun u hu hu' => by
          rw [inv_inv] at hu' ⊢
          exact hC2 j j' g hT u hu hu')
        (hC1 j) hQ.1 hQ.2.1 (hNS j' E hQ) (PT1 _ _ _ hT2) (PT2 _ _ _ hT2) hcl
        (by rw [inv_smul_smul]; exact hC1 j z hz)
      rw [inv_smul_smul] at h
      exact ih _ (hQm _ _ _ _ hT2 hQ h.1) h.2
  exact claim j0 z0 hz0 E0 hQ0 hcl0

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

-- MODULE l1 (m_l1.lean)
section L1Pretree
variable {G V : Type} [Group G] [MulAction G V] {A : ℕ → Set (Set V)}

-- x and y lie in the same direction at v.
def l1Dir (A : ℕ → Set (Set V)) (v x y : V) : Prop := ∃ n, ∃ p ∈ A n, v ∉ p ∧ x ∈ p ∧ y ∈ p

lemma l1Dir_symm {v x y : V} (h : l1Dir A v x y) : l1Dir A v y x := by
  obtain ⟨n, p, hp, h1, h2, h3⟩ := h
  exact ⟨n, p, hp, h1, h3, h2⟩

lemma l1Dir_refl (hA : Pre G V A) {v x : V} (h : x ≠ v) : l1Dir A v x x := by
  obtain ⟨n, p, hp, h1, h2⟩ := hA.sep x v h
  exact ⟨n, p, hp, h2, h1, h1⟩

lemma l1Dir_ne {v x y : V} (h : l1Dir A v x y) : v ≠ y := by
  obtain ⟨n, p, hp, h1, h2, h3⟩ := h
  rintro rfl
  exact h1 h3

lemma l1Dir_trans (hA : Pre G V A) {v x y z : V} (h : l1Dir A v x y) (h' : l1Dir A v y z) :
    l1Dir A v x z := by
  obtain ⟨n, p, hp, h1, h2, h3⟩ := h
  obtain ⟨m, q, hq, h4, h5, h6⟩ := h'
  rcases hA.nest n m p hp q hq with a | a | a | a
  · exact ⟨m, q, hq, h4, a h2, h6⟩
  · exact ⟨n, p, hp, h1, h2, a h6⟩
  · exact (a y h3 h5).elim
  · exact ((a v).elim h1 h4).elim

lemma l1Btw_iff {z x y : V} : Btw A z x y ↔ z ≠ x ∧ z ≠ y ∧ ¬ l1Dir A z x y := by
  unfold Btw l1Dir
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun ⟨n, p, hp, a, b, c⟩ => a (h3 n p hp b c)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun n p hp b c => by_contra fun a => h3 ⟨n, p, hp, a, b, c⟩⟩

lemma l1Btw_symm {z x y : V} (h : Btw A z x y) : Btw A z y x :=
  ⟨h.2.1, h.1, fun n p hp a b => h.2.2 n p hp b a⟩

lemma l1Btw_dir (hA : Pre G V A) {z x y : V} (h : Btw A z x y) : l1Dir A x z y := by
  obtain ⟨n, p, hp, h1, h2⟩ := hA.sep x z h.1.symm
  exact ⟨n, pᶜ, hA.compl n p hp, fun a => a h1, h2, fun a => h2 (h.2.2 n p hp h1 a)⟩

lemma l1Btw_trans (hA : Pre G V A) {u a b p : V} (h : Btw A u a b) (h' : Btw A p a u) :
    Btw A p a b := by
  have h1 : l1Dir A u p a := l1Btw_dir hA (l1Btw_symm h')
  rw [l1Btw_iff] at h
  have h2 : Btw A u p b := l1Btw_iff.mpr ⟨h'.2.1.symm, h.2.1,
    fun d => h.2.2 (l1Dir_trans hA (l1Dir_symm h1) d)⟩
  have h3 : l1Dir A p u b := l1Btw_dir hA h2
  rw [l1Btw_iff] at h'
  exact l1Btw_iff.mpr ⟨h'.1, l1Dir_ne h3, fun d => h'.2.2 (l1Dir_trans hA d (l1Dir_symm h3))⟩

lemma l1Dir_smul (hA : Pre G V A) (g : G) {v x y : V} (h : l1Dir A v x y) :
    l1Dir A (g • v) (g • x) (g • y) := by
  obtain ⟨n, p, hp, h1, h2, h3⟩ := h
  refine ⟨n, _, hA.smul n g p hp, ?_, ?_, ?_⟩ <;> simpa using ‹_›

lemma l1Dir_smul_iff (hA : Pre G V A) (g : G) {v x y : V} :
    l1Dir A (g • v) (g • x) (g • y) ↔ l1Dir A v x y :=
  ⟨fun h => by simpa using l1Dir_smul hA g⁻¹ h, l1Dir_smul hA g⟩

lemma l1Btw_smul_iff (hA : Pre G V A) (g : G) {v x y : V} :
    Btw A (g • v) (g • x) (g • y) ↔ Btw A v x y := by
  simp only [l1Btw_iff, l1Dir_smul_iff hA, ne_eq, smul_left_cancel_iff]

lemma l1Btw_inv (hA : Pre G V A) (g : G) {v x y : V} (h : Btw A v (g • x) (g • y)) :
    Btw A (g⁻¹ • v) x y := by
  rw [← l1Btw_smul_iff hA g, smul_inv_smul]
  exact h

-- Half edge labels.
structure L1D (V : Type) where
  r : Bool
  v : V
  s : Set V

def l1Out (A : ℕ → Set (Set V)) (u v : V) : L1D V := ⟨false, u, {x | l1Dir A u x v}⟩

def l1Rev (d : L1D V) : L1D V := ⟨!d.r, d.v, d.s⟩

def l1Src (d : L1D V) : Option V := if d.r then none else some d.v

lemma l1Rev_rev (d : L1D V) : l1Rev (l1Rev d) = d := by simp [l1Rev]

lemma l1Out_eq (hA : Pre G V A) {u v v' : V} (h : l1Dir A u v v') :
    l1Out A u v = l1Out A u v' := by
  unfold l1Out
  congr 1
  ext x
  exact ⟨fun a => l1Dir_trans hA a h, fun a => l1Dir_trans hA a (l1Dir_symm h)⟩

inductive l1Wk (A : ℕ → Set (Set V)) (E : V → V → Prop) : V → List (L1D V) → V → Prop
  | nil (u : V) : l1Wk A E u [] u
  | cons {u v w : V} {l : List (L1D V)} : E u v → l1Wk A E v l w →
      l1Wk A E u (l1Out A u v :: l1Rev (l1Out A v u) :: l) w

lemma l1Wk_append {E : V → V → Prop} {u v w : V} {l m : List (L1D V)}
    (h : l1Wk A E u l v) (h' : l1Wk A E v m w) : l1Wk A E u (l ++ m) w := by
  induction h with
  | nil => exact h'
  | cons a _ ih => exact l1Wk.cons a (ih h')

lemma l1Wk_back (hA : Pre G V A) {E : V → V → Prop} (hE : ∀ u v, E u v → u ≠ v)
    {u w : V} {l : List (L1D V)} (h : l1Wk A E u l w) :
    (l = [] ∧ u = w) ∨
    (∃ l1 a b c l2, l1Wk A E u l1 a ∧ E a b ∧ E b c ∧ l1Wk A E c l2 w ∧ l1Dir A b a c ∧
      l = l1 ++ l1Out A a b :: l1Rev (l1Out A b a) :: l1Out A b c :: l1Rev (l1Out A c b) :: l2) ∨
    (∃ v l', E u v ∧ l1Wk A E v l' w ∧ l = l1Out A u v :: l1Rev (l1Out A v u) :: l' ∧
      l1Dir A u v w) := by
  induction h with
  | nil u => exact Or.inl ⟨rfl, rfl⟩
  | @cons u v w l e h ih =>
    right
    rcases ih with ⟨rfl, rfl⟩ | ⟨l1, a, b, c, l2, h1, h2, h3, h4, h5, rfl⟩ |
      ⟨v', l', h1, h2, rfl, h3⟩
    · exact Or.inr ⟨v, [], e, h, rfl, l1Dir_refl hA (hE _ _ e).symm⟩
    · exact Or.inl ⟨_, a, b, c, l2, l1Wk.cons e h1, h2, h3, h4, h5, rfl⟩
    · by_cases hd : l1Dir A v u v'
      · exact Or.inl ⟨[], u, v, v', l', l1Wk.nil u, e, h1, h2, hd, rfl⟩
      · refine Or.inr ⟨v, _, e, h, rfl, l1Btw_dir hA (l1Btw_iff.mpr
          ⟨(hE _ _ e).symm, l1Dir_ne h3, fun a => hd (l1Dir_trans hA a (l1Dir_symm h3))⟩)⟩

-- Consecutive points of a saturated chain in the point set Q.
def l1E (A : ℕ → Set (Set V)) (Q : Set V) (u v : V) : Prop :=
  u ≠ v ∧ u ∈ Q ∧ v ∈ Q ∧ ∀ p ∈ Q, ¬ Btw A p u v

lemma l1E_symm {Q : Set V} {u v : V} (h : l1E A Q u v) : l1E A Q v u :=
  ⟨h.1.symm, h.2.2.1, h.2.1, fun p hp a => h.2.2.2 p hp (l1Btw_symm a)⟩

lemma l1Red (hA : Pre G V A) (Q : Set V) (l : List (L1D V))
    (h : ∃ u, l1Wk A (l1E A Q) u l u ∨ ∃ a l1 d l2, l1Wk A (l1E A Q) u l1 a ∧
      l1Wk A (l1E A Q) a l2 u ∧ l = l1 ++ d :: l1Rev d :: l2) :
    l = [] ∨ ∃ l1 d l2, l = l1 ++ d :: l1Rev d :: l2 ∧
      ∃ u, l1Wk A (l1E A Q) u (l1 ++ l2) u ∨ ∃ a l3 d l4, l1Wk A (l1E A Q) u l3 a ∧
        l1Wk A (l1E A Q) a l4 u ∧ l1 ++ l2 = l3 ++ d :: l1Rev d :: l4 := by
  obtain ⟨u, h | ⟨a, l1, d, l2, h1, h2, rfl⟩⟩ := h
  · rcases l1Wk_back hA (fun _ _ e => e.1) h with ⟨rfl, _⟩ |
      ⟨l1, a, b, c, l2, h1, h2, h3, h4, h5, rfl⟩ | ⟨v, l', _, _, _, h3⟩
    · exact Or.inl rfl
    · right
      refine ⟨l1 ++ [l1Out A a b], l1Rev (l1Out A b a), l1Rev (l1Out A c b) :: l2, ?_, u, ?_⟩
      · rw [l1Rev_rev, l1Out_eq hA h5]
        simp
      · by_cases hac : a = c
        · subst hac
          exact Or.inr ⟨a, l1, l1Out A a b, l2, h1, h4, by simp⟩
        · left
          have e1 : l1Out A a b = l1Out A a c := l1Out_eq hA (by
            by_contra hn
            exact h3.2.2.2 a h2.2.1 (l1Btw_iff.mpr ⟨h2.1, hac, hn⟩))
          have e2 : l1Out A c b = l1Out A c a := l1Out_eq hA (by
            by_contra hn
            exact h2.2.2.2 c h3.2.2.1
              (l1Btw_iff.mpr ⟨fun x => hac x.symm, h3.1.symm, fun d => hn (l1Dir_symm d)⟩))
          have e : l1E A Q a c := by
            refine ⟨hac, h2.2.1, h3.2.2.1, fun p hp hb => ?_⟩
            rw [l1Btw_iff] at hb
            have hpb : p ≠ b := by
              rintro rfl
              exact hb.2.2 h5
            have d1 : l1Dir A p a b := by
              by_contra hn
              exact h2.2.2.2 p hp (l1Btw_iff.mpr ⟨hb.1, hpb, hn⟩)
            have d2 : l1Dir A p b c := by
              by_contra hn
              exact h3.2.2.2 p hp (l1Btw_iff.mpr ⟨hpb, hb.2.1, hn⟩)
            exact hb.2.2 (l1Dir_trans hA d1 d2)
          rw [e1, e2, List.append_assoc]
          exact l1Wk_append h1 (l1Wk.cons e h4)
    · exact (l1Dir_ne h3 rfl).elim
  · exact Or.inr ⟨l1, d, l2, rfl, u, Or.inl (l1Wk_append h1 h2)⟩

end L1Pretree

section L1Ops
variable {P : Type} [Group P]

open Classical in
-- Subdivide the edges over i0 once.
noncomputable def l1Sub (Y : Tr P) (i0 : Y.I) : Tr P where
  X := Y.X ⊕ P
  I := Option Y.I
  J := Option Y.J
  a o := o.elim (Sum.inr 1) (fun i => Sum.inl (Y.a i))
  b o := o.elim (Sum.inl (Y.b i0)) (fun i => if i = i0 then Sum.inr 1 else Sum.inl (Y.b i))
  v o := o.elim (Sum.inr 1) (fun j => Sum.inl (Y.v j))
  conn := by
    intro S hS h
    have h0 : ∀ g : P, (Sum.inl (g • Y.a i0) : Y.X ⊕ P) ∈ S ↔ Sum.inr g ∈ S := fun g => by
      simpa using h g (some i0)
    have h1 : ∀ g : P, (Sum.inr g : Y.X ⊕ P) ∈ S ↔ Sum.inl (g • Y.b i0) ∈ S := fun g => by
      simpa using h g none
    have h2 : ∀ x, x ∈ {x : Y.X | (Sum.inl x : Y.X ⊕ P) ∈ S} := by
      apply Y.conn
      · obtain ⟨x | g, hx⟩ := hS
        · exact ⟨x, hx⟩
        · exact ⟨_, (h0 g).mpr hx⟩
      · intro g i
        by_cases hi : i = i0
        · subst hi
          exact (h0 g).trans (h1 g)
        · simpa [hi] using h g (some i)
    rintro (x | g)
    · exact h2 x
    · exact (h0 g).mp (h2 _)
  pot := by
    intro κ
    obtain ⟨φ, hφ⟩ := Y.pot (fun g i => if i = i0 then κ g (some i0) + κ g none else κ g (some i))
    refine ⟨Sum.elim φ (fun g => φ (g • Y.a i0) + κ g (some i0)), ?_⟩
    rintro g (_ | i)
    · have := hφ g i0
      simp only [if_true] at this
      simp [this, add_assoc]
    · by_cases hi : i = i0
      · subst hi
        simp
      · have := hφ g i
        simp only [hi, if_false] at this
        simp [this, hi]
  orb := by
    rintro (x | g)
    · obtain ⟨g, j, rfl⟩ := Y.orb x
      exact ⟨g, some j, rfl⟩
    · exact ⟨g, none, by simp⟩
  inj := by
    rintro g (_ | j) (_ | j') h
    · rfl
    · simp at h
    · simp at h
    · simp only [Option.elim_some, Sum.smul_inl, Sum.inl.injEq] at h
      rw [Y.inj g j j' h]
  fg := by
    rintro (x | g)
    · have : stabilizer P (Sum.inl x : Y.X ⊕ P) = stabilizer P x := by
        ext g
        simp [mem_stabilizer_iff]
      rw [this]
      exact Y.fg x
    · have : stabilizer P (Sum.inr g : Y.X ⊕ P) = ⊥ := by
        ext h
        simp [mem_stabilizer_iff]
      rw [this]
      exact ⟨∅, by simp⟩

lemma l1_ssm {I : Type} (g h : P) (i : I) :
    g • (⟨i, h⟩ : Σ _ : I, P) = ⟨i, g * h⟩ := rfl

-- Put a midpoint on every edge.
def l1Mid (Y : Tr P) : Tr P where
  X := Y.X ⊕ (Σ _ : Y.I, P)
  I := Y.I ⊕ Y.I
  J := Y.J ⊕ Y.I
  a := Sum.elim (fun i => Sum.inl (Y.a i)) (fun i => Sum.inl (Y.b i))
  b := Sum.elim (fun i => Sum.inr ⟨i, 1⟩) (fun i => Sum.inr ⟨i, 1⟩)
  v := Sum.elim (fun j => Sum.inl (Y.v j)) (fun i => Sum.inr ⟨i, 1⟩)
  conn := by
    intro S hS h
    have h0 : ∀ (g : P) i, (Sum.inl (g • Y.a i) : Y.X ⊕ (Σ _ : Y.I, P)) ∈ S ↔
        Sum.inr ⟨i, g⟩ ∈ S := fun g i => by
      simpa [l1_ssm] using h g (Sum.inl i)
    have h1 : ∀ (g : P) i, (Sum.inl (g • Y.b i) : Y.X ⊕ (Σ _ : Y.I, P)) ∈ S ↔
        Sum.inr ⟨i, g⟩ ∈ S := fun g i => by
      simpa [l1_ssm] using h g (Sum.inr i)
    have h2 : ∀ x, x ∈ {x : Y.X | (Sum.inl x : Y.X ⊕ (Σ _ : Y.I, P)) ∈ S} := by
      apply Y.conn
      · obtain ⟨x | ⟨i, g⟩, hx⟩ := hS
        · exact ⟨x, hx⟩
        · exact ⟨_, (h0 g i).mpr hx⟩
      · intro g i
        exact (h0 g i).trans (h1 g i).symm
    rintro (x | ⟨i, g⟩)
    · exact h2 x
    · exact (h0 g i).mp (h2 _)
  pot := by
    intro κ
    obtain ⟨φ, hφ⟩ := Y.pot (fun g i => κ g (Sum.inl i) + κ g (Sum.inr i))
    refine ⟨Sum.elim φ (fun p => φ (p.2 • Y.a p.1) + κ p.2 (Sum.inl p.1)), ?_⟩
    rintro g (i | i)
    · simp [l1_ssm]
    · have h := hφ g i
      have h2 : κ g (Sum.inr i) + κ g (Sum.inr i) = 0 := CharTwo.add_self_eq_zero _
      simp only [Sum.elim_inr, Sum.smul_inr, l1_ssm, mul_one, Sum.smul_inl,
        Sum.elim_inl, h]
      linear_combination -h2
  orb := by
    rintro (x | ⟨i, g⟩)
    · obtain ⟨g, j, rfl⟩ := Y.orb x
      exact ⟨g, Sum.inl j, rfl⟩
    · exact ⟨g, Sum.inr i, by simp [l1_ssm]⟩
  inj := by
    rintro g (j | i) (j' | i') h
    · simp only [Sum.elim_inl, Sum.smul_inl, Sum.inl.injEq] at h
      rw [Y.inj g j j' h]
    · simp at h
    · simp at h
    · simp only [Sum.elim_inr, Sum.smul_inr, l1_ssm, Sum.inr.injEq, Sigma.mk.injEq] at h
      rw [h.1]
  fg := by
    rintro (x | ⟨i, g⟩)
    · have : stabilizer P (Sum.inl x : Y.X ⊕ (Σ _ : Y.I, P)) = stabilizer P x := by
        ext g
        simp [mem_stabilizer_iff]
      rw [this]
      exact Y.fg x
    · have : stabilizer P (Sum.inr ⟨i, g⟩ : Y.X ⊕ (Σ _ : Y.I, P)) = ⊥ := by
        ext h
        simp [mem_stabilizer_iff, l1_ssm]
      rw [this]
      exact ⟨∅, by simp⟩

end L1Ops

section L1Base
variable {S : Type}

def l1Perm (κ : FreeGroup (Option S) → S → ZMod 2) (o : Option S) :
    Equiv.Perm (FreeGroup (Option S) × ZMod 2) where
  toFun p := (p.1 * FreeGroup.of o, p.2 + o.elim 0 (fun j => κ p.1 j))
  invFun p := (p.1 * (FreeGroup.of o)⁻¹,
    p.2 - o.elim 0 (fun j => κ (p.1 * (FreeGroup.of o)⁻¹) j))
  left_inv p := by simp
  right_inv p := by simp

noncomputable def l1Hom (κ : FreeGroup (Option S) → S → ZMod 2) :
    FreeGroup (Option S) →* Equiv.Perm (FreeGroup (Option S) × ZMod 2) :=
  FreeGroup.lift (fun o => (l1Perm κ o)⁻¹)

lemma l1Hom_of (κ : FreeGroup (Option S) → S → ZMod 2) (o : Option S) :
    l1Hom κ (FreeGroup.of o) = (l1Perm κ o)⁻¹ := by simp [l1Hom]

lemma l1Hom_fst (κ : FreeGroup (Option S) → S → ZMod 2) (h : FreeGroup (Option S)) :
    ∀ p, ((l1Hom κ h)⁻¹ p).1 = p.1 * h := by
  induction h using FreeGroup.induction_on with
  | C1 => intro p; simp
  | of o => intro p; rw [l1Hom_of, inv_inv]; rfl
  | inv_of o _ => intro p; rw [map_inv, l1Hom_of, inv_inv]; rfl
  | mul x y hx hy => intro p; rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, hy, hx, mul_assoc]

noncomputable def l1Pot (κ : FreeGroup (Option S) → S → ZMod 2) (g : FreeGroup (Option S)) :
    ZMod 2 := ((l1Hom κ g)⁻¹ (1, 0)).2

lemma l1Pot_mul (κ : FreeGroup (Option S) → S → ZMod 2) (g : FreeGroup (Option S))
    (o : Option S) :
    l1Pot κ (g * FreeGroup.of o) = l1Pot κ g + o.elim 0 (fun j => κ g j) := by
  have h := l1Hom_fst κ g (1, 0)
  rw [one_mul] at h
  unfold l1Pot
  rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, l1Hom_of, inv_inv]
  conv_rhs => rw [← h]
  simp only [h]
  change ((l1Hom κ g)⁻¹ (1, 0)).2 + o.elim 0 (fun j => κ ((l1Hom κ g)⁻¹ (1, 0)).1 j) = _
  rw [h]

lemma l1Pot_zpow (κ : FreeGroup (Option S) → S → ZMod 2) (g : FreeGroup (Option S)) (n : ℤ) :
    l1Pot κ (g * FreeGroup.of none ^ n) = l1Pot κ g := by
  have h : ∀ k : FreeGroup (Option S), l1Pot κ (k * FreeGroup.of none) = l1Pot κ k := fun k => by
    rw [l1Pot_mul]
    simp
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [zpow_add_one, ← mul_assoc, h, ih]
  | pred n ih => rw [← h, mul_assoc, ← zpow_add_one, sub_add_cancel, ih]

-- The tree of the free product of the powers of t and the free group on S.
noncomputable def l1Base (S : Type) [Fintype S] : Tr (FreeGroup (Option S)) where
  X := FreeGroup (Option S) ⧸ Subgroup.zpowers (FreeGroup.of (none : Option S))
  I := S
  J := Unit
  a _ := QuotientGroup.mk 1
  b j := QuotientGroup.mk (FreeGroup.of (some j))
  v _ := QuotientGroup.mk 1
  conn := by
    intro T hT h x
    have h0 : ∀ (g : FreeGroup (Option S)) j, (QuotientGroup.mk (g * FreeGroup.of (some j)) :
        FreeGroup (Option S) ⧸ Subgroup.zpowers (FreeGroup.of (none : Option S))) ∈ T ↔
        QuotientGroup.mk g ∈ T := fun g j => by
      have := h g j
      rw [← mul_one g]
      rw [mul_one g] at *
      exact (this.symm.trans (by
        change QuotientGroup.mk (g * 1) ∈ T ↔ _
        rw [mul_one]))
    have h1 : ∀ k g : FreeGroup (Option S), (QuotientGroup.mk (g * k) :
        FreeGroup (Option S) ⧸ Subgroup.zpowers (FreeGroup.of (none : Option S))) ∈ T ↔
        QuotientGroup.mk g ∈ T := by
      intro k
      induction k using FreeGroup.induction_on with
      | C1 => intro g; rw [mul_one]
      | of o =>
        intro g
        cases o with
        | none => rw [QuotientGroup.mk_mul_of_mem g (Subgroup.mem_zpowers _)]
        | some j => exact h0 g j
      | inv_of o ih =>
        intro g
        rw [← ih (g * (FreeGroup.of o)⁻¹), inv_mul_cancel_right]
      | mul x y hx hy => intro g; rw [← mul_assoc, hy, hx]
    obtain ⟨y, hy⟩ := hT
    induction y using QuotientGroup.induction_on with
    | H g0 =>
      induction x using QuotientGroup.induction_on with
      | H g1 =>
        have := (h1 (g0⁻¹ * g1) g0).mpr hy
        rwa [mul_inv_cancel_left] at this
  pot := by
    intro κ
    refine ⟨Quotient.lift (l1Pot κ) ?_, ?_⟩
    · intro x y h
      have h' : x⁻¹ * y ∈ Subgroup.zpowers (FreeGroup.of (none : Option S)) :=
        QuotientGroup.leftRel_apply.mp h
      obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h'
      have : y = x * FreeGroup.of none ^ n := by rw [hn, mul_inv_cancel_left]
      rw [this, l1Pot_zpow]
    · intro g j
      change l1Pot κ (g * FreeGroup.of (some j)) = l1Pot κ (g * 1) + κ g j
      rw [l1Pot_mul, mul_one]
      rfl
  orb := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g => exact ⟨g, (), by
        change _ = QuotientGroup.mk (g * 1)
        rw [mul_one]⟩
  inj := fun _ _ _ _ => rfl
  fg := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      have e : (QuotientGroup.mk g :
          FreeGroup (Option S) ⧸ Subgroup.zpowers (FreeGroup.of (none : Option S))) =
          g • QuotientGroup.mk 1 := by
        change _ = QuotientGroup.mk (g * 1)
        rw [mul_one]
      rw [e, stabilizer_smul_eq_stabilizer_map_conj]
      have e2 := stabilizer_quotient (Subgroup.zpowers (FreeGroup.of (none : Option S)))
      change stabilizer (FreeGroup (Option S)) (QuotientGroup.mk 1 :
          FreeGroup (Option S) ⧸ Subgroup.zpowers (FreeGroup.of (none : Option S))) = _ at e2
      rw [e2, MonoidHom.map_zpowers]
      exact ⟨{_}, by rw [Finset.coe_singleton, Subgroup.zpowers_eq_closure]⟩

end L1Base

section L1Stage
variable {G V F : Type} [Group G] [MulAction G V] [Group F] {A : ℕ → Set (Set V)}

def l1Adj (Y : Tr F) (M : Set (F × Y.I)) (x y : Y.X) : Prop :=
  ∃ g i, (g, i) ∈ M ∧ ((x = g • Y.a i ∧ y = g • Y.b i) ∨ (x = g • Y.b i ∧ y = g • Y.a i))

def l1Pt (π : F →* G) (Y : Tr F) (f : Y.X → V) (C : Y.I → Finset V) (M : Set (F × Y.I))
    (p : V) : Prop :=
  ∃ g i, (g, i) ∈ M ∧ (p = f (g • Y.a i) ∨ p = f (g • Y.b i) ∨ ∃ u ∈ C i, p = π g • u)

-- A labelled tree with marked edges M, still to be subdivided at the points C.
structure L1St (π : F →* G) (A : ℕ → Set (Set V)) (v0 : V) (T : Subgroup F) (W : Set F) where
  Y : Tr F
  f : Y.X → V
  w : Y.X
  C : Y.I → Finset V
  M : Set (F × Y.I)
  hf : ∀ g x, f (g • x) = π g • f x
  hne : ∀ i, f (Y.a i) ≠ f (Y.b i)
  hC : ∀ i, ∀ u ∈ C i, Btw A u (f (Y.a i)) (f (Y.b i))
  hK : ∀ g i, (g, i) ∈ M → ∀ p, l1Pt π Y f C M p →
    Btw A p (f (g • Y.a i)) (f (g • Y.b i)) → (π g)⁻¹ • p ∈ C i
  hp : ∀ ω ∈ W, Relation.ReflTransGen (l1Adj Y M) w (ω • w)
  hw : f w = v0
  hT : stabilizer F w = T

open Classical in
lemma l1_step (hA : Pre G V A) {π : F →* G} {v0 : V} {T : Subgroup F} {W : Set F}
    (s : L1St π A v0 T W) (i0 : s.Y.I) (u : V) (hu : u ∈ s.C i0) :
    ∃ s' : L1St π A v0 T W, ∑ i, 3 ^ (s'.C i).card < ∑ i, 3 ^ (s.C i).card := by
  have hub := s.hC i0 u hu
  let C' : Option s.Y.I → Finset V := fun o => o.elim
    ((s.C i0).filter (fun z => Btw A z u (s.f (s.Y.b i0))))
    (fun i => if i = i0 then (s.C i0).filter (fun z => Btw A z (s.f (s.Y.a i0)) u) else s.C i)
  let f' : s.Y.X ⊕ F → V := Sum.elim s.f (fun g => π g • u)
  let M' : Set (F × Option s.Y.I) := {m | ∃ i, (m.1, i) ∈ s.M ∧ (m.2 = some i ∨ (m.2 = none ∧ i = i0))}
  have hC0 : ∀ o i, (o = some i ∨ (o = none ∧ i = i0)) → C' o ⊆ s.C i := by
    rintro o i (rfl | ⟨rfl, rfl⟩)
    · by_cases hi : i = i0
      · subst hi
        simp only [C', Option.elim_some, if_true]
        exact Finset.filter_subset _ _
      · simp only [C', Option.elim_some, hi, if_false]
        exact subset_rfl
    · exact Finset.filter_subset _ _
  have hf' : ∀ (g : F) (x : s.Y.X ⊕ F), f' (g • x) = π g • f' x := by
    rintro g (x | h)
    · exact s.hf g x
    · change π (g * h) • u = π g • π h • u
      rw [map_mul, mul_smul]
  have hpt : ∀ p, l1Pt π (l1Sub s.Y i0) f' C' M' p → l1Pt π s.Y s.f s.C s.M p := by
    rintro p ⟨g, o, ⟨i, hi, ho⟩, h⟩
    have hmid : (g, i0) ∈ s.M → l1Pt π s.Y s.f s.C s.M (π g • u) :=
      fun h => ⟨g, i0, h, Or.inr (Or.inr ⟨u, hu, rfl⟩)⟩
    rcases h with h | h | ⟨z, hz, h⟩
    · rcases ho with e | ⟨e, rfl⟩
      · dsimp only at e; subst e
        exact ⟨g, i, hi, Or.inl h⟩
      · dsimp only at e; subst e
        have : p = π (g * 1) • u := h
        rw [mul_one] at this
        exact this ▸ hmid hi
    · rcases ho with e | ⟨e, rfl⟩
      · dsimp only at e; subst e
        by_cases hii : i = i0
        · subst hii
          have : p = f' (g • (if i = i then Sum.inr 1 else Sum.inl (s.Y.b i))) := h
          rw [if_pos rfl] at this
          have : p = π (g * 1) • u := this
          rw [mul_one] at this
          exact this ▸ hmid hi
        · have : p = f' (g • (if i = i0 then Sum.inr 1 else Sum.inl (s.Y.b i))) := h
          rw [if_neg hii] at this
          exact ⟨g, i, hi, Or.inr (Or.inl this)⟩
      · dsimp only at e; subst e
        exact ⟨g, i, hi, Or.inr (Or.inl h)⟩
    · exact ⟨g, i, hi, Or.inr (Or.inr ⟨z, hC0 o i ho hz, h⟩)⟩
  refine ⟨⟨l1Sub s.Y i0, f', Sum.inl s.w, C', M', hf', ?_, ?_, ?_, ?_, s.hw, ?_⟩, ?_⟩
  · rintro (_ | i)
    · change π 1 • u ≠ s.f (s.Y.b i0)
      rw [map_one, one_smul]
      exact hub.2.1
    · by_cases hi : i = i0
      · subst hi
        change s.f (s.Y.a i) ≠ f' (if i = i then Sum.inr 1 else Sum.inl (s.Y.b i))
        rw [if_pos rfl]
        change _ ≠ π 1 • u
        rw [map_one, one_smul]
        exact hub.1.symm
      · change s.f (s.Y.a i) ≠ f' (if i = i0 then Sum.inr 1 else Sum.inl (s.Y.b i))
        rw [if_neg hi]
        exact s.hne i
  · rintro (_ | i) z hz
    · change Btw A z (π 1 • u) (s.f (s.Y.b i0))
      rw [map_one, one_smul]
      exact (Finset.mem_filter.mp hz).2
    · by_cases hi : i = i0
      · subst hi
        change Btw A z (s.f (s.Y.a i)) (f' (if i = i then Sum.inr 1 else Sum.inl (s.Y.b i)))
        rw [if_pos rfl]
        change Btw A z _ (π 1 • u)
        rw [map_one, one_smul]
        simp only [C', Option.elim_some, if_true] at hz
        exact (Finset.mem_filter.mp hz).2
      · change Btw A z (s.f (s.Y.a i)) (f' (if i = i0 then Sum.inr 1 else Sum.inl (s.Y.b i)))
        rw [if_neg hi]
        simp only [C', Option.elim_some, hi, if_false] at hz
        exact s.hC i z hz
  · rintro g o ⟨i, hi, ho⟩ p hp hb
    have hp' := hpt p hp
    have hgu : Btw A (π g • u) (s.f (g • s.Y.a i0)) (s.f (g • s.Y.b i0)) := by
      rw [s.hf, s.hf, l1Btw_smul_iff hA]
      exact hub
    rcases ho with e | ⟨e, rfl⟩
    · dsimp only at e; subst e
      by_cases hii : i = i0
      · subst hii
        have hb' : Btw A p (s.f (g • s.Y.a i))
          (f' (g • (if i = i then Sum.inr 1 else Sum.inl (s.Y.b i)))) := hb
        rw [if_pos rfl] at hb'
        have hb' : Btw A p (s.f (g • s.Y.a i)) (π (g * 1) • u) := hb'
        rw [mul_one] at hb'
        have h1 := s.hK g i hi p hp' (l1Btw_trans hA hgu hb')
        simp only [C', Option.elim_some, if_true]
        rw [s.hf] at hb'
        exact Finset.mem_filter.mpr ⟨h1, l1Btw_inv hA _ hb'⟩
      · have hb' : Btw A p (s.f (g • s.Y.a i))
          (f' (g • (if i = i0 then Sum.inr 1 else Sum.inl (s.Y.b i)))) := hb
        rw [if_neg hii] at hb'
        simp only [C', Option.elim_some, hii, if_false]
        exact s.hK g i hi p hp' hb'
    · dsimp only at e; subst e
      have hb' : Btw A p (π (g * 1) • u) (s.f (g • s.Y.b i)) := hb
      rw [mul_one] at hb'
      have h1 := s.hK g i hi p hp' (l1Btw_symm (l1Btw_trans hA (l1Btw_symm hgu) (l1Btw_symm hb')))
      rw [s.hf] at hb'
      exact Finset.mem_filter.mpr ⟨h1, l1Btw_inv hA _ hb'⟩
  · intro ω hω
    have key : ∀ x y, l1Adj s.Y s.M x y → Relation.ReflTransGen (l1Adj (l1Sub s.Y i0) M')
        (Sum.inl x) (Sum.inl y) := by
      rintro x y ⟨g, i, hi, h⟩
      by_cases hii : i = i0
      · subst hii
        have a1 : (g, some i) ∈ M' := ⟨i, hi, Or.inl rfl⟩
        have a2 : (g, none) ∈ M' := ⟨i, hi, Or.inr ⟨rfl, rfl⟩⟩
        have e1 : g • (l1Sub s.Y i).b (some i) = Sum.inr g := by
          change g • (if i = i then Sum.inr 1 else Sum.inl (s.Y.b i)) = _
          rw [if_pos rfl]
          change Sum.inr (g * 1) = _
          rw [mul_one]
        have e2 : g • (l1Sub s.Y i).a none = Sum.inr g := by
          change Sum.inr (g * 1) = _
          rw [mul_one]
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact (Relation.ReflTransGen.single ⟨g, some i, a1, Or.inl ⟨rfl, e1.symm⟩⟩).tail
            ⟨g, none, a2, Or.inl ⟨e2.symm, rfl⟩⟩
        · exact (Relation.ReflTransGen.single ⟨g, none, a2, Or.inr ⟨rfl, e2.symm⟩⟩).tail
            ⟨g, some i, a1, Or.inr ⟨e1.symm, rfl⟩⟩
      · have e1 : g • (l1Sub s.Y i0).b (some i) = Sum.inl (g • s.Y.b i) := by
          change g • (if i = i0 then Sum.inr 1 else Sum.inl (s.Y.b i)) = _
          rw [if_neg hii]
          rfl
        refine Relation.ReflTransGen.single ⟨g, some i, ⟨i, hi, Or.inl rfl⟩, ?_⟩
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, e1.symm⟩
        · exact Or.inr ⟨e1.symm, rfl⟩
    exact Relation.ReflTransGen.lift' Sum.inl key _ _ (s.hp ω hω)
  · refine Eq.trans ?_ s.hT
    ext g
    change g • (Sum.inl s.w : s.Y.X ⊕ F) = Sum.inl s.w ↔ g • s.w = s.w
    rw [Sum.smul_inl, Sum.inl.injEq]
  · change ∑ o : Option s.Y.I, 3 ^ (C' o).card < _
    rw [Fintype.sum_option, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
      ← Finset.add_sum_erase _ (fun i => 3 ^ (s.C i).card) (Finset.mem_univ i0)]
    have e : ∑ i ∈ Finset.univ.erase i0, 3 ^ (C' (some i)).card =
        ∑ i ∈ Finset.univ.erase i0, 3 ^ (s.C i).card := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [C', Option.elim_some, Finset.ne_of_mem_erase hi, if_false]
    have c1 : (C' none).card < (s.C i0).card := Finset.card_lt_card
      (Finset.filter_ssubset.mpr ⟨u, hu, fun h => h.1 rfl⟩)
    have c2 : (C' (some i0)).card < (s.C i0).card := by
      simp only [C', Option.elim_some, if_true]
      exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨u, hu, fun h => h.2.1 rfl⟩)
    have p3 : ∀ x y : ℕ, x < y → 3 * 3 ^ x ≤ 3 ^ y := fun x y h => by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) h
    have q1 := p3 _ _ c1
    have q2 := p3 _ _ c2
    have q3 : 0 < 3 ^ (C' none).card := by positivity
    have q4 : 0 < 3 ^ (C' (some i0)).card := by positivity
    rw [e]
    omega

lemma l1_all (hA : Pre G V A) {π : F →* G} {v0 : V} {T : Subgroup F} {W : Set F} (n : ℕ) :
    ∀ s : L1St π A v0 T W, ∑ i, 3 ^ (s.C i).card = n →
      ∃ s' : L1St π A v0 T W, ∀ i, s'.C i = ∅ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hs
    by_cases h : ∀ i, s.C i = ∅
    · exact ⟨s, h⟩
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      obtain ⟨u, hu⟩ := hi
      obtain ⟨s', hs'⟩ := l1_step hA s i u hu
      exact ih _ (hs ▸ hs') s' rfl

lemma l1_marks (Y : Tr F) (x y : Y.X) :
    ∃ M : Finset (F × Y.I), Relation.ReflTransGen (l1Adj Y (M : Set (F × Y.I))) x y := by
  classical
  refine Y.conn {y | ∃ M : Finset (F × Y.I),
    Relation.ReflTransGen (l1Adj Y (M : Set (F × Y.I))) x y} ⟨x, ∅, .refl⟩ ?_ y
  have mono : ∀ (M M' : Finset (F × Y.I)) u v, M ⊆ M' → l1Adj Y (M : Set (F × Y.I)) u v →
      l1Adj Y (M' : Set (F × Y.I)) u v :=
    fun M M' u v h ⟨g, i, hi, h'⟩ => ⟨g, i, h hi, h'⟩
  intro g i
  constructor
  · rintro ⟨M, h⟩
    refine ⟨insert (g, i) M, (Relation.ReflTransGen.mono
      (fun u v => mono M _ u v (Finset.subset_insert _ _)) _ _ h).tail
      ⟨g, i, by simp, Or.inl ⟨rfl, rfl⟩⟩⟩
  · rintro ⟨M, h⟩
    refine ⟨insert (g, i) M, (Relation.ReflTransGen.mono
      (fun u v => mono M _ u v (Finset.subset_insert _ _)) _ _ h).tail
      ⟨g, i, by simp, Or.inr ⟨rfl, rfl⟩⟩⟩

end L1Stage

section L1Final
variable {G V : Type} [Group G] [MulAction G V] {A : ℕ → Set (Set V)}

lemma l1_init {S : Type} (hA : Pre G V A) [Fintype S] (σ : S → G) (t : G) (v0 : V)
    (hv0 : stabilizer G v0 = Subgroup.zpowers t) (hσ : ∀ j, σ j • v0 ≠ v0)
    (π : FreeGroup (Option S) →* G) (hπt : π (FreeGroup.of none) = t)
    (hπs : ∀ j, π (FreeGroup.of (some j)) = σ j) (W : Finset (FreeGroup (Option S))) :
    Nonempty (L1St π A v0 (Subgroup.zpowers (FreeGroup.of none))
      (W : Set (FreeGroup (Option S)))) := by
  classical
  let w : (l1Base S).X := (QuotientGroup.mk 1 :
    FreeGroup (Option S) ⧸ Subgroup.zpowers (FreeGroup.of (none : Option S)))
  choose Mf hMf using fun ω : FreeGroup (Option S) => l1_marks (l1Base S) w (ω • w)
  let M : Finset (FreeGroup (Option S) × (l1Base S).I) := W.biUnion Mf
  let f : (l1Base S).X → V := Quotient.lift (fun g => π g • v0) (by
    intro x y h
    have h' : x⁻¹ * y ∈ Subgroup.zpowers (FreeGroup.of (none : Option S)) :=
      QuotientGroup.leftRel_apply.mp h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h'
    have e : y = x * FreeGroup.of none ^ n := by rw [hn, mul_inv_cancel_left]
    have e2 : t ^ n • v0 = v0 := by
      have : t ^ n ∈ stabilizer G v0 := hv0 ▸ Subgroup.zpow_mem_zpowers t n
      exact this
    change π x • v0 = π y • v0
    rw [e, map_mul, map_zpow, hπt, mul_smul, e2])
  have hf : ∀ (g : FreeGroup (Option S)) x, f (g • x) = π g • f x := by
    intro g x
    induction x using QuotientGroup.induction_on with
    | H h =>
      change π (g * h) • v0 = π g • π h • v0
      rw [map_mul, mul_smul]
  have fa : ∀ i, f ((l1Base S).a i) = v0 := fun i => by
    change π 1 • v0 = v0
    rw [map_one, one_smul]
  have fb : ∀ i : (l1Base S).I, f ((l1Base S).b i) = (show S → G from σ) i • v0 := fun i =>
    congrArg (fun g : G => g • v0) (hπs i)
  let T : Finset (S × S × G) := (M ×ˢ M).image
    (fun m => (m.1.2, m.2.2, (π m.2.1)⁻¹ * π m.1.1))
  let Z0 : Finset (S × V) :=
    ((M ×ˢ M).image (fun m => (m.1.2, (π m.1.1)⁻¹ • f (m.2.1 • (l1Base S).a m.2.2)))) ∪
    ((M ×ˢ M).image (fun m => (m.1.2, (π m.1.1)⁻¹ • f (m.2.1 • (l1Base S).b m.2.2))))
  obtain ⟨C, hCf, hCb, hCz, hCt⟩ := orbits hA (fun _ : S => v0) (fun j => σ j • v0)
    (fun j h => hσ j h.symm) T Z0
  refine ⟨⟨l1Base S, f, w, fun j => (hCf j).toFinset, (M : Set _), hf, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i h
    rw [fa, fb] at h
    exact hσ i h.symm
  · intro i u hu
    rw [fa, fb]
    exact hCb i u ((hCf i).mem_toFinset.mp hu)
  · rintro g i hi p ⟨g', i', hi', h⟩ hb
    rw [hf, hf, fa, fb] at hb
    have hb' := l1Btw_inv hA _ hb
    refine (hCf i).mem_toFinset.mpr ?_
    rcases h with rfl | rfl | ⟨u, hu, rfl⟩
    · exact hCz i _ (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨((g, i), (g', i')), Finset.mem_product.mpr ⟨hi, hi'⟩, rfl⟩)) hb'
    · exact hCz i _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨((g, i), (g', i')), Finset.mem_product.mpr ⟨hi, hi'⟩, rfl⟩)) hb'
    · rw [← mul_smul] at hb' ⊢
      exact hCt i' i _ (Finset.mem_image.mpr
        ⟨((g', i'), (g, i)), Finset.mem_product.mpr ⟨hi', hi⟩, rfl⟩) u
        ((hCf i').mem_toFinset.mp hu) hb'
  · intro ω hω
    refine Relation.ReflTransGen.mono ?_ _ _ (hMf ω)
    rintro u v ⟨g, i, hi, h⟩
    exact ⟨g, i, Finset.mem_biUnion.mpr ⟨ω, hω, hi⟩, h⟩
  · change π 1 • v0 = v0
    rw [map_one, one_smul]
  · exact stabilizer_quotient (Subgroup.zpowers (FreeGroup.of (none : Option S)))

variable {F : Type} [Group F]

def l1ActV (π : F →* G) : MulAction F (Option V) where
  smul g o := o.map (fun v => π g • v)
  one_smul o := by
    cases o with
    | none => rfl
    | some v => exact congrArg some (show π 1 • v = v by rw [map_one, one_smul])
  mul_smul g h o := by
    cases o with
    | none => rfl
    | some v => exact congrArg some (show π (g * h) • v = π g • π h • v by rw [map_mul, mul_smul])

def l1Sm (π : F →* G) (g : F) (d : L1D V) : L1D V :=
  ⟨d.r, π g • d.v, {x | (π g)⁻¹ • x ∈ d.s}⟩

def l1ActD (π : F →* G) : MulAction F (L1D V) where
  smul g d := l1Sm π g d
  one_smul d := by
    change l1Sm π 1 d = d
    simp [l1Sm]
  mul_smul g h d := by
    change l1Sm π (g * h) d = l1Sm π g (l1Sm π h d)
    simp [l1Sm, mul_smul]

lemma l1Sm_out (hA : Pre G V A) (π : F →* G) (g : F) (u v : V) :
    l1Sm π g (l1Out A u v) = l1Out A (π g • u) (π g • v) := by
  unfold l1Sm l1Out
  congr 1
  ext x
  change l1Dir A u ((π g)⁻¹ • x) v ↔ l1Dir A (π g • u) x (π g • v)
  rw [← l1Dir_smul_iff hA (π g), smul_inv_smul]

lemma l1Out_free (hA : Pre G V A) {g : G} {u v : V} (huv : u ≠ v)
    (h : l1Out A (g • u) (g • v) = l1Out A u v) : g = 1 := by
  have h1 : g • u = u := congrArg L1D.v h
  have h2 : {x | l1Dir A (g • u) x (g • v)} = {x | l1Dir A u x v} := congrArg L1D.s h
  have h3 : g • v ∈ {x | l1Dir A (g • u) x (g • v)} :=
    l1Dir_refl hA (fun e => huv ((smul_left_cancel g e).symm))
  rw [h2] at h3
  obtain ⟨n, p, hp, a, b, c⟩ := h3
  exact hA.free g u v n p hp h1 a c b

theorem l1 {G V S : Type} [Group G] [MulAction G V] {A : ℕ → Set (Set V)} (hA : Pre G V A)
    [Fintype S] (σ : S → G) (t : G) (v0 : V) (hv0 : stabilizer G v0 = Subgroup.zpowers t)
    (hσ : ∀ j, σ j • v0 ≠ v0)
    (π : FreeGroup (Option S) →* G) (hπt : π (FreeGroup.of none) = t)
    (hπs : ∀ j, π (FreeGroup.of (some j)) = σ j)
    (W : Finset (FreeGroup (Option S))) (hW : ∀ g ∈ W, g ∈ π.ker) :
    ∃ (Y : Tr (FreeGroup (Option S))) (w : Y.X),
      Subgroup.zpowers (FreeGroup.of none) ≤ stabilizer (FreeGroup (Option S)) w ∧
      stabilizer (FreeGroup (Option S)) w ≤ Subgroup.zpowers (FreeGroup.of none) ⊔ π.ker ∧
      ∀ g ∈ W, g ∈ Nn π.ker Y := by
  obtain ⟨s0⟩ := l1_init hA σ t v0 hv0 hσ π hπt hπs W
  obtain ⟨s, hs⟩ := l1_all hA _ s0 rfl
  letI i1 : MulAction (FreeGroup (Option S)) (Option V) := l1ActV π
  letI i2 : MulAction (FreeGroup (Option S)) (L1D V) := l1ActD π
  have hsm : ∀ (g : FreeGroup (Option S)) (u v : V),
      g • l1Out A u v = l1Out A (π g • u) (π g • v) := fun g u v => l1Sm_out hA π g u v
  have hker : ∀ p ∈ π.ker, ∀ d : L1D V, p • d = d := by
    intro p hp d
    change l1Sm π p d = d
    have hp' : π p = 1 := hp
    simp [l1Sm, hp']
  have hab : ∀ i, s.f (s.Y.a i) ≠ s.f (s.Y.b i) := s.hne
  let L : Lab (l1Mid s.Y) (L1D V) (Option V) l1Rev l1Src :=
    { lam := Sum.elim (fun i => l1Out A (s.f (s.Y.a i)) (s.f (s.Y.b i)))
        (fun i => l1Out A (s.f (s.Y.b i)) (s.f (s.Y.a i)))
      f := Sum.elim (fun x => some (s.f x)) (fun _ => none)
      hf := by
        rintro g (x | p)
        · exact congrArg some (s.hf g x)
        · rfl
      ha := by rintro (i | i) <;> rfl
      hb := by rintro (i | i) <;> rfl }
  have hgood : L.Good π.ker := by
    constructor
    · rintro (i | i) g h
      · exact l1Out_free hA (hab i) ((hsm g _ _).symm.trans h)
      · exact l1Out_free hA (hab i).symm ((hsm g _ _).symm.trans h)
    · rintro (i | i) g h
      · have := congrArg L1D.r ((hsm g _ _).symm.trans h)
        exact Bool.false_ne_true this
      · have := congrArg L1D.r ((hsm g _ _).symm.trans h)
        exact Bool.false_ne_true this
  obtain ⟨Y', L', q, hq, hqf, hqs, -, -, -, hfold'⟩ := fold_all π.ker π.ker (ρ := l1Rev) (s := l1Src)
    (fun g d => rfl) l1Rev_rev (fun g d => by
      rcases d with ⟨_ | _, v, c⟩ <;> rfl) (l1Mid s.Y) L hgood
  have hfold : L'.Folded π.ker := by first | exact hfold'.1 | exact hfold'
  have hf0 : L'.f (q (Sum.inl s.w)) = some v0 := (hqf _).trans (congrArg some s.hw)
  refine ⟨Y', q (Sum.inl s.w), ?_, ?_, ?_⟩
  · intro g hg
    rw [← s.hT] at hg
    have hg' : g • s.w = s.w := hg
    change g • q (Sum.inl s.w) = q (Sum.inl s.w)
    exact (hq g _).symm.trans (congrArg (fun x => q (Sum.inl x)) hg')
  · intro g hg
    have hg' : g • q (Sum.inl s.w) = q (Sum.inl s.w) := hg
    have h1 := L'.hf g (q (Sum.inl s.w))
    rw [hg', hf0] at h1
    have h2 : v0 = π g • v0 := Option.some.inj h1
    have h3 : π g ∈ stabilizer G v0 := h2.symm
    rw [hv0] at h3
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h3
    have h4 : g = FreeGroup.of none ^ n * ((FreeGroup.of none ^ n)⁻¹ * g) :=
      (mul_inv_cancel_left _ _).symm
    rw [h4]
    refine Subgroup.mul_mem_sup (Subgroup.zpow_mem_zpowers _ n) ?_
    change π _ = 1
    rw [map_mul, map_inv, map_zpow, hπt, hn, inv_mul_cancel]
  · let Q : Set V := {p | l1Pt π s.Y s.f s.C s.M p}
    have hE : ∀ g i, (g, i) ∈ s.M → l1E A Q (s.f (g • s.Y.a i)) (s.f (g • s.Y.b i)) := by
      intro g i hi
      refine ⟨?_, ⟨g, i, hi, Or.inl rfl⟩, ⟨g, i, hi, Or.inr (Or.inl rfl)⟩, fun p hp hb => ?_⟩
      · rw [s.hf, s.hf]
        exact fun e => hab i (smul_left_cancel _ e)
      · have := s.hK g i hi p hp hb
        rw [hs i] at this
        exact absurd this (Finset.notMem_empty _)
    have mid : ∀ (g : FreeGroup (Option S)) (i : s.Y.I) (o : s.Y.I ⊕ s.Y.I),
        (o = Sum.inl i ∨ o = Sum.inr i) →
        (Sum.inr ⟨i, g⟩ : s.Y.X ⊕ (Σ _ : s.Y.I, FreeGroup (Option S))) =
          g • (l1Mid s.Y).b o := by
      rintro g i o (rfl | rfl) <;>
      · change _ = Sum.inr (⟨i, g * 1⟩ : Σ _ : s.Y.I, FreeGroup (Option S))
        rw [mul_one]
    have hpath : ∀ x y, Relation.ReflTransGen (l1Adj s.Y s.M) x y →
        ∃ l, L.Path (Sum.inl x) l (Sum.inl y) ∧ l1Wk A (l1E A Q) (s.f x) l (s.f y) := by
      intro x y h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨[], Lab.Path.nil _, l1Wk.nil _⟩
      | head h _ ih =>
        obtain ⟨g, i, hi, h⟩ := h
        obtain ⟨l, h1, h2⟩ := ih
        have e1 : l1Out A (s.f (g • s.Y.a i)) (s.f (g • s.Y.b i)) =
            g • L.lam (Sum.inl i) := by
          rw [s.hf, s.hf]
          exact (hsm g _ _).symm
        have e2 : l1Out A (s.f (g • s.Y.b i)) (s.f (g • s.Y.a i)) =
            g • L.lam (Sum.inr i) := by
          rw [s.hf, s.hf]
          exact (hsm g _ _).symm
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine ⟨_, Lab.Path.cons ⟨g, Sum.inl i, Or.inl ⟨rfl, mid g i _ (Or.inl rfl), e1⟩⟩
            (Lab.Path.cons ⟨g, Sum.inr i, Or.inr ⟨mid g i _ (Or.inr rfl), rfl,
              congrArg l1Rev e2⟩⟩ h1), l1Wk.cons (hE g i hi) h2⟩
        · refine ⟨_, Lab.Path.cons ⟨g, Sum.inr i, Or.inl ⟨rfl, mid g i _ (Or.inr rfl), e2⟩⟩
            (Lab.Path.cons ⟨g, Sum.inl i, Or.inr ⟨mid g i _ (Or.inl rfl), rfl,
              congrArg l1Rev e1⟩⟩ h1), l1Wk.cons (l1E_symm (hE g i hi)) h2⟩
    have hmap : ∀ x l y, L.Path x l y → L'.Path (q x) l (q y) := by
      intro x l y h
      induction h with
      | nil x => exact Lab.Path.nil _
      | cons h _ ih => exact Lab.Path.cons (hqs _ _ _ h) ih
    intro ω hω
    have hωk : π ω = 1 := hW ω hω
    obtain ⟨l, h1, h2⟩ := hpath _ _ (s.hp ω hω)
    rw [s.hf, hωk, one_smul] at h2
    obtain ⟨n, hn, hy⟩ := li π.ker (ρ := l1Rev) (s := l1Src) (fun g d => rfl) l1Rev_rev hker Y' L'
      hfold (fun l => ∃ u, l1Wk A (l1E A Q) u l u ∨ ∃ a l1 d l2, l1Wk A (l1E A Q) u l1 a ∧
        l1Wk A (l1E A Q) a l2 u ∧ l = l1 ++ d :: l1Rev d :: l2)
      (fun l hl => l1Red hA Q l hl) _ _ l (hmap _ _ _ h1) ⟨_, Or.inl h2⟩
    have hn' : n ∈ Nn π.ker Y' := hn
    have hnk : n ∈ π.ker := (Subgroup.normalClosure_le_normal (fun g hg => hg.1)) hn'
    have hy' : ω • q (Sum.inl s.w) = n • q (Sum.inl s.w) :=
      (hq ω _).symm.trans hy
    have h3 : n⁻¹ * ω ∈ Nn π.ker Y' := Subgroup.subset_normalClosure
      ⟨π.ker.mul_mem (π.ker.inv_mem hnk) (hW ω hω), q (Sum.inl s.w), by
        rw [mul_smul, hy', inv_smul_smul]⟩
    have := (Nn π.ker Y').mul_mem hn' h3
    rwa [mul_inv_cancel_left] at this

end L1Final

end Fld
end Ends450210

namespace Ends450210
namespace Fld
open MulAction

theorem crux {G : Type} [Group G] (t : G) (hM : Model G t) : False := by
  classical
  obtain ⟨A, hA⟩ := pretree t hM
  obtain ⟨hfg, hinj, ⟨g0, hg0⟩, hJ, _⟩ := hM
  obtain ⟨T, hT, hTf⟩ := Group.fg_iff.mp hfg
  let S : Type := {x : G // x ∈ T ∧ x ∉ Subgroup.zpowers t}
  haveI : Finite S := (hTf.subset (fun x (hx : x ∈ {x | x ∈ T ∧ x ∉ Subgroup.zpowers t}) => hx.1))
  haveI : Fintype S := Fintype.ofFinite S
  let σ : S → G := Subtype.val
  let π : FreeGroup (Option S) →* G := FreeGroup.lift (fun o => o.elim t σ)
  have hπt : π (FreeGroup.of none) = t := FreeGroup.lift_apply_of
  have hπs : ∀ j, π (FreeGroup.of (some j)) = σ j := fun j => FreeGroup.lift_apply_of
  have hsurj : Function.Surjective π := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← hT, Subgroup.closure_le]
    intro x hx
    by_cases h : x ∈ Subgroup.zpowers t
    · have h1 : Subgroup.zpowers t ≤ π.range := by
        rw [Subgroup.zpowers_le]
        exact ⟨_, hπt⟩
      exact h1 h
    · exact ⟨FreeGroup.of (some ⟨x, hx, h⟩), hπs _⟩
  have hv0 : stabilizer G ((1 : G) : G ⧸ Subgroup.zpowers t) = Subgroup.zpowers t :=
    stabilizer_quotient _
  have hσ : ∀ j, σ j • ((1 : G) : G ⧸ Subgroup.zpowers t) ≠ ((1 : G) : G ⧸ Subgroup.zpowers t) :=
    fun j h => j.2.2 (hv0.le (mem_stabilizer_iff.mpr h))
  have hne : Subgroup.zpowers (FreeGroup.of none) ⊔ π.ker ≠ ⊤ := by
    intro h
    obtain ⟨u, hu⟩ := hsurj g0
    have h1 : Subgroup.zpowers (FreeGroup.of none) ⊔ π.ker ≤ (Subgroup.zpowers t).comap π := by
      refine sup_le ?_ (fun x hx => ?_)
      · rw [Subgroup.zpowers_le, Subgroup.mem_comap, hπt]
        exact Subgroup.mem_zpowers t
      · rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp hx]
        exact Subgroup.one_mem _
    rw [h] at h1
    have h2 := h1 (Subgroup.mem_top u)
    rw [Subgroup.mem_comap, hu] at h2
    exact hg0 h2
  obtain ⟨Y, w, h1, h2, h3⟩ := main_comb π.ker (Subgroup.zpowers (FreeGroup.of none)) hne
    (fun W hW => l1 hA σ t _ hv0 hσ π hπt hπs W hW)
  exact not_joined π hsurj (FreeGroup.of none) (by rw [hπt]; exact hinj) hne Y w h1 h2 h3
    (by rw [hπt]; exact hJ)

end Fld
end Ends450210

open OMA.S_mo_450210 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450210.main) := by
  rintro ⟨G, iG, V, iV, Γ, h1, h2, h3, h4, h5, h6, h7, ω, hω, h8, h9, f, hf, hadj, hL⟩
  obtain ⟨t, ht⟩ := Ends450210.necessary Γ h1 h2 h3 h4 h5 h6 h7 ω hω h8 h9 f hf hadj hL
  exact Ends450210.Fld.crux t ht

