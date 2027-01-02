import OMAStatements.S_mo_103650_c2

namespace OMA

noncomputable section

open S_mo_103650_c2 SimpleGraph

private def toOption {V : Type} {G : SimpleGraph V} {m : ℕ} (p : Parts G m) :
    Coloring G m := by
  classical
  refine ⟨fun x => if hx : x ∈ p.1 then some (p.2.1 ⟨x, hx⟩) else none, fun x y ha he => ?_⟩
  by_cases hx : x ∈ p.1 <;> by_cases hy : y ∈ p.1 <;> simp [hx, hy] at he ⊢
  exact p.2.2 ⟨x, hx⟩ ⟨y, hy⟩ ha he

private def toPart {V : Type} {G : SimpleGraph V} {m : ℕ} (c : Coloring G m) : Parts G m :=
  ⟨{x | c.1 x ≠ none}, fun x => (c.1 x).get (Option.ne_none_iff_isSome.mp x.2),
    fun x y ha he => x.2 (c.2 x y ha (Option.get_inj.mp he))⟩

private theorem collapse_end {V : Type} {u v : V} (h : u ≠ v) :
    collapse h v = collapse h u := by
  simp [collapse, h]

private theorem collapse_coe {V : Type} {u v : V} (h : u ≠ v) (a : {w // w ≠ v}) :
    collapse h a.1 = a := by
  simp [collapse, a.2]

private theorem collapse_same {V : Type} {u v x y : V} (h : u ≠ v)
    (hne : x ≠ y) (he : collapse h x = collapse h y) : s(x,y) = s(u,v) := by
  by_cases hx : x = v <;> by_cases hy : y = v <;> simp_all [collapse]

section Edge
variable {V : Type} {G : SimpleGraph V} {u v : V} (h : G.Adj u v)

private def liftC {m : ℕ} (c : Coloring (contract G h.ne) m) : Coloring (G.deleteEdges {s(u,v)}) m :=
  ⟨fun x => c.1 (collapse h.ne x), fun x y ha he =>
    c.2 _ _ ⟨fun hh => ha.2 ⟨collapse_same h.ne ha.1.ne hh, ha.1.ne⟩, x, y, ha.1, rfl, rfl⟩ he⟩

private def zeroU {m : ℕ} (c : Coloring (contract G h.ne) m) : Prop :=
  c.1 (collapse h.ne u) = none

private def liftE {m : ℕ} (c : Coloring (extract G u v) m) : Coloring (contract G h.ne) m := by
  classical
  refine ⟨fun a => if ha : a.1 ≠ u then c.1 ⟨a.1, ha, a.2⟩ else none,
    fun a b ⟨_, x, y, hxy, hx, hy⟩ he => ?_⟩
  by_cases ha : a.1 = u
  · exact dif_neg (not_not_intro ha)
  by_cases hb : b.1 = u
  · exact he.trans (dif_neg (not_not_intro hb))
  have pre : ∀ z d, collapse h.ne z = d → d.1 ≠ u → z = d.1 := by
    rintro z _ rfl hd
    by_cases hv : z = v <;> simp_all [collapse]
  rw [pre x a hx ha, pre y b hy hb] at hxy
  simp only [dif_pos ha, dif_pos hb] at he ⊢
  exact c.2 ⟨a.1, ha, a.2⟩ ⟨b.1, hb, b.2⟩ hxy he

private def restE {m : ℕ} (c : Coloring (contract G h.ne) m) : Coloring (extract G u v) m :=
  ⟨fun a => c.1 ⟨a.1, a.2.2⟩, fun x y ha he =>
    c.2 ⟨x.1, x.2.2⟩ ⟨y.1, y.2.2⟩
      ⟨fun hh => ha.ne (Subtype.ext (Subtype.mk.inj hh)),
        x.1, y.1, ha, collapse_coe h.ne ⟨x.1, x.2.2⟩, collapse_coe h.ne ⟨y.1, y.2.2⟩⟩ he⟩

include h in
private theorem good_iff {m : ℕ} (c : Coloring (G.deleteEdges {s(u,v)}) m) :
    Valid G c.1 ↔ c.1 u = c.1 v → c.1 u = none := by
  refine ⟨fun hc => hc u v h, fun hc x y ha he => ?_⟩
  by_cases hh : s(x,y) = s(u,v)
  · rcases Sym2.eq_iff.mp hh with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc he
    · exact he.trans (hc he.symm)
  · exact c.2 x y ⟨ha, fun hm => hh hm.1⟩ he

private theorem lift_surj {m : ℕ} (c : Coloring (G.deleteEdges {s(u,v)}) m) (he : c.1 u = c.1 v) :
    ∃ a, liftC h a = c := by
  have key (x : V) : c.1 (collapse h.ne x).1 = c.1 x := by
    unfold collapse
    split <;> simp [*]
  refine ⟨⟨fun a => c.1 a.1, ?_⟩, Subtype.ext (funext key)⟩
  rintro _ _ ⟨hne, x, y, ha, rfl, rfl⟩ hh
  simp only [key] at hh ⊢
  refine c.2 x y ⟨ha, fun ⟨hs, _⟩ => ?_⟩ hh
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hne (collapse_end h.ne).symm
  · exact hne (collapse_end h.ne)

private theorem liftC_good {m : ℕ} (c : Coloring (contract G h.ne) m) :
    Valid G (liftC h c).1 ↔ zeroU h c :=
  (good_iff h _).trans (by simp [liftC, zeroU, collapse_end h.ne])

private theorem exact_edge :
    ∃ (i : Arrow G (G.deleteEdges {s(u,v)})) (j : Arrow (G.deleteEdges {s(u,v)}) (contract G h.ne)) (k : Arrow (contract G h.ne) (extract G u v)),
      ∀ m, Function.Injective (i.app m) ∧
        LinearMap.range (i.app m) = LinearMap.ker (j.app m) ∧
        LinearMap.range (j.app m) = LinearMap.ker (k.app m) ∧
        Function.Surjective (k.app m) := by
  classical
  refine ⟨⟨fun m => .pi fun c => if hc : Valid G c.1 then .proj ⟨c.1, hc⟩ else 0, fun e f => funext fun c => ?_⟩,
    ⟨fun m => .pi fun c => if zeroU h c then 0 else .proj (liftC h c), fun e f => funext fun c => ?_⟩,
    ⟨fun m => .funLeft ℚ ℚ (liftE h), fun e f => funext fun c => congrArg f ?_⟩,
    fun m => ⟨fun f g he => funext fun c => ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_,
      fun f => ⟨fun c => f (restE h c), funext fun c => congrArg f (Subtype.ext (funext fun a => dif_pos a.2.1))⟩⟩⟩
  · have H : Valid G (recolor e c).1 ↔ Valid G c.1 := by
      simp [Valid, recolor, (Option.map_injective e.injective).eq_iff]
    by_cases hc : Valid G c.1 <;> simp [pull, H, hc] <;> rfl
  · have H : zeroU h (recolor e c) ↔ zeroU h c := by simp [zeroU, recolor]
    by_cases hc : zeroU h c <;> simp [pull, H, hc] <;> rfl
  · refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x.1 = u <;> simp [liftE, recolor, hx]
  · simpa [c.2] using congrFun he ⟨c.1, fun x y ha => c.2 x y ha.1⟩
  · rintro _ ⟨g, rfl⟩
    refine funext fun c => ?_
    by_cases hc : zeroU h c <;> simp [hc, liftC_good h]
  · intro f hf
    refine ⟨fun c => f ⟨c.1, fun x y ha => c.2 x y ha.1⟩, funext fun c => ?_⟩
    by_cases hc : Valid G c.1
    · simp [hc]
    · obtain ⟨a, rfl⟩ := lift_surj h c
        (not_not.mp fun hn => hc ((good_iff h c).mpr fun he => (hn he).elim))
      rw [liftC_good h] at hc
      simpa [hc, liftC_good h] using (congrFun hf a).symm
  · rintro _ ⟨g, rfl⟩
    refine funext fun c => ?_
    have hz : zeroU h (liftE h c) := dif_neg (by simp [collapse, h.ne])
    simp [hz]
  · intro f hf
    refine ⟨Function.extend (liftC h) f 0, funext fun c => ?_⟩
    by_cases hc : zeroU h c
    · have ext : liftE h (restE h c) = c := by
        refine Subtype.ext (funext fun a => ?_)
        by_cases ha : a.1 = u
        · refine (dif_neg (not_not_intro ha)).trans ?_
          rw [← collapse_coe h.ne a, ha]
          exact hc.symm
        · exact dif_pos ha
      simpa [hc, ext] using (congrFun hf (restE h c)).symm
    · have inj : Function.Injective (@liftC V G u v h m) := fun a b he =>
        Subtype.ext (funext fun x => by simpa [liftC, collapse_coe] using congrFun (congrArg Subtype.val he) x.1)
      simp [hc, inj.extend_apply]

end Edge

private theorem card_poly (V : Type) [Finite V] (G : SimpleGraph V) :
    ∃ p : Polynomial ℤ, ∀ m : ℕ, p.eval ((m : ℤ) + 1) = (Module.finrank ℚ (A G m) : ℤ) := by
  induction hn : Nat.card V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
  induction G using WellFoundedLT.induction with
  | _ G ih' =>
  by_cases hG : G = ⊥
  · refine ⟨Polynomial.X ^ n, fun m => ?_⟩
    classical
    have := Fintype.ofFinite V
    rw [Module.finrank_pi, Fintype.card_congr (Equiv.subtypeUnivEquiv (p := Valid G) fun c => by simp [Valid, hG]), ← hn]
    simp [Nat.card_eq_fintype_card]
  · obtain ⟨u, v, h⟩ := ne_bot_iff_exists_adj.mp hG
    obtain ⟨p, hp⟩ := ih' (G.deleteEdges {s(u,v)})
      ((G.deleteEdges_le _).lt_of_not_ge fun hle => by simpa using hle h)
    obtain ⟨q, hq⟩ := ih _ ((Finite.card_subtype_lt (x := v) (by simp)).trans_eq hn) _ (contract G h.ne) rfl
    obtain ⟨r, hr⟩ := ih _ ((Finite.card_subtype_lt (x := v) (by simp)).trans_eq hn) _ (extract G u v) rfl
    refine ⟨p - q + r, fun m => ?_⟩
    obtain ⟨i, j, k, e⟩ := exact_edge h
    obtain ⟨hi, hij, hjk, hk⟩ := e m
    have h1 := (j.app m).finrank_range_add_finrank_ker
    have h2 := (k.app m).finrank_range_add_finrank_ker
    rw [← hij, LinearMap.finrank_range_of_inj hi] at h1
    rw [← hjk, LinearMap.range_eq_top.mpr hk, finrank_top] at h2
    simp only [Polynomial.eval_add, Polynomial.eval_sub, hp, hq, hr]
    omega

end
end OMA

open OMA OMA.S_mo_103650_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_103650_c2.main := by
  classical
  refine ⟨fun V _ G => ⟨⟨fun m => Equiv.ofBijective toOption ⟨fun a b hab => ?_,
      fun c => ⟨toPart c, ?_⟩⟩, fun e p => ?_⟩, fun m => ?_, fun e d => ?_, ?_⟩,
    fun V _ G u v h => exact_edge h⟩
  · have hh (x : V) := congrFun (congrArg Subtype.val hab) x
    obtain ⟨S, p⟩ := a
    obtain ⟨T, q⟩ := b
    obtain rfl : S = T := by
      ext x
      simpa [toOption, apply_dite Option.isSome] using congrArg Option.isSome (hh x)
    exact congrArg _ (Subtype.ext (funext fun x => by simpa [toOption, x.2] using hh x))
  · refine Subtype.ext (funext fun x => ?_)
    by_cases hx : c.1 x = none <;> simp [toOption, toPart, hx]
  · refine Subtype.ext (funext fun x => ?_)
    by_cases hx : x ∈ p.1 <;> simp [Equiv.ofBijective, toOption, recolor, mapParts, hx]
  · exact LinearMap.ext fun f => funext fun c => congrArg f (Subtype.ext (funext fun x => Option.map_id'))
  · exact LinearMap.ext fun f => funext fun c => congrArg f (Subtype.ext (funext fun x => (Option.map_map d e _).symm))
  · obtain ⟨p, hp⟩ := card_poly V G
    have := Fintype.ofFinite V
    exact ⟨p, fun m => ⟨by simp [Nat.card_eq_fintype_card], hp m⟩⟩
