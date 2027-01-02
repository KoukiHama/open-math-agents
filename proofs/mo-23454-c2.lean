import OMAStatements.S_mo_23454_c2

open OMA.S_mo_23454_c2
namespace Classification
noncomputable section
open scoped ContDiff

variable {M I X F : Type} [TopologicalSpace M]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {D : Atlas M I X F} {A B : Connection D} {g k : Family I X F}

lemma track_zero (A : Connection D) (i : I) (x : X) (v : F) (u : X) :
    track A.P i x v u 0 = (x,v) := by
  simp [track, A.unit]

lemma at_zero (A : Connection D) (i : I) (x : X) (v : F) (u : X) :
    HasDerivAt (track A.P i x v u) (lift A.P i x v u) 0 := by
  have hs : ContDiff ℝ ∞ (track A.P i x v u) := by
    unfold track
    apply ContDiff.prodMk
    · fun_prop
    · exact (A.smooth i).comp
        (f := fun t : ℝ => (x,x + t • u,v)) (by fun_prop)
  exact (hs.differentiable (by simp) 0).hasDerivAt

lemma tangent (A : Connection D) (i : I) (x : X) (v : F) (u : X) (t : ℝ) :
    HasDerivAt (track A.P i x v u)
      (lift A.P i (x + t • u) (A.P i x (x + t • u) v) u) t := by
  let w := A.P i x (x + t • u) v
  have e : track A.P i x v u =
      track A.P i (x + t • u) w u ∘ (fun s => s - t) := by
    funext s
    have he : x + t • u + (s - t) • u = x + s • u := by
      rw [sub_smul]; abel
    simp only [Function.comp_apply, track, he, w, A.line]
  have hz := at_zero A i (x + t • u) w u
  have hd : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id' t).sub_const t
  rw [e]
  simpa only [one_smul] using
    (HasDerivAt.scomp t (h := fun s : ℝ => s - t) (by simpa using hz :
      HasDerivAt (track A.P i (x + t • u) w u)
        (lift A.P i (x + t • u) w u) (t - t)) hd)

def back (B : Connection D) (i : I) (x : X) (q : X × F) : F := B.P i q.1 x q.2

lemma back_smooth (B : Connection D) (i : I) (x : X) :
    ContDiff ℝ ∞ (back B i x) :=
  (B.smooth i).comp (f := fun q : X × F => (q.1,x,q.2)) (by fun_prop)

/- 沿 B 的水平曲线运回起点，结果为常数。因此运回映射的微分消灭水平向量。 -/
lemma back_lift (B : Connection D) (i : I) (x : X) (w : F) (u : X) (t : ℝ) :
    fderiv ℝ (back B i x) (x + t • u,w) (lift B.P i (x + t • u) w u) = 0 := by
  have he : back B i x ∘ track B.P i (x + t • u) w u =
      fun _ => B.P i (x + t • u) x w := by
    funext s
    have hh : x + t • u + (-t) • u = x := by rw [neg_smul]; abel
    simpa only [Function.comp_apply, back, track, hh] using
      B.line i (x + t • u) u s (-t) w
  have hd := (((back_smooth B i x).differentiable (by simp)
    (track B.P i (x + t • u) w u 0)).hasFDerivAt).comp_hasDerivAt 0
    (at_zero B i (x + t • u) w u)
  rw [track_zero, he] at hd
  exact hd.unique (hasDerivAt_const _ _)

lemma segment_eq (hg : Automorphism D g k) (h : Carries A B g)
    (i : I) (x y : X) (v : F) :
    g (i,y) (A.P i x y v) = B.P i x y (g (i,x) v) := by
  let u := y - x
  let f := total g i ∘ track A.P i x v u
  have hd (t : ℝ) : HasDerivAt (back B i x ∘ f) 0 t := by
    have h₁ := (((hg.smooth i).differentiable (by simp) (track A.P i x v u t)).hasFDerivAt
      ).comp_hasDerivAt t (tangent A i x v u t)
    simp only [track, h i] at h₁
    have h₂ := (((back_smooth B i x).differentiable (by simp) (f t)).hasFDerivAt
      ).comp_hasDerivAt t (f := f) h₁
    change HasDerivAt _ (fderiv ℝ (back B i x) (x + t • u, g (i,x + t • u)
      (A.P i x (x + t • u) v)) _) t at h₂
    rw [back_lift] at h₂
    exact h₂
  have e := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) 1 0
  have hy : x + u = y := add_sub_cancel _ _
  have hinv (z : F) : B.P i y x (B.P i x y z) = z := by
    simpa only [one_smul, zero_smul, add_zero, hy, B.unit] using B.line i x u 1 0 z
  apply (B.P i y x).injective
  rw [hinv]
  simpa only [Function.comp_apply, f, back, total, track, one_smul, zero_smul, add_zero,
    hy, A.unit, B.unit] using e

lemma routes (hg : Automorphism D g k) (h : Carries A B g)
    {p q L N} (r : Route A B p q L N) : ∀ v, g q (L v) = N (g p v) := by
  induction r with
  | segment i x y => exact segment_eq hg h i x y
  | change i j x y e => exact hg.glue i j x y e
  | join _ _ ih₁ ih₂ =>
    intro v
    simp only [ContinuousLinearEquiv.trans_apply, ih₂, ih₁]
  | @rev p q L N _ ih =>
    intro v
    apply N.injective
    rw [← ih, L.apply_symm_apply, N.apply_symm_apply]

lemma carries_of_segments (hg : Automorphism D g k)
    (h : ∀ i x y v, g (i,y) (A.P i x y v) = B.P i x y (g (i,x) v)) :
    Carries A B g := by
  intro i x v u
  have he : total g i ∘ track A.P i x v u = track B.P i x (g (i,x) v) u := by
    funext t
    simp only [Function.comp_apply, total, track, h]
  have hd := (((hg.smooth i).differentiable (by simp) (track A.P i x v u 0)).hasFDerivAt
    ).comp_hasDerivAt 0 (at_zero A i x v u)
  rw [track_zero, he] at hd
  exact hd.unique (at_zero B i x (g (i,x) v) u)

/- 纤维映射可以把零向量移到别处。逆微分须在零向量的像处计算。 -/
lemma fiber_diff (hg : ∀ i, ContDiff ℝ ∞ (total g i)) (p : I × X) :
    Differentiable ℝ (g p) := by
  obtain ⟨i,x⟩ := p
  have hs : ContDiff ℝ ∞ (g (i,x)) :=
    (hg i).snd.comp (f := fun v : F => (x,v)) (by fun_prop)
  exact hs.differentiable (by simp)

lemma inv_deriv {a b : F → F} (ha : Differentiable ℝ a) (hb : Differentiable ℝ b)
    (e : ∀ v, b (a v) = v) (x v : F) :
    fderiv ℝ b (a x) (fderiv ℝ a x v) = v := by
  have hd := (hb (a x)).hasFDerivAt.comp x (ha x).hasFDerivAt
  have he : b ∘ a = id := funext e
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) v

def linearize (g : Family I X F) : Family I X F := fun p => fderiv ℝ (g p) 0

def inverseLin (g k : Family I X F) : Family I X F := fun p => fderiv ℝ (k p) (g p 0)

lemma lin_left (hg : Automorphism D g k) (p : I × X) (v : F) :
    inverseLin g k p (linearize g p v) = v :=
  inv_deriv (fiber_diff hg.smooth p) (fiber_diff hg.inverseSmooth p) (hg.left p) 0 v

lemma lin_right (hg : Automorphism D g k) (p : I × X) (v : F) :
    linearize g p (inverseLin g k p v) = v := by
  have e := inv_deriv (fiber_diff hg.inverseSmooth p) (fiber_diff hg.smooth p)
    (hg.right p) (g p 0) v
  rw [hg.left] at e
  exact e

def vertical (hg : Automorphism D g k) (p : I × X) : F ≃L[ℝ] F :=
  ContinuousLinearEquiv.equivOfInverse (fderiv ℝ (g p) 0) (fderiv ℝ (k p) (g p 0))
    (lin_left hg p) (lin_right hg p)

lemma lin_natural (hg : Automorphism D g k) {p q : I × X} {L N : F ≃L[ℝ] F}
    (he : ∀ v, g q (L v) = N (g p v)) (v : F) :
    linearize g q (L v) = N (linearize g p v) := by
  have hd := (fiber_diff hg.smooth q (L 0)).hasFDerivAt.comp 0 L.hasFDerivAt
  have h' := N.hasFDerivAt.comp 0 (fiber_diff hg.smooth p 0).hasFDerivAt
  have e : g q ∘ L = N ∘ g p := funext he
  rw [e, map_zero] at hd
  exact DFunLike.congr_fun (hd.unique h') v

lemma necessary (h : Equivalent A B) : SameHolonomy A B := by
  obtain ⟨g,k,hg,h⟩ := h
  intro p
  refine ⟨vertical hg p, ?_⟩
  intro L N r v
  exact lin_natural hg (routes hg h r) v

/- 对每个可达类选基点。用成对的沿路平行移动搬运共轭元。 -/
def connectedBy (A B : Connection D) : Setoid (I × X) where
  r p q := ∃ L N, Route A B p q L N
  iseqv := by
    constructor
    · rintro ⟨i,x⟩
      exact ⟨_,_,Route.segment i x x⟩
    · rintro p q ⟨L,N,h⟩
      exact ⟨_,_,h.rev⟩
    · rintro p q r ⟨L,N,h⟩ ⟨L',N',h'⟩
      exact ⟨_,_,h.join h'⟩

lemma propagate (h : SameHolonomy A B) :
    ∃ C : I × X → F ≃L[ℝ] F, ∀ p q L N, Route A B p q L N →
      ∀ v, C q (L v) = N (C p v) := by
  classical
  let S := connectedBy A B
  let root (p : I × X) := (Quotient.mk S p).out
  have reachable (p : I × X) : ∃ L N, Route A B (root p) p L N :=
    Quotient.mk_out (s := S) p
  choose U V path using reachable
  choose T loop using h
  refine ⟨fun p => ((U p).symm.trans (T (root p))).trans (V p), ?_⟩
  intro p q L N r v
  have er : root p = root q :=
    congrArg Quotient.out (Quotient.sound (s := S) (a := p) (b := q) ⟨L,N,r⟩)
  have hq := path q
  rw [← er] at hq
  have e := loop (root p) _ _ (((path p).join r).join hq.rev) ((U p).symm v)
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply] at e
  simp only [ContinuousLinearEquiv.trans_apply, ← er, e, ContinuousLinearEquiv.apply_symm_apply]

/- 共轭元的全局选取没有任何正则性假设。每张图内沿径向线段的公式
直接给出光滑性，对逆映射同样适用。 -/
lemma radial_smooth (A B : Connection D) (C : I × X → F ≃L[ℝ] F)
    (he : ∀ i x y v, C (i,y) (A.P i x y v) = B.P i x y (C (i,x) v)) (i : I) :
    ContDiff ℝ ∞ (total (fun p => ⇑(C p)) i) := by
  have e : total (fun p => ⇑(C p)) i = fun q : X × F =>
      (q.1, B.P i 0 q.1 (C (i,0) (back A i 0 q))) := by
    funext q
    obtain ⟨x,v⟩ := q
    have hu : A.P i 0 x (A.P i x 0 v) = v := by
      simpa [A.unit] using A.line i x (-x) 1 0 v
    simp only [total, back, ← he i 0 x, hu]
  rw [e]
  apply ContDiff.prodMk contDiff_fst
  have hc : ContDiff ℝ ∞ (fun q : X × F => C (i,0) (back A i 0 q)) :=
    (C (i,0)).contDiff.comp (back_smooth A i 0)
  exact (B.smooth i).comp (f := fun q : X × F => ((0 : X), q.1, C (i,0) (back A i 0 q)))
    (contDiff_const.prodMk (contDiff_fst.prodMk hc))

lemma sufficient (h : SameHolonomy A B) : Equivalent A B := by
  obtain ⟨C,hC⟩ := propagate h
  have he (i : I) (x y : X) (v : F) :
      C (i,y) (A.P i x y v) = B.P i x y (C (i,x) v) :=
    hC _ _ _ _ (.segment i x y) v
  have hi (i : I) (x y : X) (v : F) :
      (C (i,y)).symm (B.P i x y v) = A.P i x y ((C (i,x)).symm v) := by
    apply (C (i,y)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, he, ContinuousLinearEquiv.apply_symm_apply]
  have hg : Automorphism D (fun p => ⇑(C p)) (fun p => ⇑(C p).symm) :=
    ⟨radial_smooth A B C he, radial_smooth B A (fun p => (C p).symm) hi,
      fun p => (C p).symm_apply_apply, fun p => (C p).apply_symm_apply,
      fun i j x y e => hC _ _ _ _ (.change i j x y e)⟩
  exact ⟨_,_,hg,carries_of_segments hg he⟩

variable {G K : ℝ → Family I X F}

lemma partial_smooth (hs : JointSmooth G) (a : ℝ → I × X → F)
    (ha : ∀ i, ContDiff ℝ ∞ (fun q : ℝ × X => a q.1 (i,q.2))) :
    JointSmooth (fun t p => ⇑(fderiv ℝ (G t p) (a t p))) := by
  intro i
  have hs' : ContDiff ℝ ∞ (Function.uncurry (fun q : ℝ × X => G q.1 (i,q.2))) :=
    (hs i).comp (f := fun q : (ℝ × X) × F => (q.1.1,q.1.2,q.2)) (by fun_prop)
  have hd := hs'.fderiv (ha i) (by simp)
  exact (hd.comp (f := fun q : ℝ × X × F => (q.1,q.2.1)) (by fun_prop)).clm_apply
    (by fun_prop : ContDiff ℝ ∞ (fun q : ℝ × X × F => q.2.2))

lemma slice_smooth (hs : JointSmooth G) (t : ℝ) (i : I) :
    ContDiff ℝ ∞ (total (G t) i) :=
  contDiff_fst.prodMk ((hs i).comp (f := fun q : X × F => (t,q)) (by fun_prop))

lemma linear_isotopy (h : Isotopy D G K) :
    Isotopy D (fun t => linearize (G t)) (fun t => inverseLin (G t) (K t)) := by
  have hf : JointSmooth (fun t => linearize (G t)) :=
    partial_smooth h.smooth (fun _ _ => 0) (fun _ => contDiff_const)
  have hb : JointSmooth (fun t => inverseLin (G t) (K t)) :=
    partial_smooth h.inverseSmooth (fun t p => G t p 0) (fun i =>
      (h.smooth i).comp (f := fun q : ℝ × X => (q.1,q.2,(0 : F))) (by fun_prop))
  refine ⟨?_, hf, hb, ?_⟩
  · intro t
    exact ⟨slice_smooth hf t, slice_smooth hb t, lin_left (h.aut t), lin_right (h.aut t),
      fun i j x y e => lin_natural (h.aut t) ((h.aut t).glue i j x y e)⟩
  · intro p v
    have he : G 0 p = id := funext (h.start p)
    simp [linearize, he]

lemma isotopy_criterion : Isotopic A B ↔ LinearDeformation A B := by
  constructor
  · rintro ⟨G,K,h,hc⟩
    refine ⟨_,_,linear_isotopy h, fun t p => ⟨vertical (h.aut t) p, rfl⟩, ?_⟩
    intro p q L N r
    exact lin_natural (h.aut 1) (routes (h.aut 1) hc r)
  · rintro ⟨G,K,h,_,hr⟩
    exact ⟨G,K,h,carries_of_segments (h.aut 1) (fun i x y => hr _ _ _ _ (.segment i x y))⟩

end
end Classification

theorem OMA.solution : type_of% @OMA.S_mo_23454_c2.main := by
  intro M I X F _ _ _ _ _ _ _ _ _ D A B
  exact ⟨⟨Classification.necessary, Classification.sufficient⟩,
    Classification.isotopy_criterion⟩
