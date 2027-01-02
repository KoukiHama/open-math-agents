import OMAStatements.S_mo_485411

/- Adapted from @connoranderson's proof in lefttosolve2/open-math-agents #33672
for https://mathoverflow.net/questions/485411. The two PCA losses share the same
gap argument when expressed as weighted sums of squared projector entries. -/
namespace OMA.S_mo_485411
open Matrix Finset

private lemma projector_rank {d k} (P : Mat d) :
    Projector k P ↔ Pᵀ=P ∧ P*P=P ∧ P.rank=k :=
  and_congr_right fun _ => and_congr_right fun h => by
    have := (LinearMap.IsIdempotentElem.isProj_range _
      (IsIdempotentElem.map h toLinAlgEquiv')).trace
    rw [show P.trace=P.rank from P.trace_toLin'_eq.symm.trans this,Nat.cast_inj]

private def cut (d k : ℕ) : Mat d :=
  diagonal (fun i : Fin d => if i.val<k then 1 else 0)

private lemma cut_projector {d k : ℕ} (hk : k ≤ d) : Projector k (cut d k) :=
  ⟨by simp [cut],by simp [cut],by simp [cut,sum_boole,Fin.card_filter_val_lt,min_eq_right hk]⟩

private lemma perp_proj {d k} {P : Mat d} (hP : Projector k P) :
    (1-P)ᵀ=1-P ∧ (1-P)*(1-P)=1-P :=
  ⟨by simp [hP.1],IsIdempotentElem.one_sub hP.2.1⟩

private lemma diagonals {d} {P : Mat d} (hs : Pᵀ=P) (hp : P*P=P) (i : Fin d) :
    (∑ j, (P i j)^2) = P i i := by
  simpa only [mul_apply,IsSymm.apply hs i,← pow_two] using congrFun (congrFun hp i) i

private lemma proj_zero {d} {P : Mat d} (hs : Pᵀ=P) (hp : P*P=P)
    {i : Fin d} (h : P i i=0) (j : Fin d) : P i j=0 ∧ P j i=0 := by
  have hj := single_le_sum (f:=fun t => (P i t)^2) (fun t _ => sq_nonneg _) (mem_univ j)
  simp only [diagonals hs hp,h,sq_nonpos_iff] at hj
  exact ⟨hj,(IsSymm.apply hs i j).trans hj⟩

private def cost {d} (F : ℝ → ℝ → ℝ) (l : Fin d → ℝ) (Q : Mat d) : ℝ :=
  ∑ i, ∑ j, F (l i) (l j) * (Q i j)^2

private def Aligned {d} (l : Fin d → ℝ) (t : ℝ) (P : Mat d) : Prop :=
  (∀ i, t < l i → (1-P) i i = 0) ∧ (∀ i, l i < t → P i i=0)

-- The first two properties control the effect of clipping the eigenvalues at t.
-- The last controls the complementary projector. Symmetry of F is unnecessary.
private def Admissible (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ a b x y, 0 ≤ a → 0 ≤ b → a ≤ x → b ≤ y → F a b ≤ F x y) ∧
  (∀ a b, 0 ≤ a → a < b → F a a < F b b) ∧
  (∀ a b t, 0 ≤ a → 0 ≤ b → a ≤ t → b ≤ t → 0 ≤ F t t - F a a - F b b + F a b)

private lemma cost_gap {d k} (l : Fin d → ℝ) (hl : ∀ i, 0 ≤ l i) (t : ℝ) (ht : 0 ≤ t)
    (F : ℝ → ℝ → ℝ) (hF : Admissible F) {P : Mat d} (hp : Projector k P) :
    let c := fun i => min (l i) t
    let z := (∑ i, F (c i) (c i)) - F t t * k
    z ≤ cost F l (1-P) ∧ (z = cost F l (1-P) ↔ Aligned l t P) := by
  intro c z
  obtain ⟨hmono,hstrict,hcap⟩ := hF
  obtain ⟨hs,hi⟩ := perp_proj hp
  let a (i j : Fin d) := (F (l i) (l j) - F (c i) (c j)) * ((1-P) i j)^2
  let b (i j : Fin d) := (F t t - F (c i) (c i) - F (c j) (c j) + F (c i) (c j)) * (P i j)^2
  have hc (i) : 0 ≤ c i := le_min (hl i) ht
  have ha (i j) : 0 ≤ a i j :=
    mul_nonneg (sub_nonneg.2 (hmono _ _ _ _ (hc i) (hc j)
      (min_le_left _ _) (min_le_left _ _))) (sq_nonneg _)
  have hb (i j) : 0 ≤ b i j :=
    mul_nonneg (hcap _ _ _ (hc i) (hc j) (min_le_right _ _) (min_le_right _ _)) (sq_nonneg _)
  have hab (i j) : 0 ≤ a i j + b i j := add_nonneg (ha i j) (hb i j)
  have hn (i) : 0 ≤ ∑ j, (a i j + b i j) := sum_nonneg fun j _ => hab i j
  have key : cost F l (1-P) - z = ∑ i, ∑ j, (a i j + b i j) := by
    have h (i j : Fin d) : ((1-P) i j)^2 = (P i j)^2 + if i=j then 1-P i i-P i i else 0 := by
      by_cases hh : i=j <;> simp [hh]
      ring
    have hj : (∑ i, ∑ j, F (c j) (c j) * (P i j)^2) = ∑ i, ∑ j, F (c i) (c i) * (P i j)^2 :=
      sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [IsSymm.apply hp.1])
    simp only [cost,a,b,z,sub_mul,add_mul,sum_add_distrib,sum_sub_distrib,hj,← mul_sum,
      diagonals hp.1 hp.2.1,show ∑ i, P i i = (k:ℝ) from hp.2.2]
    simp only [h,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq,mem_univ,if_true,mul_sub,
      mul_one,sum_sub_distrib]
    ring
  refine ⟨by linarith [sum_nonneg (s:=univ) fun i _ => hn i], fun he => ?_, fun he => ?_⟩
  · have h0 (i) : a i i = 0 ∧ b i i = 0 := (add_eq_zero_iff_of_nonneg (ha i i) (hb i i)).1 <|
      (sum_eq_zero_iff_of_nonneg fun j _ => hab i j).1 ((sum_eq_zero_iff_of_nonneg fun i _ => hn i).1
        (by linarith) i (mem_univ i)) i (mem_univ i)
    refine ⟨fun i hh => ?_, fun i hh => ?_⟩
    · have := (h0 i).1
      simp only [a,c,min_eq_right hh.le,mul_eq_zero,sq_eq_zero_iff] at this
      exact this.resolve_left (sub_ne_zero.2 (hstrict _ _ ht hh).ne')
    · have := (h0 i).2
      simp only [b,c,min_eq_left hh.le,sub_add_cancel,mul_eq_zero,sq_eq_zero_iff] at this
      exact this.resolve_left (sub_ne_zero.2 (hstrict _ _ (hl i) hh).ne')
  · have : ∑ i, ∑ j, (a i j + b i j) = 0 := sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      have az : a i j = 0 := by
        by_cases h : t<l i
        · simp only [a,(proj_zero hs hi (he.1 i h) j).1]; ring
        by_cases h' : t<l j
        · simp only [a,(proj_zero hs hi (he.1 j h') i).2]; ring
        · simp [a,c,min_eq_left (le_of_not_gt h),min_eq_left (le_of_not_gt h')]
      have bz : b i j = 0 := by
        by_cases h : l i<t
        · simp only [b,(proj_zero hp.1 hp.2.1 (he.2 i h) j).1]; ring
        by_cases h' : l j<t
        · simp only [b,(proj_zero hp.1 hp.2.1 (he.2 j h') i).2]; ring
        · simp [b,c,min_eq_right (le_of_not_gt h),min_eq_right (le_of_not_gt h')]
      rw [az,bz,add_zero]
    linarith

private def err {n d} (X : Rect n d) (P : Mat d) : Mat n :=
  X*Xᵀ-(X*P)*(X*P)ᵀ

private lemma err_eq {n d k} (X : Rect n d) {P : Mat d} (hp : Projector k P) :
    err X P=X*(1-P)*Xᵀ := by
  rw [err,transpose_mul,hp.1,Matrix.mul_assoc X P,← Matrix.mul_assoc P P,hp.2.1,
    Matrix.mul_sub,Matrix.mul_one,Matrix.sub_mul,Matrix.mul_assoc]

private lemma distance_gram {n d} (X : Rect n d) (i j : Fin n) :
    dsq X i j=(X*Xᵀ) i i+(X*Xᵀ) j j-2*(X*Xᵀ) i j := by
  simp only [dsq,mul_apply,transpose_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun t _ => by ring

private lemma dist_err {n d} (X : Rect n d) (P : Mat d) :
    distanceLoss X P = ∑ i,∑ j, (err X P i i+err X P j j-2*err X P i j) :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [distance_gram,err,Matrix.sub_apply]; ring

private lemma centered_mul {n d e} (X : Rect n d) (T : Rect d e) (hx : Centered X) :
    Centered (X*T) := by
  intro j
  simp only [mul_apply]
  rw [sum_comm]
  simp [← sum_mul,hx _]

private lemma dist_trace {n d k} (X : Rect n d) (hx : Centered X) {P : Mat d} (hp : Projector k P) :
    distanceLoss X P = 2*(n:ℝ)*(err X P).trace := by
  have hz : ∑ i, ∑ j, err X P i j=0 := by
    refine sum_comm.trans (sum_eq_zero fun j _ => ?_)
    rw [err_eq X hp]
    exact centered_mul (X*(1-P)) Xᵀ (centered_mul X (1-P) hx) j
  simp [dist_err,sum_add_distrib,sum_sub_distrib,← mul_sum,hz,trace]
  ring

private lemma gram_trace {n d} (X : Rect n d) (P : Mat d) :
    gramLoss X P = (err X P*err X P).trace := by
  have h : (err X P)ᵀ=err X P := by simp [err]
  nth_rw 2 [← h]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => pow_two _

private def rotate {d} (U P : Mat d) : Mat d := Uᵀ*P*U

private lemma rotate_cancel {d} {U : Mat d} (hh : U*Uᵀ=1) (P : Mat d) :
    rotate Uᵀ (rotate U P) = P := by
  simp only [rotate,transpose_transpose,← mul_assoc,hh,one_mul]
  rw [mul_assoc,hh,mul_one]

private lemma rotate_proj {d k} {U P : Mat d} (hh : U*Uᵀ=1) (hp : Projector k P) :
    Projector k (rotate U P) := by
  have h (M : Mat d) : U*(Uᵀ*M)=M := by rw [← mul_assoc,hh,one_mul]
  refine ⟨by simp [rotate,hp.1,mul_assoc], ?_, ?_⟩
  · simp only [rotate,mul_assoc,h]
    rw [← mul_assoc P,hp.2.1]
  · rw [rotate,trace_mul_comm,h,hp.2.2]

private lemma pca_losses {n d k} (X : Rect n d) (hx : Centered X) {U : Mat d} (hu : U*Uᵀ=1)
    (l : Fin d→ℝ) (hg : (X*U)ᵀ*(X*U)=diagonal l) {P : Mat d} (hp : Projector k P) :
    distanceLoss X P = cost (fun x _ => 2 * (n:ℝ) * x) l (1-rotate U P) ∧
    gramLoss X P = cost (fun x y => x*y) l (1-rotate U P) := by
  obtain ⟨hs,hi⟩ := perp_proj (rotate_proj hu hp)
  have he : err X P=X*U*(1-rotate U P)*(X*U)ᵀ := by
    have h : U*(1-rotate U P)*Uᵀ=1-P := by
      rw [mul_sub,sub_mul,mul_one,hu]
      exact congrArg (1-·) (rotate_cancel hu P)
    rw [err_eq X hp,← h,transpose_mul]
    simp only [Matrix.mul_assoc]
  generalize X*U = Y at hg he
  generalize 1-rotate U P = Q at hs hi he ⊢
  constructor
  · rw [dist_trace X hx hp,he,trace_mul_comm,← Matrix.mul_assoc,hg]
    simp_rw [cost,← mul_sum,diagonals hs hi]
    simp [trace,mul_sum,mul_assoc]
  · rw [gram_trace,he,Matrix.mul_assoc Y,Matrix.mul_assoc Y,trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Yᵀ,hg]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply,mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [diagonal_mul,mul_diagonal,IsSymm.apply hs i j]
    ring

private lemma uncentered :
    ∃ (X : Rect 2 2) (P Z : Mat 2), Minimizes 1 (distanceLoss X) P ∧
      Projector 1 Z ∧ gramLoss X Z < gramLoss X P := by
  have hz : Projector 1 (cut 2 1) := cut_projector one_le_two
  obtain ⟨hs,hi⟩ := perp_proj hz
  refine ⟨of fun _ => ![1,0],1-cut 2 1,cut 2 1,⟨⟨hs,hi,?_⟩,fun W _ => le_of_eq ?_⟩,hz,?_⟩
  · rw [trace_sub,hz.2.2]; norm_num
  · simp [distanceLoss,dsq,mul_apply]
  · norm_num [gramLoss,cut,mul_apply,Fin.sum_univ_two,one_apply,diagonal_apply]

private lemma centered_general {n d k} (hn : 0<n) (hk : k<d) (X : Rect n d) (hx : Centered X) :
    (∃ P, Minimizes k (distanceLoss X) P) ∧
       ∀ P, Minimizes k (distanceLoss X) P ↔ Minimizes k (gramLoss X) P := by
  have hP := isPositive_toEuclideanLin_iff.2 (posSemidef_conjTranspose_mul_self X)
  let b := hP.isSymmetric.eigenvectorBasis finrank_euclideanSpace_fin
  let l := hP.isSymmetric.eigenvalues finrank_euclideanSpace_fin
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let U : Mat d := e.toBasis.toMatrix b
  have hU := e.toMatrix_orthonormalBasis_mem_orthogonal b
  have hu : U*Uᵀ=1 := hU.2
  have hut : Uᵀ*U=1 := hU.1
  have hg : (X*U)ᵀ*(X*U)=diagonal l := by
    have h : Xᵀ*X*U=U*diagonal l := by
      ext i j
      rw [mul_diagonal]
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin d) => v i)
        (hP.isSymmetric.apply_eigenvectorBasis finrank_euclideanSpace_fin j)).trans (mul_comm _ _)
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Xᵀ,h,← Matrix.mul_assoc,hut,Matrix.one_mul]
  have hl : Antitone l := hP.isSymmetric.eigenvalues_antitone _
  have h0 : ∀ i,0≤l i := hP.nonneg_eigenvalues _
  let t := l ⟨k,hk⟩
  let W := rotate Uᵀ (cut d k)
  have hw : Projector k W := rotate_proj hut (cut_projector hk.le)
  have ha : Aligned l t (rotate U W) := by
    rw [show rotate U W=cut d k from rotate_cancel hut _]
    exact ⟨fun i hi => by simp [cut,show i.val<k from hl.reflect_lt hi],
      fun i hi => by simp [cut,(show k < i.val from hl.reflect_lt hi).not_gt]⟩
  have criterion (F : ℝ → ℝ → ℝ) (f : Mat d → ℝ)
      (heq : ∀ P, Projector k P → f P = cost F l (1-rotate U P)) (hF : Admissible F) (P : Mat d) :
      Minimizes k f P ↔ Projector k P ∧ Aligned l t (rotate U P) := by
    have gap (Z) (hz : Projector k Z) := cost_gap l h0 t (h0 _) F hF (rotate_proj hu hz)
    have hcut := (gap _ hw).2.mpr ha
    refine and_congr_right fun hp => ⟨fun h => ?_, fun h Z hz => ?_⟩
    · have hle := h _ hw
      rw [heq _ hp, heq _ hw, ← hcut] at hle
      exact (gap P hp).2.mp (le_antisymm (gap P hp).1 hle)
    · rw [heq _ hp,heq _ hz,← (gap P hp).2.mpr h]
      exact (gap Z hz).1
  have hd : Admissible (fun x _ => 2 * (n:ℝ) * x) := by
    have hpos : 0 < 2 * (n:ℝ) := by positivity
    refine ⟨fun _ _ _ _ _ _ h _ => mul_le_mul_of_nonneg_left h hpos.le,
      fun _ _ _ h => mul_lt_mul_of_pos_left h hpos, fun a b t _ _ _ h => ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h hpos.le]
  have hg' : Admissible (fun x y => x*y) := by
    refine ⟨fun _ _ _ _ ha hb h h' => mul_le_mul h h' hb (ha.trans h),
      fun _ _ ha h => mul_self_lt_mul_self ha h, fun a b t ha hb h h' => ?_⟩
    nlinarith only [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'),
      mul_nonneg ha (sub_nonneg.2 h), mul_nonneg hb (sub_nonneg.2 h')]
  have dist := criterion _ (distanceLoss X) (fun _ hp => (pca_losses X hx hu l hg hp).1) hd
  have gram := criterion _ (gramLoss X) (fun _ hp => (pca_losses X hx hu l hg hp).2) hg'
  exact ⟨⟨W,(dist _).mpr ⟨hw,ha⟩⟩,fun P => (dist P).trans (gram P).symm⟩

end OMA.S_mo_485411
open OMA.S_mo_485411 in
theorem OMA.solution : type_of% @OMA.S_mo_485411.main :=
  ⟨fun _ _ P => projector_rank P, fun _ _ _ X hn hk hx => centered_general hn hk X hx,uncentered⟩
