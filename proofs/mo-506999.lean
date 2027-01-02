import OMAStatements.S_mo_506999
import Mathlib

namespace OMA.Aux506999
open OMA.S_mo_506999 Matrix Complex Finset Filter Topology
open scoped Matrix.Norms.L2Operator
lemma trace_formula {n : ℕ+} (a : Mat n) :
    (traceNormed (star a*a)).re = (∑ j,∑ i, ‖a i j‖^2)/n.val := by
  simp [traceNormed,Matrix.trace,Matrix.mul_apply,Complex.conj_mul',Complex.re_sum,← Complex.ofReal_pow]

lemma hs_le {n : ℕ+} (a : Mat n) : normTwo a ≤ ‖a‖ := by
  have hc (j : Fin n.val) : (∑ i,‖a i j‖^2) ≤ ‖a‖^2 := by
    have h := a.l2_opNorm_mulVec (PiLp.single 2 j 1)
    rw [PiLp.norm_single,norm_one,mul_one,PiLp.norm_eq_of_L2] at h
    simp at h
    exact (Real.sqrt_le_iff.mp h).2
  rw [normTwo,trace_formula,Real.sqrt_le_iff,div_le_iff₀ (by positivity)]
  exact ⟨norm_nonneg _,by simpa [mul_comm] using sum_le_sum (s := univ) fun j _ => hc j⟩

lemma four_errors {n : ℕ+} (a b c d e f : Mat n) :
    normTwo (a-f) ≤ normTwo (b-a) + normTwo (b-c) + normTwo (c-d) + normTwo (e-d) + normTwo (e-f) := by
  let V (x : Mat n) := WithLp.toLp 2 (Function.uncurry x)
  have h (x y : Mat n) : normTwo (x-y) = dist (V x) (V y) / √n.val := by
    rw [normTwo,trace_formula,Real.sqrt_div (by positivity),dist_eq_norm,PiLp.norm_eq_of_L2,Fintype.sum_prod_type_right]
    rfl
  simp only [h,← add_div]
  gcongr
  linarith [dist_triangle4_left (V b) (V e) (V a) (V f),dist_triangle4 (V b) (V c) (V d) (V e),dist_comm (V d) (V e)]

noncomputable def wt (k : ℕ) : ℝ := (1/2)^k
lemma wt_hs : HasSum wt 2 := hasSum_geometric_two
lemma wt_pos (k : ℕ) : 0<wt k := pow_pos one_half_pos _
noncomputable def piece {n : ℕ+} (a : Mat n) (k : ℕ) : Mat n := (wt k:ℂ) • a^(4^k)
noncomputable def F : Assignment 1 := fun _ x => ∑' k,piece (x.1 0) k
noncomputable def Q (N : ℕ) : FreeAlgebra ℂ (Fin 1) :=
  ∑ k∈range N,(wt k:ℂ) • FreeAlgebra.ι ℂ 0^(4^k)
lemma eval_Q {n : ℕ+} (x : MatrixTuple 1 n) (N : ℕ) :
    evalPoly (Q N) x = ∑ k∈range N,piece (x.1 0) k := by
  simp [evalPoly,Q,piece,-Complex.coe_smul]
lemma piece_bound {n : ℕ+} (x : MatrixTuple 1 n) (k : ℕ) : ‖piece (x.1 0) k‖ ≤ wt k := by
  rw [piece,norm_smul,Complex.norm_of_nonneg (wt_pos k).le]
  exact mul_le_of_le_one_right (wt_pos k).le ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (x.2 0).2))
lemma Q_bound {n : ℕ+} (x : MatrixTuple 1 n) (N : ℕ) : ‖evalPoly (Q N) x‖ ≤ 2 := by
  rw [eval_Q]
  exact (norm_sum_le_of_le _ fun k _ => piece_bound x k).trans (sum_le_hasSum _ (fun k _ => (wt_pos _).le) wt_hs)
lemma F_Q_bound {n : ℕ+} (x : MatrixTuple 1 n) (N : ℕ) :
    normTwo (F n x-evalPoly (Q N) x) ≤ 2-∑ k∈range N,wt k := by
  rw [eval_Q]
  exact (hs_le _).trans (((hasSum_nat_add_iff' N).mpr (wt_hs.summable.of_norm_bounded (piece_bound x)).hasSum).norm_le_of_bounded ((hasSum_nat_add_iff' N).mpr wt_hs) fun _ => piece_bound x _)

lemma wt_tail : Tendsto (fun N => 2-∑ k∈range N,wt k) atTop (𝓝 0) := by
  simpa using wt_hs.tendsto_sum_nat.const_sub 2
lemma is_F : IsAssignment F := by
  have hB : BddAbove (assignmentNorms F) := ⟨2,fun _ ⟨_,x,e⟩ => e.trans_le (tsum_of_norm_bounded wt_hs (piece_bound x))⟩
  refine ⟨hB,fun s _ ε he => ?_⟩
  obtain ⟨N,hN⟩ := (wt_tail.eventually_lt_const he).exists
  refine ⟨Q N,fun n y => (Q_bound y N).trans (le_csSup hB ⟨1,⟨fun _ => 1,fun _ => ⟨.one _,norm_one.le⟩⟩,?_⟩),?_⟩
  · simpa [F,piece,norm_smul] using congrArg norm ((Complex.hasSum_ofReal.mpr wt_hs).smul_const (1:Mat 1)).tsum_eq.symm
  · exact (limsup_le_of_le (isCoboundedUnder_le_of_le atTop fun i => Real.sqrt_nonneg _) (.of_forall fun i => F_Q_bound (s i).2 N)).trans hN.le

noncomputable def level (k : ℕ) : ℝ := Real.exp (-4⁻¹^k)
lemma level_pos (k : ℕ) : 0<level k := Real.exp_pos _
lemma level_le (k : ℕ) : level k≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
lemma level_gap (k : ℕ) : 1-level k≤4⁻¹^k := sub_le_comm.mp (Real.one_sub_le_exp_neg _)
lemma level_pow (k : ℕ) : level k^(4^k) ≤ 1/2 := by
  rw [level,←Real.exp_nat_mul,show ((4^k:ℕ):ℝ)*-4⁻¹^k = -1 by simp]
  exact Real.exp_neg_one_lt_half.le

abbrev Tag (n : ℕ) := (k : Fin (n+1)) × (Fin (2^(n-k.1)) × Bool)
def dim (n : ℕ) : ℕ+ := ⟨Fintype.card (Tag n),Fintype.card_pos_iff.mpr ⟨⟨0,⟨0,by positivity⟩,false⟩⟩⟩
noncomputable def eFin (n : ℕ) : Fin (dim n).val ≃ Tag n := (Fintype.equivFin _).symm
noncomputable def totalW (K) [Field K] (n : ℕ) := ∑ k∈range (n+1),(1/2:K)^k
lemma tag_avg {K : Type*} [Field K] [CharZero K] (n : ℕ) (f : ℕ→Bool→K) :
    (∑ i, f (eFin n i).1 (eFin n i).2.2) / (dim n).val =
    (∑ k∈range (n+1),(1/2)^k*(f k false+f k true)) / (2*totalW K n) := by
  have h (f : ℕ→Bool→K) : ∑ i, f (eFin n i).1 (eFin n i).2.2 = 2^n*∑ k∈range (n+1),(1/2)^k*(f k false+f k true) := by
    rw [(eFin n).sum_comp fun i : Tag n => f i.1 i.2.2,Fintype.sum_sigma,mul_sum,← Fin.sum_univ_eq_sum_range]
    congr! with k
    simp [Fintype.sum_prod_type,pow_sub₀ (2:K) two_ne_zero k.is_le,add_comm,mul_assoc,mul_add]
  have hc : ((dim n).val:K) = 2^n*(2*totalW K n) := by
    simpa [totalW,mul_add,sum_add_distrib,two_mul] using h fun _ _ => 1
  rw [h f,hc,mul_div_mul_left _ _ (pow_ne_zero n two_ne_zero)]

noncomputable def value (sw : ℕ→Bool) (k : ℕ) (b : Bool) : ℝ := if b=sw k then 1 else level k
noncomputable def evalDiag (n : ℕ) (sw : ℕ→Bool) (f : ℝ→ℂ) : Mat (dim n) :=
  Matrix.diagonal fun i => f (value sw (eFin n i).1 (eFin n i).2.2)
noncomputable def tuple (n : ℕ) (sw : ℕ→Bool) : MatrixTuple 1 (dim n) := by
  refine ⟨fun _ => evalDiag n sw (↑),fun _ => ⟨?_,?_⟩⟩
  · simp [evalDiag,IsSelfAdjoint,Matrix.star_eq_conjTranspose]
  · refine (Matrix.l2_opNorm_diagonal _).trans_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_)
    unfold value; split <;> simp [abs_of_pos,level_pos,level_le]

noncomputable def sval (P : FreeAlgebra ℂ (Fin 1)) (z : ℂ) := FreeAlgebra.lift ℂ (fun _ => z) P

lemma scalar_eval (n : ℕ) (sw : ℕ→Bool) (P : FreeAlgebra ℂ (Fin 1)) :
    evalPoly P (tuple n sw) = evalDiag n sw (sval P ·) := by
  unfold evalPoly sval evalDiag
  induction P using FreeAlgebra.induction <;> simp_all [Matrix.algebraMap_eq_diagonal,← Matrix.diagonal_add,tuple,evalDiag]

lemma sval_cont (P : FreeAlgebra ℂ (Fin 1)) : Continuous (sval P) := by
  unfold sval
  induction P using FreeAlgebra.induction <;> simp only [map_mul,map_add,AlgHom.commutes,FreeAlgebra.lift_ι_apply] <;> fun_prop

lemma trace_stage (P : FreeAlgebra ℂ (Fin 1)) (n : ℕ) (sw : ℕ→Bool) :
    traceNormed (evalPoly P (tuple n sw)) =
      (∑ k∈range (n+1),(1/2)^k*(sval P 1+sval P (level k))) / (2*totalW ℂ n) := by
  have h (k) : sval P (value sw k false)+sval P (value sw k true) = sval P 1+sval P (level k) := by
    cases he : sw k <;> simp [value,he,add_comm]
  simp only [scalar_eval,traceNormed,evalDiag,Matrix.trace_diagonal,tag_avg n fun k b => sval P (value sw k b),h]

def toggle (m k : ℕ) : Bool := k=m
noncomputable def seqM : MatrixSequence 1 := fun t => ⟨_,tuple (t/2) fun k => t%2==1 && toggle (t/2).unpair.1 k⟩
lemma moments : MomentsConverge seqM := by
  intro P
  obtain ⟨B,hp⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn (sval_cont P).continuousOn
  have ht : Summable (fun k => (1/2)^k*(sval P 1+sval P (level k))) := by
    refine (wt_hs.summable.mul_right (B+B)).of_norm_bounded fun k => ?_
    rw [norm_mul,show ‖(1/2:ℂ)^k‖ = wt k by simp [wt]]
    exact mul_le_mul_of_nonneg_left (norm_add_le_of_le (hp _ (by simp)) (hp _ (by simp [abs_of_pos,level_pos,level_le]))) (wt_pos _).le
  have hd := (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop two_ne_zero)
  exact ⟨_,((ht.hasSum.tendsto_sum_nat.comp hd).div (((hasSum_geometric_of_norm_lt_one (ξ := (1/2:ℂ)) (by norm_num)).tendsto_sum_nat.comp hd).const_mul 2) (by norm_num)).congr fun i => (trace_stage P (i/2) _).symm⟩

noncomputable def strength (n m : ℕ) := √(wt m/totalW ℝ n)
lemma dist_diag (n m : ℕ) (hm : m≤n) (f : ℝ→ℂ) :
    normTwo (evalDiag n (fun _=>false) f - evalDiag n (toggle m) f) =
      ‖f 1 - f (level m)‖ * strength n m := by
  let d := fun k b => f (value (fun _=>false) k b) - f (value (toggle m) k b)
  have he : evalDiag n (fun _=>false) f - evalDiag n (toggle m) f = Matrix.diagonal fun i => d (eFin n i).1 (eFin n i).2.2 :=
    Matrix.diagonal_sub _ _
  rw [he,normTwo,trace_formula]
  simp [Matrix.diagonal_apply,apply_ite (‖·‖),ite_pow]
  rw [← Real.sqrt_div' _ (Nat.cast_nonneg _),tag_avg n fun k b => ‖d k b‖^2]
  have hd (k : ℕ) : ‖d k false‖^2+‖d k true‖^2 = if k=m then 2*‖f 1-f (level m)‖^2 else 0 := by
    split_ifs with h <;> simp [d,value,toggle,h,norm_sub_rev,two_mul]
  simp only [hd,mul_ite,mul_zero,sum_ite_eq',mem_range,Nat.lt_add_one_of_le hm,if_true]
  rw [show (1/2)^m*(2*‖f 1-f (level m)‖^2)/(2*totalW ℝ n) = ‖f 1-f (level m)‖^2*(wt m/totalW ℝ n) by unfold wt; ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

lemma Q_dist (m n N : ℕ) (hm : m≤n) (hN : m<N) :
    (wt m/2)*strength n m ≤ normTwo (evalPoly (Q N) (tuple n (fun _=>false))-evalPoly (Q N) (tuple n (toggle m))) := by
  have h : wt m/2 ≤ ‖sval (Q N) 1 - sval (Q N) (level m)‖ := by
    rw [show sval (Q N) 1 - sval (Q N) (level m) = (∑ k∈range N,wt k*(1-level m^(4^k)) : ℝ) by simp [sval,Q,mul_sub,sum_sub_distrib,-Complex.coe_smul],Complex.norm_real]
    refine le_trans ?_ ((single_le_sum (fun k _ => mul_nonneg (wt_pos k).le (sub_nonneg.mpr (pow_le_one₀ (level_pos _).le (level_le _)))) (mem_range.mpr hN)).trans (Real.le_norm_self _))
    nlinarith [level_pow m,wt_pos m]
  rw [scalar_eval,scalar_eval,dist_diag _ _ hm]
  exact mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)

lemma inp_dist (m n : ℕ) (hm : m≤n) (j : Fin 1) :
    normTwo ((tuple n (fun _=>false)).1 j - (tuple n (toggle m)).1 j) =
      (1-level m)*strength n m := by
  refine (dist_diag n m hm (↑)).trans ?_
  rw [← Complex.ofReal_sub,Complex.norm_of_nonneg (sub_nonneg.mpr (level_le m))]

lemma geom_ratio (C : ℝ) (hC : 0<C) : ∃ m : ℕ,C*(1-level m)<wt m/2 := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (2*C) (one_lt_two (α := ℝ))
  refine ⟨m,(mul_le_mul_of_nonneg_left (level_gap m) hC.le).trans_lt ?_⟩
  rw [show (4:ℝ)=2^2 by norm_num,inv_pow,pow_right_comm,wt,one_div,inv_pow]
  have := pow_pos (two_pos (α := ℝ)) m
  field_simp
  nlinarith

lemma fail_match (g : Assignment 1) (hg : IsUniformlyLipschitz g)
    (hf : Tendsto (fun i => normTwo (F (seqM i).1 (seqM i).2-g (seqM i).1 (seqM i).2)) atTop (𝓝 0)) : False := by
  obtain ⟨C,hC,hLip⟩ := hg
  obtain ⟨m,hm⟩ := geom_ratio C hC
  let E := (wt m/2-C*(1-level m))*√(wt m/2)
  have hE : 0<E/8 := div_pos (mul_pos (sub_pos.mpr hm) (Real.sqrt_pos.mpr (half_pos (wt_pos m)))) (by norm_num)
  obtain ⟨N,hN,hNm⟩ := ((wt_tail.eventually_lt_const hE).and (eventually_gt_atTop m)).exists
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hf.eventually_lt_const hE)
  let n := Nat.pair m M
  have hn : m≤n := Nat.left_le_pair _ _
  have hM' : M≤n := Nat.right_le_pair _ _
  let a := tuple n fun _=>false
  let b := tuple n (toggle m)
  have hay := hM (2*n) (by omega)
  have hby := hM (2*n+1) (by omega)
  rw [show seqM (2*n) = ⟨_,a⟩ by unfold seqM; rw [show 2*n/2=n by omega,Nat.mul_mod_right]; rfl] at hay
  rw [show seqM (2*n+1) = ⟨_,b⟩ by unfold seqM; rw [show (2*n+1)/2=n by omega,show (2*n+1)%2=1 by omega,show n.unpair.1=m by simp [n]]; rfl] at hby
  have hmid := hLip _ a b
  rw [funext (inp_dist m n hn),Set.range_const,csSup_singleton] at hmid
  have hh := four_errors (evalPoly (Q N) a) (F _ a) (g _ a) (g _ b) (F _ b) (evalPoly (Q N) b)
  have he : E ≤ (wt m/2-C*(1-level m))*strength n m := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (wt_pos m).le (sum_pos (fun k _ => wt_pos k) nonempty_range_add_one) (sum_le_hasSum (range (n+1)) (fun k _ => (wt_pos k).le) wt_hs))) (sub_nonneg.mpr hm.le)
  have hl : _ ≤ normTwo (evalPoly (Q N) a - evalPoly (Q N) b) := Q_dist m n N hn hNm
  linarith [F_Q_bound a N,F_Q_bound b N]
end OMA.Aux506999

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506999.main) := by
  intro h
  obtain ⟨g,_,hg,he⟩ := h 1 (by decide) OMA.Aux506999.seqM OMA.Aux506999.F OMA.Aux506999.moments OMA.Aux506999.is_F
  exact OMA.Aux506999.fail_match g hg he
