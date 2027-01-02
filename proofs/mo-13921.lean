import OMAStatements.S_mo_13921

/-!
# Lower bounds for signed Gaussian translates

Source: gondolier, https://mathoverflow.net/questions/13921 (CC BY-SA 2.5).
The trigonometric moment matrix method is due to Yun Ma, Yihong Wu and
Pengkun Yang, Proposition 2, https://arxiv.org/abs/2404.08913.
Formalization: @thomasharvey94.

The target is the density of the sum of two independent standard Gaussian
variables. Every real linear combination of m translated standard Gaussian
densities has the stated positive lower bound for its L¹ approximation error.
-/

section
open MeasureTheory ProbabilityTheory Complex OMA.S_mo_13921
open scoped ComplexConjugate Real

noncomputable def phase (t x:ℝ) : ℂ := exp (t*x*I)

@[simp] theorem norm_phase (t x:ℝ) : ‖phase t x‖=1 := by simp [phase,norm_exp]

theorem error_bound {m:ℕ} (a x:Fin m→ℝ) (t:ℝ) :
    ‖charFun (gaussianReal 0 1) t-∑ i, a i*phase t (x i)‖ ≤ Real.exp (t^2/2)*errorL1 a x := by
  have hg (μ v) (hv:v≠0) : ∫ y, gaussianPDFReal μ v y*phase t y = charFun (gaussianReal μ v) t :=
    (integral_gaussianReal_eq_integral_smul (f:=phase t) hv).symm.trans (charFun_apply_real ..).symm
  have hI (μ v) : Integrable fun y => gaussianPDFReal μ v y*phase t y :=
    (integrable_gaussianPDFReal μ v).ofReal.mul_bdd (c:=1) (by unfold phase;fun_prop) (ae_of_all _ fun _ => (norm_phase ..).le)
  have factor : ∫ y, densityError a x y*phase t y = charFun (gaussianReal 0 1) t*(charFun (gaussianReal 0 1) t-∑ i, a i*phase t (x i)) := by
    simp only [densityError,ofReal_sub,ofReal_sum,ofReal_mul,sub_mul,Finset.sum_mul,mul_assoc]
    rw [integral_sub (hI 0 2) (integrable_finsetSum _ fun i _ => (hI (x i) 1).const_mul (a i:ℂ)),
      integral_finsetSum _ fun i _ => (hI (x i) 1).const_mul (a i:ℂ)]
    simp only [integral_const_mul,hg _ _ two_ne_zero,hg _ _ one_ne_zero,charFun_gaussianReal,mul_sub,Finset.mul_sum]
    congr 1
    · rw [←exp_add];push_cast;ring_nf
    · exact Finset.sum_congr rfl fun i _ => by rw [phase,mul_left_comm,←exp_add];push_cast;ring_nf
  have h : ‖∫ y, densityError a x y*phase t y‖ ≤ errorL1 a x :=
    (norm_integral_le_integral_norm _).trans (by simp [errorL1])
  have hd : ‖charFun (gaussianReal 0 1) t‖=(Real.exp (t^2/2))⁻¹ := by
    simp [charFun_gaussianReal,norm_exp,←ofReal_pow,Real.exp_neg]
  rwa [factor,norm_mul,hd,inv_mul_le_iff₀ (Real.exp_pos _)] at h

variable {n:ℕ} (s:ℝ) (c:Fin n→ℂ)

noncomputable def power (x:ℝ) : ℝ := ‖∑ i, c i*phase (i*s) x‖^2

theorem expand_power (x:ℝ) : (power s c x:ℂ) = ∑ i, ∑ j, c i*conj (c j)*phase (((i:ℝ)-j)*s) x := by
  rw [power,ofReal_pow,←mul_conj',map_sum,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul,mul_mul_mul_comm]
  congr 1
  simp [phase,←exp_conj,←exp_add]
  ring_nf

theorem char_power (μ:Measure ℝ) [IsFiniteMeasure μ] :
    ((∫ x,power s c x ∂μ:ℝ):ℂ) = ∑ i, ∑ j, c i*conj (c j)*charFun μ (((i:ℝ)-j)*s) := by
  have hi (i j:Fin n) : Integrable (fun x => c i*conj (c j)*phase (((i:ℝ)-j)*s) x) μ :=
    .const_mul (.of_bound (by unfold phase;fun_prop) 1 (ae_of_all _ fun _ => (norm_phase ..).le)) _
  simp only [←integral_complex_ofReal,expand_power,charFun_apply_real,←integral_const_mul]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => hi i j

theorem gaussian_window {T:ℝ} (hT:0<T) :
    2*T*gaussianPDFReal 0 1 T*∑ i,‖c i‖^2 ≤ ∫ y,power (π/T) c y ∂gaussianReal 0 1 := by
  have hle : -T≤T := by linarith
  have ortho (i j:Fin n) : charFun (volume.restrict (Set.Ioc (-T) T)) (((i:ℝ)-j)*(π/T)) = if i=j then 2*(T:ℂ) else 0 := by
    rw [charFun_apply_real,←intervalIntegral.integral_of_le hle]
    split_ifs with h
    · simp [h,two_mul]
    simp_rw [mul_right_comm _ _ I]
    rw [integral_exp_mul_complex,div_eq_zero_iff,sub_eq_zero,exp_eq_exp_iff_exists_int]
    · exact .inl ⟨(i:ℤ)-j,by push_cast;field_simp [hT.ne'];ring⟩
    · simp [sub_eq_zero,Fin.val_inj,h,hT.ne',Real.pi_ne_zero]
  have hp : ∫ x in -T..T, power (π/T) c x = 2*T*∑ i,‖c i‖^2 := by
    apply ofReal_injective
    rw [intervalIntegral.integral_of_le hle,char_power]
    simp only [ortho,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    simp [mul_conj',Finset.mul_sum,mul_comm]
  have hc : Continuous (power (π/T) c) := by unfold power phase;fun_prop
  have hI : Integrable fun y => gaussianPDFReal 0 1 y*power (π/T) c y :=
    (integrable_gaussianPDFReal 0 1).mul_bdd (c:=(∑ i,‖c i‖)^2) hc.aestronglyMeasurable (ae_of_all _ fun y => (Real.norm_of_nonneg (sq_nonneg _)).trans_le
      (pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (by simp)) 2))
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero,mul_right_comm,mul_comm,←hp,
    intervalIntegral.integral_of_le hle,←integral_const_mul]
  refine (setIntegral_mono_on (hc.integrableOn_Ioc.const_mul _) hI.integrableOn measurableSet_Ioc
    fun y hy => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans
    (setIntegral_le_integral hI (ae_of_all _ fun y => mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)))
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [sq_le_sq' hy.1.le hy.2])) (by positivity)

theorem upper {m:ℕ} {s:ℝ} (c:Fin (m+1)→ℂ) (a x:Fin m→ℝ) (hz:∀ k,power s c (x k)=0) :
    ∫ y,power s c y ∂gaussianReal 0 1 ≤ (∑ i,‖c i‖)^2*(Real.exp (((m:ℝ)*s)^2/2)*errorL1 a x) := by
  let M (i j:Fin (m+1)) := charFun (gaussianReal 0 1) (((i:ℝ)-j)*s)-∑ k, a k*phase (((i:ℝ)-j)*s) (x k)
  have hM (i j:Fin (m+1)) : ‖M i j‖≤Real.exp (((m:ℝ)*s)^2/2)*errorL1 a x := by
    refine (error_bound a x _).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (integral_nonneg fun _ => abs_nonneg _))
    have h (i:Fin (m+1)) : (i:ℝ)≤ m := mod_cast i.le_last
    rw [mul_pow,mul_pow]
    gcongr ?_*_/_
    exact sq_le_sq.2 ((abs_sub_le_of_nonneg_of_le (Nat.cast_nonneg _) (h i) (Nat.cast_nonneg _) (h j)).trans (le_abs_self _))
  have he : ((∫ y,power s c y ∂gaussianReal 0 1:ℝ):ℂ) = ∑ i, ∑ j, c i*conj (c j)*M i j := by
    have h0 : ∑ k, (a k:ℂ)*power s c (x k) = 0 := by simp [hz]
    simp only [expand_power,Finset.mul_sum,mul_left_comm (a _:ℂ)] at h0
    rw [←Finset.sum_comm_cycle] at h0
    simp only [char_power,M,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum,h0,sub_zero]
  have h : ‖∑ i, ∑ j, c i*conj (c j)*M i j‖ ≤ (∑ i,‖c i‖)^2*(Real.exp (((m:ℝ)*s)^2/2)*errorL1 a x) := by
    rw [sq,Finset.sum_mul_sum,Finset.sum_mul]
    refine norm_sum_le_of_le _ fun i _ => ?_
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [norm_mul,norm_mul,norm_conj]
    exact mul_le_mul_of_nonneg_left (hM i j) (by positivity)
  rw [←he,norm_real] at h
  exact (Real.le_norm_self _).trans h

theorem window {m:ℕ} (a x:Fin m→ℝ) {T:ℝ} (hT:0<T) :
    2*T*gaussianPDFReal 0 1 T/((m:ℝ)+1)*Real.exp (-((m:ℝ)*(π/T))^2/2) ≤ errorL1 a x := by
  obtain ⟨c,hc,i,hi⟩ := Fintype.not_linearIndependent_iff.1 (show ¬LinearIndependent ℂ fun (i:Fin (m+1)) j => phase (i*(π/T)) (x j) from
    fun h => by simpa using h.fintype_card_le_finrank)
  have h := ((gaussian_window c hT).trans (upper c a x fun k => by simpa [power] using congrFun hc k)).trans
    (mul_le_mul_of_nonneg_right sq_sum_le_card_mul_sum_sq (mul_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => abs_nonneg _)))
  have hS : 0<∑ i,‖c i‖^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,pow_pos (norm_pos_iff.2 hi) 2⟩
  rw [neg_div,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),div_le_iff₀ (by positivity:(0:ℝ)< m+1)]
  refine le_of_mul_le_mul_right ?_ hS
  simp at h
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_13921.main := by
  refine ⟨@window,fun {m} hm a x => ?_,fun a x => ?_⟩
  · obtain ⟨T,hT,hT2⟩ : ∃ T:ℝ,0<T ∧ T^2=π*m := ⟨√(π*m),by positivity,Real.sq_sqrt (by positivity)⟩
    have h := window a x hT
    rw [show (m:ℝ)*(π/T)=T by field_simp [hT.ne'];linarith,gaussianPDFReal] at h
    simp only [NNReal.coe_one,mul_one,sub_zero] at h
    rw [show -π*m = -T^2/2+ -T^2/2 by linarith,Real.exp_add,
      show √(2*m) = 2*T*(√(2*π))⁻¹ by
        refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
        rw [mul_pow,mul_pow,inv_pow,Real.sq_sqrt Real.two_pi_pos.le,hT2]
        field_simp]
    exact le_of_eq_of_le (by ring) h
  · simp [errorL1,densityError,abs_of_nonneg,gaussianPDFReal_nonneg,integral_gaussianPDFReal_eq_one]

end
