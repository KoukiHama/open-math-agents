import OMAStatements.S_mo_326165

section
open MeasureTheory Set Filter Real OMA.S_mo_326165
open scoped Topology

noncomputable def kern (s x t : ℝ) := t ^ (s-1) * exp (-t^2 + 2*x*t)

lemma knorm (s x : ℝ) {t : ℝ} (ht : 0 < t) : ‖kern s x t‖ = kern s x t :=
  norm_of_nonneg (by unfold kern; positivity)

lemma kmono (s : ℝ) {x a t : ℝ} (h : x ≤ a) (ht : 0 ≤ t) : kern s x t ≤ kern s a t := by
  unfold kern
  gcongr

lemma kint (s x : ℝ) (hs : 0 < s) : IntegrableOn (kern s x) (Ioi 0) := by
  have h := (integrableOn_rpow_mul_exp_neg_mul_sq (b := 1/2) (by norm_num)
    (s := s-1) (by linarith)).const_mul (exp (2*x^2))
  apply h.mono' (by unfold kern; fun_prop)
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => ?_
  rw [knorm _ _ ht, mul_left_comm, ← exp_add, kern]
  gcongr _ * exp ?_
  nlinarith [sq_nonneg (t-2*x)]

lemma shift (s x : ℝ) {t : ℝ} (ht : 0 < t) : kern (s+1) x t = t * kern s x t := by
  unfold kern
  rw [add_sub_cancel_right, rpow_sub_one ht.ne']
  field_simp

lemma dmoment (s x : ℝ) (hs : 0 < s) : HasDerivAt (moment s) (2*moment (s+1) x) x := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := kern s)
    (F' := fun v t => 2*kern (s+1) v t) (bound := fun t => 2*kern (s+1) (x+1) t)
    (Iio_mem_nhds (lt_add_one x)) (.of_forall fun v => (kint s v hs).1)
    (kint s x hs) ((kint (s+1) x (by linarith)).1.const_mul 2)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) v (hv : v < x+1) => by
      rw [norm_mul, knorm _ _ ht, norm_two]
      gcongr
      exact kmono _ hv.le ht.le)
    ((kint (s+1) (x+1) (by linarith)).const_mul 2)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) v _ => by
      rw [shift _ _ ht]
      apply ((((hasDerivAt_id v).const_mul 2).mul_const t).const_add _).exp.const_mul _ |>.congr_deriv
      simp [kern]
      ring)
  rw [integral_const_mul] at h
  exact h.2

lemma moment_bot (s : ℝ) (hs : 0 < s) : Tendsto (moment s) atBot (𝓝 0) := by
  have h := tendsto_integral_filter_of_dominated_convergence (l := atBot) (F := kern s)
    (f := 0) (kern s 0) (.of_forall fun x => (kint s x hs).1)
    ((eventually_le_atBot 0).mono fun x hx =>
      ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) =>
        (knorm _ _ ht).trans_le (kmono _ hx ht.le))
    (kint s 0 hs)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) => by
      simpa [kern, Function.comp_def] using (tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _
        (-t^2) ((tendsto_id.const_mul_atBot two_pos).atBot_mul_const ht))).const_mul (t^(s-1)))
  simp only [Pi.zero_apply, integral_zero] at h
  exact h

lemma recurrence (s x : ℝ) (hs : 0 < s) :
    s*moment s x + 2*x*moment (s+1) x - 2*moment (s+1+1) x = 0 := by
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt (kern (s+1) x)
      (s*kern s x t + 2*x*kern (s+1) x t - 2*kern (s+1+1) x t) t := by
    have h : HasDerivAt (fun u : ℝ => -u^2+2*x*u) (-2*t+2*x) t := by
      apply (((hasDerivAt_id t).pow 2).neg.add ((hasDerivAt_id t).const_mul (2*x))).congr_deriv
      simp only [id_eq]
      ring
    apply ((hasDerivAt_rpow_const (Or.inl ht.ne')).mul h.exp).congr_deriv
    rw [shift (s+1) x ht, shift s x ht]
    unfold kern
    rw [add_sub_cancel_right, rpow_sub_one ht.ne']
    field_simp
    ring
  have i₀ := (kint s x hs).const_mul s
  have i₁ := kint (s+1) x (by linarith)
  have i₂ := (kint (s+1+1) x (by linarith)).const_mul 2
  have i := i₀.fun_add (i₁.const_mul (2*x))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto
    ((continuous_rpow_const (by linarith)).mul (by fun_prop)).continuousWithinAt hder
    (i.sub i₂) (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hder (i.sub i₂) i₁)
  rw [integral_sub i i₂, integral_add i₀ (i₁.const_mul _)] at h
  simpa [integral_const_mul, moment, kern, hs.ne'] using h

noncomputable def lin (s A B x : ℝ) := A*moment s x + B*moment s (-x)

lemma dlin (s A B x : ℝ) (hs : 0 < s) : HasDerivAt (lin s A B) (lin (s+1) (2*A) (-2*B) x) x := by
  apply (((dmoment s x hs).const_mul A).add (((dmoment s (-x) hs).comp x (hasDerivAt_neg x)).const_mul B)).congr_deriv
  unfold lin
  ring

lemma lin_bot (s A B : ℝ) (hs : 0 < s) : Tendsto (lin s A B) atBot (𝓝 0) ↔ B = 0 := by
  have h₁ := (moment_bot s hs).const_mul A
  refine ⟨fun h => by_contra fun hn => ?_, fun h => by unfold lin; simpa [h] using h₁⟩
  have h₃ : Tendsto (fun t => moment s (-t)) atBot (𝓝 0) := by
    simpa [lin, hn] using (h.sub h₁).div_const B
  have h₄ : moment s 0 ≤ 0 := ge_of_tendsto h₃ ((eventually_le_atBot 0).mono fun t ht =>
    setIntegral_mono_on (kint s 0 hs) (kint s (-t) hs) measurableSet_Ioi
      fun u (hu : 0 < u) => kmono s (by linarith) hu.le)
  have h₅ := integral_rpow_mul_exp_neg_rpow (p := 2) (q := s-1) two_pos (by linarith)
  simp [moment] at h₄ h₅
  linarith [Gamma_pos_of_pos (half_pos hs)]

theorem OMA.solution : type_of% @OMA.S_mo_326165.main := by
  intro l hl _ a b y
  obtain ⟨s, rfl⟩ := neg_surjective l
  have hs : 0 < s := neg_lt_zero.mp hl
  let A := a / Gamma (s/2)
  let B := A + b / Gamma s
  have h₁ : y = lin s A B := by
    funext x
    simp only [y, hermiteSolution, lin, neg_neg, A, B]
    ring
  have D (r P Q : ℝ) (hr : 0 < r) := funext fun x => (dlin r P Q x hr).deriv
  rw [h₁, D _ _ _ hs]
  refine ⟨fun x => (dlin _ _ _ x hs).differentiableAt,
    fun x => (dlin _ _ _ x (by linarith)).differentiableAt, fun x => ?_, ?_⟩
  · rw [D _ _ _ (by linarith)]
    unfold lin
    linear_combination (-2*A)*recurrence s x hs + (-2*B)*recurrence s (-x) hs
  · rw [lin_bot _ _ _ (by linarith)]
    have := Gamma_pos_of_pos hs
    have := Gamma_pos_of_pos (half_pos hs)
    simp [A, B]
    field_simp
    simp
end
