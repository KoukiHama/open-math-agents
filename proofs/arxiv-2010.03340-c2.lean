import OMAStatements.S_arxiv_2010_03340_c2
import Mathlib


namespace BrwTight

open MeasureTheory OMA.S_arxiv_2010_03340_c2

/-- expectation of `f` under `p` -/
noncomputable def E {α : Type} [MeasurableSpace α] (p : PMF α) (f : α → ℝ) : ℝ := ∫ a, f a ∂p.toMeasure

section gen
variable {α γ : Type} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
  [MeasurableSpace γ] [MeasurableSingletonClass γ] [Countable γ]

lemma integ (p : PMF α) (hp : p.support.Finite) (f : α → ℝ) : Integrable f p.toMeasure := by
  rw [← p.restrict_toMeasure_support]
  exact IntegrableOn.of_finite hp

lemma E_sum (p : PMF α) (S : Finset α) (hS : p.support ⊆ S) (f : α → ℝ) :
    E p f = ∑ a ∈ S, (p a).toReal * f a :=
  (p.integral_eq_tsum f (integ p (S.finite_toSet.subset hS) f)).trans <|
    tsum_eq_sum fun a ha => by simp [(p.apply_eq_zero_iff a).2 fun h => ha (hS h)]

lemma bind_fin {p : PMF α} {q : α → PMF γ} (hp : p.support.Finite)
    (hq : ∀ a, (q a).support.Finite) : (p.bind q).support.Finite := by
  rw [PMF.support_bind]
  exact hp.biUnion fun a _ => hq a

lemma E_bind {p : PMF α} {q : α → PMF γ} (hp : p.support.Finite)
    (hq : ∀ a, (q a).support.Finite) (f : γ → ℝ) :
    E (p.bind q) f = E p (fun a => E (q a) f) := by
  have hT := bind_fin hp hq
  have h : ∀ a ∈ hp.toFinset, (p a).toReal * E (q a) f
      = ∑ b ∈ hT.toFinset, (p a).toReal * (q a b).toReal * f b := fun a ha => by
    rw [E_sum (q a) hT.toFinset, Finset.mul_sum]
    · simp only [mul_assoc]
    · intro b hb
      simp only [Set.Finite.coe_toFinset, PMF.support_bind, Set.mem_iUnion]
      exact ⟨a, hp.mem_toFinset.1 ha, hb⟩
  rw [E_sum _ hT.toFinset (by simp), E_sum p hp.toFinset (by simp), Finset.sum_congr rfl h,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [PMF.bind_apply, tsum_eq_sum (s := hp.toFinset) fun a ha => by
      simp [(p.apply_eq_zero_iff a).2 (by simpa using ha)],
    ENNReal.toReal_sum fun a _ => ENNReal.mul_ne_top (p.apply_ne_top a) ((q a).apply_ne_top b),
    Finset.sum_mul]
  simp

lemma E_map (p : PMF α) (g : α → γ) (f : γ → ℝ) : E (p.map g) f = E p (fun a => f (g a)) := by
  rw [E, ← p.toMeasure_map (f := g) .of_discrete]
  exact integral_map Measurable.of_discrete.aemeasurable .of_discrete

lemma E_mono {p : PMF α} (hp : p.support.Finite) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    E p f ≤ E p g := integral_mono (integ p hp f) (integ p hp g) h

lemma E_const (p : PMF α) (c : ℝ) : E p (fun _ => c) = c := by simp [E]

lemma E_add {p : PMF α} (hp : p.support.Finite) (f g : α → ℝ) :
    E p (fun a => f a + g a) = E p f + E p g := integral_add (integ p hp f) (integ p hp g)

lemma E_sub {p : PMF α} (hp : p.support.Finite) (f g : α → ℝ) :
    E p (fun a => f a - g a) = E p f - E p g := integral_sub (integ p hp f) (integ p hp g)

lemma E_mul (p : PMF α) (c : ℝ) (f : α → ℝ) :
    E p (fun a => c * f a) = c * E p f := integral_const_mul c f

lemma E_abs (p : PMF α) (f : α → ℝ) : |E p f| ≤ E p (fun a => |f a|) :=
  abs_integral_le_integral_abs

lemma E_pure (a : α) (f : α → ℝ) : E (PMF.pure a) f = f a := by
  simp [E, PMF.toMeasure_pure]

end gen

lemma step_fin (x : ℤ) : (step x).support.Finite := by
  rw [step, PMF.support_map]
  exact Set.toFinite _

lemma E_step (x : ℤ) (f : ℤ → ℝ) : E (step x) f = (f (x + 1) + f (x - 1)) / 2 := by
  rw [step, E_map, E, PMF.integral_eq_sum]
  simp
  ring

variable (ξ : ℤ → unitInterval)

/-- one particle steps, then runs for time `n` -/
noncomputable def G (n : ℕ) (x : ℤ) : PMF ℤ := (step x).bind (maxLaw ξ n)

lemma law_fin : ∀ n x, (maxLaw ξ n x).support.Finite := by
  intro n
  induction n with
  | zero => intro x; simp [maxLaw]
  | succ n ih =>
    intro x
    unfold maxLaw
    refine bind_fin (Set.toFinite _) fun s => ?_
    split_ifs
    · exact bind_fin (step_fin x) fun y => bind_fin (step_fin x) fun z =>
        bind_fin (ih y) fun k => bind_fin (ih z) fun l => by simp
    · exact bind_fin (step_fin x) ih

lemma G_fin (n : ℕ) (x : ℤ) : (G ξ n x).support.Finite := bind_fin (step_fin x) (law_fin ξ n)

lemma E_G (n : ℕ) (x : ℤ) (f : ℤ → ℝ) :
    E (G ξ n x) f = (E (maxLaw ξ n (x+1)) f + E (maxLaw ξ n (x-1)) f) / 2 :=
  (E_bind (step_fin x) (law_fin ξ n) f).trans (E_step _ _)

lemma E_succ (n : ℕ) (x : ℤ) (f : ℤ → ℝ) :
    E (maxLaw ξ (n+1) x) f =
      (ξ x : ℝ) * E (G ξ n x) (fun k => E (G ξ n x) (fun l => f (max k l)))
        + (1 - (ξ x : ℝ)) * E (G ξ n x) f := by
  have h : maxLaw ξ (n+1) x = (PMF.bernoulli (unitInterval.toNNReal (ξ x)) (ξ x).2.2).bind fun s =>
      if s then (G ξ n x).bind fun k => (G ξ n x).map (max k) else G ξ n x := by
    rw [maxLaw]
    congr 1; funext s; cases s
    · rfl
    · simp only [if_true, G, PMF.bind_bind, PMF.map_bind]
      exact congrArg _ (funext fun y => PMF.bind_comm _ _ _)
  have hm : ∀ k, ((G ξ n x).map (max k)).support.Finite := fun k =>
    bind_fin (G_fin ξ n x) fun _ => by simp
  rw [h, E_bind (Set.toFinite _) (fun s => by cases s; exacts [G_fin ξ n x, bind_fin (G_fin ξ n x) hm]),
    E, PMF.integral_eq_sum]
  simp [E_bind (G_fin ξ n x) hm, E_map]
  change _ + ((1 - unitInterval.toNNReal (ξ x) : NNReal) : ℝ) * _ = _
  rw [NNReal.coe_sub (ξ x).2.2]; rfl

/-- mean -/
noncomputable def e (n : ℕ) (x : ℤ) : ℝ := E (maxLaw ξ n x) (fun k => (k : ℝ))

lemma dom : ∀ n x (f : ℤ → ℝ), Monotone f →
    E (maxLaw ξ (n+1) x) f ≤ E (maxLaw ξ n x) (fun k => f (k + 1)) := by
  intro n
  induction n with
  | zero =>
    intro x f hf
    have a : x - 1 ≤ x + 1 := by omega
    have a1 := hf a
    rw [E_succ]
    simp only [E_G, maxLaw, E_pure, max_self, max_eq_left a, max_eq_right a]
    nlinarith [mul_nonneg (sub_nonneg.2 (ξ x).2.2) (sub_nonneg.2 a1)]
  | succ n ih =>
    intro x f hf
    rw [E_succ ξ (n+1) x f, E_succ ξ n x]
    have hG : ∀ g : ℤ → ℝ, Monotone g → E (G ξ (n+1) x) g ≤ E (G ξ n x) (fun k => g (k+1)) := by
      intro g hg
      rw [E_G, E_G]
      linarith [ih (x+1) g hg, ih (x-1) g hg]
    have h2 : E (G ξ (n+1) x) (fun k => E (G ξ (n+1) x) (fun l => f (max k l))) ≤
        E (G ξ n x) (fun k => E (G ξ n x) (fun l => f (max k l + 1))) := by
      refine (hG _ ?_).trans ?_
      · exact fun k k' hk => E_mono (G_fin ξ _ _) fun l => hf (max_le_max_right l hk)
      · refine E_mono (G_fin ξ _ _) fun k =>
          (hG (fun l => f (max (k+1) l)) fun l l' hl => hf (max_le_max_left _ hl)).trans_eq ?_
        simp only [max_add_add_right]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 (ξ x).2.1)
      (mul_le_mul_of_nonneg_left (hG f hf) (sub_nonneg.2 (ξ x).2.2))

lemma e_succ_le (n : ℕ) (x : ℤ) : e ξ (n+1) x ≤ e ξ n x + 1 := by
  refine (dom ξ n x _ Int.cast_mono).trans_eq ?_
  simp only [Int.cast_add, Int.cast_one, E_add (law_fin ξ n x), E_const, e]

lemma G_mean (n : ℕ) (x : ℤ) : E (G ξ n x) (fun k => (k:ℝ)) = (e ξ n (x+1) + e ξ n (x-1)) / 2 := E_G ξ n x _

/-- lower bound through one of the children -/
lemma pair_ge (n : ℕ) (x : ℤ) :
    (3 * e ξ n (x+1) + e ξ n (x-1)) / 4 ≤
      E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) ∧
    (3 * e ξ n (x-1) + e ξ n (x+1)) / 4 ≤
      E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) := by
  have hm := G_mean ξ n x
  set g := E (G ξ n x) (fun k => (k:ℝ))
  have h : E (G ξ n x) (fun k => max (k:ℝ) g) ≤
      E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) := by
    refine E_mono (G_fin ξ n x) fun k => max_le ?_ (E_mono (G_fin ξ n x) fun l => by simp)
    exact (E_const (G ξ n x) _).symm.trans_le (E_mono (G_fin ξ n x) fun l => by simp)
  have h1 : ∀ y, e ξ n y ≤ E (maxLaw ξ n y) (fun k => max (k:ℝ) g) := fun y =>
    E_mono (law_fin ξ n y) fun k => le_max_left _ _
  have h2 : ∀ y, g ≤ E (maxLaw ξ n y) (fun k => max (k:ℝ) g) := fun y =>
    (E_const (maxLaw ξ n y) _).symm.trans_le (E_mono (law_fin ξ n y) fun k => le_max_right _ _)
  rw [E_G ξ n x (fun k => max (k:ℝ) g)] at h
  constructor <;> linarith [h1 (x+1), h1 (x-1), h2 (x+1), h2 (x-1)]

variable {β : ℝ}

lemma grad (hβ : 0 < β) (hξ : ∀ y, β ≤ ξ y) : ∀ n x, |e ξ n (x+1) - e ξ n x| ≤ 2 / β := by
  have hβ1 : β ≤ 1 := (hξ 0).trans (ξ 0).2.2
  have h2 : 1 + (1 - β/2) * (2/β) = 2/β := by field_simp; ring
  have hpos : 0 < 2/β := by positivity
  intro n
  induction n with
  | zero =>
    intro x
    have : 1 ≤ 2/β := (one_le_div hβ).2 (by linarith)
    simpa [e, maxLaw, E_pure] using this
  | succ n ih =>
    intro x
    -- each site compared with its neighbours one generation earlier
    have low : ∀ y, e ξ n (y+1) - (1 - β/2) * (2/β) ≤ e ξ (n+1) y ∧
        e ξ n (y-1) - (1 - β/2) * (2/β) ≤ e ξ (n+1) y := by
      intro y
      have hb0 := (ξ y).2.1
      have hb1 := (ξ y).2.2
      have hb := hξ y
      obtain ⟨p1, p2⟩ := pair_ge ξ n y
      have hs : e ξ (n+1) y = (ξ y : ℝ) * E (G ξ n y) (fun k => E (G ξ n y) (fun l => ((max k l : ℤ) : ℝ)))
        + (1 - (ξ y : ℝ)) * E (G ξ n y) (fun k => (k:ℝ)) := E_succ ξ n y _
      rw [G_mean] at hs
      have q1 := mul_le_mul_of_nonneg_left p1 hb0
      have q2 := mul_le_mul_of_nonneg_left p2 hb0
      have d1 := abs_le.1 (ih y)
      have d2 := abs_le.1 (ih (y-1))
      rw [sub_add_cancel] at d2
      set c := 2/β
      have hc : 0 ≤ (ξ y - β) * c := mul_nonneg (by linarith) hpos.le
      have r1 : 0 ≤ (1 - (ξ y:ℝ)/2) * (2*c - (e ξ n (y+1) - e ξ n (y-1))) :=
        mul_nonneg (by linarith) (by linarith)
      have r2 : 0 ≤ (1 - (ξ y:ℝ)/2) * (2*c + (e ξ n (y+1) - e ξ n (y-1))) :=
        mul_nonneg (by linarith) (by linarith)
      constructor <;> nlinarith
    have u1 := e_succ_le ξ n (x+1)
    have u2 := e_succ_le ξ n x
    have l1 := (low x).1
    have l2 := (low (x+1)).2
    rw [add_sub_cancel_right] at l2
    rw [abs_le]
    constructor <;> linarith

lemma spread (hβ : 0 < β) (hξ : ∀ y, β ≤ ξ y) (n : ℕ) (x : ℤ) :
    E (G ξ n x) (fun k => E (G ξ n x) (fun l => |(k:ℝ) - l|)) ≤ 2 * (1 + 2/β) / β := by
  set g := E (G ξ n x) (fun k => (k:ℝ)) with hg
  set D := E (G ξ n x) (fun k => E (G ξ n x) (fun l => |(k:ℝ) - l|)) with hD
  have hF := G_fin ξ n x
  have hD0 : 0 ≤ D := integral_nonneg fun k => integral_nonneg fun l => abs_nonneg _
  have hmax : E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ))) = g + D / 2 := by
    have h1 : ∀ k l : ℤ, ((max k l : ℤ) : ℝ) = 1/2 * ((k:ℝ) + l + |(k:ℝ) - l|) := fun k l => by
      rw [Int.cast_max]
      rcases le_total (k:ℝ) l with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg] <;> ring
    simp only [h1, E_mul, E_add hF, E_const, ← hg, ← hD]; ring
  have hs : e ξ (n+1) x = (ξ x : ℝ) * E (G ξ n x) (fun k => E (G ξ n x) (fun l => ((max k l : ℤ) : ℝ)))
        + (1 - (ξ x : ℝ)) * E (G ξ n x) (fun k => (k:ℝ)) := E_succ ξ n x _
  rw [hmax, ← hg] at hs
  have hgm : g = (e ξ n (x+1) + e ξ n (x-1)) / 2 := G_mean ξ n x
  have d1 := abs_le.1 (grad ξ hβ hξ n x)
  have d2 := abs_le.1 (grad ξ hβ hξ n (x-1))
  rw [sub_add_cancel] at d2
  have u := e_succ_le ξ n x
  have hb := mul_le_mul_of_nonneg_right (hξ x) hD0
  rw [le_div_iff₀ hβ]
  nlinarith

lemma dev (hβ : 0 < β) (hξ : ∀ y, β ≤ ξ y) (n : ℕ) (x : ℤ) :
    E (maxLaw ξ n x) (fun k => |(k:ℝ) - e ξ n x|) ≤ 8 * (1 + 2/β) / β := by
  cases n with
  | zero =>
    simp only [e, maxLaw, E_pure, sub_self, abs_zero]; positivity
  | succ n =>
    have hF := G_fin ξ n x
    have hL := law_fin ξ (n+1) x
    have hsp := spread ξ hβ hξ n x
    set D := E (G ξ n x) (fun k => E (G ξ n x) (fun l => |(k:ℝ) - l|))
    set g := E (G ξ n x) (fun k => (k:ℝ))
    have hb0 := (ξ x).2.1
    have hb1 := (ξ x).2.2
    have a1 : E (G ξ n x) (fun k => |(k:ℝ) - g|) ≤ D := by
      refine E_mono hF fun k => le_of_eq_of_le ?_ (E_abs _ _)
      rw [E_sub hF, E_const]
    have a0 : 0 ≤ E (G ξ n x) (fun k => |(k:ℝ) - g|) := integral_nonneg fun l => abs_nonneg _
    have a2 : E (G ξ n x) (fun k => E (G ξ n x) (fun l => |((max k l : ℤ):ℝ) - g|)) ≤ 2 * D := by
      have : ∀ k : ℤ, E (G ξ n x) (fun l => |((max k l : ℤ):ℝ) - g|) ≤
          |(k:ℝ) - g| + E (G ξ n x) (fun k => |(k:ℝ) - g|) := by
        intro k
        have hc := E_add hF (fun _ => |(k:ℝ) - g|) (fun l => |(l:ℝ) - g|)
        rw [E_const] at hc
        rw [← hc]
        refine E_mono hF fun l => ?_
        rcases max_choice k l with h | h <;> simp [h]
      refine (E_mono hF this).trans ?_
      rw [E_add hF, E_const]
      linarith
    have a3 : E (maxLaw ξ (n+1) x) (fun k => |(k:ℝ) - g|) ≤ 2 * D := by
      rw [E_succ]
      nlinarith
    have a4 : |g - e ξ (n+1) x| ≤ 2 * D := by
      have : g - e ξ (n+1) x = E (maxLaw ξ (n+1) x) (fun l => g - l) := by
        rw [E_sub hL, E_const]; rfl
      rw [this]
      refine (E_abs _ _).trans ?_
      simpa only [abs_sub_comm] using a3
    refine (E_mono hL fun k => abs_sub_le (k:ℝ) g _).trans ?_
    rw [E_add hL, E_const]
    linarith [show 8 * (1 + 2/β) / β = 4 * (2 * (1 + 2/β) / β) by ring]

lemma tail (μ : Measure ℤ) [IsProbabilityMeasure μ] (d : ℤ → ℝ) (h0 : ∀ k, 0 ≤ d k) (hi : Integrable d μ)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hd : ∫ k, d k ∂μ ≤ C) :
    μ {k : ℤ | C/ε < d k} ≤ ENNReal.ofReal ε := by
  have h := (mul_meas_ge_le_integral_of_nonneg (.of_forall h0) hi (C/ε)).trans hd
  refine (measure_mono (t := {k | C/ε ≤ d k}) fun k (hk : C/ε < d k) => hk.le).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    (le_of_mul_le_mul_left (h.trans_eq (div_mul_cancel₀ C hε.ne').symm) (div_pos hC hε))

end BrwTight

open MeasureTheory BrwTight OMA.S_arxiv_2010_03340_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_03340_c2.main := by
  intro β hβ
  have hC : 0 < 8 * (1 + 2/β) / β := by positivity
  refine ⟨⟨8 * (1 + 2/β) / β, fun ξ hξ n x => ⟨integ _ (law_fin ξ n x) _, dev ξ hβ hξ n x⟩⟩, ?_⟩
  intro ε hε
  set C := 8 * (1 + 2/β) / β
  have key : ∀ ξ : ℤ → unitInterval, (∀ y, β ≤ ξ y) → ∀ (n : ℕ) (x : ℤ),
      (maxLaw ξ n x).toMeasure {k : ℤ | C/ε < |(k : ℝ) - meanMax ξ n x|} ≤ ENNReal.ofReal ε :=
    fun ξ hξ n x => tail _ _ (fun k => abs_nonneg _) (integ _ (law_fin ξ n x) _) hC hε (dev ξ hβ hξ n x)
  refine ⟨C/ε, key, ?_⟩
  intro Ω _ P _ ξ _ hξ n x
  exact (lintegral_mono_ae (hξ.mono fun ω hω => key (ξ ω) hω n x)).trans_eq (by simp)
