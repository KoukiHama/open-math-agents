import OMAStatements.S_arxiv_2306_01537_c2
import Mathlib

namespace KentC2306

open OMA.S_arxiv_2306_01537_c2

def Adj (p q : ℤ × ℤ) : Prop := |p.1 - q.1| + |p.2 - q.2| = 1

/-- Reflection of the part of the walk after its last visit to the extreme level. -/
lemma unfold (T : ℕ) (L : ℤ × ℤ → ℤ) (R : ℤ → ℤ × ℤ → ℤ × ℤ)
    (hinv : ∀ M p, R M (R M p) = p) (hL : ∀ M p, L (R M p) = 2 * M - L p)
    (hadj : ∀ M p q, Adj p q → Adj (R M p) (R M q)) (hfix : ∀ M p, L p = M → R M p = p)
    (h0 : L 0 = 0) (ω : Fin (T + 1) → ℤ × ℤ) (hω : ω ∈ SAW T) :
    ∃ ω' ∈ SAW T, ∃ M : ℤ, 0 ≤ M ∧ M ≤ L (ω' (Fin.last T)) ∧ (∀ i, L (ω i) ≤ M) ∧
      ω = fun i => if L (ω' i) ≤ M then ω' i else R M (ω' i) := by
  obtain ⟨hz, hs, hi⟩ := hω
  obtain ⟨σ, -, hσ⟩ := Finset.exists_max_image Finset.univ (fun i => L (ω i)) ⟨0, Finset.mem_univ _⟩
  obtain ⟨τ, hτm, hτ⟩ := Finset.exists_max_image
    (Finset.univ.filter fun i => L (ω i) = L (ω σ)) id ⟨σ, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id, true_implies] at hτm hτ hσ
  set M := L (ω σ) with hM
  have hlt : ∀ i, τ < i → L (ω i) < M := fun i h =>
    lt_of_le_of_ne (hσ i) fun he => absurd (hτ i he) (not_le.2 h)
  have hR : ∀ i, τ < i → M < L (R M (ω i)) := fun i h => by rw [hL]; have := hlt i h; omega
  have hM0 : 0 ≤ M := by have := hσ 0; rw [hz, h0] at this; exact this
  refine ⟨fun i => if i ≤ τ then ω i else R M (ω i), ⟨?_, ?_, ?_⟩, M, hM0, ?_, hσ, ?_⟩
  · simp [hz]
  · intro i
    change Adj _ _
    have hi' : Adj (ω i.castSucc) (ω i.succ) := hs i
    by_cases h1 : i.succ ≤ τ
    · have h2 : i.castSucc ≤ τ := le_trans (Fin.castSucc_lt_succ).le h1
      simpa [h1, h2] using hi'
    · by_cases h2 : i.castSucc ≤ τ
      · have h3 : i.castSucc = τ := le_antisymm h2 (by
          rw [not_le] at h1
          exact Fin.le_castSucc_iff.2 h1)
        have h4 : R M (ω i.castSucc) = ω i.castSucc := hfix _ _ (by rw [h3, hτm])
        simp only [h1, h2, if_true, if_false]
        rw [← h4]
        exact hadj _ _ _ hi'
      · simp only [h1, h2, if_false]
        exact hadj _ _ _ hi'
  · intro i j hij
    dsimp only at hij
    split_ifs at hij with h1 h2 h2
    · exact hi hij
    · have := hR j (not_le.1 h2); rw [← hij] at this; exact absurd (hσ i) (not_le.2 this)
    · have := hR i (not_le.1 h1); rw [hij] at this; exact absurd (hσ j) (not_le.2 this)
    · exact hi (by rw [← hinv M (ω i), hij, hinv])
  · dsimp only
    split_ifs with h
    · have : τ = Fin.last T := le_antisymm (Fin.le_last _) h
      rw [← this, hτm]
    · exact (hR _ (not_le.1 h)).le
  · funext i
    dsimp only
    by_cases h : i ≤ τ
    · simp [h, hσ i]
    · have := hR i (not_le.1 h)
      simp [h, not_le.2 this, hinv]

noncomputable def G (X : ℤ) : ℤ := ∑ m ∈ Finset.Icc 0 X, m

lemma G_neg (X : ℤ) (h : X < 0) : G X = 0 := by simp [G, h]

lemma G_nat (n : ℕ) : 2 * G n = n * (n + 1) := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    have : Finset.Icc (0 : ℤ) ((n + 1 : ℕ) : ℤ) = insert ((n : ℤ) + 1) (Finset.Icc 0 (n : ℤ)) := by
      ext x; simp; omega
    unfold G at ih ⊢
    rw [this, Finset.sum_insert (by simp), mul_add, ih]
    push_cast; ring

lemma G_add (X : ℤ) : G X + G (-X) ≤ X ^ 2 := by
  have key : ∀ n : ℕ, G n + G (-n) ≤ (n : ℤ) ^ 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [G]
    · rw [G_neg (-n) (by omega)]
      have := G_nat n
      have h1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
      nlinarith
  obtain ⟨n, rfl | rfl⟩ := X.eq_nat_or_neg
  · exact key n
  · have := key n
    rw [neg_neg, neg_sq]; linarith

lemma key (T : ℕ) (F : Finset (Fin (T + 1) → ℤ × ℤ)) (hF : ∀ ω, ω ∈ F ↔ ω ∈ SAW T)
    (L : ℤ × ℤ → ℤ) (R : ℤ → ℤ × ℤ → ℤ × ℤ)
    (hinv : ∀ M p, R M (R M p) = p) (hL : ∀ M p, L (R M p) = 2 * M - L p)
    (hadj : ∀ M p q, Adj p q → Adj (R M p) (R M q)) (hfix : ∀ M p, L p = M → R M p = p)
    (h0 : L 0 = 0) :
    ∃ m : (Fin (T + 1) → ℤ × ℤ) → ℤ, (∀ ω ∈ F, ∀ i, L (ω i) ≤ m ω) ∧
      ∑ ω ∈ F, m ω ≤ ∑ ω ∈ F, G (L (ω (Fin.last T))) := by
  have H := unfold T L R hinv hL hadj hfix h0
  choose! Φ hΦ m hm0 hmle hmax hrec using H
  refine ⟨m, fun ω hω => hmax ω ((hF ω).1 hω), ?_⟩
  unfold G
  rw [Finset.sum_sigma' F (fun ω => Finset.Icc 0 (L (ω (Fin.last T)))) (fun _ x => x)]
  have hinj : Set.InjOn (fun ω => (⟨Φ ω, m ω⟩ : (_ : Fin (T + 1) → ℤ × ℤ) × ℤ)) F := by
    intro a ha b hb hab
    simp only [Sigma.mk.injEq, heq_eq_eq] at hab
    rw [hrec a ((hF a).1 ha), hrec b ((hF b).1 hb), hab.1, hab.2]
  rw [← Finset.sum_image (f := fun x : (_ : Fin (T + 1) → ℤ × ℤ) × ℤ => x.2) hinj]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hx
    have hω' := (hF ω).1 hω
    simp [hF, hΦ ω hω', hm0 ω hω', hmle ω hω']
  · intro x hx _
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hx
    exact hx.2.1

lemma norm_le (T : ℕ) (ω : Fin (T + 1) → ℤ × ℤ) (hω : ω ∈ SAW T) (i : Fin (T + 1)) :
    |(ω i).1| + |(ω i).2| ≤ (i : ℕ) := by
  induction i using Fin.induction with
  | zero => simp [hω.1]
  | succ i ih =>
    have h := hω.2.1 i
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    have h1 := abs_sub_abs_le_abs_sub (ω i.succ).1 (ω i.castSucc).1
    have h2 := abs_sub_abs_le_abs_sub (ω i.succ).2 (ω i.castSucc).2
    rw [abs_sub_comm] at h1 h2
    push_cast
    linarith

lemma finite_SAW (T : ℕ) : (SAW T).Finite := by
  refine (Set.Finite.pi' (t := fun _ : Fin (T + 1) => Set.Icc ((-T : ℤ), (-T : ℤ)) ((T : ℤ), (T : ℤ)))
    fun _ => Set.finite_Icc _ _).subset ?_
  intro ω hω i
  have h := norm_le T ω hω i
  have hi : ((i : ℕ) : ℤ) ≤ T := by exact_mod_cast Nat.lt_succ_iff.1 i.2
  have h1 := abs_nonneg (ω i).1
  have h2 := abs_nonneg (ω i).2
  have h3 := abs_le.1 (show |(ω i).1| ≤ T by linarith)
  have h4 := abs_le.1 (show |(ω i).2| ≤ T by linarith)
  exact ⟨⟨h3.1, h4.1⟩, ⟨h3.2, h4.2⟩⟩

lemma nonempty_SAW (T : ℕ) : (SAW T).Nonempty := by
  refine ⟨fun i => ((i : ℕ), 0), ?_, ?_, ?_⟩
  · simp
  · intro i; simp
  · intro i j h
    simpa [Fin.ext_iff] using h

lemma box (T : ℕ) (ω : Fin (T + 1) → ℤ × ℤ) (hω : ω ∈ SAW T) (a b c d : ℤ)
    (ha : ∀ i, (ω i).1 ≤ a) (hb : ∀ i, -(ω i).1 ≤ b) (hc : ∀ i, (ω i).2 ≤ c) (hd : ∀ i, -(ω i).2 ≤ d) :
    2 * Real.sqrt (T + 1) - 2 ≤ ((a + b + c + d : ℤ) : ℝ) := by
  have h0 := hω.1
  have ha0 := ha 0
  have hb0 := hb 0
  have hc0 := hc 0
  have hd0 := hd 0
  simp only [h0, Prod.fst_zero, Prod.snd_zero, neg_zero] at ha0 hb0 hc0 hd0
  have hcard : (Finset.univ.image ω).card ≤ (Finset.Icc (-b) a ×ˢ Finset.Icc (-d) c).card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp
    have := ha i; have := hb i; have := hc i; have := hd i
    simp only [Finset.mem_product, Finset.mem_Icc]
    omega
  rw [Finset.card_image_of_injective _ hω.2.2, Finset.card_product, Int.card_Icc, Int.card_Icc] at hcard
  have h1 : ((T : ℤ) + 1) ≤ (a + b + 1) * (c + d + 1) := by
    have : ((Fintype.card (Fin (T + 1)) : ℕ) : ℤ) ≤ (((a + 1 - -b).toNat * (c + 1 - -d).toNat : ℕ) : ℤ) := by
      exact_mod_cast hcard
    rw [Fintype.card_fin, Nat.cast_mul, Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
    push_cast at this
    nlinarith
  have h2 : ((T : ℝ) + 1) ≤ ((a : ℝ) + b + 1) * (c + d + 1) := by exact_mod_cast h1
  have h3 : (0 : ℝ) ≤ (a : ℝ) + b + c + d := by exact_mod_cast (by omega : (0 : ℤ) ≤ a + b + c + d)
  have h4 : Real.sqrt (T + 1) ≤ ((a : ℝ) + b + c + d + 2) / 2 := by
    apply Real.sqrt_le_iff.2
    constructor
    · linarith
    · nlinarith [sq_nonneg (((a : ℝ) + b) - (c + d))]
  push_cast
  linarith

lemma lower_sum (T : ℕ) (F : Finset (Fin (T + 1) → ℤ × ℤ)) (hF : ∀ ω, ω ∈ F ↔ ω ∈ SAW T) :
    F.card * (2 * Real.sqrt (T + 1) - 2) ≤
      ∑ ω ∈ F, (((ω (Fin.last T)).1 : ℝ) ^ 2 + ((ω (Fin.last T)).2 : ℝ) ^ 2) := by
  obtain ⟨a, ha, ha'⟩ := key T F hF (fun p => p.1) (fun M p => (2 * M - p.1, p.2))
    (by intro M p; ext <;> simp) (by intro M p; rfl)
    (by
      intro M p q h
      unfold Adj at h ⊢
      dsimp only
      rw [← h, ← abs_neg (p.1 - q.1)]; congr 2; ring)
    (by intro M p h; ext <;> simp <;> omega) rfl
  obtain ⟨b, hb, hb'⟩ := key T F hF (fun p => -p.1) (fun M p => (-2 * M - p.1, p.2))
    (by intro M p; ext <;> simp) (by intro M p; dsimp only; ring)
    (by
      intro M p q h
      unfold Adj at h ⊢
      dsimp only
      rw [← h, ← abs_neg (p.1 - q.1)]; congr 2; ring)
    (by intro M p h; ext <;> simp <;> omega) rfl
  obtain ⟨c, hc, hc'⟩ := key T F hF (fun p => p.2) (fun M p => (p.1, 2 * M - p.2))
    (by intro M p; ext <;> simp) (by intro M p; rfl)
    (by
      intro M p q h
      unfold Adj at h ⊢
      dsimp only
      rw [← h, ← abs_neg (p.2 - q.2)]; congr 2; ring)
    (by intro M p h; ext <;> simp <;> omega) rfl
  obtain ⟨d, hd, hd'⟩ := key T F hF (fun p => -p.2) (fun M p => (p.1, -2 * M - p.2))
    (by intro M p; ext <;> simp) (by intro M p; dsimp only; ring)
    (by
      intro M p q h
      unfold Adj at h ⊢
      dsimp only
      rw [← h, ← abs_neg (p.2 - q.2)]; congr 2; ring)
    (by intro M p h; ext <;> simp <;> omega) rfl
  have h1 : ∑ ω ∈ F, (a ω + b ω + c ω + d ω) ≤
      ∑ ω ∈ F, ((ω (Fin.last T)).1 ^ 2 + (ω (Fin.last T)).2 ^ 2) := by
    have h2 : ∑ ω ∈ F, (a ω + b ω + c ω + d ω) ≤ ∑ ω ∈ F, ((G (ω (Fin.last T)).1 +
        G (-(ω (Fin.last T)).1)) + (G (ω (Fin.last T)).2 + G (-(ω (Fin.last T)).2))) := by
      simp only [Finset.sum_add_distrib] at *
      linarith
    exact h2.trans (Finset.sum_le_sum fun ω _ => add_le_add (G_add _) (G_add _))
  calc F.card * (2 * Real.sqrt (T + 1) - 2) = ∑ ω ∈ F, (2 * Real.sqrt (T + 1) - 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ F, ((a ω + b ω + c ω + d ω : ℤ) : ℝ) := Finset.sum_le_sum fun ω hω =>
        box T ω ((hF ω).1 hω) _ _ _ _ (ha ω hω) (hb ω hω) (hc ω hω) (hd ω hω)
    _ ≤ _ := by exact_mod_cast h1

lemma bounds (T : ℕ) : 2 * Real.sqrt (T + 1) - 2 ≤ meanSq T ∧ meanSq T ≤ (T : ℝ) ^ 2 := by
  have hfin := finite_SAW T
  have hF : ∀ ω, ω ∈ hfin.toFinset ↔ ω ∈ SAW T := fun ω => hfin.mem_toFinset
  have hpos : (0 : ℝ) < hfin.toFinset.card := by
    exact_mod_cast Finset.card_pos.2 ((Set.Finite.toFinset_nonempty hfin).2 (nonempty_SAW T))
  unfold meanSq
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin, Set.ncard_eq_toFinset_card _ hfin]
  constructor
  · rw [le_div_iff₀ hpos, mul_comm]
    exact lower_sum T _ hF
  · rw [div_le_iff₀ hpos, mul_comm]
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun ω hω => ?_
    have h := norm_le T ω ((hF ω).1 hω) (Fin.last T)
    have h1 := abs_nonneg (ω (Fin.last T)).1
    have h2 := abs_nonneg (ω (Fin.last T)).2
    have h3 : (ω (Fin.last T)).1 ^ 2 + (ω (Fin.last T)).2 ^ 2 ≤ (T : ℤ) ^ 2 := by
      rw [← sq_abs (ω (Fin.last T)).1, ← sq_abs (ω (Fin.last T)).2]
      simp only [Fin.val_last] at h
      nlinarith
    exact_mod_cast h3

end KentC2306

open OMA.S_arxiv_2306_01537_c2 KentC2306 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2306_01537_c2.main := by
  refine ⟨fun T => ⟨finite_SAW T, nonempty_SAW T, bounds T⟩, fun ν h => ?_⟩
  have hev : ∀ᶠ T : ℕ in atTop, 1 / 2 ≤ Real.log (meanSq T) / Real.log T ∧
      Real.log (meanSq T) / Real.log T ≤ 2 := by
    filter_upwards [eventually_ge_atTop 4] with T hT
    have hT' : (4 : ℝ) ≤ T := by exact_mod_cast hT
    have hlog : 0 < Real.log T := Real.log_pos (by linarith)
    obtain ⟨h1, h2⟩ := bounds T
    have h3 : (2 : ℝ) ≤ Real.sqrt T := Real.le_sqrt_of_sq_le (by linarith)
    have h4 : Real.sqrt T ≤ Real.sqrt (T + 1) := Real.sqrt_le_sqrt (by linarith)
    have h5 : Real.sqrt T ≤ meanSq T := by linarith
    have h6 : 0 < meanSq T := by linarith
    constructor
    · rw [le_div_iff₀ hlog]
      have := Real.log_le_log (by linarith) h5
      rw [Real.log_sqrt (by linarith)] at this
      linarith
    · rw [div_le_iff₀ hlog]
      have := Real.log_le_log h6 h2
      rw [Real.log_pow] at this
      exact_mod_cast this
  have h1 := ge_of_tendsto h (hev.mono fun _ h => h.1)
  have h2 := le_of_tendsto h (hev.mono fun _ h => h.2)
  constructor <;> linarith
