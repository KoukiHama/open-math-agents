import OMAStatements.S_mo_331319_c2

open OMA.S_mo_331319_c2
open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_331319_c2.main := by
  intro p n hp hn
  classical
  have hn0 : 0 < n := by omega
  letI : NeZero n := ⟨by omega⟩
  let q : Padic p := p
  have hq : q ≠ 0 := by
    change (p : Padic p) ≠ 0
    exact_mod_cast hp.out.ne_zero
  have hnorm : ‖q‖ < 1 := by
    change ‖(p : Padic p)‖ < 1
    rw [Padic.norm_p]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    simpa [one_div] using inv_lt_one_of_one_lt₀ hp1
  have hnounit (z : PadicInt p) : q * (z : Padic p) ≠ 1 := by
    intro he
    have hz : ‖(z : Padic p)‖ ≤ 1 := z.property
    have h := mul_le_mul_of_nonneg_left hz (norm_nonneg q)
    rw [← norm_mul, he, norm_one, mul_one] at h
    linarith
  let c (i j : Fin n) : Padic p := if j < i then q else 1
  let e (i j : Fin n) : Fin n → Padic p := Pi.single j (c i j)
  let A (i : Fin n) := Submodule.span (PadicInt p) (Set.range (e i))
  have he (i j : Fin n) : e i j ∈ A i := Submodule.subset_span ⟨j, rfl⟩
  have hmem (i : Fin n) (x : Fin n → Padic p) :
      x ∈ A i ↔ ∀ j, ∃ z : PadicInt p, x j = c i j * (z : Padic p) := by
    constructor
    · intro hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        intro j
        by_cases hj : j = k
        · subst j
          exact ⟨1, by simp [e]⟩
        · exact ⟨0, by simp [e, Pi.single_eq_of_ne hj]⟩
      | zero => exact fun j => ⟨0, by simp⟩
      | add x y hx hy ihx ihy =>
        intro j
        obtain ⟨u, hu⟩ := ihx j
        obtain ⟨v, hv⟩ := ihy j
        exact ⟨u + v, by simp [hu, hv, mul_add]⟩
      | smul a x hx ih =>
        intro j
        obtain ⟨z, hz⟩ := ih j
        refine ⟨a * z, ?_⟩
        change (a : Padic p) * x j = c i j * (↑(a * z) : Padic p)
        push_cast
        rw [hz]
        ring
    · intro hx
      choose z hz using hx
      have hs : (∑ j, z j • e i j) = x := by
        ext k
        simp [e, Finset.sum_apply, Pi.single_apply, hz, mul_comm, Algebra.smul_def]
      rw [← hs]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (he i j)
  let L (i : Fin n) : Lattice p n := ⟨A i, by
    refine ⟨Submodule.fg_span (Set.finite_range _), top_unique ?_⟩
    intro x _
    have hne (j : Fin n) : c i j ≠ 0 := by
      dsimp [c]
      split <;> simp_all
    have hs : (∑ j, (x j / c i j) • e i j) = x := by
      ext k
      simp [e, Finset.sum_apply, Pi.single_apply, hne]
    rw [← hs]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (he i j))⟩
  have hanti : StrictAnti (fun i => (L i).val) := by
    intro i j hij
    apply lt_of_le_not_ge
    · intro x hx
      apply (hmem i x).2
      intro k
      obtain ⟨z, hz⟩ := (hmem j x).1 hx k
      by_cases hki : k < i
      · exact ⟨z, by simpa [c, hki, lt_trans hki hij] using hz⟩
      · have hy : ‖x k‖ ≤ 1 := by
          rw [hz, norm_mul]
          have hz' : ‖(z : Padic p)‖ ≤ 1 := z.property
          have hc : ‖c j k‖ ≤ 1 := by
            dsimp [c]
            split <;> simp [hnorm.le]
          exact mul_le_one₀ hc (norm_nonneg _) hz'
        exact ⟨⟨x k, hy⟩, by simp [c, hki]⟩
    · intro h
      obtain ⟨z, hz⟩ := (hmem j (e i i)).1 (h (he i i)) i
      simp [e, c, hij] at hz
      exact hnounit z hz.symm
  let t : Fin n := Fin.rev ⟨0, hn0⟩
  have htop (i : Fin n) : c i t = 1 := by
    have h : ¬ t < i := by
      intro hi
      change n - 1 - 0 < i.val at hi
      omega
    simp [c, h]
  have hpstrict :
      q • ((L ⟨0, hn0⟩).val : Set (Fin n → Padic p)) ⊂
        ((L t).val : Set (Fin n → Padic p)) := by
    apply lt_of_le_not_ge
    · rintro x ⟨y, hy, rfl⟩
      apply (hmem t _).2
      intro j
      obtain ⟨z, hz⟩ := (hmem ⟨0, hn0⟩ y).1 hy j
      have h0 : ¬ j < (⟨0, hn0⟩ : Fin n) := by simp [Fin.lt_def]
      simp [c, h0] at hz
      by_cases hj : j < t
      · exact ⟨z, by simp [c, hj, hz]⟩
      · have hqz : ‖q * (z : Padic p)‖ ≤ 1 := by
          rw [norm_mul]
          exact mul_le_one₀ hnorm.le (norm_nonneg _) z.property
        exact ⟨⟨_, hqz⟩, by simp [c, hj, hz]⟩
    · intro h
      obtain ⟨y, hy, heq⟩ := h (he t t)
      obtain ⟨z, hz⟩ := (hmem ⟨0, hn0⟩ y).1 hy t
      have h0 : ¬ t < (⟨0, hn0⟩ : Fin n) := by simp [Fin.lt_def]
      apply hnounit z
      simpa [e, htop, c, h0, hz] using congrFun heq t
  have hhom : Equivalence (Homothetic (p := p) (n := n)) := by
    constructor
    · intro a
      exact ⟨1, one_ne_zero, one_smul _ _⟩
    · rintro a b ⟨u, hu, hab⟩
      refine ⟨u⁻¹, inv_ne_zero hu, ?_⟩
      rw [← hab, smul_smul, inv_mul_cancel₀ hu, one_smul]
    · rintro a b d ⟨u, hu, hab⟩ ⟨v, hv, hbd⟩
      exact ⟨v * u, mul_ne_zero hv hu, by rw [← smul_smul, hab, hbd]⟩
  have hinj : Function.Injective (fun i => vertexOf (L i)) := by
    intro i j hij
    letI : Setoid (Lattice p n) := ⟨Homothetic, hhom⟩
    have hh : Homothetic (L i) (L j) :=
      @Quotient.exact _ _ _ _ hij
    obtain ⟨u, hu, heq⟩ := hh
    have hle (a b : Fin n) (v : Padic p)
        (hv : v • ((L a).val : Set (Fin n → Padic p)) =
          ((L b).val : Set (Fin n → Padic p))) : A b ≤ A a := by
      have hvm : v • e a t ∈ A b := by
        change v • e a t ∈ ((L b).val : Set (Fin n → Padic p))
        rw [← hv]
        exact ⟨e a t, he a t, rfl⟩
      obtain ⟨z, hz⟩ := (hmem b _).1 hvm t
      have hvz : v = (z : Padic p) := by simpa [e, htop] using hz
      intro x hx
      change x ∈ ((L b).val : Set (Fin n → Padic p)) at hx
      rw [← hv] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [hvz]
      exact Submodule.smul_mem _ z hy
    exact hanti.injective (le_antisymm
      (hle j i u⁻¹ (by rw [← heq, smul_smul, inv_mul_cancel₀ hu, one_smul]))
      (hle i j u heq))
  refine ⟨⟨⟨_, ⟨hn0, L, hanti, hpstrict, rfl⟩⟩, hinj⟩, ?_⟩
  intro s hs m
  let shift (i : Fin (m + 1)) : Fin n := ⟨i.val % n, Nat.mod_lt _ hn0⟩
  let f (i : Fin (m + 1)) (j : Fin n) := s.val (j + shift i)
  have hr (i : Fin (m + 1)) : Set.range (f i) = Set.range s.val := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨j + shift i, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j - shift i, by simp [f]⟩
  let g (i : Fin (m + 1)) : OrientedChamber p n := ⟨f i, (hr i).symm ▸ s.property⟩
  have hch (i : Fin (m + 1)) : underlyingChamber (g i) = underlyingChamber s :=
    Subtype.ext (hr i)
  refine ⟨g, Subtype.ext (funext fun j => ?_), ?_, hch, ?_⟩
  · change s.val (j + shift 0) = s.val j
    have h0 : shift 0 = 0 := by ext <;> simp [shift]
    simp [h0]
  · intro i
    have hshift : shift i.succ = shift i.castSucc + 1 := by
      apply Fin.ext
      simp [shift, Fin.val_add, Nat.add_mod, Nat.mod_eq_of_lt (show 1 < n by omega)]
    have hstep (j : Fin n) (hj : j.val + 1 < n) :
        (g i.succ).val j = (g i.castSucc).val ⟨j.val + 1, hj⟩ := by
      change s.val (j + shift i.succ) = s.val (⟨j.val + 1, hj⟩ + shift i.castSucc)
      have hj' : (⟨j.val + 1, hj⟩ : Fin n) = j + 1 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt (show 1 < n by omega)]
      rw [hshift, hj']
      congr 1
      abel
    refine ⟨hstep, ?_⟩
    intro h
    have hx := congrArg (fun w : OrientedChamber p n => w.val 0) h
    change s.val (0 + shift i.castSucc) = s.val (0 + shift i.succ) at hx
    have hy := hs hx
    have hz : shift i.castSucc = shift i.castSucc + 1 := by simpa [hshift] using hy
    have : (0 : Fin n) = 1 := by
      have hz' := congrArg (fun x : Fin n => x - shift i.castSucc) hz
      simpa [add_comm (shift i.castSucc)] using hz'
    have hv := congrArg Fin.val this
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at hv
  · rw [hch, hch, SimpleGraph.dist_self]
