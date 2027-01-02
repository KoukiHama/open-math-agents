import OMAStatements.S_oeis_a358267

/-!
A proof of the permutation conjecture for A358267.
The free-step strategy is inspired by N. J. A. Sloane's proof for the
related but distinct greedy sequence https://oeis.org/A280866.
-/

namespace A358267Proof
open OMA.S_oeis_a358267

/-- The terms with offset 0. -/
noncomputable def f : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n+2 => next (hist n)

lemma hist_eq : ∀ n, hist n = ((List.range (n+2)).map f).reverse
  | 0 => rfl
  | n+1 => by
    rw [List.range_succ, List.map_append, List.reverse_append, ← hist_eq n]
    rfl

lemma hist_shape (n : ℕ) : hist n = f (n+1) :: f n :: ((List.range n).map f).reverse := by
  simp [hist_eq, List.range_succ]

lemma lm_spec (L : List ℕ) (k : ℕ) (hk : 0 < k) : 0 < lm L k ∧ k ∣ lm L k ∧ lm L k ∉ L :=
  Nat.sInf_mem (s := {m | 0 < m ∧ k ∣ m ∧ m ∉ L})
    ⟨k * (L.sum + 1), by positivity, dvd_mul_right _ _, fun h => by
      have := List.le_sum_of_mem h
      have := Nat.le_mul_of_pos_left (L.sum + 1) hk
      omega⟩

lemma lm_eq {L : List ℕ} {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (hkm : k ∣ m) (hnew : m ∉ L)
    (h : m ∣ lm L k) : lm L k = m :=
  le_antisymm (Nat.sInf_le ⟨hm, hkm, hnew⟩) (Nat.le_of_dvd (lm_spec L k hk).1 h)

lemma unused_eq (L : List ℕ) : unused L = lm L 1 := by simp [unused, lm]

lemma next_hist (n : ℕ) : ∃ k, 0 < k ∧ k ∣ ∏ p ∈ (f (n+1)).primeFactors, p ∧
    next (hist n) = lm (hist n) k := by
  rw [hist_shape]
  simp only [next]
  split
  · exact ⟨_, Finset.prod_pos fun _ => Nat.pos_of_mem_primeFactors, dvd_rfl, rfl⟩
  split
  · exact ⟨1, one_pos, one_dvd _, unused_eq _⟩
  rename_i h
  obtain ⟨p, hp, e⟩ := Nat.sInf_mem (Set.Nonempty.image _ (Finset.nonempty_iff_ne_empty.mpr h))
  have hp' := (Finset.mem_filter.mp hp).1
  exact ⟨p, Nat.pos_of_mem_primeFactors hp', Finset.dvd_prod_of_mem _ hp', e.symm⟩

lemma hist_pos_nodup (n : ℕ) : (∀ x ∈ hist n, 0 < x) ∧ (hist n).Nodup := by
  induction n with
  | zero => simp [hist]
  | succ n ih =>
    obtain ⟨k, hk, -, e⟩ := next_hist n
    have h := lm_spec (hist n) k hk
    rw [← e] at h
    exact ⟨List.forall_mem_cons.mpr ⟨h.1, ih.1⟩, List.nodup_cons.mpr ⟨h.2.2, ih.2⟩⟩

lemma f_injective : Function.Injective f := fun i j h => by
  have := (hist_pos_nodup (i+j)).2
  rw [hist_eq, List.nodup_reverse] at this
  exact List.inj_on_of_nodup_map this (List.mem_range.mpr (by omega)) (List.mem_range.mpr (by omega)) h

lemma new_prime (N : ℕ) : ∃ p j, N ≤ j ∧ p.Prime ∧ p ∣ next (hist j) ∧ ∀ z ∈ hist j, ¬p ∣ z := by
  by_contra! h
  have hR : 0 < (hist N).prod := List.prod_pos (hist_pos_nodup N).1
  have key : ∀ j ≥ N, ∀ z ∈ hist j, ∀ p, p.Prime → p ∣ z → p ∣ (hist N).prod := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun z hz _ _ hd => hd.trans (List.dvd_prod hz)
    | succ j hj ih =>
      refine List.forall_mem_cons.mpr ⟨fun p hp hd => ?_, ih⟩
      obtain ⟨z, hz, hpz⟩ := h p j hj hp hd
      exact ih z hz p hp hpz
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes ((hist N).prod + 1)
  obtain ⟨_, ⟨n, rfl⟩, hlt⟩ := (Set.infinite_range_of_injective
    (f_injective.comp (add_left_injective (N+2)))).exists_gt (q * (hist N).prod)
  have hn : N ≤ n + N := Nat.le_add_left _ _
  obtain ⟨k, hk, hkx, e⟩ := next_hist (n+N)
  have hkR := hkx.trans <| Finset.prod_primes_dvd _
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime)
    fun p hp => key _ hn _ (by simp [hist_shape]) p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  refine not_le_of_gt hlt ((e.trans_le (Nat.sInf_le ⟨Nat.mul_pos hqp.pos hk, dvd_mul_left _ _, fun c => ?_⟩)).trans
    (Nat.mul_le_mul_left q (Nat.le_of_dvd hR hkR)))
  have := Nat.le_of_dvd hR (key _ hn _ c q hqp (dvd_mul_right _ _))
  omega

lemma free_steps (N : ℕ) : ∃ n ≥ N, next (hist n) = unused (hist n) := by
  by_contra! h
  obtain ⟨p, j, hj, hp, hd, hfresh⟩ := new_prime N
  obtain ⟨k, hk, hkx, e⟩ := next_hist j
  have hka := hkx.trans (Nat.prod_primeFactors_dvd _)
  have hk1 : k ≠ 1 := fun c => h j hj (by rw [e, c, unused_eq])
  have hpa : ¬p ∣ f (j+1) := hfresh _ (by simp [hist_shape])
  have hN : next (hist j) = p * k := by
    rw [e] at hd ⊢
    exact lm_eq hk (Nat.mul_pos hp.pos hk) (dvd_mul_left _ _) (fun c => hfresh _ c (dvd_mul_right _ _))
      ((hp.coprime_iff_not_dvd.mpr fun c => hpa (c.trans hka)).mul_dvd_of_dvd_of_dvd hd (lm_spec _ _ hk).2.1)
  have h1 : next (hist (j+1)) = p := by
    have hQ : (p*k).primeFactors.filter (fun r => ¬r ∣ f (j+1)) = {p} := by
      rw [Nat.primeFactors_mul hp.ne_zero hk.ne', Finset.filter_union, hp.primeFactors, Finset.filter_singleton,
        if_pos hpa, Finset.filter_false_of_mem fun r hr c => c ((Nat.dvd_of_mem_primeFactors hr).trans hka),
        Finset.union_empty]
    have hne : {p} ≠ (p*k).primeFactors := fun c => by
      obtain ⟨r, hr⟩ := Nat.nonempty_primeFactors.mpr (show 1 < k by omega)
      have := Nat.primeFactors_mono (dvd_mul_left k p) (Nat.mul_pos hp.pos hk).ne' hr
      rw [← c, Finset.mem_singleton] at this
      exact hpa (this ▸ (Nat.dvd_of_mem_primeFactors hr).trans hka)
    have hnew : p ∉ (p*k) :: hist j :=
      List.not_mem_cons_of_ne_of_not_mem (fun c => hk1 ((mul_eq_left₀ hp.ne_zero).mp c.symm))
        fun c => hfresh _ c dvd_rfl
    change next (next (hist j) :: hist j) = p
    rw [hN]
    rw [hist_shape] at hnew ⊢
    simp [next, hQ, hne]
    exact lm_eq hp.pos hp.pos dvd_rfl hnew (lm_spec _ _ hp.pos).2.1
  refine h (j+2) (by omega) ?_
  rw [show hist (j+2) = p :: (p*k) :: hist j by rw [← hN, ← h1]; rfl]
  simp [next, hp.primeFactors]

lemma every_positive (m : ℕ) (hm : 0 < m) : ∃ n, m ∈ hist n := by
  by_contra! h
  have hS : {n | next (hist n) = unused (hist n)}.Infinite := Set.infinite_of_forall_exists_gt fun N =>
    let ⟨n, hn, he⟩ := free_steps (N+1); ⟨n, he, hn⟩
  obtain ⟨_, ⟨n, hn, rfl⟩, hlt⟩ := (hS.image (f_injective.comp (add_left_injective 2)).injOn).exists_gt m
  exact not_le_of_gt hlt (hn.out.trans_le (Nat.sInf_le ⟨hm, h n⟩))

end A358267Proof

open OMA.S_oeis_a358267 A358267Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a358267.main := by
  have ha (i) : a (i+1) = f i := by simp [a, hist_eq, List.getElem?_range (by omega : i < i+1+2)]
  intro m hm
  obtain ⟨j, hj⟩ := every_positive m hm
  rw [hist_eq, List.mem_reverse, List.mem_map] at hj
  obtain ⟨i, -, rfl⟩ := hj
  refine ⟨i+1, ⟨by omega, ha i⟩, fun k ⟨hk, he⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [f_injective ((ha k).symm.trans he)]
