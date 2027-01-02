import OMAStatements.S_mo_402168_c2

open OMA.S_mo_402168_c2

theorem OMA.solution : type_of% @OMA.S_mo_402168_c2.main := by
  constructor
  · intro M N _ _ F φ sp l n P Q hp h
    have hQ : l ^ n • (F Q - Q) = 0 := by
      rw [nsmul_sub, ← map_nsmul, h.div, h.fixP, sub_self]
    have hf : ∀ m ≤ n, (∃ y, φ y = y ∧ l ^ m • y = sp P) ↔
        l ^ (n - m) • (F Q - Q) = 0 := by
      intro m hm
      let k := l ^ (n - m)
      have hk : l ^ m * k = l ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      have hsplit : l ^ m • (k • sp Q) = sp P := by
        rw [smul_smul, hk, ← map_nsmul, h.div]
      have hfix : ∀ z : N, l ^ n • z = 0 → φ z = z := by
        intro z hz
        obtain ⟨x, hx, rfl⟩ := h.bij.surjOn hz
        exact (h.comm x).symm.trans (congrArg sp (h.fixTorsion x hx))
      have hdiff : φ (k • sp Q) - k • sp Q = sp (k • (F Q - Q)) := by
        rw [map_nsmul, ← h.comm, map_nsmul, map_sub, nsmul_sub]
      constructor
      · rintro ⟨y, hy, hyP⟩
        have hz : l ^ m • (y - k • sp Q) = 0 := by
          rw [nsmul_sub, hyP, hsplit, sub_self]
        have hz' : l ^ n • (y - k • sp Q) = 0 := by
          rw [← hk, Nat.mul_comm, ← smul_smul, hz, smul_zero]
        have ht := hfix _ hz'
        rw [map_sub, hy] at ht
        have he := sub_right_inj.mp ht
        have hmem : k • (F Q - Q) ∈ {x : M | l ^ n • x = 0} := by
          change l ^ n • (k • (F Q - Q)) = 0
          rw [smul_comm, hQ, smul_zero]
        exact h.bij.injOn hmem (by simp) (by rw [map_zero, ← hdiff, he, sub_self])
      · intro hz
        refine ⟨k • sp Q, sub_eq_zero.mp ?_, hsplit⟩
        rw [hdiff, show k • (F Q - Q) = 0 from hz, map_zero]
    refine ⟨hf, ?_⟩
    intro hne _
    by_contra hnd
    have hc : Nat.Coprime (l ^ n) (addOrderOf (sp P)) :=
      ((hp.coprime_iff_not_dvd).2 hnd).pow_left _
    have hb := Nat.gcd_eq_gcd_ab (l ^ n) (addOrderOf (sp P))
    rw [show Nat.gcd (l ^ n) (addOrderOf (sp P)) = 1 from hc] at hb
    let a := Nat.gcdA (l ^ n) (addOrderOf (sp P))
    let b := Nat.gcdB (l ^ n) (addOrderOf (sp P))
    have hb' : (1 : ℤ) = (↑(l ^ n) : ℤ) * a + (↑(addOrderOf (sp P)) : ℤ) * b := hb
    have hroot : l ^ n • (a • sp P) = sp P := by
      calc
        _ = ((↑(l ^ n) : ℤ) * a) • sp P := by rw [mul_smul, natCast_zsmul]
        _ = ((↑(l ^ n) : ℤ) * a + (↑(addOrderOf (sp P)) : ℤ) * b) • sp P := by
          rw [add_smul, mul_comm (↑(addOrderOf (sp P)) : ℤ), mul_smul b,
            natCast_zsmul, addOrderOf_nsmul_eq_zero, smul_zero, add_zero]
        _ = _ := by rw [← hb', one_smul]
    have hn := (hf n le_rfl).mp ⟨a • sp P, by rw [map_zsmul, ← h.comm, h.fixP], hroot⟩
    exact hne (sub_eq_zero.mp (by simpa using hn))
  · intro l n hp hn
    let d := l ^ n
    let A := ZMod (l ^ (n + 1))
    letI : NeZero (l ^ (n + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    let F : A →+ A :=
      { toFun := fun x => x + d • x
        map_zero' := by simp
        map_add' := by intro x y; rw [smul_add]; abel }
    have hd : (d : A) ≠ 0 := by
      intro hz
      have hv : l ^ (n + 1) ∣ d := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have hlt : d < l ^ (n + 1) := by
        calc
          d = d * 1 := (Nat.mul_one d).symm
          _ < d * l := Nat.mul_lt_mul_of_pos_left hp.one_lt (pow_pos hp.pos _)
          _ = l ^ (n + 1) := (pow_succ l n).symm
      exact (not_lt_of_ge (Nat.le_of_dvd (pow_pos hp.pos _) hv)) hlt
    have hdd : (d : A) * (d : A) = 0 := by
      rw [← Nat.cast_mul]
      apply (ZMod.natCast_eq_zero_iff _ _).mpr
      dsimp [d]
      rw [← pow_add]
      exact pow_dvd_pow l (by omega)
    refine ⟨A, A, inferInstance, inferInstance, F, F, AddMonoidHom.id A, d • (1 : A), 1, ?_, ?_, ?_⟩
    · constructor
      · intro x
        rfl
      · exact Set.bijOn_id _
      · intro x hx
        change x + d • x = x
        rw [show d • x = 0 from hx, add_zero]
      · change d • (1 : A) + d • (d • (1 : A)) = d • (1 : A)
        simp [nsmul_eq_mul, hdd]
      · rfl
    · change (1 : A) + d • (1 : A) ≠ 1
      simpa [nsmul_eq_mul] using hd
    · change IsOfFinAddOrder (d • (1 : ZMod (l ^ (n + 1))))
      exact isOfFinAddOrder_of_finite _
