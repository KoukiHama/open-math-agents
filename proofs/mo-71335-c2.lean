import OMAStatements.S_mo_71335_c2

namespace OMA.P_mo_71335_c2

open OMA.S_mo_71335_c2

private lemma mulBy_apply (m n : ℕ) (x : ZMod m) : mulBy m n x = (n : ZMod m) * x := by
  simp [mulBy, nsmul_eq_mul]

private lemma ker_equiv (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Nonempty ((mulBy m n).ker ≃+ ZMod (Nat.gcd m n)) := by
  let d := Nat.gcd m n
  have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let m' := m / d
  let n' := n / d
  have hm_eq : d * m' = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)
  have hn_eq : d * n' = n := Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)
  have hm'_pos : 0 < m' := by
    by_contra h
    have h0 : m' = 0 := Nat.eq_zero_of_not_pos h
    rw [h0, mul_zero] at hm_eq
    exact absurd hm_eq.symm (Nat.ne_of_gt hm)
  have hcop : Nat.Coprime m' n' := Nat.coprime_div_gcd_div_gcd hd
  -- Map ZMod d →+ (mulBy m n).ker sending x ↦ m' * x.val (mod m)
  have hmem : ∀ x : ZMod d, ((m' * x.val : ℕ) : ZMod m) ∈ (mulBy m n).ker := by
    intro x
    rw [AddMonoidHom.mem_ker, mulBy_apply]
    have hmul : (n : ZMod m) * ((m' * x.val : ℕ) : ZMod m) = ((n * (m' * x.val) : ℕ) : ZMod m) := by
      push_cast; rfl
    rw [hmul, ZMod.natCast_eq_zero_iff]
    refine ⟨n' * x.val, ?_⟩
    calc
      n * (m' * x.val) = (d * n') * (m' * x.val) := by rw [hn_eq]
      _ = (d * m') * (n' * x.val) := by ring
      _ = m * (n' * x.val) := by rw [hm_eq]
  let φ : ZMod d →+ (mulBy m n).ker :=
    { toFun := fun x => ⟨((m' * x.val : ℕ) : ZMod m), hmem x⟩
      map_zero' := by ext; simp
      map_add' := fun x y => by
        ext
        change ((m' * (x + y).val : ℕ) : ZMod m) =
          ((m' * x.val : ℕ) : ZMod m) + ((m' * y.val : ℕ) : ZMod m)
        rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff]
        have hxy : (x + y).val ≡ x.val + y.val [MOD d] := by
          rw [ZMod.val_add]
          exact Nat.mod_modEq _ _
        have hmul : m' * (x + y).val ≡ m' * (x.val + y.val) [MOD m' * d] :=
          Nat.ModEq.mul_left' m' hxy
        rw [mul_comm m' d, hm_eq, mul_add] at hmul
        exact hmul }
  have hbij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      have hval : ((m' * x.val : ℕ) : ZMod m) = ((m' * y.val : ℕ) : ZMod m) :=
        congrArg Subtype.val hxy
      rw [ZMod.natCast_eq_natCast_iff, ← hm_eq, mul_comm d m', Nat.modEq_iff_dvd] at hval
      have hdvd : (d : ℤ) ∣ (y.val : ℤ) - (x.val : ℤ) := by
        obtain ⟨k, hk⟩ := hval
        refine ⟨k, ?_⟩
        have hm'_ne : (m' : ℤ) ≠ 0 := Int.natCast_ne_zero.2 (Nat.ne_of_gt hm'_pos)
        apply mul_left_cancel₀ hm'_ne
        push_cast at hk
        linarith
      have hx : x.val < d := ZMod.val_lt x
      have hy : y.val < d := ZMod.val_lt y
      have heq : x.val = y.val := by
        obtain ⟨k, hk⟩ := hdvd
        have hlt : -(d : ℤ) < (y.val : ℤ) - (x.val : ℤ) ∧ (y.val : ℤ) - (x.val : ℤ) < (d : ℤ) := by
          omega
        have hk0 : k = 0 := by nlinarith
        rw [hk0, mul_zero] at hk
        omega
      exact ZMod.val_injective d heq
    · rintro ⟨y, hy⟩
      rw [AddMonoidHom.mem_ker, mulBy_apply] at hy
      have hdiv : m ∣ n * y.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        simpa using hy
      have hdiv' : m' ∣ n' * y.val := by
        have : d * m' ∣ d * (n' * y.val) := by
          rw [hm_eq, ← mul_assoc, hn_eq]
          exact hdiv
        exact (Nat.mul_dvd_mul_iff_left hd).1 this
      have hm'_dvd : m' ∣ y.val := hcop.dvd_of_dvd_mul_left hdiv'
      obtain ⟨k, hk⟩ := hm'_dvd
      have hk_lt : k < d := by
        have hy_lt : y.val < m := ZMod.val_lt y
        rw [hk, ← hm_eq, mul_comm d m'] at hy_lt
        exact Nat.lt_of_mul_lt_mul_left hy_lt
      refine ⟨(k : ZMod d), ?_⟩
      ext
      change ((m' * (k : ZMod d).val : ℕ) : ZMod m) = y
      rw [ZMod.val_natCast_of_lt hk_lt, ← hk, ZMod.natCast_zmod_val]
  exact ⟨(AddEquiv.ofBijective φ hbij).symm⟩

private lemma coker_equiv (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    Nonempty ((ZMod m ⧸ (mulBy m n).range) ≃+ ZMod (Nat.gcd m n)) := by
  let d := Nat.gcd m n
  let ψr : ZMod m →+* ZMod d := ZMod.castHom (Nat.gcd_dvd_left m n) (ZMod d)
  let ψ : ZMod m →+ ZMod d := ψr.toAddMonoidHom
  have hsurj : Function.Surjective ψ := ZMod.castHom_surjective (Nat.gcd_dvd_left m n)
  have hker : ψ.ker = (mulBy m n).range := by
    ext y
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hy
      have hd : 0 < d := Nat.gcd_pos_of_pos_left n hm
      have : NeZero m := ⟨Nat.ne_of_gt hm⟩
      have hdvd : d ∣ y.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        have h1 : ψ (y.val : ZMod m) = (y.val : ZMod d) := by simp [ψ, ψr]
        rw [ZMod.natCast_zmod_val] at h1
        rw [← h1, hy]
      obtain ⟨q, hq⟩ := hdvd
      have hbez : (d : ℤ) = (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n :=
        Nat.gcd_eq_gcd_ab m n
      refine ⟨((Nat.gcdB m n * (q : ℤ) : ℤ) : ZMod m), ?_⟩
      rw [mulBy_apply]
      have hcast : (d : ZMod m) = (n : ZMod m) * ((Nat.gcdB m n : ℤ) : ZMod m) := by
        have := congrArg (Int.cast (R := ZMod m)) hbez
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
          zero_add] at this
        exact this
      calc
        (n : ZMod m) * ((Nat.gcdB m n * (q : ℤ) : ℤ) : ZMod m)
            = ((n : ZMod m) * ((Nat.gcdB m n : ℤ) : ZMod m)) * (q : ZMod m) := by
                push_cast; ring
        _ = (d : ZMod m) * (q : ZMod m) := by rw [← hcast]
        _ = ((d * q : ℕ) : ZMod m) := by push_cast; rfl
        _ = (y.val : ZMod m) := by rw [← hq]
        _ = y := ZMod.natCast_zmod_val y
    · rintro ⟨x, rfl⟩
      rw [mulBy_apply]
      have h1 : ψ ((n : ZMod m) * x) = (n : ZMod d) * ψ x := by
        change ψr ((n : ZMod m) * x) = (n : ZMod d) * ψr x
        rw [map_mul, map_natCast]
      rw [h1]
      have hn0 : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).2 (Nat.gcd_dvd_right m n)
      rw [hn0, zero_mul]
  rw [← hker]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective ψ hsurj⟩

end OMA.P_mo_71335_c2

theorem OMA.solution : type_of% @OMA.S_mo_71335_c2.main := by
  open OMA.S_mo_71335_c2 OMA.P_mo_71335_c2 in
  intro m n hm hn
  have hker := ker_equiv m n hm hn
  have hcoker := coker_equiv m n hm hn
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  have hd : 0 < Nat.gcd m n := Nat.gcd_pos_of_pos_left n hm
  have : NeZero (Nat.gcd m n) := ⟨Nat.ne_of_gt hd⟩
  have hcard : Nat.card (mulBy m n).ker = Nat.gcd m n := by
    obtain ⟨e⟩ := hker
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  refine ⟨hker, hcoker, hcard, ?_⟩
  rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card, hcard, Nat.Coprime]
  omega
