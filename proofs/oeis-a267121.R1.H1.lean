-- Port: Legendre three-squares theorem (ThreeSquares namespace) from proofs/oeis-a267534.lean
import OMAReductions.R_oeis_a267121_R1
import Mathlib

section
open Matrix NumberTheorySymbols

theorem round_exists (a b : ℤ) (ha : 0 < a) : ∃ k : ℤ, |2 * (b + k * a)| ≤ a := by
  refine ⟨-((2 * b + a) / (2 * a)), abs_le.2 ?_⟩
  have h1 := Int.emod_nonneg (2 * b + a) (by omega : 2 * a ≠ 0)
  have h2 := Int.emod_lt_of_pos (2 * b + a) (by omega : 0 < 2 * a)
  rw [Int.emod_def] at h1 h2
  constructor <;> linarith

def IsGram (A : Matrix (Fin 3) (Fin 3) ℤ) : Prop := ∃ U : Matrix (Fin 3) (Fin 3) ℤ, A = Uᵀ * U

variable {A : Matrix (Fin 3) (Fin 3) ℤ}

theorem IsGram.of (M N : Matrix (Fin 3) (Fin 3) ℤ) (h : M * N = 1) : IsGram (Mᵀ * A * M) → IsGram A
  | ⟨U, hU⟩ => ⟨U * N, by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, ← hU, Matrix.mul_assoc _ M, h, Matrix.mul_one,
      ← Matrix.mul_assoc, ← transpose_mul, h, transpose_one, Matrix.one_mul]⟩

theorem IsGram.sub (σ : Equiv.Perm (Fin 3)) : IsGram (A.submatrix σ σ) → IsGram A
  | ⟨U, hU⟩ => ⟨U.submatrix id σ.symm, by
    ext i j
    simpa [mul_apply] using congr_fun₂ hU (σ.symm i) (σ.symm j)⟩

theorem tern (A : Matrix (Fin 3) (Fin 3) ℤ) (hs : A.IsSymm) (h1 : 0 < A 0 0)
    (h2 : 0 < A 0 0 * A 1 1 - A 0 1 ^ 2) (h3 : A.det = 1) : IsGram A := by
  obtain ⟨m, hm⟩ := round_exists _ (A 0 0 * A 1 2 - A 0 1 * A 0 2) h2
  obtain ⟨k, hk⟩ := round_exists _ (A 0 1) h1
  obtain ⟨l, hl⟩ := round_exists _ (A 0 2 + m * A 0 1) h1
  refine IsGram.of !![1, k, l; 0, 1, m; 0, 0, 1] !![1, -k, k * m - l; 0, 1, -m; 0, 0, 1]
    (by simp [one_fin_three]) ?_
  generalize hB : _ᵀ * A * _ = B
  have hBs : B.IsSymm := by simp [← hB, IsSymm, hs.eq, Matrix.mul_assoc]
  have hB3 : B.det = 1 := by
    rw [← hB, det_mul, det_mul, det_transpose, h3]
    simp [det_fin_three]
  obtain ⟨e0, e1, e2, e3, e4⟩ : B 0 0 = A 0 0 ∧ B 0 1 = A 0 1 + k * A 0 0 ∧
      B 0 2 = A 0 2 + m * A 0 1 + l * A 0 0 ∧ B 0 0 * B 1 1 - B 0 1 ^ 2 = A 0 0 * A 1 1 - A 0 1 ^ 2 ∧
      B 0 0 * B 1 2 - B 0 1 * B 0 2 = A 0 0 * A 1 2 - A 0 1 * A 0 2 + m * (A 0 0 * A 1 1 - A 0 1 ^ 2) := by
    simp [← hB, mul_apply, Fin.sum_univ_three, hs.apply 0 1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rw [← e1, ← e0] at hk
  rw [← e2, ← e0] at hl
  rw [← e4, ← e3] at hm
  rw [← e0] at h1
  rw [← e3] at h2
  have key : (B 0 0 * B 1 1 - B 0 1 ^ 2) * (B 0 0 * B 2 2 - B 0 2 ^ 2) -
      (B 0 0 * B 1 2 - B 0 1 * B 0 2) ^ 2 = B 0 0 := by
    rw [det_fin_three, hBs.apply 0 1, hBs.apply 0 2, hBs.apply 1 2] at hB3
    linear_combination B 0 0 * hB3
  by_cases hC : B 0 0 * B 2 2 - B 0 2 ^ 2 < B 0 0 * B 1 1 - B 0 1 ^ 2
  · have : 0 < B 0 0 * B 2 2 - B 0 2 ^ 2 := pos_of_mul_pos_right (by nlinarith only [key, h1, sq_nonneg (B 0 0 * B 1 2 - B 0 1 * B 0 2)]) h2.le
    exact IsGram.sub (Equiv.swap 1 2) (tern _ (hBs.submatrix _) h1 this ((det_submatrix_equiv_self _ _).trans hB3))
  by_cases hd : B 1 1 < B 0 0
  · have : 0 < B 1 1 * B 0 0 - B 1 0 ^ 2 := by rw [hBs.apply 0 1]; linarith
    have : 0 < B 1 1 := pos_of_mul_pos_left (by nlinarith only [this, sq_nonneg (B 1 0)]) h1.le
    exact IsGram.sub (Equiv.swap 0 1) (tern _ (hBs.submatrix _) this ‹_› ((det_submatrix_equiv_self _ _).trans hB3))
  have h4 := sq_le_sq' (abs_le.1 hk).1 (abs_le.1 hk).2
  have h5 := sq_le_sq' (abs_le.1 hm).1 (abs_le.1 hm).2
  have h6 : 3 * (B 0 0 * B 1 1 - B 0 1 ^ 2) ^ 2 ≤ 4 * B 0 0 := by
    linarith only [mul_le_mul_of_nonneg_left (not_lt.1 hC) h2.le, key, h5]
  have h7 : 3 * B 0 0 ^ 2 ≤ 4 * (B 0 0 * B 1 1 - B 0 1 ^ 2) := by
    linarith only [mul_le_mul_of_nonneg_left (not_lt.1 hd) h1.le, h4]
  have ha : B 0 0 = 1 := by
    by_contra
    have : 2 ≤ B 0 0 := by omega
    have : B 0 0 ≤ B 0 0 * B 1 1 - B 0 1 ^ 2 := by nlinarith only [h7, this]
    nlinarith only [h6, this, ‹2 ≤ B 0 0›]
  have hA : B 0 0 * B 1 1 - B 0 1 ^ 2 = 1 := by nlinarith only [ha, h2, h6]
  rw [ha] at hk hl
  rw [hA] at hm key
  have hb : B 0 1 = 0 := by have := abs_le.1 hk; omega
  have hc : B 0 2 = 0 := by have := abs_le.1 hl; omega
  have hE : B 0 0 * B 1 2 - B 0 1 * B 0 2 = 0 := by have := abs_le.1 hm; omega
  simp [ha, hb, hc] at hA hE
  simp [ha, hb, hc, hE] at key
  refine ⟨1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hA, hE, key, hBs.apply 0 1, hBs.apply 0 2, hBs.apply 1 2]
termination_by (A 0 0 + (A 0 0 * A 1 1 - A 0 1 ^ 2)).toNat
decreasing_by
  all_goals
    simp [Equiv.swap_apply_def, hBs.apply 0 1]
    rw [← e3, ← e0]
    constructor <;> linarith

theorem arith (N r c t : ℕ) (ht : t ∣ 2) (hrel : t * r + 1 = c * N) (hc : ZMod.χ₄ c = J(t | c))
    (h : r % 4 = 1 ∧ c = 1 ∨ r % 2 = 1 ∧ c = 3) (hlt : r < 4 * N) :
    ∃ d : ℕ, ∃ b : ℤ, 0 < (d : ℤ) * N - 1 ∧ ((d : ℤ) * N - 1) ∣ b ^ 2 + d := by
  have hco : r.Coprime (4 * N) :=
    Nat.Coprime.mul_right ((Nat.coprime_two_right.2 (Nat.odd_iff.2 (by omega))).pow_right 2)
      (Nat.isCoprime_iff_coprime.1 ⟨-t, c, by zify at hrel; linear_combination -hrel⟩)
  obtain ⟨p, -, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 0 (by omega : 4 * N ≠ 0) hco
  obtain ⟨j, hj⟩ : ∃ j, p = 4 * N * j + r := ⟨p / (4 * N), by
    conv_lhs => rw [← Nat.div_add_mod p (4 * N), show p % (4 * N) = r % (4 * N) from hmod, Nat.mod_eq_of_lt hlt]⟩
  have hp4 : p % 4 = r % 4 := hmod.of_mul_right N
  obtain ⟨d, hd⟩ : ∃ d, d = 4 * t * j + c := ⟨_, rfl⟩
  have hdN : d * N = t * p + 1 := by rw [hd, hj]; linear_combination -hrel
  have hd4 : d % 4 = c % 4 := by rw [hd, mul_assoc, Nat.mul_add_mod]
  have hdo : Odd d := Nat.odd_iff.2 (by omega)
  have hpo : Odd p := Nat.odd_iff.2 (by omega)
  have hpd : J(p | d) = 1 := by
    have key : J(t * p | d) = J(-1 | d) :=
      jacobiSym.mod_left' (Int.modEq_iff_dvd.2 ⟨N, by zify at hdN; linear_combination -hdN⟩).symm
    rw [jacobiSym.mul_left, jacobiSym.at_neg_one hdo,
      show J(t | d) = J(t | c) by
        rw [jacobiSym.mod_right' t hdo, jacobiSym.mod_right' t (Nat.odd_iff.2 (by omega : c % 2 = 1)), hd,
          Nat.mul_add_mod],
      show ZMod.χ₄ d = ZMod.χ₄ c by rw [ZMod.χ₄_nat_mod_four, hd4, ← ZMod.χ₄_nat_mod_four], hc] at key
    exact mul_left_cancel₀ (by rw [← hc, ZMod.χ₄_nat_eq_if_mod_four]; split_ifs <;> omega)
      (key.trans (mul_one _).symm)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := ZMod.isSquare_of_jacobiSym_eq_one (a := -d) (p := p) (by
    rw [jacobiSym.neg _ hpo, ← jacobiSym.quadratic_reciprocity_if (Nat.odd_iff.1 hdo) (Nat.odd_iff.1 hpo), hpd,
      ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> omega)
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective x
  refine ⟨d, y + p * (y + 1), ?_⟩
  rw [show (d : ℤ) * N - 1 = t * p by zify at hdN; linear_combination hdN]
  refine ⟨mul_pos (by exact_mod_cast Nat.pos_of_dvd_of_pos ht two_pos) (by exact_mod_cast hp.pos),
    (mul_dvd_mul_right (by exact_mod_cast ht : (t : ℤ) ∣ 2) _).trans (IsCoprime.mul_dvd ?_ ?_ ?_)⟩
  · exact Nat.isCoprime_iff_coprime.2 (Nat.coprime_two_left.2 hpo)
  · exact even_iff_two_dvd.1 (by simp [parity_simps, ← Nat.not_odd_iff_even, ← Int.not_even_iff_odd, hdo, hpo])
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hx ⊢
    rw [ZMod.natCast_self]
    linear_combination -hx

theorem OMA.solution : OMA.R_oeis_a267121_R1.H1 := by
  intro n h4 h8
  obtain ⟨d, b, hdn, a, ha⟩ : ∃ d : ℕ, ∃ b : ℤ, 0 < (d : ℤ) * n - 1 ∧ ((d : ℤ) * n - 1) ∣ b ^ 2 + d := by
    rcases (by omega : n % 4 = 2 ∨ n % 4 = 1 ∨ n % 8 = 3) with h | h | h
    · exact arith n (n - 1) 1 1 (by norm_num) (by omega) (by simp) (by omega) (by omega)
    · exact arith n ((3 * n - 1) / 2) 3 2 (by norm_num) (by omega) (by norm_num [ZMod.χ₄_nat_eq_if_mod_four]) (by omega) (by omega)
    · exact arith n ((n - 1) / 2) 1 2 (by norm_num) (by omega) (by simp) (by omega) (by omega)
  have hd : 0 < (d : ℤ) := pos_of_mul_pos_left (by omega : 0 < (d : ℤ) * n) (by positivity)
  have ha0 : 0 < a := pos_of_mul_pos_right (ha ▸ by positivity) hdn.le
  obtain ⟨U, hU⟩ := tern !![a, b, 1; b, d * n - 1, 0; 1, 0, n]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl) ha0 (by simp; linarith)
    (by simp [det_fin_three]; linear_combination -(n : ℤ) * ha)
  have := congr_fun₂ hU 2 2
  simp [mul_apply, Fin.sum_univ_three, ← sq] at this
  refine ⟨(U 0 2).natAbs, (U 1 2).natAbs, (U 2 2).natAbs, ?_⟩
  zify
  simpa using this

end
