import OMAStatements.S_mo_196390
import Mathlib

namespace OMA.P_mo_196390

open OMA.S_mo_196390 Complex Matrix ZMod

lemma mem_iff (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) :
    M ∈ symplecticGroup (Fin 2) ℤ ↔ Mᵀ * Jmat * M = Jmat := by
  simp [SymplecticGroup.mem_iff', show Jmat = -J (Fin 2) ℤ by simp [Jmat, J, fromBlocks_neg]]

lemma quad_im (W : Matrix (Fin 2) (Fin 2) ℂ) (hs : W 0 1 = W 1 0) (v : Fin 2 → ℂ) :
    (star v ⬝ᵥ ((W - Wᴴ) *ᵥ v)).im = 2 * ((W 0 0).im * normSq (v 0) +
      2 * (W 0 1).im * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      (W 1 1).im * normSq (v 1)) := by
  simp [dotProduct, mulVec, Fin.sum_univ_two, normSq_apply, ← hs]
  ring

lemma quad_pos {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z ∈ SiegelH2) {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ ((Z - Zᴴ) *ᵥ v)).im := by
  obtain ⟨hs, h0, hd⟩ := hZ
  rw [quad_im Z hs]
  refine mul_pos two_pos (pos_of_mul_pos_right ?_ h0.le)
  rcases eq_or_ne (v 1) 0 with h | h
  · have : v 0 ≠ 0 := fun h0 => hv (by ext i; fin_cases i <;> assumption)
    simp [h]
    exact mul_pos h0 (mul_pos h0 (normSq_pos.2 this))
  · have := mul_pos hd (normSq_pos.2 h)
    simp only [normSq_apply] at this ⊢
    nlinarith [sq_nonneg ((Z 0 0).im * (v 0).re + (Z 0 1).im * (v 1).re),
      sq_nonneg ((Z 0 0).im * (v 0).im + (Z 0 1).im * (v 1).im)]

lemma mem_of_quad {W : Matrix (Fin 2) (Fin 2) ℂ} (hs : W 0 1 = W 1 0)
    (hq : ∀ v : Fin 2 → ℂ, v ≠ 0 → 0 < (star v ⬝ᵥ ((W - Wᴴ) *ᵥ v)).im) : W ∈ SiegelH2 := by
  have h0 := hq ![1, 0] (by simp)
  rw [quad_im W hs] at h0
  simp at h0
  have h1 := hq ![-(W 0 1).im, (W 0 0).im] fun h => h0.ne' (by simpa using congrFun h 1)
  rw [quad_im W hs] at h1
  simp at h1
  exact ⟨hs, h0, pos_of_mul_pos_right (by linarith) h0.le⟩

lemma act_mem (γ : Sp4Z) {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z ∈ SiegelH2) :
    IsUnit (jfac γ Z) ∧ act γ Z ∈ SiegelH2 := by
  set G := (fromBlocks γ.A γ.B γ.C γ.D).map (Int.castRingHom ℂ) with hG'
  set M := γ.C.map (Int.cast : ℤ → ℂ) * Z + γ.D.map Int.cast with hM
  set N := γ.A.map (Int.cast : ℤ → ℂ) * Z + γ.B.map Int.cast with hN
  show IsUnit M.det ∧ N * M⁻¹ ∈ SiegelH2
  have hG : Gᵀ * J (Fin 2) ℂ * G = J (Fin 2) ℂ :=
    SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem ((mem_iff _).2 γ.sympl) _)
  have key (W V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
      W * Gᵀ * J (Fin 2) ℂ * (G * V) = W * J (Fin 2) ℂ * V := by
    simpa only [Matrix.mul_assoc] using congr(W * $hG * V)
  have hGH : Gᴴ = Gᵀ := by ext; simp [G]
  have hZt : Zᵀ = Z := by ext i j; fin_cases i <;> fin_cases j <;> simp [hZ.1]
  set V : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := fromBlocks Z 0 1 0 with hV
  have hGV : G * V = fromBlocks N 0 M 0 := by
    simp [G, V, M, N, fromBlocks_map, fromBlocks_multiply]
  have I1 : Mᴴ * N - Nᴴ * M = Z - Zᴴ := by
    have := key Vᴴ V
    rw [← hGH, ← conjTranspose_mul, hGV] at this
    simpa [V, J, fromBlocks_conjTranspose, fromBlocks_multiply, ← sub_eq_add_neg] using this
  have I2 : Mᵀ * N - Nᵀ * M = Z - Zᵀ := by
    have := key Vᵀ V
    rw [← transpose_mul, hGV] at this
    simpa [V, J, fromBlocks_transpose, fromBlocks_multiply, ← sub_eq_add_neg] using this
  rw [hZt, sub_self, sub_eq_zero] at I2
  have hdet : M.det ≠ 0 := by
    intro h
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 h
    apply (quad_pos hZ hv).ne'
    rw [← I1, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero, sub_zero,
      dotProduct_mulVec, ← star_mulVec, h, star_zero, zero_dotProduct, zero_im]
  have hu : IsUnit M := (isUnit_iff_isUnit_det M).2 hdet.isUnit
  refine ⟨hdet.isUnit, ?_⟩
  obtain ⟨W, hW, e⟩ : ∃ W, W * M = N ∧ N * M⁻¹ = W :=
    ⟨_, nonsing_inv_mul_cancel_right _ _ hdet.isUnit, rfl⟩
  rw [e]
  rw [← hW, conjTranspose_mul] at I1
  rw [← hW, transpose_mul] at I2
  have I3 : Mᴴ * (W - Wᴴ) * M = Z - Zᴴ := by rw [← I1]; noncomm_ring
  have hs : Wᵀ = W := by
    have h : Mᵀ * (W - Wᵀ) * M = 0 := by
      simpa [mul_sub, sub_mul, sub_eq_zero, mul_assoc] using I2
    rw [hu.mul_left_eq_zero, ((isUnit_transpose M).2 hu).mul_right_eq_zero, sub_eq_zero] at h
    exact h.symm
  refine mem_of_quad (congrFun₂ hs 1 0) fun v hv => ?_
  obtain ⟨u, rfl⟩ := mulVec_surjective_iff_isUnit.2 hu v
  have := quad_pos hZ (v := u) fun h => hv (by rw [h, mulVec_zero])
  rwa [← I3, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec] at this

section Fourier

variable {p : ℕ} [NeZero p]

noncomputable def xs (s : Fin 3 → ZMod p) : ℂ × ℂ × ℂ :=
  ((s 0).val / p, (s 1).val / p, (s 2).val / p)

lemma symm_add (x y : ℂ × ℂ × ℂ) : symm (x + y) = symm x + symm y := by
  simp [S_mo_196390.symm]

lemma shift_mem {Z : Matrix (Fin 2) (Fin 2) ℂ} (hZ : Z ∈ SiegelH2) (s : Fin 3 → ZMod p) :
    Z + symm (xs s) ∈ SiegelH2 := by
  simpa [SiegelH2, S_mo_196390.symm, xs, -ZMod.natCast_val] using hZ

lemma fourierTerm_add (t : ℤ × ℤ × ℤ) (W : Matrix (Fin 2) (Fin 2) ℂ) (s : Fin 3 → ZMod p) :
    fourierTerm t (W + symm (xs s)) =
      fourierTerm t W * stdAddChar (s ⬝ᵥ ![(t.1 : ZMod p), t.2.1, t.2.2]) := by
  have h : s ⬝ᵥ ![(t.1 : ZMod p), t.2.1, t.2.2] =
      ((t.1 * (s 0).val + t.2.1 * (s 1).val + t.2.2 * (s 2).val : ℤ) : ZMod p) := by
    simp [dotProduct, Fin.sum_univ_three, mul_comm]
  rw [fourierTerm, fourierTerm, h, stdAddChar_coe, ← Complex.exp_add]
  congr 1
  simp [halfIntMat, S_mo_196390.symm, xs, trace_fin_two, vecMul, dotProduct, Fin.sum_univ_two]
  ring

lemma sum_char (v : Fin 3 → ZMod p) :
    ∑ s : Fin 3 → ZMod p, stdAddChar (s ⬝ᵥ v) = if v = 0 then (p : ℂ) ^ 3 else 0 := by
  have h (s : Fin 3 → ZMod p) : stdAddChar (s ⬝ᵥ v) = ∏ i, stdAddChar (s i * v i) := by
    simp [dotProduct, Fin.sum_univ_three, Fin.prod_univ_three, AddChar.map_add_eq_mul]
  simp only [h, ← Fintype.prod_sum fun i x => stdAddChar (x * v i),
    AddChar.sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card]
  simp [Finset.prod_ite_zero, funext_iff]

lemma depl_eq (a : Idx → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ → ℂ)
    (hF_exp : ∀ Z ∈ SiegelH2, HasSum (fun t : Idx => a t * fourierTerm t.1 Z) (F Z)) :
    ∃ c : (Fin 3 → ZMod p) → ℂ, ∀ W ∈ SiegelH2,
      depletion p a W = ∑ s, c s * F (W + symm (xs s)) := by
  obtain ⟨c, hc⟩ : ∃ c : (Fin 3 → ZMod p) → ℂ, ∀ w, ∑ s, c s * stdAddChar (s ⬝ᵥ w) =
      if 4 * w 0 * w 2 - w 1 ^ 2 = 0 then 0 else 1 := by
    let f (w : Fin 3 → ZMod p) : ℂ := if 4 * w 0 * w 2 - w 1 ^ 2 = 0 then 0 else 1
    refine ⟨fun s => ((p : ℂ) ^ 3)⁻¹ * ∑ u, f u * stdAddChar (s ⬝ᵥ -u), fun w => ?_⟩
    change _ = f w
    simp only [mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← AddChar.map_add_eq_mul, ← dotProduct_add, sum_char,
      neg_add_eq_zero]
    simp
    field_simp
    exact mul_div_cancel_left₀ _ (NeZero.ne _)
  refine ⟨c, fun W hW => ((hasSum_sum (s := Finset.univ) fun s _ =>
    (hF_exp _ (shift_mem hW s)).mul_left (c s)).congr_fun fun t => ?_).tsum_eq⟩
  simp_rw [fourierTerm_add, ← mul_assoc (a t), mul_left_comm (c _), ← Finset.mul_sum, hc]
  simp [← intCast_zmod_eq_zero_iff_dvd]
  split_ifs <;> simp_all

lemma conj_exists (N : ℕ) (γ : Sp4Z) (hγ : InPrincipal (N * p ^ 2) γ) (s : Fin 3 → ZMod p)
    {Z : Matrix (Fin 2) (Fin 2) ℂ} (hu : IsUnit (jfac γ Z)) :
    ∃ γ' : Sp4Z, InPrincipal N γ' ∧ jfac γ' (Z + symm (xs s)) = jfac γ Z ∧
      act γ' (Z + symm (xs s)) = act γ Z + symm (xs s) := by
  set X := symm (xs s) with hX
  have hXt : Xᵀ = X := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have T (Y : Matrix (Fin 2) (Fin 2) ℂ) (hY : Yᵀ = Y) :
      fromBlocks 1 Y 0 1 ∈ symplecticGroup (Fin 2) ℂ :=
    SymplecticGroup.fromBlocks_mem_iff.2 (by simp [hY])
  set S : Matrix (Fin 2) (Fin 2) ℤ := !![(s 0).val, (s 1).val; (s 1).val, (s 2).val] with hS
  have hSX : S.map Int.cast = (p : ℂ) • X := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, X, S_mo_196390.symm, xs, mul_div_cancel₀, NeZero.ne p]
  choose H hH using (show ∀ i j, ((N * p ^ 2 : ℕ) : ℤ) ∣
      fromBlocks (γ.A - 1) γ.B γ.C (γ.D - 1) i j by
    rintro (i|i) (j|j); exacts [(hγ i j).1, (hγ i j).2.1, (hγ i j).2.2.1, (hγ i j).2.2.2])
  have hG : fromBlocks γ.A γ.B γ.C γ.D = 1 + ((N * p ^ 2 : ℕ) : ℤ) • of H := by
    rw [← show fromBlocks (γ.A - 1) γ.B γ.C (γ.D - 1) = ((N * p ^ 2 : ℕ) : ℤ) • of H from
      Matrix.ext hH]
    simp [← fromBlocks_one, fromBlocks_add]
  set c := (Int.castRingHom ℂ).mapMatrix (m := Fin 2 ⊕ Fin 2) with hc
  have hP (Y : Matrix (Fin 2) (Fin 2) ℤ) (X : Matrix (Fin 2) (Fin 2) ℂ)
      (h : Y.map Int.cast = (p : ℂ) • X) :
      c (fromBlocks ((p : ℤ) • 1) Y 0 ((p : ℤ) • 1)) = (p : ℂ) • fromBlocks 1 X 0 1 := by
    ext (i|i) (j|j) <;>
      simp [c, Matrix.natCast_apply, Matrix.one_apply,
        show (Y i j : ℂ) = p * X i j from congrFun₂ h i j]
  set M := fromBlocks ((p : ℤ) • 1) S 0 ((p : ℤ) • 1) * of H *
    fromBlocks ((p : ℤ) • 1) (-S) 0 ((p : ℤ) • 1) with hM
  have e : c (1 + (N : ℤ) • M) =
      fromBlocks 1 X 0 1 * c (fromBlocks γ.A γ.B γ.C γ.D) * fromBlocks 1 (-X) 0 1 := by
    have h1 : (fromBlocks 1 X 0 1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * fromBlocks 1 (-X) 0 1 = 1 := by
      simp [fromBlocks_multiply]
    have h2 : (-S).map Int.cast = (p : ℂ) • -X := by rw [smul_neg, ← hSX]; ext; simp
    rw [hG]
    simp only [M, map_add, map_one, map_zsmul, map_mul, hP _ _ hSX, hP _ _ h2, mul_add, add_mul,
      mul_one, h1, Matrix.mul_smul, Matrix.smul_mul]
    push_cast
    module
  have hm : 1 + (N : ℤ) • M ∈ symplecticGroup (Fin 2) ℤ := by
    have h : c (1 + (N : ℤ) • M) ∈ symplecticGroup (Fin 2) ℂ := by
      rw [e]
      exact mul_mem (mul_mem (T X hXt) (SymplecticGroup.map_mem ((mem_iff _).2 γ.sympl) _))
        (T _ (by rw [transpose_neg, hXt]))
    rw [SymplecticGroup.mem_iff'] at h ⊢
    apply Matrix.map_injective (Int.castRingHom ℂ).injective_int
    simp only [Matrix.map_mul, transpose_map, map_J]
    exact h
  obtain ⟨A', B', C', D', hb⟩ : ∃ A' B' C' D', fromBlocks A' B' C' D' = 1 + (N : ℤ) • M :=
    ⟨_, _, _, _, fromBlocks_toBlocks _⟩
  rw [← hb] at e hm
  refine ⟨⟨A', B', C', D', (mem_iff _).1 hm⟩, fun i j => ?_, ?_⟩
  · have h (x y) : (N : ℤ) ∣ (fromBlocks A' B' C' D' - 1) x y := by
      rw [hb, add_sub_cancel_left]; exact dvd_mul_right _ _
    exact ⟨by simpa [one_apply] using h (.inl i) (.inl j), by simpa using h (.inl i) (.inr j),
      by simpa using h (.inr i) (.inl j), by simpa [one_apply] using h (.inr i) (.inr j)⟩
  simp [c, fromBlocks_map, fromBlocks_multiply] at e
  obtain ⟨eA, eB, eC, eD⟩ := e
  unfold jfac act
  dsimp only
  rw [eA, eB, eC, eD, show γ.C.map (Int.cast : ℤ → ℂ) * (Z + X) + (-(γ.C.map Int.cast * X) +
    γ.D.map Int.cast) = γ.C.map Int.cast * Z + γ.D.map Int.cast by noncomm_ring]
  refine ⟨rfl, ?_⟩
  rw [show (γ.A.map (Int.cast : ℤ → ℂ) + X * γ.C.map Int.cast) * (Z + X) +
      (-((γ.A.map Int.cast + X * γ.C.map Int.cast) * X) +
        (γ.B.map Int.cast + X * γ.D.map Int.cast)) =
      γ.A.map Int.cast * Z + γ.B.map Int.cast +
        X * (γ.C.map Int.cast * Z + γ.D.map Int.cast) by noncomm_ring,
    add_mul, mul_assoc, mul_nonsing_inv _ hu, mul_one]

end Fourier

end OMA.P_mo_196390

open OMA.S_mo_196390 OMA.P_mo_196390 Complex Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_196390.main := by
  intro N _hN p hp _hp2 _hpN k Γ hΓ F hF_hol hF_mod a hF_exp
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨c, hc⟩ := depl_eq (p := p) a F hF_exp
  refine ⟨DifferentiableOn.congr ?_ fun x hx => hc _ hx, fun γ hγ Z hZ => ?_⟩
  · simp only [← symm_add]
    exact DifferentiableOn.fun_sum fun s _ => (hF_hol.comp (differentiableOn_id.add_const (xs s))
      fun x hx => by simpa [symm_add] using shift_mem hx s).const_mul _
  · obtain ⟨hu, hW⟩ := act_mem γ hZ
    rw [hc _ hW, hc _ hZ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    obtain ⟨γ', hγ', hj, ha⟩ := conj_exists N γ hγ s hu
    rw [← ha, hF_mod γ' (hΓ γ' hγ') _ (shift_mem hZ s), hj, mul_left_comm]
