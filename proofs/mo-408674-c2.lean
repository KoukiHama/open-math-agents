import OMAStatements.S_mo_408674_c2

open OMA.S_mo_408674_c2

namespace OMA.P_mo_408674_c2

open MvPolynomial

def s (v : Fin 4 → ℂ) : ℂ := ∑ x, v x
noncomputable def P (l : ℂ) (v : Fin 4 → ℂ) : ℂ :=
  4 * l * (s v) ^ 2 + ((s v) ^ 2 - ∑ x, (v x) ^ 2) / 2
def D (l : ℂ) (v : Fin 4 → ℂ) : ℂ := (8 * l + 1) * s v
def pr (v : Fin 4 → ℂ) : ℂ := ∏ x, v x
def q (v : Fin 4 → ℂ) (x : Fin 4) : ℂ := ∏ z, if z = x then 1 else v z
def r (v : Fin 4 → ℂ) (x y : Fin 4) : ℂ := ∏ z, if z = x ∨ z = y then 1 else v z
def R (v h : Fin 4 → ℂ) (x : Fin 4) : ℂ := ∑ y, if x = y then 0 else r v x y * h y
def T (l : ℂ) (v h : Fin 4 → ℂ) : ℂ := ∑ y, (D l v - v y) * h y

lemma val (l : ℂ) (v : Fin 4 → ℂ) :
    eval v (quartic l) = (1 + 12 * l) * pr v + l * (P l v) ^ 2 := by
  simp only [quartic, P, s, pr, Fin.sum_univ_four, Fin.prod_univ_four, map_add, map_mul, map_pow,
    eval_C, eval_X]
  ring

lemma grad (l : ℂ) (v : Fin 4 → ℂ) (i : Fin 4) :
    eval v (pderiv i (quartic l)) =
      (1 + 12 * l) * q v i + 2 * l * P l v * (D l v - v i) := by
  fin_cases i <;>
  · simp [quartic, P, D, s, q, Fin.sum_univ_four, Fin.prod_univ_four, pderiv_X, Pi.single_apply,
      Derivation.leibniz, Derivation.leibniz_pow]
    ring

lemma pd2 (i : Fin 4) : pderiv i (2 : MvPolynomial (Fin 4) ℂ) = 0 := by
  have h : (2 : MvPolynomial (Fin 4) ℂ) = C 2 := (map_ofNat C 2).symm
  rw [h, pderiv_C]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma hess (l : ℂ) (v h : Fin 4 → ℂ) (i : Fin 4) :
    ∑ j, eval v (pderiv j (pderiv i (quartic l))) * h j =
      (1 + 12 * l) * R v h i + 2 * l * ((D l v - v i) * T l v h +
        P l v * ((8 * l + 1) * s h - h i)) := by
  fin_cases i <;>
  · simp [pd2, quartic, P, D, s, R, r, T, Fin.sum_univ_four, Fin.prod_univ_four, pderiv_X,
      Pi.single_apply, Derivation.leibniz, Derivation.leibniz_pow]
    ring

lemma sing_iff (l : ℂ) (v : Fin 4 → ℂ) : IsSing l v ↔
    (1 + 12 * l) * pr v + l * (P l v) ^ 2 = 0 ∧
    ∀ i, (1 + 12 * l) * q v i + 2 * l * P l v * (D l v - v i) = 0 := by
  simp only [IsSing, val, grad]

/-- pairwise distinct indices -/
def Dis (i j k m : Fin 4) : Prop := i ≠ j ∧ i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m ∧ k ≠ m

lemma univ4 : ∀ i j k m : Fin 4, (i ≠ j ∧ i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m ∧ k ≠ m) →
    (Finset.univ : Finset (Fin 4)) = {i, j, k, m} := by decide

lemma compl2 : ∀ i j : Fin 4, i ≠ j → ∃ k m : Fin 4,
    (i ≠ j ∧ i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m ∧ k ≠ m) := by decide

lemma compl1 : ∀ i : Fin 4, ∃ j k m : Fin 4,
    (i ≠ j ∧ i ≠ k ∧ i ≠ m ∧ j ≠ k ∧ j ≠ m ∧ k ≠ m) := by decide

lemma sum4 {i j k m : Fin 4} (hd : Dis i j k m) (f : Fin 4 → ℂ) :
    ∑ x, f x = f i + f j + f k + f m := by
  rw [univ4 i j k m hd]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  rw [Finset.sum_insert (by simp [*]), Finset.sum_insert (by simp [*]),
    Finset.sum_insert (by simp [*]), Finset.sum_singleton]
  ring

lemma prod4 {i j k m : Fin 4} (hd : Dis i j k m) (f : Fin 4 → ℂ) :
    ∏ x, f x = f i * f j * f k * f m := by
  rw [univ4 i j k m hd]
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  rw [Finset.prod_insert (by simp [*]), Finset.prod_insert (by simp [*]),
    Finset.prod_insert (by simp [*]), Finset.prod_singleton]
  ring

lemma cases4 {i j k m : Fin 4} (hd : Dis i j k m) (x : Fin 4) :
    x = i ∨ x = j ∨ x = k ∨ x = m := by
  have h := Finset.mem_univ x
  rw [univ4 i j k m hd] at h
  simpa using h

/-- the sixteen nodes -/
def w (a b : ℂ) (i j : Fin 4) : Fin 4 → ℂ := fun k =>
  if i = j then (if k = i then b else 1) else if k = i then 1 else if k = j then a else 0

lemma wE {a b : ℂ} {i j k m : Fin 4} (hd : Dis i j k m) :
    w a b i j i = 1 ∧ w a b i j j = a ∧ w a b i j k = 0 ∧ w a b i j m = 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  simp [w, h1, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm]

lemma wB {a b : ℂ} {i j k m : Fin 4} (hd : Dis i j k m) :
    w a b i i i = b ∧ w a b i i j = 1 ∧ w a b i i k = 1 ∧ w a b i i m = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  simp [w, h1.symm, h2.symm, h3.symm]

lemma Rrows {i j k m : Fin 4} (hd : Dis i j k m) (v h : Fin 4 → ℂ) :
    R v h i = v k * v m * h j + v j * v m * h k + v j * v k * h m := by
  have hd' := hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  simp only [R, r, sum4 hd', prod4 hd']
  simp [h1, h2, h3, h4, h5, h6, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm]

lemma qrows {i j k m : Fin 4} (hd : Dis i j k m) (v : Fin 4 → ℂ) :
    q v i = v j * v k * v m := by
  have hd' := hd
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  simp only [q, prod4 hd']
  simp [h1.symm, h2.symm, h3.symm]

lemma d1 {i j k m : Fin 4} (hd : Dis i j k m) : Dis j i k m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  exact ⟨h1.symm, h4, h5, h2, h3, h6⟩
lemma d2 {i j k m : Fin 4} (hd : Dis i j k m) : Dis k i j m := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  exact ⟨h2.symm, h4.symm, h6, h1, h3, h5⟩
lemma d3 {i j k m : Fin 4} (hd : Dis i j k m) : Dis m i j k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hd
  exact ⟨h3.symm, h5.symm, h6.symm, h1, h2, h4⟩

section
variable {l a b : ℂ}

lemma PE (ha : 4 * l * (a + 1) ^ 2 + a = 0) {i j k m : Fin 4} (hd : Dis i j k m) :
    P l (w a b i j) = 0 := by
  obtain ⟨e1, e2, e3, e4⟩ := wE (a := a) (b := b) hd
  simp only [P, s, sum4 hd, e1, e2, e3, e4]
  linear_combination ha

lemma PB (hb : 4 * l * b + 12 * l + 1 = 0) {i j k m : Fin 4} (hd : Dis i j k m) :
    P l (w a b i i) = 2 * b := by
  obtain ⟨e1, e2, e3, e4⟩ := wB (a := a) (b := b) hd
  simp only [P, s, sum4 hd, e1, e2, e3, e4]
  linear_combination (b + 3) * hb

lemma DB (hb : 4 * l * b + 12 * l + 1 = 0) {i j k m : Fin 4} (hd : Dis i j k m) :
    D l (w a b i i) = b + 1 := by
  obtain ⟨e1, e2, e3, e4⟩ := wB (a := a) (b := b) hd
  simp only [D, s, sum4 hd, e1, e2, e3, e4]
  linear_combination 2 * hb

lemma singE (ha : 4 * l * (a + 1) ^ 2 + a = 0) {i j k m : Fin 4} (hd : Dis i j k m) :
    IsSing l (w a b i j) := by
  obtain ⟨e1, e2, e3, e4⟩ := wE (a := a) (b := b) hd
  rw [sing_iff, PE ha hd]
  refine ⟨by simp [pr, prod4 hd, e3], fun x => ?_⟩
  rcases cases4 hd x with rfl | rfl | rfl | rfl
  · simp [qrows hd, e3]
  · simp [qrows (d1 hd), e3]
  · simp [qrows (d2 hd), e4]
  · simp [qrows (d3 hd), e3]

lemma singB (hb : 4 * l * b + 12 * l + 1 = 0) {i j k m : Fin 4} (hd : Dis i j k m) :
    IsSing l (w a b i i) := by
  obtain ⟨e1, e2, e3, e4⟩ := wB (a := a) (b := b) hd
  rw [sing_iff, PB hb hd, DB hb hd]
  refine ⟨?_, fun x => ?_⟩
  · simp only [pr, prod4 hd, e1, e2, e3, e4]
    linear_combination b * hb
  rcases cases4 hd x with rfl | rfl | rfl | rfl
  · simp only [qrows hd, e1, e2, e3, e4]
    linear_combination hb
  · simp only [qrows (d1 hd), e1, e2, e3, e4]
    linear_combination b * hb
  · simp only [qrows (d2 hd), e1, e2, e3, e4]
    linear_combination b * hb
  · simp only [qrows (d3 hd), e1, e2, e3, e4]
    linear_combination b * hb

lemma singW (ha : 4 * l * (a + 1) ^ 2 + a = 0) (hb : 4 * l * b + 12 * l + 1 = 0)
    (i j : Fin 4) : IsSing l (w a b i j) := by
  by_cases h : i = j
  · subst h
    obtain ⟨j, k, m, hd⟩ := compl1 i
    exact singB hb hd
  · obtain ⟨k, m, hd⟩ := compl2 i j h
    exact singE ha hd

lemma kerE (hl : l ≠ 0) (hK : 1 + 12 * l ≠ 0) (ha : 4 * l * (a + 1) ^ 2 + a = 0)
    (ha0 : a ≠ 0) (ha1 : a - 1 ≠ 0)
    {i j k m : Fin 4} (hd : Dis i j k m) (h : Fin 4 → ℂ)
    (H : ∀ x, ∑ y, eval (w a b i j) (pderiv y (pderiv x (quartic l))) * h y = 0) :
    ∃ c : ℂ, h = c • w a b i j := by
  obtain ⟨e1, e2, e3, e4⟩ := wE (a := a) (b := b) hd
  simp only [hess, PE ha hd] at H
  have Hi := H i
  have Hj := H j
  have Hk := H k
  have Hm := H m
  rw [Rrows hd] at Hi
  rw [Rrows (d1 hd)] at Hj
  rw [Rrows (d2 hd)] at Hk
  rw [Rrows (d3 hd)] at Hm
  simp only [e1, e2, e3, e4] at Hi Hj Hk Hm
  have hT : T l (w a b i j) h = 0 := by
    have : (2 * l * (a - 1)) * T l (w a b i j) h = 0 := by linear_combination Hi - Hj
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hl) ha1)
  rw [hT] at Hk Hm
  have hm : h m = 0 := by
    have : ((1 + 12 * l) * a) * h m = 0 := by linear_combination Hk
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hK ha0)
  have hk : h k = 0 := by
    have : ((1 + 12 * l) * a) * h k = 0 := by linear_combination Hm
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hK ha0)
  simp only [T, D, s, sum4 hd, e1, e2, e3, e4, hm, hk] at hT
  have hj : h j = h i * a := by
    have : (a - 1) * (h j - h i * a) = 0 := by
      linear_combination (-(a + 1)) * hT + 2 * (h i + h j) * ha
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha1)
  refine ⟨h i, funext fun x => ?_⟩
  rcases cases4 hd x with rfl | rfl | rfl | rfl <;> simp [e1, e2, e3, e4, hm, hk, hj]

lemma kerB (hl : l ≠ 0) (h16 : 1 + 16 * l ≠ 0) (hb : 4 * l * b + 12 * l + 1 = 0)
    (hb0 : b ≠ 0)
    {i j k m : Fin 4} (hd : Dis i j k m) (h : Fin 4 → ℂ)
    (H : ∀ x, ∑ y, eval (w a b i i) (pderiv y (pderiv x (quartic l))) * h y = 0) :
    ∃ c : ℂ, h = c • w a b i i := by
  obtain ⟨e1, e2, e3, e4⟩ := wB (a := a) (b := b) hd
  simp only [hess, PB hb hd, DB hb hd] at H
  have Hi := H i
  have Hj := H j
  have Hk := H k
  have Hm := H m
  rw [Rrows hd] at Hi
  rw [Rrows (d1 hd)] at Hj
  rw [Rrows (d2 hd)] at Hk
  rw [Rrows (d3 hd)] at Hm
  simp only [e1, e2, e3, e4] at Hi Hj Hk Hm
  have hk : h k = h j := by
    have : ((1 + 16 * l) * b) * (h k - h j) = 0 := by linear_combination Hj - Hk
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h16 hb0))
  have hm : h m = h j := by
    have : ((1 + 16 * l) * b) * (h m - h j) = 0 := by linear_combination Hj - Hm
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero h16 hb0))
  simp only [T, DB hb hd, s, sum4 hd, e1, e2, e3, e4, hm, hk] at Hi
  have hi : h i = h j * b := by
    have : (-6 * l * (1 + 16 * l)) * (h i - h j * b) = 0 := by
      linear_combination Hi - (3 * h j + 8 * l * h i) * hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) hl) h16))
  refine ⟨h j, funext fun x => ?_⟩
  rcases cases4 hd x with rfl | rfl | rfl | rfl <;> simp [e1, e2, e3, e4, hm, hk, hi]

lemma mkE (ha : 4 * l * (a + 1) ^ 2 + a = 0)
    {i j k m : Fin 4} (hd : Dis i j k m) (v : Fin 4 → ℂ) (hv : v ≠ 0) (hP : P l v = 0)
    (hk : v k = 0) (hm : v m = 0) : ∃ i j : Fin 4, ∃ c : ℂ, c ≠ 0 ∧ v = c • w a b i j := by
  simp only [P, s, sum4 hd, hk, hm] at hP
  have key : (v j - v i * a) * (v i - v j * a) = 0 := by
    linear_combination (a + 1) ^ 2 * hP - (v i + v j) ^ 2 * ha
  rcases mul_eq_zero.mp key with h | h
  · have hj := sub_eq_zero.mp h
    obtain ⟨e1, e2, e3, e4⟩ := wE (a := a) (b := b) hd
    have hf : v = v i • w a b i j := by
      funext x
      rcases cases4 hd x with rfl | rfl | rfl | rfl <;> simp [e1, e2, e3, e4, hm, hk, hj]
    refine ⟨i, j, v i, fun h0 => hv ?_, hf⟩
    rw [hf, h0, zero_smul]
  · have hj := sub_eq_zero.mp h
    obtain ⟨e1, e2, e3, e4⟩ := wE (a := a) (b := b) (d1 hd)
    have hf : v = v j • w a b j i := by
      funext x
      rcases cases4 hd x with rfl | rfl | rfl | rfl <;> simp [e1, e2, e3, e4, hm, hk, hj]
    refine ⟨j, i, v j, fun h0 => hv ?_, hf⟩
    rw [hf, h0, zero_smul]

lemma mkB (hl : l ≠ 0) (hb : 4 * l * b + 12 * l + 1 = 0)
    {i j k m : Fin 4} (hd : Dis i j k m) (v : Fin 4 → ℂ) (hv : v j ≠ 0)
    (hk : v k = v j) (hm : v m = v j) (hD : D l v = v i + v j) :
    ∃ i j : Fin 4, ∃ c : ℂ, c ≠ 0 ∧ v = c • w a b i j := by
  simp only [D, s, sum4 hd, hk, hm] at hD
  have hi : v i = v j * b := by
    have : (8 * l) * (v i - v j * b) = 0 := by linear_combination hD - 2 * v j * hb
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hl))
  obtain ⟨e1, e2, e3, e4⟩ := wB (a := a) (b := b) hd
  refine ⟨i, i, v j, hv, ?_⟩
  funext x
  rcases cases4 hd x with rfl | rfl | rfl | rfl <;> simp [e1, e2, e3, e4, hm, hk, hi]

lemma no22 (h16 : 1 + 16 * l ≠ 0)
    {i j k m : Fin 4} (hd : Dis i j k m) (v : Fin 4 → ℂ) (hv : v i ≠ 0)
    (hj : v j = v i) (hm : v m = v k) (hD : D l v = v i + v k)
    (hQ : (1 + 12 * l) * pr v + l * (P l v) ^ 2 = 0) : False := by
  simp only [D, s, sum4 hd, hj, hm] at hD
  have hk : v k = - v i := by
    have : (1 + 16 * l) * (v i + v k) = 0 := by linear_combination hD
    have := (mul_eq_zero.mp this).resolve_left h16
    linear_combination this
  simp only [P, pr, s, sum4 hd, prod4 hd, hj, hm, hk] at hQ
  have : (1 + 16 * l) * (v i) ^ 4 = 0 := by linear_combination hQ
  exact (mul_ne_zero h16 (pow_ne_zero 4 hv)) this

lemma no40 (h16 : 1 + 16 * l ≠ 0) (v : Fin 4 → ℂ) (hv : v 0 ≠ 0)
    (h1 : v 1 = v 0) (h2 : v 2 = v 0) (h3 : v 3 = v 0)
    (hQ : (1 + 12 * l) * pr v + l * (P l v) ^ 2 = 0) : False := by
  simp only [P, pr, s, Fin.sum_univ_four, Fin.prod_univ_four, h1, h2, h3] at hQ
  have : (1 + 16 * l) ^ 3 * (v 0) ^ 4 = 0 := by linear_combination hQ
  exact (mul_ne_zero (pow_ne_zero 3 h16) (pow_ne_zero 4 hv)) this

lemma classify (hl : l ≠ 0) (hK : 1 + 12 * l ≠ 0) (h16 : 1 + 16 * l ≠ 0)
    (ha : 4 * l * (a + 1) ^ 2 + a = 0) (hb : 4 * l * b + 12 * l + 1 = 0)
    (v : Fin 4 → ℂ) (hv : v ≠ 0) (hs : IsSing l v) :
    ∃ i j : Fin 4, ∃ c : ℂ, c ≠ 0 ∧ v = c • w a b i j := by
  rw [sing_iff] at hs
  obtain ⟨hQ, hG⟩ := hs
  by_cases hP : P l v = 0
  · have hq : ∀ x, ∃ z, z ≠ x ∧ v z = 0 := by
      intro x
      have h := hG x
      rw [hP] at h
      have h' : q v x = 0 := by
        have : (1 + 12 * l) * q v x = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_left hK
      obtain ⟨z, -, hz⟩ := Finset.prod_eq_zero_iff.mp h'
      by_cases hzx : z = x
      · simp [hzx] at hz
      · exact ⟨z, hzx, by simpa [hzx] using hz⟩
    obtain ⟨k, -, hk⟩ := hq 0
    obtain ⟨m, hmk, hm⟩ := hq k
    obtain ⟨i, j, g1, g2, g3, g4, g5, g6⟩ := compl2 k m hmk.symm
    exact mkE ha (i := i) (j := j) (k := k) (m := m)
      ⟨g6, g2.symm, g4.symm, g3.symm, g5.symm, g1⟩ v hv hP hk hm
  · have hp : pr v ≠ 0 := by
      intro h
      rw [h] at hQ
      have : l * (P l v) ^ 2 = 0 := by linear_combination hQ
      exact (mul_ne_zero hl (pow_ne_zero 2 hP)) this
    have hne : ∀ x, v x ≠ 0 := fun x h => hp (Finset.prod_eq_zero (Finset.mem_univ x) h)
    have hqx : ∀ x, q v x * v x = pr v := by
      intro x
      obtain ⟨j, k, m, hd⟩ := compl1 x
      rw [qrows hd, pr, prod4 hd]
      ring
    have pair : ∀ x, v x = v 0 ∨ D l v = v 0 + v x := by
      intro x
      have : (2 * l * P l v) * ((v x - v 0) * (D l v - v 0 - v x)) = 0 := by
        linear_combination v x * hG x - v 0 * hG 0 - (1 + 12 * l) * hqx x
          + (1 + 12 * l) * hqx 0
      have := (mul_eq_zero.mp this).resolve_left
        (mul_ne_zero (mul_ne_zero two_ne_zero hl) hP)
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (by linear_combination h)
    rcases pair 1 with h1 | h1 <;> rcases pair 2 with h2 | h2 <;> rcases pair 3 with h3 | h3
    · exact (no40 h16 v (hne 0) h1 h2 h3 hQ).elim
    · exact mkB hl hb (i := 3) (j := 0) (k := 1) (m := 2) (by unfold Dis; decide) v (hne 0) h1 h2
        (by linear_combination h3)
    · exact mkB hl hb (i := 2) (j := 0) (k := 1) (m := 3) (by unfold Dis; decide) v (hne 0) h1 h3
        (by linear_combination h2)
    · exact (no22 h16 (i := 0) (j := 1) (k := 2) (m := 3) (by unfold Dis; decide) v (hne 0) h1
        (by linear_combination h2 - h3) h2 hQ).elim
    · exact mkB hl hb (i := 1) (j := 0) (k := 2) (m := 3) (by unfold Dis; decide) v (hne 0) h2 h3
        (by linear_combination h1)
    · exact (no22 h16 (i := 0) (j := 2) (k := 1) (m := 3) (by unfold Dis; decide) v (hne 0) h2
        (by linear_combination h1 - h3) h1 hQ).elim
    · exact (no22 h16 (i := 0) (j := 3) (k := 1) (m := 2) (by unfold Dis; decide) v (hne 0) h3
        (by linear_combination h1 - h2) h1 hQ).elim
    · exact mkB hl hb (i := 0) (j := 1) (k := 2) (m := 3) (by unfold Dis; decide) v (hne 1)
        (by linear_combination h1 - h2) (by linear_combination h1 - h3) h1

lemma P_smul (c : ℂ) (v : Fin 4 → ℂ) : P l (c • v) = c ^ 2 * P l v := by
  simp only [P, s, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring
lemma D_smul (c : ℂ) (v : Fin 4 → ℂ) : D l (c • v) = c * D l v := by
  simp only [D, s, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring
lemma pr_smul (c : ℂ) (v : Fin 4 → ℂ) : pr (c • v) = c ^ 4 * pr v := by
  simp only [pr, Fin.prod_univ_four, Pi.smul_apply, smul_eq_mul]; ring
lemma q_smul (c : ℂ) (v : Fin 4 → ℂ) (i : Fin 4) : q (c • v) i = c ^ 3 * q v i := by
  obtain ⟨j, k, m, hd⟩ := compl1 i
  simp only [qrows hd, Pi.smul_apply, smul_eq_mul]; ring
lemma R_smul (c : ℂ) (v h : Fin 4 → ℂ) (i : Fin 4) : R (c • v) h i = c ^ 2 * R v h i := by
  obtain ⟨j, k, m, hd⟩ := compl1 i
  simp only [Rrows hd, Pi.smul_apply, smul_eq_mul]; ring
lemma T_smul (c : ℂ) (v h : Fin 4 → ℂ) : T l (c • v) h = c * T l v h := by
  simp only [T, D_smul, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]; ring

lemma sing_smul (c : ℂ) (v : Fin 4 → ℂ) (h : IsSing l v) : IsSing l (c • v) := by
  rw [sing_iff] at h ⊢
  refine ⟨?_, fun i => ?_⟩
  · rw [P_smul, pr_smul]; linear_combination c ^ 4 * h.1
  · rw [P_smul, D_smul, q_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination c ^ 3 * h.2 i

lemma node (hl : l ≠ 0) (hK : 1 + 12 * l ≠ 0) (h16 : 1 + 16 * l ≠ 0)
    (ha : 4 * l * (a + 1) ^ 2 + a = 0) (hb : 4 * l * b + 12 * l + 1 = 0)
    (ha0 : a ≠ 0) (ha1 : a - 1 ≠ 0) (hb0 : b ≠ 0)
    (v : Fin 4 → ℂ) (hv : v ≠ 0) (hs : IsSing l v) : IsNode l v := by
  refine ⟨hs, fun h H => ?_⟩
  obtain ⟨i, j, c, hc, rfl⟩ := classify hl hK h16 ha hb v hv hs
  have H' : ∀ x, ∑ y, eval (w a b i j) (pderiv y (pderiv x (quartic l))) * h y = 0 := by
    intro x
    have hx := H x
    rw [hess, P_smul, D_smul, R_smul, T_smul, Pi.smul_apply, smul_eq_mul] at hx
    rw [hess]
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hc)
    linear_combination hx
  have : ∃ c : ℂ, h = c • w a b i j := by
    by_cases hij : i = j
    · subst hij
      obtain ⟨j, k, m, hd⟩ := compl1 i
      exact kerB hl h16 hb hb0 hd h H'
    · obtain ⟨k, m, hd⟩ := compl2 i j hij
      exact kerE hl hK ha ha0 ha1 hd h H'
  obtain ⟨t, ht⟩ := this
  refine ⟨t / c, ?_⟩
  rw [ht, smul_smul, div_mul_cancel₀ _ hc]

lemma w_ne (i j : Fin 4) : w a b i j ≠ 0 := by
  intro h
  by_cases hij : i = j
  · subst hij
    obtain ⟨j, k, m, hd⟩ := compl1 i
    have := congrFun h j
    rw [(wB hd).2.1] at this
    simp at this
  · obtain ⟨k, m, hd⟩ := compl2 i j hij
    have := congrFun h i
    rw [(wE hd).1] at this
    simp at this

lemma w_inj (ha0 : a ≠ 0) (ha1 : a - 1 ≠ 0) (ha2 : a + 1 ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1)
    {i j i' j' : Fin 4} {c : ℂ} (h : c • w a b i' j' = w a b i j) : i = i' ∧ j = j' := by
  have hc : c ≠ 0 := by
    rintro rfl
    exact w_ne (a := a) (b := b) i j (by rw [← h, zero_smul])
  have hx : ∀ x, c * w a b i' j' x = w a b i j x := fun x => congrFun h x
  have diag : ∀ i x, w a b i i x ≠ 0 := by
    intro i x
    by_cases hxi : x = i <;> simp [w, hxi, hb0]
  by_cases hij : i = j
  · subst hij
    by_cases hij' : i' = j'
    · subst hij'
      by_cases hii : i = i'
      · exact ⟨hii, hii⟩
      · exfalso
        obtain ⟨k, m, hd⟩ := compl2 i i' hii
        have h1 := hx i
        have h2 := hx k
        rw [(wB hd).1, (wB (d1 hd)).2.1] at h1
        rw [(wB hd).2.2.1, (wB (d1 hd)).2.2.1] at h2
        exact hb1 (by linear_combination h2 - h1)
    · exfalso
      obtain ⟨k, m, hd⟩ := compl2 i' j' hij'
      have h1 := hx k
      rw [(wE hd).2.2.1, mul_zero] at h1
      exact diag i k h1.symm
  · obtain ⟨k, m, hd⟩ := compl2 i j hij
    obtain ⟨e1, e2, e3, e4⟩ := wE (a := a) (b := b) hd
    by_cases hij' : i' = j'
    · exfalso
      subst hij'
      have h1 := hx k
      rw [e3] at h1
      exact mul_ne_zero hc (diag i' k) h1
    · obtain ⟨k', m', hd'⟩ := compl2 i' j' hij'
      obtain ⟨f1, f2, f3, f4⟩ := wE (a := a) (b := b) hd'
      have h1 := hx i
      have h2 := hx j
      rw [e1] at h1
      rw [e2] at h2
      rcases cases4 hd' i with g | g | g | g
      · rcases cases4 hd' j with g' | g' | g' | g'
        · exact (hij (g.trans g'.symm)).elim
        · exact ⟨g, g'⟩
        · rw [g', f3, mul_zero] at h2; exact (ha0 h2.symm).elim
        · rw [g', f4, mul_zero] at h2; exact (ha0 h2.symm).elim
      · rcases cases4 hd' j with g' | g' | g' | g'
        · exfalso
          rw [g, f2] at h1
          rw [g', f1] at h2
          have : (a - 1) * (a + 1) = 0 := by linear_combination h1 - a * h2
          exact mul_ne_zero ha1 ha2 this
        · exact (hij (g.trans g'.symm)).elim
        · rw [g', f3, mul_zero] at h2; exact (ha0 h2.symm).elim
        · rw [g', f4, mul_zero] at h2; exact (ha0 h2.symm).elim
      · rw [g, f3, mul_zero] at h1; exact (zero_ne_one h1).elim
      · rw [g, f4, mul_zero] at h1; exact (zero_ne_one h1).elim

lemma count (hl : l ≠ 0) (hK : 1 + 12 * l ≠ 0) (h16 : 1 + 16 * l ≠ 0)
    (ha : 4 * l * (a + 1) ^ 2 + a = 0) (hb : 4 * l * b + 12 * l + 1 = 0)
    (ha0 : a ≠ 0) (ha1 : a - 1 ≠ 0) (ha2 : a + 1 ≠ 0) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    {p : Projectivization ℂ (Fin 4 → ℂ) | IsSing l p.rep}.ncard = 16 := by
  let g : Fin 4 × Fin 4 → Projectivization ℂ (Fin 4 → ℂ) :=
    fun x => Projectivization.mk ℂ (w a b x.1 x.2) (w_ne x.1 x.2)
  have hg : Function.Injective g := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    obtain ⟨h1, h2⟩ := w_inj ha0 ha1 ha2 hb0 hb1 hc
    simp only at h1 h2
    rw [h1, h2]
  have hr : {p : Projectivization ℂ (Fin 4 → ℂ) | IsSing l p.rep} = g '' Set.univ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.image_univ, Set.mem_range]
    constructor
    · intro hp
      obtain ⟨i, j, c, hc, h⟩ := classify hl hK h16 ha hb p.rep p.rep_nonzero hp
      refine ⟨(i, j), ?_⟩
      symm
      rw [← p.mk_rep]
      exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨c, h.symm⟩
    · rintro ⟨⟨i, j⟩, rfl⟩
      obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ (w a b i j) (w_ne i j)
      change IsSing l (Projectivization.mk ℂ (w a b i j) (w_ne i j)).rep
      rw [← hc]
      exact sing_smul (c : ℂ) _ (singW ha hb i j)
  rw [hr, Set.ncard_image_of_injective _ hg, Set.ncard_univ]
  simp

end

end OMA.P_mo_408674_c2

open OMA.P_mo_408674_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_408674_c2.main := by
  refine ⟨by simp [quartic], fun l hl h12 h16' => ?_⟩
  have hK : 1 + 12 * l ≠ 0 := fun h => h12 (by linear_combination h / 12)
  have h16 : 1 + 16 * l ≠ 0 := fun h => h16' (by linear_combination h / 16)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (1 + 16 * l) (n := 2) (by norm_num)
  obtain ⟨a, ha⟩ : ∃ a : ℂ, 4 * l * (a + 1) ^ 2 + a = 0 := by
    refine ⟨(-(8 * l + 1) + t) / (8 * l), ?_⟩
    field_simp
    linear_combination 4 * ht
  obtain ⟨b, hb⟩ : ∃ b : ℂ, 4 * l * b + 12 * l + 1 = 0 := by
    refine ⟨-(12 * l + 1) / (4 * l), ?_⟩
    field_simp
    ring
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hl (by linear_combination ha / 4)
  have ha1 : a - 1 ≠ 0 := by
    intro h
    obtain rfl : a = 1 := sub_eq_zero.mp h
    exact h16 (by linear_combination ha)
  have ha2 : a + 1 ≠ 0 := by
    intro h
    obtain rfl : a = -1 := by linear_combination h
    norm_num at ha
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hK (by linear_combination hb)
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact h16 (by linear_combination hb)
  exact ⟨count hl hK h16 ha hb ha0 ha1 ha2 hb0 hb1,
    fun v hv hs => node hl hK h16 ha hb ha0 ha1 hb0 v hv hs⟩
