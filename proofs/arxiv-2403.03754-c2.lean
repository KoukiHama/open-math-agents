import OMAStatements.S_arxiv_2403_03754_c2

open OMA.S_arxiv_2403_03754_c2

namespace OMA.P_arxiv_2403_03754_c2

open LaurentPolynomial Polynomial

section green
variable {K : Type*} [Field K]

def lev (q k : ℕ) : ℕ := if k < q then k else k - q

def bb (T : K) (x y : ℕ) (u : K) : K :=
  if x % 2 = 0 then (if y % 2 = 0 then (1 + T * u) / (1 + T) else T * (1 - u) / (1 + T))
  else (if y % 2 = 0 then (1 - u) / (1 + T) else (T + u) / (1 + T))

def HH (T : K) (q a x b y : ℕ) : K :=
  (if a ≤ b then bb T x y ((-T) ^ b / (-T) ^ a) else 0)
    + bb T x 1 ((-T) ^ q / (-T) ^ a) * bb T 1 y ((-T) ^ b) * (1 + T) / (1 - (-T) ^ q)

def gg (T : K) (q k v : ℕ) : K := HH T q (lev q k) k (lev q v) v

lemma HH_congr (T : K) (q a b : ℕ) {x x' y y' : ℕ} (h : x % 2 = x' % 2) (h' : y % 2 = y' % 2) :
    HH T q a x b y = HH T q a x' b y' := by
  unfold HH bb
  rw [h, h']

lemma HH_even (T : K) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ) (hq : 1 - (-T) ^ q ≠ 0) (a b y : ℕ) :
    HH T q a 0 b y = (if a = b ∧ y % 2 = 0 then 1 else 0)
      + T * HH T q (a + 1) 1 b y + (1 - T) * HH T q (a + 1) 0 b y := by
  have ha : (-T) ^ a ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h0)
  have hb : (-T) ^ b ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h0)
  unfold HH bb
  rw [pow_succ (-T) a]
  generalize hw : (-T) ^ q = w at *
  rcases lt_trichotomy a b with h | h | h
  · have e1 : a ≤ b := h.le
    have e2 : a + 1 ≤ b := h
    have e3 : a ≠ b := h.ne
    generalize (-T) ^ a = u at *
    generalize (-T) ^ b = v at *
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [e1, e2, e3, hy] <;> field_simp <;> ring
  · subst h
    generalize (-T) ^ a = u at *
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hy] <;> field_simp <;> ring
  · have e1 : ¬ a ≤ b := by omega
    have e2 : ¬ a + 1 ≤ b := by omega
    have e3 : a ≠ b := by omega
    generalize (-T) ^ a = u at *
    generalize (-T) ^ b = v at *
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [e1, e2, e3, hy] <;> field_simp <;> ring

lemma HH_odd (T : K) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ) (hq : 1 - (-T) ^ q ≠ 0) (a b y : ℕ) :
    HH T q a 1 b y = (if a = b ∧ y % 2 = 1 then 1 else 0) + HH T q (a + 1) 0 b y := by
  have ha : (-T) ^ a ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h0)
  have hb : (-T) ^ b ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h0)
  unfold HH bb
  rw [pow_succ (-T) a]
  generalize hw : (-T) ^ q = w at *
  rcases lt_trichotomy a b with h | h | h
  · have e1 : a ≤ b := h.le
    have e2 : a + 1 ≤ b := h
    have e3 : a ≠ b := h.ne
    generalize (-T) ^ a = u at *
    generalize (-T) ^ b = v at *
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [e1, e2, e3, hy] <;> field_simp <;> ring
  · subst h
    generalize (-T) ^ a = u at *
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [hy] <;> field_simp <;> ring
  · have e1 : ¬ a ≤ b := by omega
    have e2 : ¬ a + 1 ≤ b := by omega
    have e3 : a ≠ b := by omega
    generalize (-T) ^ a = u at *
    generalize (-T) ^ b = v at *
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [e1, e2, e3, hy] <;> field_simp <;> ring

lemma HH_wrap (T : K) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ) (hq : 1 - (-T) ^ q ≠ 0) (b y : ℕ)
    (hb : b < q ∨ (b = q ∧ y % 2 = 0)) :
    HH T q 0 1 b y = HH T q q 1 b y := by
  have hw : (-T) ^ q ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h0)
  unfold HH bb
  rcases hb with h | ⟨rfl, hy⟩
  · have e : ¬ q ≤ b := by omega
    generalize (-T) ^ q = w at *
    generalize (-T) ^ b = v at *
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [e, hy] <;> field_simp <;> ring
  · generalize (-T) ^ b = w at *
    simp [hy]; field_simp; ring

lemma HH_last (T : K) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ) (b y : ℕ)
    (hb : b < q ∨ (b = q ∧ y % 2 = 0)) :
    HH T q q 0 b y = if b = q then 1 else 0 := by
  have hw : (-T) ^ q ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h0)
  unfold HH bb
  rcases hb with h | ⟨rfl, hy⟩
  · have e : ¬ q ≤ b := by omega
    have e' : b ≠ q := by omega
    simp [e, e', hw]
  · simp [hy, hw, h1]

lemma lev_cases (q v : ℕ) (hodd : q % 2 = 1) (hv : v ≤ 2 * q) :
    lev q v < q ∨ (lev q v = q ∧ v % 2 = 0) := by
  unfold lev; split_ifs <;> omega

/-- value of `gg` at the strand `k`, reached at height `a` -/
lemma gg_eq (T : K) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ) (hq : 1 - (-T) ^ q ≠ 0)
    (hodd : q % 2 = 1) (k v a x : ℕ) (hv : v ≤ 2 * q) (hx : k % 2 = x % 2)
    (ha : lev q k = a ∨ (k = q ∧ a = q)) :
    gg T q k v = HH T q a x (lev q v) v := by
  rcases ha with h | ⟨hk, ha⟩
  · unfold gg; rw [h]; exact HH_congr T q _ _ hx rfl
  · have h3 : lev q k = 0 := by rw [hk]; simp [lev]
    unfold gg
    rw [h3, ha, HH_congr T q 0 _ (x' := 1) (y' := v) (by omega) rfl,
      HH_wrap T h0 h1 q hq _ _ (lev_cases q v hodd hv)]
    exact HH_congr T q _ _ (by omega) rfl

lemma gg_even (T : K) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ) (hq : 1 - (-T) ^ q ≠ 0)
    (hodd : q % 2 = 1) (k v : ℕ) (hv : v ≤ 2 * q) (hk : k < 2 * q) (hx : k % 2 = 0) :
    gg T q k v = (if k = v then 1 else 0) + T * gg T q (k + 1) v
      + (1 - T) * gg T q (if k < q then k + q + 1 else k - q + 1) v := by
  rw [gg_eq T h0 h1 q hq hodd k v (lev q k) 0 hv hx (Or.inl rfl),
    gg_eq T h0 h1 q hq hodd (k + 1) v (lev q k + 1) 1 hv (by omega)
      (by unfold lev; split_ifs <;> omega),
    gg_eq T h0 h1 q hq hodd (if k < q then k + q + 1 else k - q + 1) v (lev q k + 1) 0 hv
      (by split_ifs <;> omega) (by unfold lev; split_ifs <;> omega),
    HH_even T h0 h1 q hq]
  have : (lev q k = lev q v ∧ v % 2 = 0) ↔ k = v := by
    constructor
    · unfold lev; split_ifs <;> omega
    · rintro rfl; exact ⟨rfl, hx⟩
  simp only [this]

lemma gg_odd (T : K) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ) (hq : 1 - (-T) ^ q ≠ 0)
    (hodd : q % 2 = 1) (k v : ℕ) (hv : v ≤ 2 * q) (hk : k < 2 * q) (hx : k % 2 = 1) :
    gg T q k v = (if k = v then 1 else 0) + gg T q (k + 1) v := by
  rw [gg_eq T h0 h1 q hq hodd k v (lev q k) 1 hv hx (Or.inl rfl),
    gg_eq T h0 h1 q hq hodd (k + 1) v (lev q k + 1) 0 hv (by omega)
      (by unfold lev; split_ifs <;> omega),
    HH_odd T h0 h1 q hq]
  have : (lev q k = lev q v ∧ v % 2 = 1) ↔ k = v := by
    constructor
    · unfold lev; split_ifs <;> omega
    · rintro rfl; exact ⟨rfl, hx⟩
  simp only [this]

lemma gg_last (T : K) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ) (hq : 1 - (-T) ^ q ≠ 0)
    (hodd : q % 2 = 1) (v : ℕ) (hv : v ≤ 2 * q) :
    gg T q (2 * q) v = if 2 * q = v then 1 else 0 := by
  rw [gg_eq T h0 h1 q hq hodd (2 * q) v q 0 hv (by omega) (by unfold lev; split_ifs <;> omega),
    HH_last T h0 h1 q _ _ (lev_cases q v hodd hv)]
  have : (lev q v = q) ↔ 2 * q = v := by
    unfold lev; split_ifs <;> omega
  simp only [this]

/-- the contribution of the crossing number `c` -/
def EE (T w u : K) : K := (-T * u - (w ^ 2 + 1) / 2 + T * w / u + w ^ 2 / u ^ 2) / (1 - w) ^ 2

lemma crossing (T : K) (h2 : (2 : K) ≠ 0) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (q : ℕ)
    (hq : 1 - (-T) ^ q ≠ 0) (c i j j' : ℕ) (hi : lev q i = c) (hj : lev q j = c)
    (hj' : lev q j' = c + 1) (pi : i % 2 = 0) (pj : j % 2 = 1) (pj' : j' % 2 = 0) :
    gg T q j i * (gg T q j' j + gg T q j j' - gg T q i j) - gg T q i i * (gg T q j j' - 1) - 1 / 2
      = EE T ((-T) ^ q) ((-T) ^ c) := by
  have ha : (-T) ^ c ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h0)
  unfold gg HH bb EE
  rw [hi, hj, hj', pow_succ (-T) c]
  generalize (-T) ^ q = w at *
  generalize (-T) ^ c = u at *
  simp [pi, pj, pj']
  field_simp
  ring

lemma sum_EE (T w : K) (h2 : (2 : K) ≠ 0) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (h1' : 1 - T ≠ 0) (hq : 1 - w ≠ 0) (m : ℕ) :
    ∑ c ∈ Finset.range m, EE T w ((-T) ^ c) =
      (-T * (1 - (-T) ^ m) / (1 + T) - m * (w ^ 2 + 1) / 2
        - T ^ 2 * w * (1 - (-T) ^ m) / ((-T) ^ m * (1 + T))
        + w ^ 2 * T ^ 2 * (1 - ((-T) ^ m) ^ 2) / (((-T) ^ m) ^ 2 * ((1 + T) * (1 - T)))) / (1 - w) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have ha : (-T) ^ m ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 h0)
    rw [Finset.sum_range_succ, ih, pow_succ (-T) m]
    unfold EE
    generalize (-T) ^ m = u at *
    push_cast
    field_simp
    ring

lemma total (T w S : K) (h2 : (2 : K) ≠ 0) (h0 : T ≠ 0) (h1 : 1 + T ≠ 0) (h1' : 1 - T ≠ 0) (hq : 1 - w ≠ 0)
    (hw : w ≠ 0) (t : ℕ) (hS : (1 - T ^ 2) * S = T ^ 2 - w ^ 2) :
    ((1 - w) / (1 + T)) ^ 2 * ((-T * (1 - w) / (1 + T) - ((2 * t + 1 : ℕ) : K) * (w ^ 2 + 1) / 2
        - T ^ 2 * w * (1 - w) / (w * (1 + T))
        + w ^ 2 * T ^ 2 * (1 - w ^ 2) / (w ^ 2 * ((1 + T) * (1 - T)))) / (1 - w) ^ 2
        + ((1 + T) / (1 - w) - 1 / 2)) = (-t * (1 + w ^ 2) + S) / (1 + T) ^ 2 := by
  have h3 : 1 - T ^ 2 ≠ 0 := by
    have : 1 - T ^ 2 = (1 + T) * (1 - T) := by ring
    rw [this]; exact mul_ne_zero h1 h1'
  have : S = (T ^ 2 - w ^ 2) / ((1 + T) * (1 - T)) := by
    rw [eq_div_iff (mul_ne_zero h1 h1')]; linear_combination hS
  rw [this]
  push_cast
  field_simp
  ring
end green
section torus
open Matrix

lemma X0 : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero

lemma polyne (p : ℚ[X]) (a : ℚ) (h : p.eval a ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 := by
  intro h'
  rw [map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)] at h'
  rw [h'] at h; simp at h

lemma X1 : (1 + RatFunc.X : RatFunc ℚ) ≠ 0 := by
  have := polyne (1 + Polynomial.X) 0 (by simp)
  simpa using this

lemma X1' : (1 - RatFunc.X : RatFunc ℚ) ≠ 0 := by
  have := polyne (1 - Polynomial.X) 0 (by simp)
  simpa using this

lemma Xq (q : ℕ) (hq : q ≠ 0) : (1 - (-RatFunc.X) ^ q : RatFunc ℚ) ≠ 0 := by
  have := polyne (1 - (-Polynomial.X) ^ q) 0 (by simp [hq])
  simpa using this

lemma single_mulVec' {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K]
    (i j k : n) (b : K) (w : n → K) :
    (Matrix.single i j b *ᵥ w) k = if i = k then b * w j else 0 := by
  rw [Matrix.single_mulVec]
  by_cases h : i = k
  · subst h; simp
  · simp [h, Function.update_apply, Ne.symm h]

lemma trans_mulVec (t : ℕ) (f : ℕ → RatFunc ℚ) (k : Fin (2 * (2 * t + 1) + 1)) :
    (transition (torusDiagram t) *ᵥ fun v => f v) k =
      if (k : ℕ) = 2 * (2 * t + 1) then 0 else
      if (k : ℕ) % 2 = 0 then RatFunc.X * f (k + 1)
        + (1 - RatFunc.X) * f (if (k : ℕ) < 2 * t + 1 then k + (2 * t + 1) + 1 else k - (2 * t + 1) + 1)
      else f (k + 1) := by
  unfold transition
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  simp only [Matrix.add_mulVec, Pi.add_apply, single_mulVec', Fin.val_succ]
  by_cases hk : (k : ℕ) = 2 * (2 * t + 1)
  · rw [if_pos hk]
    apply Finset.sum_eq_zero
    intro c _
    have e1 : ((torusDiagram t).overIn c).castSucc ≠ k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have e2 : ((torusDiagram t).underIn c).castSucc ≠ k := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [e1, e2]
  · rw [if_neg hk]
    have hk' := k.2
    have hl : lev (2 * t + 1) k < 2 * t + 1 := by unfold lev; split_ifs <;> omega
    rw [Finset.sum_eq_single (⟨lev (2 * t + 1) k, hl⟩ : Fin (2 * t + 1))]
    · rcases Nat.mod_two_eq_zero_or_one (k : ℕ) with hp | hp
      · have e1 : (((torusDiagram t).overIn ⟨lev (2 * t + 1) k, hl⟩ : Fin _) : ℕ) = k := by
          simp only [torusDiagram, lev]; split_ifs <;> simp <;> omega
        have e2 : (((torusDiagram t).underIn ⟨lev (2 * t + 1) k, hl⟩ : Fin _) : ℕ)
            = if (k : ℕ) < 2 * t + 1 then k + (2 * t + 1) else k - (2 * t + 1) := by
          simp only [torusDiagram, lev]; split_ifs <;> simp <;> omega
        have e1' : ((torusDiagram t).overIn ⟨lev (2 * t + 1) k, hl⟩).castSucc = k := Fin.ext (by simpa using e1)
        have e2' : ((torusDiagram t).underIn ⟨lev (2 * t + 1) k, hl⟩).castSucc ≠ k := by
          intro h; have := congrArg Fin.val h; simp only [Fin.val_castSucc, e2] at this
          split_ifs at this <;> omega
        rw [if_pos e1', if_pos e1', if_neg e2', if_pos hp, e1, e2]
        simp only [torusDiagram]
        split_ifs <;> simp
      · have e1 : (((torusDiagram t).underIn ⟨lev (2 * t + 1) k, hl⟩ : Fin _) : ℕ) = k := by
          simp only [torusDiagram, lev]; split_ifs <;> simp <;> omega
        have e1' : ((torusDiagram t).underIn ⟨lev (2 * t + 1) k, hl⟩).castSucc = k := Fin.ext (by simpa using e1)
        have e2' : ((torusDiagram t).overIn ⟨lev (2 * t + 1) k, hl⟩).castSucc ≠ k := by
          intro h; have := congrArg Fin.val h
          simp only [Fin.val_castSucc, torusDiagram, lev] at this
          split_ifs at this <;> simp at this <;> omega
        rw [if_neg e2', if_neg e2', if_pos e1', if_neg (by omega), e1]
        simp
    · intro c _ hc
      have hc' : (c : ℕ) ≠ lev (2 * t + 1) k := fun h => hc (Fin.ext h)
      have e1 : ((torusDiagram t).overIn c).castSucc ≠ k := by
        intro h; have := congrArg Fin.val h
        simp only [Fin.val_castSucc, torusDiagram] at this
        unfold lev at hc'
        split_ifs at this hc' <;> simp at this <;> omega
      have e2 : ((torusDiagram t).underIn c).castSucc ≠ k := by
        intro h; have := congrArg Fin.val h
        simp only [Fin.val_castSucc, torusDiagram] at this
        unfold lev at hc'
        split_ifs at this hc' <;> simp at this <;> omega
      simp [e1, e2]
    · simp

lemma mul_green (t : ℕ) : (1 - transition (torusDiagram t)) *
    (Matrix.of fun k v : Fin (2 * (2 * t + 1) + 1) => gg (RatFunc.X : RatFunc ℚ) (2 * t + 1) k v) = 1 := by
  ext k v
  have h := trans_mulVec t (fun k => gg (RatFunc.X : RatFunc ℚ) (2 * t + 1) k v) k
  have e : (transition (torusDiagram t) * (Matrix.of fun k v : Fin (2 * (2 * t + 1) + 1) =>
      gg (RatFunc.X : RatFunc ℚ) (2 * t + 1) k v)) k v =
      (transition (torusDiagram t) *ᵥ fun k => gg (RatFunc.X : RatFunc ℚ) (2 * t + 1) k v) k := rfl
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, e, h, Matrix.of_apply, Matrix.one_apply]
  have hv : (v : ℕ) ≤ 2 * (2 * t + 1) := by omega
  have hkv : (k = v) ↔ (k : ℕ) = v := Fin.ext_iff
  have hq := Xq (2 * t + 1) (by omega)
  simp only [hkv]
  by_cases hk : (k : ℕ) = 2 * (2 * t + 1)
  · rw [if_pos hk, hk, gg_last _ X0 X1 _ hq (by omega) _ hv, sub_zero]
  · rw [if_neg hk]
    rcases Nat.mod_two_eq_zero_or_one (k : ℕ) with hp | hp
    · rw [if_pos hp, gg_even _ X0 X1 _ hq (by omega) k v hv (by omega) hp]; ring
    · rw [if_neg (by omega), gg_odd _ X0 X1 _ hq (by omega) k v hv (by omega) hp]; ring

lemma green_eq (t : ℕ) (k v : Fin (2 * (2 * t + 1) + 1)) :
    green (torusDiagram t) k v = gg (RatFunc.X : RatFunc ℚ) (2 * t + 1) k v := by
  unfold green
  rw [Matrix.inv_eq_right_inv (mul_green t)]; rfl

lemma trans_apply (t : ℕ) (k v : Fin (2 * (2 * t + 1) + 1)) :
    transition (torusDiagram t) k v =
      (transition (torusDiagram t) *ᵥ fun w => (fun n : ℕ => if n = v then (1 : RatFunc ℚ) else 0) w) k := by
  simp [Matrix.mulVec, dotProduct, ← Fin.ext_iff]

lemma gg_mid (q : ℕ) (hq : q % 2 = 1) :
    gg (RatFunc.X : RatFunc ℚ) q q q = (1 + RatFunc.X) / (1 - (-RatFunc.X) ^ q) := by
  have h := Xq q (by omega)
  have h1 := X1
  have e : lev q q = 0 := by simp [lev]
  unfold gg HH bb
  rw [e]
  generalize (-RatFunc.X : RatFunc ℚ) ^ q = w at *
  simp [hq]
  field_simp
  ring

lemma det_one_of {n : ℕ} (N : Matrix (Fin n) (Fin n) (RatFunc ℚ)) (b : Fin n → ℕ)
    (h : ∀ i j, b j ≤ b i → N i j = if i = j then 1 else 0) : N.det = 1 := by
  have hb : N.BlockTriangular b := by
    intro i j hij
    rw [h i j hij.le, if_neg]
    rintro rfl; exact lt_irrefl _ hij
  rw [hb.det]
  apply Finset.prod_eq_one
  intro a _
  have : N.toSquareBlock b a = 1 := by
    ext i j
    rw [Matrix.toSquareBlock_def, Matrix.of_apply, h _ _ (by rw [i.2, j.2]), Matrix.one_apply]
    simp [Subtype.ext_iff]
  rw [this, Matrix.det_one]

lemma det_eq (t : ℕ) : (1 - transition (torusDiagram t)).det
    = (1 - (-RatFunc.X) ^ (2 * t + 1)) / (1 + RatFunc.X) := by
  set M := 1 - transition (torusDiagram t) with hM
  set G := (Matrix.of fun k v : Fin (2 * (2 * t + 1) + 1) => gg (RatFunc.X : RatFunc ℚ) (2 * t + 1) k v) with hG
  have hMG : M * G = 1 := mul_green t
  have hadj : M.adjugate = M.det • G := by
    calc M.adjugate = M.adjugate * (M * G) := by rw [hMG, Matrix.mul_one]
      _ = M.det • G := by rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  let m : Fin (2 * (2 * t + 1) + 1) := ⟨2 * t + 1, by omega⟩
  have h1 : M.adjugate m m = 1 := by
    rw [Matrix.adjugate_apply]
    apply det_one_of _ (fun k => if (k : ℕ) ≤ 2 * t + 1 then (k : ℕ) else k - (2 * t + 1))
    intro i j hij
    by_cases him : i = m
    · subst him
      rw [Matrix.updateRow_self, Pi.single_apply]
      simp only [eq_comm]
    · rw [Matrix.updateRow_ne him, hM, Matrix.sub_apply, Matrix.one_apply, trans_apply,
        trans_mulVec t (fun n : ℕ => if n = (j : ℕ) then (1 : RatFunc ℚ) else 0)]
      have him' : (i : ℕ) ≠ 2 * t + 1 := fun h => him (Fin.ext h)
      have hj := j.2
      have hi := i.2
      rw [sub_eq_self]
      by_cases hk : (i : ℕ) = 2 * (2 * t + 1)
      · rw [if_pos hk]
      · rw [if_neg hk]
        have a1 : (i : ℕ) + 1 ≠ j := by split_ifs at hij <;> omega
        have a2 : (i : ℕ) % 2 = 0 → (if (i : ℕ) < 2 * t + 1 then (i : ℕ) + (2 * t + 1) + 1 else i - (2 * t + 1) + 1) ≠ j := by
          intro _; split_ifs at hij ⊢ <;> omega
        by_cases hp : (i : ℕ) % 2 = 0
        · rw [if_pos hp, if_neg a1, if_neg (a2 hp)]; simp
        · rw [if_neg hp, if_neg a1]
  have h2 : M.det * ((1 + RatFunc.X) / (1 - (-RatFunc.X) ^ (2 * t + 1))) = 1 := by
    rw [← gg_mid (2 * t + 1) (by omega), ← h1, hadj]; rfl
  have h3 := Xq (2 * t + 1) (by omega)
  have h4 := X1
  field_simp at h2 ⊢
  linear_combination h2

lemma R1_eq (t : ℕ) (c : Fin (2 * t + 1)) :
    R1 (torusDiagram t) c = EE (RatFunc.X : RatFunc ℚ) ((-RatFunc.X) ^ (2 * t + 1)) ((-RatFunc.X) ^ (c : ℕ)) := by
  have hc := c.2
  rw [← crossing (RatFunc.X : RatFunc ℚ) two_ne_zero X0 X1 (2 * t + 1) (Xq _ (by omega)) c
    ((torusDiagram t).overIn c) ((torusDiagram t).underIn c) ((torusDiagram t).underIn c + 1)
    (by simp only [torusDiagram, lev]; split_ifs <;> simp_all <;> omega)
    (by simp only [torusDiagram, lev]; split_ifs <;> simp_all <;> omega)
    (by simp only [torusDiagram, lev]; split_ifs <;> simp_all <;> omega)
    (by simp only [torusDiagram]; split_ifs <;> simp <;> omega)
    (by simp only [torusDiagram]; split_ifs <;> simp <;> omega)
    (by simp only [torusDiagram]; split_ifs <;> simp <;> omega)]
  unfold R1
  simp only [green_eq, Fin.val_castSucc, Fin.val_succ]
  have : (torusDiagram t).sign c = 1 := rfl
  rw [this]; simp

lemma rho1_eq (t : ℕ) (S : RatFunc ℚ)
    (hS : (1 - RatFunc.X ^ 2) * S = RatFunc.X ^ 2 - ((-RatFunc.X) ^ (2 * t + 1)) ^ 2) :
    rho1 (torusDiagram t) * ((1 + RatFunc.X) ^ 2 * RatFunc.X ^ (2 * t)) =
      -(t : RatFunc ℚ) * (1 + RatFunc.X ^ (4 * t + 2)) + S := by
  let m : Fin (2 * (2 * t + 1) + 1) := ⟨2 * t + 1, by omega⟩
  have hturn : ∀ k, (torusDiagram t).turning k = if k = m then -1 else 0 := by
    intro k; simp [torusDiagram, m, Fin.ext_iff]
  have h1 : totalTurning (torusDiagram t) = -1 := by
    unfold totalTurning; simp [hturn]
  have h2 : writhe (torusDiagram t) = 2 * t + 1 := by
    unfold writhe
    have : ∀ c, (torusDiagram t).sign c = 1 := fun _ => rfl
    simp [this]
  have h3 : ∑ k, ((torusDiagram t).turning k : RatFunc ℚ) * (green (torusDiagram t) k k - 1 / 2)
      = -((1 + RatFunc.X) / (1 - (-RatFunc.X) ^ (2 * t + 1)) - 1 / 2) := by
    rw [Finset.sum_eq_single m]
    · rw [hturn, if_pos rfl, green_eq, ← gg_mid (2 * t + 1) (by omega)]; simp [m]
    · intro k _ hk; rw [hturn, if_neg hk]; simp
    · simp
  have h4 : ∑ c, R1 (torusDiagram t) c = ∑ c ∈ Finset.range (2 * t + 1),
      EE (RatFunc.X : RatFunc ℚ) ((-RatFunc.X) ^ (2 * t + 1)) ((-RatFunc.X) ^ c) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun c _ => R1_eq t c
  have hq := Xq (2 * t + 1) (by omega)
  have h5 := total (RatFunc.X : RatFunc ℚ) ((-RatFunc.X) ^ (2 * t + 1)) S two_ne_zero X0 X1 X1' hq
    (pow_ne_zero _ (neg_ne_zero.2 X0)) t hS
  have h6 : ((-(-1) : ℤ) - (2 * t + 1)) / 2 = -(t : ℤ) := by omega
  unfold rho1 alexander
  rw [h1, h2, h3, h4, sum_EE _ _ two_ne_zero X0 X1 X1' hq, det_eq, h6, sub_neg_eq_add, mul_pow,
    mul_assoc (((RatFunc.X : RatFunc ℚ) ^ (-(t : ℤ))) ^ 2)
      (((1 - (-RatFunc.X) ^ (2 * t + 1)) / (1 + RatFunc.X)) ^ 2), h5]
  have h7 : ((-RatFunc.X : RatFunc ℚ) ^ (2 * t + 1)) ^ 2 = RatFunc.X ^ (4 * t + 2) := by
    rw [← pow_mul, Even.neg_pow ⟨2 * t + 1, by ring⟩]; congr 1; ring
  rw [h7]
  have h8 : ((RatFunc.X : RatFunc ℚ) ^ (-(t : ℤ))) ^ 2 * RatFunc.X ^ (2 * t) = 1 := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow, ← pow_mul, mul_comm t 2]
    exact inv_mul_cancel₀ (pow_ne_zero _ X0)
  have h9 := X1
  calc _ = (((RatFunc.X : RatFunc ℚ) ^ (-(t : ℤ))) ^ 2 * RatFunc.X ^ (2 * t)) *
        ((-(t : RatFunc ℚ) * (1 + RatFunc.X ^ (4 * t + 2)) + S) / (1 + RatFunc.X) ^ 2 * (1 + RatFunc.X) ^ 2) := by ring
    _ = _ := by rw [h8, one_mul, div_mul_cancel₀ _ (pow_ne_zero _ h9)]
end torus
section laurent

lemma sum_fold {M : Type*} [AddCommMonoid M] (t : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 (2 * t), f k = ∑ k ∈ Finset.Icc 1 t, (f k + f (2 * t + 1 - k)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_filter_add_sum_filter_not _ (fun k => k ≤ t)]
  congr 1
  · apply Finset.sum_congr _ fun _ _ => rfl
    ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  · apply Finset.sum_nbij' (fun k => 2 * t + 1 - k) (fun k => 2 * t + 1 - k)
    · intro k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · intro k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · intro k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    · intro k; simp only [Finset.mem_Icc]; omega
    · intro k; simp only [Finset.mem_filter, Finset.mem_Icc]; intro h; congr 1; omega

noncomputable def geo (k : ℕ) : ℤ[T;T⁻¹] := ∑ i ∈ Finset.range k, (T 1 ^ 2) ^ i

lemma geo_mul (k : ℕ) : (1 - T 1 ^ 2) * geo k = 1 - (T 1 ^ 2) ^ k := mul_neg_geom_sum _ _

noncomputable def rr (t : ℕ) : ℤ[T;T⁻¹] :=
  -∑ k ∈ Finset.Icc 1 t, T (-(2 * t)) * (1 - T 1) ^ 2 * (geo k * geo (2 * t + 1 - k))

lemma T_nat (n : ℕ) : (T (n : ℤ) : ℤ[T;T⁻¹]) = T 1 ^ n := by rw [T_pow]; simp

lemma rr_formula' (t : ℕ) : (1 + T 1) ^ 2 * (T (2 * t) * rr t) =
    -(t : ℤ[T;T⁻¹]) * (1 + T 1 ^ (4 * t + 2)) + ∑ k ∈ Finset.Icc 1 (2 * t), (T 1 ^ 2) ^ k := by
  have h0 : (T (2 * t) * T (-(2 * t)) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  rw [sum_fold, rr]
  have h1 : ∀ k ∈ Finset.Icc 1 t, (1 + T 1) ^ 2 * (T (2 * t) * (T (-(2 * t)) * (1 - T 1) ^ 2 * (geo k * geo (2 * t + 1 - k))))
      = (1 + T 1 ^ (4 * t + 2)) - ((T 1 ^ 2) ^ k + (T 1 ^ 2) ^ (2 * t + 1 - k) : ℤ[T;T⁻¹]) := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    have e : (T 1 ^ (4 * t + 2) : ℤ[T;T⁻¹]) = (T 1 ^ 2) ^ k * (T 1 ^ 2) ^ (2 * t + 1 - k) := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    rw [e]
    calc _ = (T (2 * t) * T (-(2 * t))) * (((1 - T 1 ^ 2) * geo k) * ((1 - T 1 ^ 2) * geo (2 * t + 1 - k))) := by ring
      _ = _ := by rw [h0, geo_mul, geo_mul]; ring
  rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum, Finset.sum_congr rfl h1, Finset.sum_sub_distrib]
  simp
  ring

lemma rr_formula (t : ℕ) : (1 + T 1) ^ 2 * (T (2 * t) * rr t) =
    -(t : ℤ[T;T⁻¹]) * (1 + T (4 * t + 2)) + ∑ k ∈ Finset.Icc 1 (2 * t), T (2 * (k : ℤ)) := by
  rw [rr_formula']
  have h1 : (T (4 * t + 2) : ℤ[T;T⁻¹]) = T 1 ^ (4 * t + 2) := by
    rw [← T_nat]; push_cast; rfl
  have h2 : ∀ k : ℕ, (T (2 * (k : ℤ)) : ℤ[T;T⁻¹]) = (T 1 ^ 2) ^ k := by
    intro k; rw [← pow_mul, ← T_nat]; push_cast; rfl
  simp only [h1, h2]

lemma toRat_T (n : ℤ) : toRat (T n) = RatFunc.X ^ n := by
  unfold toRat; rw [LaurentPolynomial.eval₂_T]; simp [varUnit]

/-! the Conway side -/

noncomputable def SD : ℕ → ℤ[X] × ℤ[X]
  | 0 => (0, 1)
  | k + 1 => ((SD k).1 + (SD k).2, Polynomial.X ^ 2 * ((SD k).1 + (SD k).2) + (SD k).2)

def NN (p : ℤ[X]) : Prop := ∀ k, 0 ≤ p.coeff k

lemma NN.add {p q : ℤ[X]} (hp : NN p) (hq : NN q) : NN (p + q) := fun k => by
  rw [Polynomial.coeff_add]; exact add_nonneg (hp k) (hq k)

lemma NN.mul {p q : ℤ[X]} (hp : NN p) (hq : NN q) : NN (p * q) := fun k => by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (hq _)

lemma NN.X2 : NN (Polynomial.X ^ 2) := fun k => by
  rw [Polynomial.coeff_X_pow]; split_ifs <;> norm_num

lemma SD_nonneg (k : ℕ) : NN (SD k).1 ∧ NN (SD k).2 := by
  induction k with
  | zero => exact ⟨fun k => by simp [SD], fun k => by simp only [SD, Polynomial.coeff_one]; split_ifs <;> norm_num⟩
  | succ k ih => exact ⟨ih.1.add ih.2, (NN.X2.mul (ih.1.add ih.2)).add ih.2⟩

noncomputable def ev : ℤ[X] →ₐ[ℤ] RatFunc ℚ := Polynomial.aeval ((RatFunc.X : RatFunc ℚ) - RatFunc.X⁻¹)

noncomputable def ps : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (varUnit ^ 2)

lemma ps_T (n : ℤ) : ps (T n) = (RatFunc.X ^ 2) ^ n := by
  unfold ps; rw [LaurentPolynomial.eval₂_T]; simp [varUnit]

lemma SD_ev {x : RatFunc ℚ} (hx : x = RatFunc.X) (k : ℕ) :
    ev (SD k).1 * (x ^ 4 - 1) * x ^ (2 * k) = (x ^ (4 * k) - 1) * x ^ 2 ∧
    ev (SD k).2 * (x ^ 4 - 1) * x ^ (2 * k) = (x ^ (4 * k + 2) + 1) * (x ^ 2 - 1) := by
  have h0 : x ≠ 0 := hx ▸ X0
  induction k with
  | zero => simp [SD]; ring
  | succ k ih =>
    obtain ⟨a, b⟩ := ih
    have hz : ev (Polynomial.X ^ 2) * x ^ 2 = (x ^ 2 - 1) ^ 2 := by
      unfold ev; simp only [map_pow, Polynomial.aeval_X, ← hx]; field_simp
    have a' : ev (SD (k+1)).1 = ev (SD k).1 + ev (SD k).2 := by simp [SD]
    have b' : ev (SD (k+1)).2 = ev (Polynomial.X ^ 2) * (ev (SD k).1 + ev (SD k).2) + ev (SD k).2 := by simp [SD]
    rw [a', b']
    constructor
    · linear_combination (x ^ 2) * a + x ^ 2 * b
    · linear_combination (ev (SD k).1 + ev (SD k).2) * (x ^ 4 - 1) * x ^ (2 * k) * hz + (x ^ 2 - 1) ^ 2 * a + ((x ^ 2 - 1) ^ 2 + x ^ 2) * b

lemma X4 : (RatFunc.X ^ 4 - 1 : RatFunc ℚ) ≠ 0 := by
  have := polyne (Polynomial.X ^ 4 - 1) 0 (by simp)
  simpa using this

lemma X2 : (1 - RatFunc.X ^ 2 : RatFunc ℚ) ≠ 0 := by
  have := polyne (1 - Polynomial.X ^ 2) 0 (by simp)
  simpa using this

lemma S_geo (k : ℕ) : ev (SD k).1 * RatFunc.X ^ (2 * k) = RatFunc.X ^ 2 * ps (geo k) := by
  have h := (SD_ev rfl k).1
  have h2 := congrArg ps (geo_mul k)
  simp only [map_mul, map_sub, map_one, map_pow, ps_T, zpow_one] at h2
  apply mul_right_cancel₀ X4
  have e : (((RatFunc.X : RatFunc ℚ) ^ 2) ^ 2) ^ k = RatFunc.X ^ (4 * k) := by
    rw [← pow_mul, ← pow_mul]; congr 1; ring
  rw [e] at h2
  linear_combination h + RatFunc.X ^ 2 * h2

noncomputable def dd (t : ℕ) : ℤ[X] := -∑ k ∈ Finset.Icc 1 t, (SD k).1 * (SD (2 * t + 1 - k)).1

lemma dd_nonpos (t k : ℕ) : (dd t).coeff k ≤ 0 := by
  unfold dd
  rw [Polynomial.coeff_neg, Polynomial.finset_sum_coeff, neg_nonpos]
  exact Finset.sum_nonneg fun i _ => ((SD_nonneg i).1.mul (SD_nonneg _).1) k

lemma dd_conway (t : ℕ) : IsPerturbedConway (rr t) (dd t) := by
  change ev (dd t) = RatFunc.X ^ 2 / (1 - RatFunc.X ^ 2) ^ 2 * ps (rr t)
  unfold dd rr
  rw [map_neg, map_neg, map_sum, map_sum, mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  have hk' := Finset.mem_Icc.1 hk
  have a := S_geo k
  have b := S_geo (2 * t + 1 - k)
  simp only [map_mul, map_sub, map_one, map_pow, ps_T, zpow_one]
  have c : ((RatFunc.X : RatFunc ℚ) ^ 2) ^ (-(2 * (t : ℤ))) = (RatFunc.X ^ (4 * t))⁻¹ := by
    rw [zpow_neg, show (2 * (t : ℤ)) = ((2 * t : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, ← pow_mul]; congr 1; ring
  rw [c]
  have h0 := X0
  have h2 := X2
  have e : (RatFunc.X : RatFunc ℚ) ^ (2 * k) * RatFunc.X ^ (2 * (2 * t + 1 - k)) = RatFunc.X ^ (4 * t) * RatFunc.X ^ 2 := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have f : ev (SD k).1 * ev (SD (2 * t + 1 - k)).1 * (RatFunc.X ^ (4 * t) * RatFunc.X ^ 2) =
      RatFunc.X ^ 2 * ps (geo k) * (RatFunc.X ^ 2 * ps (geo (2 * t + 1 - k))) := by
    rw [← e, ← a, ← b]; ring
  have h4 : (RatFunc.X : RatFunc ℚ) ^ (4 * t) ≠ 0 := pow_ne_zero _ h0
  have h5 : (RatFunc.X : RatFunc ℚ) ^ 2 ≠ 0 := pow_ne_zero _ h0
  apply mul_right_cancel₀ (mul_ne_zero h4 h5)
  rw [f]
  field_simp
end laurent
section stab

lemma coeff_map (p : ℤ[T;T⁻¹]) (r : ℤ) :
    ((toRat p : RatFunc ℚ) : LaurentSeries ℚ).coeff r = ((p.coeff r : ℤ) : ℚ) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, HahnSeries.coeff_add, hp, hq, AddMonoidAlgebra.coeff_add]
    simp
  | C_mul_T n a =>
    have h1 : toRat (LaurentPolynomial.C a * T n) = (a : RatFunc ℚ) * RatFunc.X ^ n := by
      rw [map_mul, toRat_T]; unfold toRat; rw [LaurentPolynomial.eval₂_C]; simp
    rw [h1, map_mul, map_zpow₀, RatFunc.coe_X, map_intCast, ← LaurentPolynomial.single_eq_C_mul_T]
    have h2 : ((a : LaurentSeries ℚ)) * (HahnSeries.single 1 1) ^ n = HahnSeries.single n (a : ℚ) := by
      rw [← RatFunc.single_zpow, ← map_intCast (HahnSeries.C : ℚ →+* LaurentSeries ℚ) a, HahnSeries.C_mul_eq_smul]
      ext m; simp [HahnSeries.coeff_single]
    rw [h2, HahnSeries.coeff_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : r = n
    · subst h; simp
    · simp [h, Ne.symm h]

lemma growth_formula (t : ℕ) : (1 + T 1) ^ 2 * growth 2 rr t =
    -1 + T 1 ^ (4 * t + 2) * (((t : ℤ[T;T⁻¹]) + 1) + T 1 ^ 2 - ((t : ℤ[T;T⁻¹]) + 1) * T 1 ^ 4) := by
  have h1 := rr_formula' t
  have h2 := rr_formula' (t + 1)
  have e1 : (T ((t : ℤ) * 2 * (2 - 1)) : ℤ[T;T⁻¹]) = T (2 * t) := congrArg T (by omega)
  have e3 : (T ((2 : ℤ) * (2 - 1)) : ℤ[T;T⁻¹]) = T 2 := congrArg T (by omega)
  have e2 : (T (2 * ((t + 1 : ℕ) : ℤ)) : ℤ[T;T⁻¹]) = T (2 * t) * T 2 := by
    rw [← T_add]; exact congrArg T (by push_cast; omega)
  rw [e2, show 2 * (t + 1) = 2 * t + 1 + 1 by ring, Finset.sum_Icc_succ_top (by omega),
    Finset.sum_Icc_succ_top (by omega)] at h2
  unfold growth
  rw [e1, e3]
  push_cast at h2
  linear_combination h2 - h1

lemma stab : StabilizesTo (growth 2 rr) (-1 / (1 + RatFunc.X) ^ 2) := by
  intro r₀
  refine ⟨r₀.toNat, fun t ht r hr => ?_⟩
  have hrt : r < 4 * t + 2 := by omega
  rw [← coeff_map]
  have h := congrArg (fun p => ((toRat p : RatFunc ℚ) : LaurentSeries ℚ)) (growth_formula t)
  simp only [map_mul, map_add, map_sub, map_neg, map_one, map_pow, toRat_T, zpow_one, map_natCast, RatFunc.coe_X] at h
  have hX : (HahnSeries.single 1 1 : LaurentSeries ℚ) = ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) :=
    PowerSeries.coe_X.symm
  let Q : PowerSeries ℚ := (1 + PowerSeries.X) ^ 2
  let P : PowerSeries ℚ := ((t : PowerSeries ℚ) + 1) + PowerSeries.X ^ 2 - ((t : PowerSeries ℚ) + 1) * PowerSeries.X ^ 4
  have hQ : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [Q])
  have hQ' := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hQ
  have hQe : HahnSeries.ofPowerSeries ℤ ℚ Q = (1 + HahnSeries.single 1 1) ^ 2 := by
    simp only [Q, hX, map_pow, map_add, map_one]
  have hPe : HahnSeries.ofPowerSeries ℤ ℚ P = ((t : LaurentSeries ℚ) + 1) + (HahnSeries.single 1 1) ^ 2 - ((t : LaurentSeries ℚ) + 1) * (HahnSeries.single 1 1) ^ 4 := by
    simp only [P, hX, map_pow, map_add, map_one, map_sub, map_mul, map_natCast]
  rw [map_mul, map_one, hQe] at hQ'
  have hne : (1 + HahnSeries.single 1 1 : LaurentSeries ℚ) ^ 2 ≠ 0 := left_ne_zero_of_mul_eq_one hQ'
  rw [← hPe] at h
  have hf : ((-1 / (1 + RatFunc.X) ^ 2 : RatFunc ℚ) : LaurentSeries ℚ) = -1 / (1 + HahnSeries.single 1 1) ^ 2 := by
    simp only [map_div₀, map_neg, map_one, map_pow, map_add, RatFunc.coe_X]
  have key : ((toRat (growth 2 rr t) : RatFunc ℚ) : LaurentSeries ℚ) =
      ((-1 / (1 + RatFunc.X) ^ 2 : RatFunc ℚ) : LaurentSeries ℚ) +
      HahnSeries.single (4 * t + 2 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℚ (P * Q⁻¹) := by
    have hs : (HahnSeries.single (4 * t + 2 : ℤ) 1 : LaurentSeries ℚ) = (HahnSeries.single 1 1) ^ (4 * t + 2) := by
      rw [HahnSeries.single_pow]; simp
    rw [hf, hs]
    apply mul_left_cancel₀ hne
    rw [h, mul_add, mul_div_cancel₀ _ hne, map_mul]
    linear_combination (-(HahnSeries.single 1 1) ^ (4 * t + 2) * HahnSeries.ofPowerSeries ℤ ℚ P) * hQ'
  rw [key, HahnSeries.coeff_add]
  have hz : (HahnSeries.single (4 * t + 2 : ℤ) 1 * HahnSeries.ofPowerSeries ℤ ℚ (P * Q⁻¹)).coeff r = 0 := by
    have := HahnSeries.coeff_single_mul_add (r := (1 : ℚ)) (x := HahnSeries.ofPowerSeries ℤ ℚ (P * Q⁻¹)) (a := r - (4 * t + 2)) (b := (4 * t + 2 : ℤ))
    rw [sub_add_cancel] at this
    rw [this, PowerSeries.coeff_coe, if_pos (by omega), mul_zero]
  rw [hz, add_zero]
end stab

lemma toRat_rr (t : ℕ) : toRat (rr t) = rho1 (torusDiagram t) := by
  have h := congrArg toRat (rr_formula' t)
  have h2 : toRat (T (2 * (t : ℤ))) = RatFunc.X ^ (2 * t) := by
    rw [toRat_T, show (2 * (t : ℤ)) = ((2 * t : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  simp only [map_mul, map_add, map_neg, map_one, map_pow, toRat_T, zpow_one, map_natCast, map_sum] at h
  rw [← toRat_T, h2] at h
  have hS : ∀ m : ℕ, (1 - RatFunc.X ^ 2 : RatFunc ℚ) * ∑ k ∈ Finset.Icc 1 m, (RatFunc.X ^ 2) ^ k
      = RatFunc.X ^ 2 - (RatFunc.X ^ 2) ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), mul_add, ih]; ring
  have h3 := rho1_eq t (∑ k ∈ Finset.Icc 1 (2 * t), (RatFunc.X ^ 2) ^ k) (by
    rw [hS]; congr 1
    rw [← pow_mul, ← pow_mul, Even.neg_pow ⟨2 * t + 1, by ring⟩]; congr 1; ring)
  rw [← h] at h3
  apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 X1) (pow_ne_zero (2 * t) X0))
  rw [h3]; ring

end OMA.P_arxiv_2403_03754_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754_c2.main :=
  ⟨OMA.P_arxiv_2403_03754_c2.rr, OMA.P_arxiv_2403_03754_c2.toRat_rr,
    OMA.P_arxiv_2403_03754_c2.rr_formula, OMA.P_arxiv_2403_03754_c2.stab,
    fun t => ⟨OMA.P_arxiv_2403_03754_c2.dd t, OMA.P_arxiv_2403_03754_c2.dd_conway t,
      OMA.P_arxiv_2403_03754_c2.dd_nonpos t⟩⟩
