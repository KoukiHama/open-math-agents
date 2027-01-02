import OMAStatements.S_oeis_a353735
import Mathlib

/-!
Proof of both ratio limits of A353735 (Schott, Conjectures 1 and 2).
Intermediate lemma `closed`: 1024*a(n+1) = Sum_i (cN(i)*(i-10) - cM(i))*(i-10)^n,
obtained by writing the indicator of the digit condition as a product over the ten digits of
sums of multiplicative weights (parity characters), summing over the n-digit numbers digit by
digit, and collecting the result in a polynomial product. Lemma `lim` then reads off both ratio
limits from the dominant terms.
-/

namespace OMA.P353735
open Finset Polynomial

noncomputable section

def G (β : Fin 10 → ℝ) (l : List ℕ) : ℝ := ∏ d : Fin 10, β d ^ l.count (d : ℕ)

lemma T (f : ℕ → ℝ) (M N : ℕ) : ∑ m ∈ Ico (10 * M) (10 * N), f m =
    ∑ q ∈ Ico M N, ∑ r ∈ range 10, f (10 * q + r) := by
  rw [← sum_product']
  apply sum_nbij' (fun m => (m / 10, m % 10)) (fun p => 10 * p.1 + p.2) <;> intros <;>
    simp_all [Prod.ext_iff, Nat.div_add_mod] <;> omega

lemma S (β : Fin 10 → ℝ) (n : ℕ) : ∑ m ∈ Ico (10 ^ n) (10 ^ (n + 1)), G β (Nat.digits 10 m) =
    (∑ d, β d - β 0) * (∑ d, β d) ^ n := by
  have hc (x l) : G β (x :: l) = G β [x] * G β l := by
    simp only [G, ← prod_mul_distrib, ← pow_add, ← List.count_append, List.singleton_append]
  have h (i : Fin 10) : G β [(i : ℕ)] = β i := by
    simp [G, List.count_singleton, Fin.val_inj, pow_ite]
  have hs : ∑ r ∈ range 10, G β [r] = ∑ d, β d := by
    simp only [← Fin.sum_univ_eq_sum_range (fun r => G β [r]), h]
  induction n with
  | zero =>
    norm_num [← hs, ← show G β [0] = β 0 from h 0, sum_Ico_eq_sum_range, sum_range_succ]
    ring
  | succ n ih =>
    rw [pow_succ' 10 (n + 1), pow_succ' 10 n, T, ← pow_succ' 10 n, pow_succ (∑ d, β d),
      ← mul_assoc, ← ih, sum_mul]
    refine sum_congr rfl fun q hq => ?_
    rw [← hs, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    have := (mem_Ico.1 hq).1
    have := n.one_le_pow 10 (by norm_num)
    rw [add_comm, Nat.digits_add 10 (by norm_num) r q (mem_range.1 hr) (by omega), hc, mul_comm]

def kk : Fin 3 → ℕ := ![2, 0, 1]
def bet (j : Fin 3) : ℝ := kk j - 1
def e (d : ℕ) : Fin 3 → ℝ := ![1, (-1) ^ d, 1 - (-1) ^ d]

lemma ind (l : List ℕ) (hl : ∀ x ∈ l, x < 10) :
    ∏ d : Fin 10, ∑ j : Fin 3, e d j * bet j ^ l.count (d : ℕ) =
      if (∀ d ∈ l, l.count d % 2 = d % 2) then 1024 else 0 := by
  have J (d c : ℕ) : ∑ j : Fin 3, e d j * bet j ^ c = if c = 0 ∨ c % 2 = d % 2 then 2 else 0 := by
    rw [Fin.sum_univ_three]
    rcases Nat.even_or_odd d with hd | hd <;> rcases Nat.even_or_odd c with hc | hc <;>
      by_cases h : c = 0 <;>
      simp_all [e, bet, kk, hd.neg_one_pow, hc.neg_one_pow, Nat.even_iff, Nat.odd_iff] <;> norm_num
  simp_rw [J, prod_ite_zero]
  refine ite_congr (propext ⟨fun h d hd => ?_, fun h d _ => ?_⟩) (fun _ => by norm_num) fun _ => rfl
  · exact (h ⟨d, hl d hd⟩ (mem_univ _)).resolve_left (List.count_pos_iff.2 hd).ne'
  · exact or_iff_not_imp_left.2 fun h0 => h _ (List.count_pos_iff.1 (Nat.pos_of_ne_zero h0))

open OMA.S_oeis_a353735 in
lemma a_succ (n : ℕ) : (a (n + 1) : ℝ) * 1024 =
    ∑ m ∈ Ico (10 ^ n) (10 ^ (n + 1)),
      ∏ d : Fin 10, ∑ j : Fin 3, e d j * bet j ^ (Nat.digits 10 m).count (d : ℕ) := by
  classical
  have hset : {m : ℕ | (Nat.digits 10 m).length = n + 1 ∧ IsSimber m} =
      ↑((Ico (10 ^ n) (10 ^ (n + 1))).filter
        (fun m => ∀ d ∈ Nat.digits 10 m, (Nat.digits 10 m).count d % 2 = d % 2)) := by
    ext m
    have h1 := Nat.lt_digits_length_iff (b := 10) (k := n) (by norm_num) m
    have h2 := Nat.digits_length_le_iff (b := 10) (k := n + 1) (by norm_num) m
    have := n.one_le_pow 10 (by norm_num)
    simp [IsSimber]
    constructor
    · rintro ⟨h, -, h3⟩
      exact ⟨⟨h1.1 (by omega), h2.1 h.le⟩, h3⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩
      have := h1.2 h3
      have := h2.2 h4
      exact ⟨by omega, by omega, h5⟩
  rw [a, hset, Set.ncard_coe_finset, card_filter, Nat.cast_sum, sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [ind _ fun x => Nat.digits_lt_base (by norm_num)]
  split_ifs <;> simp

def x (i : Fin 21) : ℝ := i - 10

lemma key (n : ℕ) (ee : Fin 10 → Fin 3 → ℝ) (p : Fin 21 → ℝ)
    (h : ∏ d, ∑ j, C (ee d j) * X ^ kk j = ∑ i : Fin 21, C (p i) * X ^ (i : ℕ)) :
    ∑ c : Fin 10 → Fin 3, (∏ d, ee d (c d)) * (∑ d, bet (c d)) ^ n = ∑ i, p i * x i ^ n := by
  simp only [Fintype.prod_sum, prod_mul_distrib, ← map_prod C, prod_pow_eq_pow_sum] at h
  simpa [C_mul_X_pow_eq_monomial, sum_monomial_index, bet, x, sum_sub_distrib, -map_prod] using
    congrArg (lsum fun i => LinearMap.mulRight ℝ (((i : ℝ) - 10) ^ n)) h

def cN : Fin 21 → ℝ :=
  ![-1, 10, -40, 90, -155, 232, -240, 200, -170, -20, 0, -20, 170, 200, 240, 232, 155, 90, 40, 10, 1]
def cM : Fin 21 → ℝ :=
  ![1, -10, 38, -70, 77, -72, 8, 104, -78, 116, -92, -116, -78, -104, 8, 72, 77, 70, 38, 10, 1]

lemma PN : ∏ d : Fin 10, ∑ j : Fin 3, C (e d j) * X ^ kk j = ∑ i : Fin 21, C (cN i) * X ^ (i : ℕ) := by
  norm_num [Fin.prod_univ_succ, Fin.sum_univ_succ, e, kk, cN, map_ofNat]
  ring

lemma PM : ∏ d : Fin 10, ∑ j : Fin 3, C (e d j * if d = 0 then bet j else 1) * X ^ kk j =
    ∑ i : Fin 21, C (cM i) * X ^ (i : ℕ) := by
  norm_num [Fin.prod_univ_succ, Fin.sum_univ_succ, e, kk, cM, bet, Fin.succ_ne_zero, map_ofNat]
  ring

def r (i : Fin 21) : ℝ := cN i * x i - cM i

open OMA.S_oeis_a353735 in
lemma closed (n : ℕ) : (a (n + 1) : ℝ) * 1024 = ∑ i, r i * x i ^ n := by
  simp_rw [r, sub_mul, sum_sub_distrib, mul_assoc, ← pow_succ']
  rw [← key _ _ _ PN, ← key _ _ _ PM, ← sum_sub_distrib, a_succ]
  simp_rw [Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  simp_rw [prod_mul_distrib]
  rw [← mul_sum]
  change (∏ d : Fin 10, e d (c d)) * ∑ m ∈ Ico _ _, G (fun d => bet (c d)) (Nat.digits 10 m) = _
  rw [S]
  simp [prod_ite_eq']
  ring

open Filter Topology

lemma lim (b : ℕ → ℝ) (ρ : ℝ) (α q : Fin 21 → ℝ) (hρ : 0 < ρ) (h0 : ∀ i, 0 ≤ q i) (h1 : ∀ i, q i ≤ ρ)
    (hb : ∀ k, b k * 1024 = ∑ i, α i * q i ^ k) (hA : (∑ i, if q i = ρ then α i else 0) ≠ 0) :
    Tendsto (fun k => b (k + 1) / b k) atTop (𝓝 ρ) := by
  have h : Tendsto (fun k => b k * 1024 / ρ ^ k) atTop (𝓝 (∑ i, if q i = ρ then α i else 0)) := by
    simp_rw [hb, sum_div, mul_div_assoc, ← div_pow]
    refine tendsto_finsetSum _ fun i _ => ?_
    split_ifs with h
    · simp [h, hρ.ne']
    · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (h0 i) hρ.le)
        ((div_lt_one hρ).2 ((h1 i).lt_of_ne h))).const_mul (α i)
  have := (((tendsto_add_atTop_iff_nat 1).2 h).div h hA).const_mul ρ
  rw [div_self hA, mul_one] at this
  refine this.congr fun k => ?_
  simp only [Pi.div_apply, pow_succ]
  field_simp

end
end OMA.P353735

open Filter Topology OMA.P353735 OMA.S_oeis_a353735 in
theorem OMA.solution : type_of% @OMA.S_oeis_a353735.main := by
  constructor <;> rw [← tendsto_add_atTop_iff_nat 1]
  · exact lim (fun k => a (2 * k + 1)) 100 r (fun i => x i ^ 2) (by norm_num) (fun i => sq_nonneg _)
      (fun i => by fin_cases i <;> norm_num [x]) (fun k => by rw [closed]; simp_rw [pow_mul])
      (by norm_num [Fin.sum_univ_succ, r, x, cN, cM])
  · exact lim (fun k => a (2 * k + 1 + 1)) 81 (fun i => r i * x i) (fun i => min (x i ^ 2) 81)
      (by norm_num) (fun i => le_min (sq_nonneg _) (by norm_num)) (fun i => min_le_right _ _)
      (fun k => by
        rw [closed]
        norm_num [Fin.sum_univ_succ, r, x, cN, cM, pow_succ, pow_mul]
        ring)
      (by norm_num [Fin.sum_univ_succ, r, x, cN, cM])
