import OMAStatements.S_oeis_a356432
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.Divisors

/-!
# A356432 is a permutation of the positive integers

A prime factor recurring in the greedy controller forces all its multiples to
occur. If even controllers stopped, candidates of the form `2*p` would make
all sufficiently late terms prime, and the resulting next-prime-divides-previous-plus-two
dynamics cannot continue. Once all evens occur, Fermat's little theorem
produces powers of two making every odd prime recur in the controller.
-/

namespace OMA.S_oeis_a356432

def control (x : ℕ) := x + x.divisors.card
noncomputable def term (n : ℕ) := (terms n).headD 0

theorem next_mem (l : List ℕ) (h : 0 < l.headD 0) :
    next l ∈ {k | 0 < k ∧ k ∉ l ∧ 1 < k.gcd (control (l.headD 0))} := by
  have hv : 1 < control (l.headD 0) := by
    have := Finset.card_pos.2 (Nat.nonempty_divisors.2 h.ne')
    unfold control
    omega
  refine Nat.sInf_mem ⟨(l.sum+1) * control (l.headD 0), Nat.mul_pos (by omega) (by omega),
    fun hh => ?_, ?_⟩
  · have := List.le_sum_of_mem hh
    have := Nat.le_mul_of_pos_right (l.sum+1) (show 0 < control (l.headD 0) by omega)
    omega
  · rwa [Nat.gcd_eq_right (dvd_mul_left _ _)]

theorem term_pos : ∀ n, 0 < term n
  | 0 => Nat.one_pos
  | n+1 => (next_mem _ (term_pos n)).1

theorem term_coprime (n : ℕ) : 1 < (term (n+1)).gcd (control (term n)) :=
  (next_mem _ (term_pos n)).2.2

theorem mem_terms (n k : ℕ) : k ∈ terms n ↔ ∃ i ≤ n, term i = k := by
  have : terms n = ((List.range (n+1)).map term).reverse := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.range_succ, List.map_append, List.reverse_append, ← ih]; rfl
  simp [this]

theorem term_injective : Function.Injective term := .of_lt_imp_ne fun i j h he => by
  cases j with
  | zero => omega
  | succ n =>
    have := (mem_terms n _).2 ⟨i, by omega, rfl⟩
    rw [he] at this
    exact (next_mem _ (term_pos n)).2.1 this

theorem term_eventually_gt (B : ℕ) : ∃ N, ∀ n ≥ N, B < term n :=
  Filter.eventually_atTop.1 (term_injective.nat_tendsto_atTop.eventually_gt_atTop B)

theorem term_le {p n m : ℕ} (hp : 1 < p) (hc : p ∣ control (term n)) (hpm : p ∣ m) (hm : 0 < m)
    (h : ∀ i, term i ≠ m) : term (n+1) ≤ m :=
  Nat.sInf_le ⟨hm, fun hh => let ⟨i,_,hi⟩ := (mem_terms n m).1 hh; h i hi,
    hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hpm hc))⟩

theorem saturate (p : ℕ) (hp : 1 < p) (h : ∀ N, ∃ n ≥ N, p ∣ control (term n))
    (m : ℕ) (hm : 0 < m) (hpm : p ∣ m) : ∃ n, term n = m := by
  by_contra! hmiss
  obtain ⟨N,hN⟩ := term_eventually_gt m
  obtain ⟨n,hn,hc⟩ := h N
  exact (term_le hp hc hpm hm hmiss).not_gt (hN _ (by omega))

theorem control_prime {q : ℕ} (hq : q.Prime) : control q = q+2 := by
  rw [control, hq.divisors, Finset.card_pair hq.ne_one.symm]

theorem even_control {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (e : ℕ) (he : 0 < e) :
    2 ∣ control (2^e*q) := by
  rw [control, Nat.Coprime.card_divisors_mul
    (((Nat.coprime_primes Nat.prime_two hq).2 hq2.symm).pow_left e),
    hq.divisors, Finset.card_pair hq.ne_one.symm]
  exact (dvd_mul_of_dvd_left (dvd_pow_self _ he.ne') _).add (dvd_mul_left _ _)

theorem eventually_prime_of_no_even (N : ℕ) (hN : ∀ n ≥ N, ¬ 2 ∣ control (term n)) :
    ∃ N, ∀ n ≥ N, (term n).Prime := by
  obtain ⟨B,hB⟩ : ∃ B, B = (terms N).sum+2 := ⟨_, rfl⟩
  have hsum : ∀ j < N, term j < B := fun j hj => by
    have := List.le_sum_of_mem ((mem_terms N _).2 ⟨j, hj.le, rfl⟩)
    omega
  have hbig : ∀ q : ℕ, q.Prime → ∀ᶠ n in Filter.atTop, ¬ q ∣ control (term n) := fun q hq => by
    rw [Filter.eventually_atTop]
    rcases eq_or_ne q 2 with rfl | hq2
    · exact ⟨N,hN⟩
    by_contra! hh
    obtain ⟨n,hn⟩ := saturate q hq.one_lt hh (2^B*q) (Nat.mul_pos (Nat.two_pow_pos _) hq.pos)
      (dvd_mul_left _ _)
    refine hN n (not_lt.1 fun h => ?_) (hn ▸ even_control hq hq2 B (by omega))
    have := hsum n h
    have := Nat.lt_two_pow_self (n := B)
    have := Nat.le_mul_of_pos_right (2^B) hq.pos
    omega
  obtain ⟨M,hM⟩ := Filter.eventually_atTop.1 <| (Set.finite_le_nat B).eventually_all.2 fun q _ =>
    Filter.eventually_imp_distrib_left.2 (hbig q)
  refine ⟨M+1, fun n hn => ?_⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd (term_coprime i).ne'
  have hc := hqd.trans (Nat.gcd_dvd_right _ _)
  have hqB : B < q := not_le.1 fun h => hM i (by omega) q h hq hc
  have hmiss : ∀ j, term j ≠ 2*q := fun j hj => by
    rcases lt_or_ge j N with h | h
    · have := hsum j h
      omega
    · have := even_control hq (by omega) 1 one_pos
      rw [pow_one, ← hj] at this
      exact hN j h this
  have h0 := term_pos (i+1)
  have h1 := hmiss (i+1)
  have hle := term_le hq.one_lt hc (dvd_mul_left q 2) (by omega) hmiss
  obtain ⟨k,hk⟩ := hqd.trans (Nat.gcd_dvd_left _ _)
  rw [hk] at h0 h1 hle ⊢
  have : k ≤ 2 := Nat.le_of_mul_le_mul_left (hle.trans_eq (mul_comm _ _)) hq.pos
  interval_cases k <;> simp_all [mul_comm]

theorem descent {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (ha6 : 6 < a)
    (hab : b ∣ a+2) (hbc : c ∣ b+2) : c < a := by
  have key : ∀ m d : ℕ, d ∣ m → 0 < m → d = m ∨ 2*d ≤ m := fun m d ⟨k,hk⟩ hm => by
    rcases k with _|_|k
    · omega
    · exact .inl (by omega)
    · exact .inr (by nlinarith)
  have h3 : ∀ p : ℕ, p.Prime → 3 ∣ p → p = 3 := fun p hp h =>
    ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h).symm
  have := h3 _ ha
  have := h3 _ hb
  have := h3 _ hc
  have := key _ _ hab (by omega)
  have := key _ _ hbc (by omega)
  omega

theorem term_prime_divides_control {n : ℕ} (hp : (term (n+1)).Prime) :
    term (n+1) ∣ control (term n) :=
  not_not.1 fun h => (term_coprime n).ne' (hp.coprime_iff_not_dvd.2 h)

theorem term_exists_nonprime (N : ℕ) : ∃ n ≥ N, ¬ (term n).Prime := by
  by_contra! hN
  obtain ⟨K,hK⟩ := term_eventually_gt 6
  refine not_strictAnti_of_wellFoundedLT (fun k => term (N+K+2*k))
    (strictAnti_nat_of_succ_lt fun k => ?_)
  have h0 := hN (N+K+2*k) (by omega)
  have h1 := hN (N+K+2*k+1) (by omega)
  have h2 := hN (N+K+2*k+2) (by omega)
  exact descent h0 h1 h2 (hK _ (by omega)) (control_prime h0 ▸ term_prime_divides_control h1)
    (control_prime h1 ▸ term_prime_divides_control h2)

theorem even_control_recurs (N : ℕ) : ∃ n ≥ N, 2 ∣ control (term n) := by
  by_contra! h
  obtain ⟨M,hM⟩ := eventually_prime_of_no_even N h
  obtain ⟨n,hn,hp⟩ := term_exists_nonprime M
  exact hp (hM n hn)

theorem recurs {p : ℕ} (hp : p.Prime) (N : ℕ) : ∃ n ≥ N, p ∣ control (term n) := by
  rcases hp.two_le.eq_or_lt with rfl | hp₂
  · exact even_control_recurs N
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := Ring.two_ne_zero (by rw [ZMod.ringChar_zmod_n]; omega)
  set e := (p-1) * (2+p*(terms N).sum) with he
  have hB : (terms N).sum < e := by
    have := Nat.le_mul_of_pos_left (terms N).sum hp.pos
    have := Nat.le_mul_of_pos_left (2+p*(terms N).sum) (show 0 < p-1 by omega)
    omega
  obtain ⟨n,hn⟩ := saturate 2 one_lt_two even_control_recurs (2^e) (Nat.two_pow_pos _)
    (dvd_pow_self _ (by omega))
  refine ⟨n, not_lt.1 fun h => ?_, hn ▸ ?_⟩
  · have := List.le_sum_of_mem ((mem_terms N _).2 ⟨n, h.le, rfl⟩)
    have := Nat.lt_two_pow_self (n := e)
    omega
  · rw [← ZMod.natCast_eq_zero_iff]
    have : (2 : ZMod p)^e = 1 := by rw [he, pow_mul, ZMod.pow_card_sub_one_eq_one h2, one_pow]
    simp [control, Nat.divisors_prime_pow Nat.prime_two, this]
    simp [he, hp.one_le]
    ring

end OMA.S_oeis_a356432

open OMA.S_oeis_a356432 in
theorem OMA.solution : type_of% @OMA.S_oeis_a356432.main := by
  refine ⟨fun n hn => ?_, fun x hx y hy h => ?_, fun m hm => ?_⟩
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact term_pos i
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' hx
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hy
    exact congrArg (· + 1) (term_injective h)
  · by_cases h1 : m = 1
    · exact ⟨1, Nat.le_refl 1, h1.symm⟩
    have hp := Nat.minFac_prime h1
    obtain ⟨n,hn⟩ := saturate _ hp.one_lt (recurs hp) m hm m.minFac_dvd
    exact ⟨n+1, Nat.le_add_left 1 n, hn⟩
