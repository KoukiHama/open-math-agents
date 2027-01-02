import OMAStatements.S_oeis_a058249_c2
import Mathlib

/-!
Use Bertrand on each side and parity modulo two and three for the lower bound.
A factorial period makes each odd candidate above a power have a proper divisor.
-/

set_option maxHeartbeats 1200000 in
open OMA.S_oeis_a058249_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a058249_c2.main := by
  have ex : ∀ n : ℕ, 1 ≤ n → ∃ p q : ℕ, IsLeast {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} p ∧
      IsGreatest {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} q ∧ a n = p - q := by
    intro n hn
    obtain ⟨p,hp,lt,_⟩ := Nat.exists_prime_lt_and_le_two_mul (2^n) (by positivity)
    have ne : {p : ℕ | p.Prime ∧ 2 ^ n ≤ p}.Nonempty := ⟨p,hp,lt.le⟩
    have ne' : {q : ℕ | q.Prime ∧ q ≤ 2 ^ n}.Nonempty :=
      ⟨2,Nat.prime_two,Nat.one_lt_two_pow (by omega)⟩
    have bd : BddAbove {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} := ⟨2^n,fun _ h => h.2⟩
    exact ⟨_,_,⟨Nat.sInf_mem ne,fun _ h => Nat.sInf_le h⟩,
      ⟨Nat.sSup_mem ne' bd,fun _ h => le_csSup bd h⟩,rfl⟩
  refine ⟨ex, ?_, ?_, ?_, ?_⟩
  · have calcGap (n p q : ℕ) (hn : 1 ≤ n) (hp : p.Prime) (hq : q.Prime)
        (l : 2^n ≤ p) (u : q ≤ 2^n) (strict : p = q ∨ (q < 2^n ∧ 2^n < p)) (mid : ∀ i : ℕ, q < i → i < p → ¬ i.Prime) :
        a n = p-q := by
      obtain ⟨x,y,hx,hy,e⟩ := ex n hn
      have b := hx.2 (show p ∈ {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} from ⟨hp,l⟩)
      have c := hy.2 (show q ∈ {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} from ⟨hq,u⟩)
      obtain ⟨px,lx⟩ := hx.1
      obtain ⟨py,uy⟩ := hy.1
      have mx := mid x
      have my := mid y
      have xp : x = p := by by_contra! hh; exact mx (by omega) (by omega) px
      have : y = q := by by_contra! hh; exact my (by omega) (by omega) py
      omega
    exact ⟨calcGap 1 2 2 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by intro i hi hu; omega),
      calcGap 2 5 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by intro i hi hu; rw [show i = 4 by omega]; decide),
      calcGap 3 11 7 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by intro i hi hu; interval_cases i <;> norm_num),
      calcGap 9 521 509 (by decide) (by norm_num) (by norm_num) (by decide) (by decide)
        (by decide) (by intro i hi hu; interval_cases i <;> norm_num)⟩
  · intro K
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M,hM⟩
    let m := M+2
    let d := Nat.factorial (2^m+K)
    let n := m+d
    have dn : 0 < d := Nat.factorial_pos _
    have mn : m < n := by unfold n; omega
    have mm : M+2 = m := rfl
    obtain ⟨p,q,hp,hq,e⟩ := ex n (by omega)
    have pp := hp.1.1
    have lp := hp.1.2
    have uq := hq.1.2
    have big : 2^m < 2^n := Nat.pow_lt_pow_right (by decide) mn
    have bm : 1 < 2^m := Nat.one_lt_two_pow (by omega)
    apply (show ¬ n ≤ M by omega)
    apply hM
    change K < a n
    by_contra! h
    let j := p-2^n
    have ej : p = 2^n+j := by unfold j; omega
    have jk : j ≤ K := by omega
    have cp : Nat.Coprime 2 (2^m+j) := by
      apply Nat.prime_two.coprime_iff_not_dvd.mpr
      intro hd
      have dm : 2 ∣ 2^m := dvd_pow_self _ (by omega)
      have dn' : 2 ∣ 2^n := dvd_pow_self _ (by omega)
      have bad := (Nat.dvd_prime_two_le pp (le_refl 2)).mp (by omega)
      omega
    obtain ⟨b,hb⟩ : Nat.totient (2^m+j) ∣ d := Nat.dvd_factorial
      (Nat.totient_pos.mpr (by omega)) ((Nat.totient_le _).trans (Nat.add_le_add (le_refl _) jk))
    have modp : 2^n ≡ 2^m [MOD 2^m+j] := by
      rw [show n=m+d by rfl,pow_add (2 : ℕ) m d,hb,pow_mul (2 : ℕ) (Nat.totient (2^m+j)) b]
      simpa only [one_pow,mul_one] using ((Nat.ModEq.pow_totient cp).pow b).mul_left (2^m)
    have dvd : 2^m+j ∣ p := by
      rw [ej]
      exact Nat.modEq_zero_iff_dvd.mp ((modp.add_right j).trans (dvd_refl _).modEq_zero_nat)
    have := (Nat.dvd_prime_two_le pp (by omega)).mp dvd
    omega
  · intro n hn
    obtain ⟨p,q,hp,hq,e⟩ := ex n (by omega)
    have pp := hp.1.1
    have pq := hq.1.1
    have lp := hp.1.2
    have uq := hq.1.2
    have big : 8 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
    have q7 := hq.2 (show 7 ∈ {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} from ⟨by decide,by omega⟩)
    obtain ⟨b,hb⟩ := pp.odd_of_ne_two (by omega)
    obtain ⟨c,hc⟩ := pq.odd_of_ne_two (by omega)
    refine ⟨⟨b-c,by omega⟩, ?_⟩
    have even : 2 ∣ 2^n := dvd_pow_self _ (by omega)
    have np : ¬ 3 ∣ p := fun h => by
      have := (Nat.dvd_prime_two_le pp (by decide : 2 ≤ 3)).mp h
      omega
    have nq : ¬ 3 ∣ q := fun h => by
      have := (Nat.dvd_prime_two_le pq (by decide : 2 ≤ 3)).mp h
      omega
    have nt : ¬ 3 ∣ 2^n := fun h =>
      (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h)
    by_contra! h
    have ep : p = 2^n+1 := by omega
    have eq : q+1 = 2^n := by omega
    have r := Nat.mod_add_div (2^n) 3
    have lt := Nat.mod_lt (2^n) (by decide : 0 < 3)
    rcases (show 2^n % 3 = 0 ∨ 2^n % 3 = 1 ∨ 2^n % 3 = 2 by omega) with v|v|v
    · exact nt (Nat.dvd_of_mod_eq_zero v)
    · apply nq
      refine ⟨2^n/3, ?_⟩
      rw [v] at r
      exact add_left_cancel (show 1+q = 1+3*(2^n/3) by rw [add_comm 1 q,eq,r])
    · apply np
      refine ⟨2^n/3+1, ?_⟩
      rw [v] at r
      rw [ep]
      linear_combination r.symm
  · intro n hn
    obtain ⟨p,q,hp,hq,e⟩ := ex n (by omega)
    obtain ⟨x,px,lx,ux⟩ := Nat.exists_prime_lt_and_le_two_mul (2^n) (by positivity)
    obtain ⟨y,py,ly,uy⟩ := Nat.exists_prime_lt_and_le_two_mul (2^(n-1)) (by positivity)
    have eq : 2^n = 2*2^(n-1) := by rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have b := hp.2 (show x ∈ {p : ℕ | p.Prime ∧ 2 ^ n ≤ p} from ⟨px,lx.le⟩)
    have c := hq.2 (show y ∈ {q : ℕ | q.Prime ∧ q ≤ 2 ^ n} from ⟨py,by omega⟩)
    have : 0 < 2^(n-1) := by positivity
    omega
