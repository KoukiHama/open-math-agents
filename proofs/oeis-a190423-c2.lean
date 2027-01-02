import OMAStatements.S_oeis_a190423_c2
import Mathlib.Tactic

open OMA.S_oeis_a190423_c2

private instance (n : Nat) : Decidable (prime n) := by
  unfold prime
  infer_instance

private instance (p k : Nat) : Decidable (works p k) := by
  unfold works
  infer_instance

private theorem prime_rem {n d : Nat} (hn : prime n) (hd : 2 ≤ d)
    (hlt : d < n) : n % d ≠ 0 :=
  hn.2 ⟨d, hlt⟩ hd

private theorem two_fails (k : Nat) (h : works 2 k) : False := by
  have hk := h.1
  have hr := prime_rem h.2.2 (d := 2) (by omega) (by omega)
  omega

private theorem step_six {p k : Nat} (hp : prime p) (hp3 : 3 < p)
    (h : works p k) : 6 ∣ k := by
  have hp2 := prime_rem hp (d := 2) (by omega) (by omega)
  have ha2 := prime_rem h.2.1 (d := 2) (by omega) (by omega)
  have hp3r := prime_rem hp (d := 3) (by omega) (by omega)
  have ha3 := prime_rem h.2.1 (d := 3) (by omega) (by omega)
  have hb3 := prime_rem h.2.2 (d := 3) (by omega) (by omega)
  have hk2 : k % 2 = 0 := by omega
  have hk3 : k % 3 = 0 := by
    have hp_res : p % 3 = 1 ∨ p % 3 = 2 := by omega
    have hk_res : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hk_res with hz | ho | ht
    · exact hz
    · rcases hp_res with hp_one | hp_two <;> omega
    · rcases hp_res with hp_one | hp_two <;> omega
  apply Nat.dvd_of_mod_eq_zero
  omega

private theorem first_value {p i j : Nat} (hi : first p i) (hj : first p j) :
    i = j :=
  Nat.le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)

theorem OMA.solution : type_of% @OMA.S_oeis_a190423_c2.main := by
  have hthree : first 3 2 := by
    refine ⟨by decide, ?_⟩
    intro j hj
    by_contra h
    have hjpos := hj.1
    have he : j = 1 := by omega
    subst j
    exact (by decide : ¬ works 3 1) hj
  have hfive : first 5 6 := by
    refine ⟨by decide, ?_⟩
    intro j hj
    obtain ⟨m, hm⟩ := step_six (by decide : prime 5) (by omega) hj
    have hjpos := hj.1
    omega
  refine ⟨two_fails, ?_, ?_, fun p k hp hp3 h => step_six hp hp3 h, ?_⟩
  · refine ⟨by decide, hthree, ?_⟩
    intro q j hq hlt hj
    have hq2 := hq.1
    have he : q = 2 := by omega
    subst q
    exact (two_fails j hj.1).elim
  · refine ⟨by decide, hfive, ?_⟩
    intro q j hq hlt hj
    have hq2 := hq.1
    have he : q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases he with rfl | rfl | rfl
    · exact (two_fails j hj.1).elim
    · have heq := first_value hj hthree
      omega
    · exact ((by decide : ¬ prime 4) hq).elim
  · intro p k hp hr
    have hk := hr.2.2 5 6 (by decide) hp hfive
    obtain ⟨m, hm⟩ := step_six hr.1 (by omega) hr.2.1.1
    omega
