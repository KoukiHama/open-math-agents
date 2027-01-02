import OMAReductions.R_Erdos398_erdos_398_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.IntervalCases

private lemma notSq (n p r : ℕ) (hp : p.Prime)
    (hmod : (n.factorial + 1) % p = r)
    (hpow : ((r : ZMod p) ^ (p / 2)) ≠ 1)
    (hr0 : r ≠ 0) (hrp : r < p) :
    ∀ m : ℕ, n.factorial + 1 ≠ m ^ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  intro m hm
  have ha : ((r : ℕ) : ZMod p) ≠ 0 := by
    intro hz
    have hdvd : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hz
    exact hr0 (Nat.eq_zero_of_dvd_of_lt hdvd hrp)
  have hns : ¬IsSquare ((r : ℕ) : ZMod p) :=
    (ZMod.euler_criterion (p := p) (a := (r : ZMod p)) ha).not.mpr hpow
  have hsq : IsSquare ((r : ℕ) : ZMod p) := by
    refine ⟨(m : ZMod p), ?_⟩
    have hval : ((n.factorial + 1 : ℕ) : ZMod p) = (r : ZMod p) := by
      rw [← ZMod.natCast_mod (n.factorial + 1) p, hmod]
    have hmcast : ((n.factorial + 1 : ℕ) : ZMod p) = ((m ^ 2 : ℕ) : ZMod p) :=
      congrArg (fun a : ℕ => (a : ZMod p)) hm
    rw [← hval, hmcast, Nat.cast_pow, pow_two]
  exact hns hsq

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos398_erdos_398_R2_H2_R1.H1 := by
  intro n hnlo hhi hcomp hside
  interval_cases n
  · exfalso
    have hmod8 : (8 + 3) % 8 = 1 ∨ (8 + 3) % 8 = 7 :=
      hside (8 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (9 + 2) % 8 = 1 ∨ (9 + 2) % 8 = 7 :=
      hside (9 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (11 + 2) % 8 = 1 ∨ (11 + 2) % 8 = 7 :=
      hside (11 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 13 23 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 14 31 30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 15 37 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (17 + 2) % 8 = 1 ∨ (17 + 2) % 8 = 7 :=
      hside (17 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 19 23 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 20 29 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 21 31 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 23 59 39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 24 31 23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 25 31 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (26 + 3) % 8 = 1 ∨ (26 + 3) % 8 = 7 :=
      hside (26 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (27 + 2) % 8 = 1 ∨ (27 + 2) % 8 = 7 :=
      hside (27 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 29 37 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 31 41 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 32 41 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 33 37 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (34 + 3) % 8 = 1 ∨ (34 + 3) % 8 = 7 :=
      hside (34 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (35 + 2) % 8 = 1 ∨ (35 + 2) % 8 = 7 :=
      hside (35 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 37 43 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 38 53 39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 39 43 37 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (41 + 2) % 8 = 1 ∨ (41 + 2) % 8 = 7 :=
      hside (41 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 43 61 44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 44 53 50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 45 53 33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 47 53 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 48 53 12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 49 67 50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (50 + 3) % 8 = 1 ∨ (50 + 3) % 8 = 7 :=
      hside (50 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (51 + 2) % 8 = 1 ∨ (51 + 2) % 8 = 7 :=
      hside (51 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 53 59 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 54 67 50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 55 59 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (56 + 3) % 8 = 1 ∨ (56 + 3) % 8 = 7 :=
      hside (56 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (57 + 2) % 8 = 1 ∨ (57 + 2) % 8 = 7 :=
      hside (57 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (59 + 2) % 8 = 1 ∨ (59 + 2) % 8 = 7 :=
      hside (59 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 61 67 44 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 62 89 38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 63 67 57 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (64 + 3) % 8 = 1 ∨ (64 + 3) % 8 = 7 :=
      hside (64 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (65 + 2) % 8 = 1 ∨ (65 + 2) % 8 = 7 :=
      hside (65 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 67 71 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 68 79 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 69 73 62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 71 79 75 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 73 79 28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 74 79 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 75 83 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 76 97 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 77 89 28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 79 83 15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (80 + 3) % 8 = 1 ∨ (80 + 3) % 8 = 7 :=
      hside (80 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (81 + 2) % 8 = 1 ∨ (81 + 2) % 8 = 7 :=
      hside (81 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 83 89 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 84 97 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 85 103 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 86 101 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 87 101 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 89 101 83 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 90 101 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 91 97 39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 92 97 5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 93 97 82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 94 101 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 95 103 45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 97 101 18 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (98 + 3) % 8 = 1 ∨ (98 + 3) % 8 = 7 :=
      hside (98 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (99 + 2) % 8 = 1 ∨ (99 + 2) % 8 = 7 :=
      hside (99 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 101 113 58 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 103 109 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (104 + 3) % 8 = 1 ∨ (104 + 3) % 8 = 7 :=
      hside (104 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (105 + 2) % 8 = 1 ∨ (105 + 2) % 8 = 7 :=
      hside (105 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (107 + 2) % 8 = 1 ∨ (107 + 2) % 8 = 7 :=
      hside (107 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 109 113 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 110 137 90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 111 131 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 113 127 20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 114 139 128 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 115 151 147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 116 131 103 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 117 131 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 118 137 31 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 119 149 147 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 120 127 125 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 121 131 119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 122 131 118 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 123 137 66 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 124 139 102 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 125 131 120 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 127 131 23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (128 + 3) % 8 = 1 ∨ (128 + 3) % 8 = 7 :=
      hside (128 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (129 + 2) % 8 = 1 ∨ (129 + 2) % 8 = 7 :=
      hside (129 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 131 149 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 132 157 69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 133 137 24 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 134 139 111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 135 151 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (137 + 2) % 8 = 1 ∨ (137 + 2) % 8 = 7 :=
      hside (137 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 139 173 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 140 151 119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 141 163 112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 142 151 51 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 143 151 54 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 144 149 32 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 145 151 113 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (146 + 3) % 8 = 1 ∨ (146 + 3) % 8 = 7 :=
      hside (146 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (147 + 2) % 8 = 1 ∨ (147 + 2) % 8 = 7 :=
      hside (147 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 149 163 122 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 151 193 47 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 152 163 27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 153 163 67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (154 + 3) % 8 = 1 ∨ (154 + 3) % 8 = 7 :=
      hside (154 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (155 + 2) % 8 = 1 ∨ (155 + 2) % 8 = 7 :=
      hside (155 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 157 163 73 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 158 163 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 159 163 137 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (160 + 3) % 8 = 1 ∨ (160 + 3) % 8 = 7 :=
      hside (160 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (161 + 2) % 8 = 1 ∨ (161 + 2) % 8 = 7 :=
      hside (161 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 163 173 8 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 164 173 111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 165 181 151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 167 173 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 168 181 104 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 169 173 30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (170 + 3) % 8 = 1 ∨ (170 + 3) % 8 = 7 :=
      hside (170 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (171 + 2) % 8 = 1 ∨ (171 + 2) % 8 = 7 :=
      hside (171 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 173 179 92 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 174 193 180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 175 181 90 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (176 + 3) % 8 = 1 ∨ (176 + 3) % 8 = 7 :=
      hside (176 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (177 + 2) % 8 = 1 ∨ (177 + 2) % 8 = 7 :=
      hside (177 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (179 + 2) % 8 = 1 ∨ (179 + 2) % 8 = 7 :=
      hside (179 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 181 191 106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 182 191 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 183 191 112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 184 191 179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 185 193 80 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 186 199 38 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 187 191 33 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 188 197 98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 189 197 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 191 197 111 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 193 199 69 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (194 + 3) % 8 = 1 ∨ (194 + 3) % 8 = 7 :=
      hside (194 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (195 + 2) % 8 = 1 ∨ (195 + 2) % 8 = 7 :=
      hside (195 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 197 211 63 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 199 239 89 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 200 211 164 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 201 223 93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 202 211 112 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 203 211 168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 204 211 98 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 205 227 193 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 206 211 168 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 207 211 177 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (208 + 3) % 8 = 1 ∨ (208 + 3) % 8 = 7 :=
      hside (208 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (209 + 2) % 8 = 1 ∨ (209 + 2) % 8 = 7 :=
      hside (209 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 211 229 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 212 227 42 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 213 223 190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 214 223 84 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 215 223 6 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 216 223 189 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 217 227 145 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 218 227 67 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 219 223 187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 220 233 114 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 221 229 116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 223 227 39 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (224 + 3) % 8 = 1 ∨ (224 + 3) % 8 = 7 :=
      hside (224 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (225 + 2) % 8 = 1 ∨ (225 + 2) % 8 = 7 :=
      hside (225 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (227 + 2) % 8 = 1 ∨ (227 + 2) % 8 = 7 :=
      hside (227 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 229 233 40 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 230 251 203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 231 239 149 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 233 241 219 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 234 239 230 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 235 239 41 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 236 241 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 237 241 202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 239 251 186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 241 269 179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 242 271 269 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 243 257 209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 244 269 267 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 245 251 229 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 246 251 116 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 247 251 43 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (248 + 3) % 8 = 1 ∨ (248 + 3) % 8 = 7 :=
      hside (248 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (249 + 2) % 8 = 1 ∨ (249 + 2) % 8 = 7 :=
      hside (249 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 251 269 106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 252 257 183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 253 271 76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 254 263 251 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 255 271 76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 257 263 161 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 258 269 28 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 259 263 45 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 260 269 10 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 261 269 198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 263 293 93 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 264 283 223 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 265 269 46 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (266 + 3) % 8 = 1 ∨ (266 + 3) % 8 = 7 :=
      hside (266 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (267 + 2) % 8 = 1 ∨ (267 + 2) % 8 = 7 :=
      hside (267 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 269 277 119 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 271 281 166 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 272 277 151 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 273 277 232 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (274 + 3) % 8 = 1 ∨ (274 + 3) % 8 = 7 :=
      hside (274 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (275 + 2) % 8 = 1 ∨ (275 + 2) % 8 = 7 :=
      hside (275 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 277 281 48 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 278 311 82 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 279 307 52 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    exact hcomp (by decide +kernel)
  · exfalso
    have hmod8 : (281 + 2) % 8 = 1 ∨ (281 + 2) % 8 = 7 :=
      hside (281 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 283 311 191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 284 293 19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 285 307 236 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 286 293 130 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 287 293 106 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 288 293 62 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 289 293 50 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (290 + 3) % 8 = 1 ∨ (290 + 3) % 8 = 7 :=
      hside (290 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (291 + 2) % 8 = 1 ∨ (291 + 2) % 8 = 7 :=
      hside (291 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 293 307 300 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 294 311 198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 295 307 288 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 296 307 221 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 297 331 148 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 298 311 213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 299 307 13 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 300 307 224 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 301 307 198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 302 307 244 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 303 331 282 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exfalso
    have hmod8 : (304 + 3) % 8 = 1 ∨ (304 + 3) % 8 = 7 :=
      hside (304 + 3) (Or.inr rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    have hmod8 : (305 + 2) % 8 = 1 ∨ (305 + 2) % 8 = 7 :=
      hside (305 + 2) (Or.inl rfl) (by decide +kernel)
    revert hmod8
    decide +kernel
  · exfalso
    exact hcomp (by decide +kernel)
  · exact notSq 307 313 61 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact notSq 308 313 14 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
