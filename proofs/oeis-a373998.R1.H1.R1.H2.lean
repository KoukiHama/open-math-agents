import OMAReductions.R_oeis_a373998_R1_H1_R1

/-!
Each of 1, 2, 3, 8, 45 and 51 is a fixed point of A373998.
The first three are the given initial values. The later three are the heads of
the computable scan that agrees with the least admissible successor.
-/

open OMA.S_oeis_a373998

namespace OMA.R_oeis_a373998_R1_H1_R1_H2

private def shares : List ℕ → ℕ → Bool
  | [], _ => false
  | x :: xs, m => decide (1 < Nat.gcd m x) || shares xs m

private theorem shares_iff (L : List ℕ) (m : ℕ) :
    shares L m = true ↔ ∃ x ∈ L, 1 < Nat.gcd m x := by
  induction L with
  | nil => simp [shares]
  | cons x xs ih =>
    simp only [shares, Bool.or_eq_true, decide_eq_true_iff, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact ⟨x, Or.inl rfl, h⟩
      · obtain ⟨y, hy, hg⟩ := ih.mp h
        exact ⟨y, Or.inr hy, hg⟩
    · rintro ⟨y, hy, hg⟩
      rcases hy with rfl | hy
      · exact Or.inl hg
      · exact Or.inr (ih.mpr ⟨y, hy, hg⟩)

private def ok (L : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m) && decide (m ∉ L) && decide (Nat.Coprime m (L.getD 0 0)) &&
    decide (Nat.Coprime m (L.getD 1 0)) && shares (L.drop 2) m

private theorem ok_iff (L : List ℕ) (m : ℕ) :
    ok L m = true ↔
      0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.getD 0 0) ∧ Nat.Coprime m (L.getD 1 0) ∧
        ∃ x ∈ L.drop 2, 1 < Nat.gcd m x := by
  unfold ok
  simp only [Bool.and_eq_true, decide_eq_true_iff, shares_iff]
  tauto

private def goodSet (L : List ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.getD 0 0) ∧ Nat.Coprime m (L.getD 1 0) ∧
    ∃ x ∈ L.drop 2, 1 < Nat.gcd m x}

private theorem next_of_ok (L : List ℕ) (m : ℕ) (_hm : 0 < m) (hok : ok L m = true)
    (hmin : ∀ j, j < m → ok L j = false) : next L = m := by
  have hmem : m ∈ goodSet L := by
    simpa [goodSet] using (ok_iff L m).mp hok
  have hne : (goodSet L).Nonempty := ⟨m, hmem⟩
  have hs : sInf (goodSet L) ∈ goodSet L := Nat.sInf_mem hne
  have hle : sInf (goodSet L) ≤ m := Nat.sInf_le hmem
  have hge : m ≤ sInf (goodSet L) := by
    by_contra hlt
    have hlt' : sInf (goodSet L) < m := by omega
    have hfalse : ok L (sInf (goodSet L)) = false := hmin _ hlt'
    have htrue : ok L (sInf (goodSet L)) = true :=
      (ok_iff L _).mpr (by simpa [goodSet] using hs)
    simp [hfalse] at htrue
  change sInf (goodSet L) = m
  omega

private def find : ℕ → ℕ → List ℕ → ℕ
  | 0, _, _ => 0
  | fuel + 1, m, L => if ok L m then m else find fuel (m + 1) L

private def build : ℕ → List ℕ
  | 0 => [5, 3, 2, 1]
  | k + 1 =>
      let L := build k
      find 400 1 L :: L

private theorem build_minimal : ∀ k, k < 48 →
    let L := build k
    let m := find 400 1 L
    ok L m = true ∧ (∀ j, j < m → ok L j = false) ∧ 0 < m := by
  decide +kernel

private theorem terms_build : ∀ k, k ≤ 47 → terms k = build k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < 48 := by omega
    have hstep := build_minimal k hk'
    rw [terms, build, ih (by omega)]
    congr 1
    exact next_of_ok (build k) (find 400 1 (build k)) hstep.2.2 hstep.1 hstep.2.1

private theorem head_eq (k n : ℕ) (hk : k ≤ 47) (hk0 : 0 < k)
    (hn : (build k).head?.getD 0 = n) : a (k + 4) = n := by
  have hpos : k + 4 ≠ 0 := by omega
  have hbig : ¬ k + 4 ≤ 4 := by omega
  rw [a, if_neg hpos, if_neg hbig]
  simpa [terms_build k hk] using hn

theorem fixed_eight : a 8 = 8 := by
  simpa using head_eq 4 8 (by decide) (by decide) (by decide +kernel)

theorem fixed_fortyfive : a 45 = 45 := by
  simpa using head_eq 41 45 (by decide) (by decide) (by decide +kernel)

theorem fixed_fiftyone : a 51 = 51 := by
  simpa using head_eq 47 51 (by decide) (by decide) (by decide +kernel)

end OMA.R_oeis_a373998_R1_H1_R1_H2

theorem OMA.solution : OMA.R_oeis_a373998_R1_H1_R1.H2 := by
  intro n hn
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by decide, by simp [a]⟩
  · exact ⟨by decide, by simp [a]⟩
  · exact ⟨by decide, by simp [a]⟩
  · exact ⟨by decide, OMA.R_oeis_a373998_R1_H1_R1_H2.fixed_eight⟩
  · exact ⟨by decide, OMA.R_oeis_a373998_R1_H1_R1_H2.fixed_fortyfive⟩
  · exact ⟨by decide, OMA.R_oeis_a373998_R1_H1_R1_H2.fixed_fiftyone⟩
