import OMAReductions.R_oeis_a124648_R1_H1_R1_H1_R1

open Finset

theorem OMA.solution : OMA.R_oeis_a124648_R1_H1_R1_H1_R1.H2 := by
  intro A w b P h
  let F := fun s : Finset (Fin 5) => (∑ n ∈ A, (∏ i ∈ s, (w n i - b i)) * ∏ i ∈ univ \ s, b i)
  let S := (univ : Finset (Fin 5)).powerset
  have iden : (∑ n ∈ A, ∏ i, w n i) = ∑ s ∈ S, F s := by
    unfold F S
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    simpa only [sub_add_cancel] using
      prod_add (fun i => w n i - b i) b univ
  have he : (∅ : Finset (Fin 5)) ∈ S := by simp [S]
  have hc : (S.erase ∅).card = 31 := by
    rw [card_erase_of_mem he]
    simp [S]
  have hb : (∑ s ∈ S.erase ∅, F s) ≤ 31*P := by
    calc
      _ ≤ ∑ _s ∈ S.erase ∅, P :=
        sum_le_sum fun s hs => h s (nonempty_iff_ne_empty.mpr (mem_erase.mp hs).1)
      _ = 31*P := by rw [sum_const,hc]; simp
  rw [iden,← sum_erase_add _ _ he,add_comm]
  have h0 : F ∅ = A.card * (∏ i, b i) := by simp [F]
  rw [h0]
  exact add_le_add le_rfl hb

