import OMAStatements.S_mo_429182_c2
import Mathlib

open Set

theorem OMA.solution : type_of% @OMA.S_mo_429182_c2.main := by
  intro n Ω Γ₀ u c ε ho hg hc hb he
  set S := {x | x ∈ Ω ∧ c + ε < u x} with hSdef
  have hSΩ : S ⊆ Ω := fun x hx => hx.1
  have h1 : closure S ⊆ Ω ∪ (frontier Ω \ Γ₀) := by
    intro y hy
    have hyc : y ∈ closure Ω := closure_mono hSΩ hy
    by_cases hyΩ : y ∈ Ω
    · exact Or.inl hyΩ
    have hyf : y ∈ frontier Ω := by
      rw [frontier, ho.interior_eq]
      exact ⟨hyc, hyΩ⟩
    refine Or.inr ⟨hyf, fun hyg => ?_⟩
    have hcw : ContinuousWithinAt u S y :=
      (hc y (Or.inr hyg)).mono (hSΩ.trans subset_union_left)
    have hmaps : MapsTo u S (Ici (c + ε)) := fun x hx => le_of_lt hx.2
    have := hcw.mem_closure hy hmaps
    rw [closure_Ici] at this
    have := hb y hyg
    simp only [mem_Ici] at *
    linarith
  refine ⟨h1, fun hΓ hbd => ?_, fun x => ?_⟩
  · have h2 : closure S ⊆ Ω := by
      intro y hy
      rcases h1 hy with h | ⟨h, h'⟩
      · exact h
      · exact absurd (hΓ ▸ h) h'
    refine ⟨?_, h2⟩
    exact (hbd.subset hSΩ).isCompact_closure
  · rcases le_total (u x) c with h | h
    · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
      simp; linarith
    · rcases le_total (u x) (c + ε) with h' | h'
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
        rw [abs_le]; constructor <;> linarith
      · rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        rw [abs_le]; constructor <;> linarith
