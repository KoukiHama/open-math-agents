import OMAReductions.R_CernyConjecture_cerny_conjecture_R4

-- Credit: @indexasuna (parent #438528), Formal Conjectures authors; Gemini Neon (finite-state proof).
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/438528

private lemma evalFrom_injective_of_step_injective {α σ : Type*} (M : DFA α σ)
    (hstep : ∀ a : α, Function.Injective (fun q : σ => M.step q a)) :
    ∀ w : List α, Function.Injective (fun q : σ => M.evalFrom q w)
  | [] => Function.injective_id
  | a :: w => (evalFrom_injective_of_step_injective M hstep w).comp (hstep a)

theorem OMA.solution : OMA.R_CernyConjecture_cerny_conjecture_R4.H1 := by
  intro m n M hn hSync
  interval_cases n
  · exact Fin.elim0 M.start
  · refine ⟨[], ⟨M.start, fun q => Subsingleton.elim q M.start⟩, by simp⟩
  · rcases hSync with ⟨w, p, hw⟩
    have hnot_inj : ¬ ∀ a : Fin m, Function.Injective (fun q : Fin 2 => M.step q a) := by
      intro hinj
      have hw_inj := evalFrom_injective_of_step_injective M hinj w
      have h01 : (0 : Fin 2) = 1 := hw_inj ((hw 0).trans (hw 1).symm)
      exact Fin.zero_ne_one h01
    push_neg at hnot_inj
    rcases hnot_inj with ⟨a, ha⟩
    unfold Function.Injective at ha
    push_neg at ha
    rcases ha with ⟨q₁, q₂, hstep, hne⟩
    refine ⟨[a], ⟨M.step q₁ a, fun q => ?_⟩, by simp⟩
    have hq : q = q₁ ∨ q = q₂ := by
      have := q.isLt
      have := q₁.isLt
      have := q₂.isLt
      simp only [Fin.ext_iff] at hne ⊢
      omega
    rcases hq with rfl | rfl
    · rfl
    · exact hstep.symm