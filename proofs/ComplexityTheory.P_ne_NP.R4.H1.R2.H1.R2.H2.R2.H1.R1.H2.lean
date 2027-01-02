import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2_H1_R1
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R2.H1.R1.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R2.H1.R1
-- Credit: @Zauberio

/-!
# Constant-Time `1`-Bit Output Drop `FinTM2` Post-Processor (`ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R2.H2.R2.H1.R1.H2`)

Given any polynomial-time `FinTM2` computing `f : α → List Bool`, redirects `TM2.Stmt.halt` to a
`1`-state linear chain that pops `1` symbols from the output stack `tm.k₁` before halting,
computing `fun x => (f x).drop 1` in `time + 1` steps with no extra stacks or alphabet change.
-/

namespace Drop1Proof_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2_H1_R1

open ComplexityTheory Turing Computability StateTransition

private lemma dropK_tm2 {α αΓ : Type} {ea : α → List αΓ} {f : α → List Bool}
    (cF : TM2ComputableInPolyTime ea id f) :
    Nonempty (TM2ComputableInPolyTime ea id fun x => (f x).drop 1) := by
  let tm := cF.tm
  letI := tm.kDecidableEq
  letI := tm.kFin
  letI := tm.ΛFin
  letI := tm.σFin
  let liftStmt : TM2.Stmt tm.Γ tm.Λ tm.σ → TM2.Stmt tm.Γ (tm.Λ ⊕ Fin 1) tm.σ :=
    @TM2.Stmt.rec tm.K tm.Γ tm.Λ tm.σ
      (fun _ => TM2.Stmt tm.Γ (tm.Λ ⊕ Fin 1) tm.σ)
      (fun stack fn _ ih => TM2.Stmt.push stack fn ih)
      (fun stack fn _ ih => TM2.Stmt.peek stack fn ih)
      (fun stack fn _ ih => TM2.Stmt.pop stack fn ih)
      (fun fn _ ih => TM2.Stmt.load fn ih)
      (fun fn _ _ ih₁ ih₂ => TM2.Stmt.branch fn ih₁ ih₂)
      (fun fn => TM2.Stmt.goto fun v => Sum.inl (fn v))
      (TM2.Stmt.goto fun _ => Sum.inr ⟨0, by decide⟩)
  let prog : tm.Λ ⊕ Fin 1 → TM2.Stmt tm.Γ (tm.Λ ⊕ Fin 1) tm.σ := fun q =>
    match q with
    | Sum.inl l => liftStmt (tm.m l)
    | Sum.inr j =>
      if hj : j.val + 1 < 1 then
        TM2.Stmt.pop tm.k₁ (fun v _ => v) (TM2.Stmt.goto fun _ => Sum.inr ⟨j.val + 1, hj⟩)
      else
        TM2.Stmt.pop tm.k₁ (fun v _ => v) TM2.Stmt.halt
  let N : FinTM2 :=
    { K := tm.K
      k₀ := tm.k₀
      k₁ := tm.k₁
      Γ := tm.Γ
      Λ := tm.Λ ⊕ Fin 1
      main := Sum.inl tm.main
      σ := tm.σ
      initialState := tm.initialState
      Γk₀Fin := tm.Γk₀Fin
      m := prog }
  let liftCfg (c : TM2.Cfg tm.Γ tm.Λ tm.σ) : N.Cfg :=
    ⟨match c.l with | some l => some (Sum.inl l) | none => some (Sum.inr ⟨0, by decide⟩),
      c.var, c.stk⟩
  have stepAux_lift (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (v : tm.σ) (S : ∀ s, List (tm.Γ s)) :
      TM2.stepAux (liftStmt q) v S = liftCfg (TM2.stepAux q v S) := by
    induction q generalizing v S with
    | push stack fn q ih => exact ih _ _
    | peek stack fn q ih => exact ih _ _
    | pop stack fn q ih => exact ih _ _
    | load fn q ih => exact ih _ _
    | branch fn q₁ q₂ ih₁ ih₂ =>
      change TM2.stepAux (TM2.Stmt.branch fn (liftStmt q₁) (liftStmt q₂)) v S = _
      simp only [TM2.stepAux, ih₁, ih₂]; cases fn v <;> rfl
    | goto fn => rfl
    | halt => rfl
  have step_lift_some (l : tm.Λ) (v : tm.σ) (S : ∀ s, List (tm.Γ s)) :
      N.step (liftCfg ⟨some l, v, S⟩) = some (liftCfg (TM2.stepAux (tm.m l) v S)) :=
    congrArg some (stepAux_lift (tm.m l) v S)
  have iter_lift (n : ℕ) (c₁ c₂ : TM2.Cfg tm.Γ tm.Λ tm.σ)
      (h : (flip bind tm.step)^[n] (some c₁) = some c₂) :
      (flip bind N.step)^[n] (some (liftCfg c₁)) = some (liftCfg c₂) := by
    induction n generalizing c₁ with
    | zero =>
      cases h; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply] at h ⊢
      rcases c₁ with ⟨_ | l, v, S⟩
      · have hnone : ∀ m, (flip bind tm.step)^[m] none = none := by
          intro m; induction m with | zero => rfl | succ m ihm => rw [Function.iterate_succ_apply]; exact ihm
        have h0 : (flip bind tm.step)^[n] none = some c₂ := h
        rw [hnone n] at h0; cases h0
      · change (flip bind tm.step)^[n] (some (TM2.stepAux (tm.m l) v S)) = some c₂ at h
        change (flip bind N.step)^[n] (N.step (liftCfg ⟨some l, v, S⟩)) = _
        rw [step_lift_some]
        exact ih _ h
  have hpost (out : List (tm.Γ tm.k₁)) :
      (flip bind N.step)^[1] (some (liftCfg (haltList tm out))) =
        some (haltList N (out.drop 1)) := by
    change N.step (liftCfg (haltList tm out)) = some (haltList N (out.drop 1))
    show some (TM2.stepAux (prog (Sum.inr ⟨0, by decide⟩)) tm.initialState (haltList tm out).stk) = _
    dsimp only [prog, haltList, N]
    simp only [lt_self_iff_false, ↓reduceDIte, TM2.stepAux, Function.update_self, List.drop_one]
    congr 2; funext s
    by_cases hs : s = tm.k₁
    · subst hs; simp [Function.update]
    · simp [Function.update, hs]
  refine ⟨{ tm := N
            inputAlphabet := cF.inputAlphabet
            outputAlphabet := cF.outputAlphabet
            time := cF.time + Polynomial.C 1
            outputsFun := fun x =>
              let ⟨⟨n, heq⟩, hn⟩ := cF.outputsFun x
              ⟨⟨1 + n, by
                rw [Function.iterate_add_apply]
                change (flip bind N.step)^[1] ((flip bind N.step)^[n]
                  (some (liftCfg (initList tm (List.map cF.inputAlphabet.invFun (ea x)))))) = _
                rw [iter_lift n _ _ heq, hpost]
                dsimp only [id_eq]
                rw [← List.map_drop]; rfl⟩,
                by simp only [Polynomial.eval_add, Polynomial.eval_C, List.length_map] at hn ⊢; omega⟩ }⟩

theorem h2_main : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2_H1_R1.H2 := by
  intro f ⟨cF⟩
  exact dropK_tm2 cF

end Drop1Proof_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2_H1_R1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2_H1_R1.H2 :=
  Drop1Proof_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R2_H2_R2_H1_R1.h2_main
