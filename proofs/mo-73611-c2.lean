import OMAStatements.S_mo_73611_c2
import Mathlib

namespace W2_73611

open OMA.S_mo_73611_c2

variable {D : Type} {R : ℕ → Type}

lemma cons_comp_cases {k n : ℕ} (σ : Fin k → Fin n) (d : D) (x : Row D n) :
    (Fin.cons d x : Row D (n + 1)) ∘ (Fin.cases 0 (fun i => (σ i).succ) : Fin (k + 1) → Fin (n + 1)) =
      Fin.cons d (x ∘ σ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

lemma holds_rename (I : ∀ k, R k → Set (Row D k)) :
    ∀ {k n : ℕ} (σ : Fin k → Fin n) (p : Formula R k) (x : Row D n),
      holds I (rename σ p) x ↔ holds I p (x ∘ σ)
  | _, _, σ, .atom r s, x => by simp only [rename, holds]; rfl
  | _, _, σ, .equal i j, x => by simp only [rename, holds, Function.comp]
  | _, _, σ, .conj p q, x => by
      simp only [rename, holds, holds_rename I σ p x, holds_rename I σ q x]
  | _, _, σ, .neg p, x => by
      simp only [rename, holds, holds_rename I σ p x]
  | _, _, σ, .ex p, x => by
      simp only [rename, holds]
      constructor
      · rintro ⟨d, hd⟩
        refine ⟨d, ?_⟩
        rw [holds_rename I _ p, cons_comp_cases] at hd
        exact hd
      · rintro ⟨d, hd⟩
        refine ⟨d, ?_⟩
        rw [holds_rename I _ p, cons_comp_cases]
        exact hd

lemma project_iff {n : ℕ} (T : Set (Row D (n + 1))) (x : Row D n) :
    x ∈ (fun y : Row D (n + 1) => y ∘ Fin.succ) '' T ↔ ∃ d : D, (Fin.cons d x : Row D (n + 1)) ∈ T := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y 0, ?_⟩
    have : (Fin.cons (y 0) (y ∘ Fin.succ) : Row D (n + 1)) = y := Fin.cons_self_tail y
    rw [this]; exact hy
  · rintro ⟨d, hd⟩
    exact ⟨Fin.cons d x, hd, by funext i; simp⟩

lemma toFormula_correct (I : ∀ k, R k → Set (Row D k)) :
    ∀ {n : ℕ} (a : Alg R n) (x : Row D n), x ∈ evalAlg I a ↔ holds I (toFormula a) x
  | _, .table r, x => by simp only [evalAlg, toFormula, holds]; rfl
  | _, .diag, x => by simp only [evalAlg, toFormula, holds, Set.mem_ofPred_eq]
  | _, .pull s a, x => by
      simp only [evalAlg, toFormula, Set.mem_preimage]
      rw [holds_rename I s, toFormula_correct I a]
  | _, .meet a b, x => by
      simp only [evalAlg, toFormula, holds, Set.mem_inter_iff,
        toFormula_correct I a x, toFormula_correct I b x]
  | _, .compl a, x => by
      simp only [evalAlg, toFormula, holds, Set.mem_compl_iff, toFormula_correct I a x]
  | _, .project a, x => by
      simp only [evalAlg, toFormula, holds]
      rw [project_iff]
      exact exists_congr fun d => toFormula_correct I a _

lemma compile_correct (I : ∀ k, R k → Set (Row D k)) :
    ∀ {n : ℕ} (p : Formula R n) (x : Row D n), holds I p x ↔ x ∈ evalAlg I (compile p)
  | _, .atom r s, x => by simp only [compile, evalAlg, holds, Set.mem_preimage]
  | _, .equal i j, x => by
      simp only [compile, evalAlg, holds, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp]
      simp
  | _, .conj p q, x => by
      simp only [compile, evalAlg, holds, Set.mem_inter_iff,
        compile_correct I p x, compile_correct I q x]
  | _, .neg p, x => by
      simp only [compile, evalAlg, holds, Set.mem_compl_iff, compile_correct I p x]
  | _, .ex p, x => by
      simp only [compile, evalAlg, holds]
      rw [project_iff]
      exact exists_congr fun d => compile_correct I p _

end W2_73611

open W2_73611 OMA.S_mo_73611_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_73611_c2.main := by
  intro D R I n
  refine ⟨fun a x => toFormula_correct I a x, fun S => ?_⟩
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨toFormula a, by ext x; exact (toFormula_correct I a x).symm⟩
  · rintro ⟨p, rfl⟩
    exact ⟨compile p, by ext x; exact (compile_correct I p x).symm⟩
