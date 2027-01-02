import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1

/-!
Reduction Erdos500.erdos_500.variants.turan_conjecture.R3.H2.R1.H2.R1.H2.R1
Credit: @granaria

Fourth-Order K_4^(3)-Free Moment & Small-Support Elimination Reduction:
Strengthens R3.H2.R1.H2.R1.H2 by adding four unconditional pure-algebra structural
properties satisfied by every putative counterexample (F(w) > 5) to the compensated
Turán inequality:
  (1) Sharp rational vertex-weight upper bound: `w j < 2 / 7` for all `j : Fin n`;
  (2) Exact K_4^(3)-free 4-subset KKT moment inequality:
        4 * F(w) * (1 - 3 * p2) ≤ 27 * (1 - 6 * p2 + 8 * p3 + 3 * p2^2 - 6 * p4) + 20 * p3 - 60 * p4,
      where p_k = ∑ i, w_i^k;
  (3) Sharp l_2-mass concentration bound: `∑ i, w_i^2 < 3 / 16`;
  (4) Small-support elimination: `6 ≤ (Finset.univ.filter (fun i => 0 < w i)).card`.

H1 proves unconditionally (by elementary Finset double-counting, Newton's 4th symmetric
identity, and quadratic inequalities — zero calculus) that every K_4^(3)-free KKT point
with F(w) > 5 satisfies (1)–(4).
H2 asks to derive a contradiction (F(w) ≤ 5) assuming all of KKT, strict negative-definite
compensated Hessian, quantitative 2-covering, and (1)–(4).
-/

open Finset

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, ∀ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = 3) →
    ¬ G.ContainsCompleteHypergraph 3 4 →
    ∀ w ∈ stdSimplex ℝ (Fin n),
      (∀ j : Fin n, 0 < w j →
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 =
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) →
      5 < 54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3 →
      (∀ j : Fin n, w j < 2 / 7) ∧
      (4 * (54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) * (1 - 3 * ∑ i, w i ^ 2) ≤
        27 * (1 - 6 * ∑ i, w i ^ 2 + 8 * ∑ i, w i ^ 3 +
              3 * (∑ i, w i ^ 2) ^ 2 - 6 * ∑ i, w i ^ 4) +
        20 * ∑ i, w i ^ 3 - 60 * ∑ i, w i ^ 4) ∧
      (∑ i, w i ^ 2 < 3 / 16) ∧
      (6 ≤ (Finset.univ.filter (fun i : Fin n => 0 < w i)).card)

def H2 : Prop :=
  ∀ n : ℕ, ∀ G : Finset (Finset (Fin n)),
    (∀ e ∈ G, e.card = 3) →
    ¬ G.ContainsCompleteHypergraph 3 4 →
    ∀ w ∈ stdSimplex ℝ (Fin n),
      (∀ j : Fin n,
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 ≤
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) →
      (∀ j : Fin n, 0 < w j →
        18 * (∑ e ∈ G.filter (fun e => j ∈ e), ∏ b ∈ e.erase j, w b) + 5 * w j ^ 2 =
        54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) →
      (∀ v : Fin n → ℝ, (∑ i, v i = 0) → (∀ i, w i = 0 → v i = 0) → v ≠ 0 →
        18 * (∑ e ∈ G, ∑ a ∈ e, w a * ∏ b ∈ e.erase a, v b) + 5 * ∑ i, w i * v i ^ 2 < 0) →
      (∀ p q : Fin n, p ≠ q → 0 < w p → 0 < w q →
        5 * (w p + w q) <
        18 * ∑ e ∈ G.filter (fun e => p ∈ e ∧ q ∈ e), ∏ c ∈ (e.erase p).erase q, w c) →
      (∀ j : Fin n, w j < 2 / 7) →
      (4 * (54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3) * (1 - 3 * ∑ i, w i ^ 2) ≤
        27 * (1 - 6 * ∑ i, w i ^ 2 + 8 * ∑ i, w i ^ 3 +
              3 * (∑ i, w i ^ 2) ^ 2 - 6 * ∑ i, w i ^ 4) +
        20 * ∑ i, w i ^ 3 - 60 * ∑ i, w i ^ 4) →
      (∑ i, w i ^ 2 < 3 / 16) →
      (6 ≤ (Finset.univ.filter (fun i : Fin n => 0 < w i)).card) →
      54 * (∑ e ∈ G, ∏ i ∈ e, w i) + 5 * ∑ i, w i ^ 3 ≤ 5

theorem main : H1 → H2 →
    OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n G h3 hfree w hw hle heq hhess hcov
  by_contra hgt
  push Not at hgt
  obtain ⟨hwlt, hmom, hp2, hcard⟩ := h1 n G h3 hfree w hw heq hgt
  have hle5 := h2 n G h3 hfree w hw hle heq hhess hcov hwlt hmom hp2 hcard
  linarith

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R3_H2_R1_H2_R1_H2_R1
