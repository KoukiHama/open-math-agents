-- corrects: mo-253831-c2
import Mathlib

/-!
Does there exist a linear-time algorithm to find a basis of the null space of the adjacency matrix
of a tree?, https://mathoverflow.net/questions/253831

This edition replaces `mo-253831-c2`, which only proved a twin-vertex kernel identity and an
explicit basis for star graphs without formalizing general trees, an algorithm, or a time
complexity bound.

Here we formalize the full algorithmic complexity question over `ℚ` for all finite trees
`T : SimpleGraph (Fin n)` (`T.IsTree`) using a fixed-instruction imperative RAM model (`Stmt`)
with scalar integer registers, indexed integer arrays, and exact step-counting big-step operational
semantics (`Exec`). A tree is provided in standard compressed-sparse-row (CSR) adjacency-list
format (`IsTreeInput`), and the algorithm outputs a sparse CSR list of integer vectors
(`IsNullSpaceBasis`) forming a basis of the null space of `T.adjMatrix ℚ`. The theorem asserts the
existence of a single fixed program `prog : Stmt` and universal constant `C : ℕ` that computes a
sparse null-space basis for every finite tree on `n` vertices in at most `C * n` steps.
-/

namespace OMA.S_mo_253831_c3

open scoped Matrix

/-- Machine state of an imperative RAM with integer registers and integer arrays. -/
structure State where
  var : ℕ → ℤ
  arr : ℕ → ℕ → ℤ

/-- Update scalar register `r` to `v`. -/
def State.setVar (s : State) (r : ℕ) (v : ℤ) : State :=
  { s with var := Function.update s.var r v }

/-- Update array `a` at index `i` to `v`. -/
def State.setArr (s : State) (a i : ℕ) (v : ℤ) : State :=
  { s with arr := Function.update s.arr a (Function.update (s.arr a) i v) }

/-- Arithmetic and array-read expressions. -/
inductive Expr where
  | const (c : ℤ)
  | var (r : ℕ)
  | read (a : ℕ) (idx : Expr)
  | add (e1 e2 : Expr)
  | sub (e1 e2 : Expr)

/-- Boolean test conditions. -/
inductive Cond where
  | lt (e1 e2 : Expr)
  | eq (e1 e2 : Expr)
  | not (b : Cond)
  | and (b1 b2 : Cond)

/-- Imperative RAM statements. -/
inductive Stmt where
  | skip
  | assign (r : ℕ) (e : Expr)
  | write (a : ℕ) (idx val : Expr)
  | seq (s1 s2 : Stmt)
  | ite (c : Cond) (s1 s2 : Stmt)
  | while (c : Cond) (body : Stmt)

/-- Evaluate an expression in state `s`. -/
def evalExpr (s : State) : Expr → ℤ
  | .const c => c
  | .var r => s.var r
  | .read a idx => s.arr a (evalExpr s idx).toNat
  | .add e1 e2 => evalExpr s e1 + evalExpr s e2
  | .sub e1 e2 => evalExpr s e1 - evalExpr s e2

/-- Unit-cost step count of evaluating an expression. -/
def exprCost : Expr → ℕ
  | .const _ => 1
  | .var _ => 1
  | .read _ idx => 1 + exprCost idx
  | .add e1 e2 => 1 + exprCost e1 + exprCost e2
  | .sub e1 e2 => 1 + exprCost e1 + exprCost e2

/-- Evaluate a boolean condition in state `s`. -/
def evalCond (s : State) : Cond → Bool
  | .lt e1 e2 => if evalExpr s e1 < evalExpr s e2 then true else false
  | .eq e1 e2 => if evalExpr s e1 = evalExpr s e2 then true else false
  | .not b => !evalCond s b
  | .and b1 b2 => evalCond s b1 && evalCond s b2

/-- Unit-cost step count of evaluating a boolean condition. -/
def condCost : Cond → ℕ
  | .lt e1 e2 => 1 + exprCost e1 + exprCost e2
  | .eq e1 e2 => 1 + exprCost e1 + exprCost e2
  | .not b => 1 + condCost b
  | .and b1 b2 => 1 + condCost b1 + condCost b2

/-- Exact step-counting big-step operational semantics for `Stmt`. -/
inductive Exec : Stmt → State → State → ℕ → Prop where
  | skip (s : State) : Exec .skip s s 1
  | assign (r : ℕ) (e : Expr) (s : State) :
      Exec (.assign r e) s (s.setVar r (evalExpr s e)) (1 + exprCost e)
  | write (a : ℕ) (ie ve : Expr) (s : State) :
      Exec (.write a ie ve) s
        (s.setArr a (evalExpr s ie).toNat (evalExpr s ve))
        (1 + exprCost ie + exprCost ve)
  | seq {s1 s2 : Stmt} {st0 st1 st2 : State} {t1 t2 : ℕ} :
      Exec s1 st0 st1 t1 → Exec s2 st1 st2 t2 →
      Exec (.seq s1 s2) st0 st2 (t1 + t2)
  | iteTrue {c : Cond} {s1 s2 : Stmt} {st0 st1 : State} {t : ℕ} :
      evalCond st0 c = true → Exec s1 st0 st1 t →
      Exec (.ite c s1 s2) st0 st1 (condCost c + t)
  | iteFalse {c : Cond} {s1 s2 : Stmt} {st0 st1 : State} {t : ℕ} :
      evalCond st0 c = false → Exec s2 st0 st1 t →
      Exec (.ite c s1 s2) st0 st1 (condCost c + t)
  | whileFalse {c : Cond} {body : Stmt} {st0 : State} :
      evalCond st0 c = false →
      Exec (.while c body) st0 st0 (condCost c)
  | whileTrue {c : Cond} {body : Stmt} {st0 st1 st2 : State} {t1 t2 : ℕ} :
      evalCond st0 c = true →
      Exec body st0 st1 t1 →
      Exec (.while c body) st1 st2 t2 →
      Exec (.while c body) st0 st2 (condCost c + t1 + t2)

/--
`IsTreeInput T s0` states that `s0` holds the graph `T` on `Fin n` in standard CSR
adjacency-list format:
- `var 0 = n`, all other scalar registers are `0`;
- array `0` holds prefix offsets (`arr 0 0 = 0`, monotone);
- array `1` holds for each vertex `v : Fin n` its distinct neighbors in `T` on the slice
  `[arr 0 v, arr 0 (v + 1))`;
- all scratch/output arrays (`a ≥ 2`) start initialized to `0`.
-/
def IsTreeInput {n : ℕ} (T : SimpleGraph (Fin n)) (s0 : State) : Prop :=
  s0.var 0 = (n : ℤ) ∧
  (∀ r, r ≠ 0 → s0.var r = 0) ∧
  (∀ a, a ≠ 0 → a ≠ 1 → ∀ i, s0.arr a i = 0) ∧
  s0.arr 0 0 = 0 ∧
  (∀ i, i ≤ n → 0 ≤ s0.arr 0 i) ∧
  (∀ v : Fin n, s0.arr 0 v.1 ≤ s0.arr 0 (v.1 + 1)) ∧
  (∀ v : Fin n,
    let lo := (s0.arr 0 v.1).toNat
    let hi := (s0.arr 0 (v.1 + 1)).toNat
    (∀ p, lo ≤ p → p < hi → 0 ≤ s0.arr 1 p ∧ (s0.arr 1 p).toNat < n) ∧
    (∀ p q, lo ≤ p → p < hi → lo ≤ q → q < hi → s0.arr 1 p = s0.arr 1 q → p = q) ∧
    (∀ u : Fin n, T.Adj v u ↔ ∃ p, lo ≤ p ∧ p < hi ∧ s0.arr 1 p = (u.1 : ℤ)))

/-- Decode the `i`-th sparse output vector from CSR arrays `2` (offsets), `3` (vertices),
and `4` (integer values). -/
def decodeVec (n : ℕ) (s : State) (i : ℕ) : Fin n → ℚ :=
  fun v =>
    ∑ p ∈ Finset.Ico (s.arr 2 i).toNat (s.arr 2 (i + 1)).toNat,
      if s.arr 3 p = (v.1 : ℤ) then (s.arr 4 p : ℚ) else 0

/--
`IsNullSpaceBasis T s1` states that `s1` encodes a well-formed sparse CSR list of `k = var 1`
vectors (with distinct in-range vertex indices and nonzero entries per vector) that form a basis
of the null space `ker (T.adjMatrix ℚ)` over `ℚ`.
-/
def IsNullSpaceBasis {n : ℕ} (T : SimpleGraph (Fin n)) [DecidableRel T.Adj] (s1 : State) : Prop :=
  0 ≤ s1.var 1 ∧
  let k := (s1.var 1).toNat
  s1.arr 2 0 = 0 ∧
  (∀ i, i ≤ k → 0 ≤ s1.arr 2 i) ∧
  (∀ i, i < k → s1.arr 2 i ≤ s1.arr 2 (i + 1)) ∧
  (∀ i, i < k →
    let lo := (s1.arr 2 i).toNat
    let hi := (s1.arr 2 (i + 1)).toNat
    (∀ p, lo ≤ p → p < hi → 0 ≤ s1.arr 3 p ∧ (s1.arr 3 p).toNat < n ∧ s1.arr 4 p ≠ 0) ∧
    (∀ p q, lo ≤ p → p < hi → lo ≤ q → q < hi → s1.arr 3 p = s1.arr 3 q → p = q)) ∧
  let b : Fin k → Fin n → ℚ := fun i => decodeVec n s1 i.1
  (∀ i : Fin k, T.adjMatrix ℚ *ᵥ b i = 0) ∧
  LinearIndependent ℚ b ∧
  (∀ x : Fin n → ℚ, T.adjMatrix ℚ *ᵥ x = 0 → x ∈ Submodule.span ℚ (Set.range b))

/-- There exists a fixed RAM program `prog` and a universal constant `C` such that for every
finite tree `T` on `Fin n` presented in CSR adjacency-list format, `prog` terminates in at most
`C * n` steps and outputs a sparse basis of the null space of `T.adjMatrix ℚ`. -/
theorem main :
    ∃ (prog : Stmt) (C : ℕ),
      ∀ (n : ℕ) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj],
        T.IsTree →
        ∀ (s0 : State),
          IsTreeInput T s0 →
          ∃ (s1 : State) (steps : ℕ),
            Exec prog s0 s1 steps ∧
            steps ≤ C * n ∧
            IsNullSpaceBasis T s1 := by
  sorry

end OMA.S_mo_253831_c3
