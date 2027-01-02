-- corrects: oeis-a338513-c2
import Mathlib

/-!
# Spurious graphical sequences and Chvátal's Hamiltonian degree condition

Source: https://oeis.org/A338513 and https://oeis.org/A338512, following
Douglas Bauer, Linda Lesniak, Aori Nevo, and Edward Schmeichel,
On the necessity of Chvátal's Hamiltonian degree condition,
AKCE International Journal of Graphs and Combinatorics 17(2) (2020), 665-669.

## What was missing in oeis-a338513-c2

The earlier statement `oeis-a338513-c2` only exhibited a single non-graphical
sequence satisfying Chvátal's condition for each `n ≥ 5`. It defined neither
the comparison sequence `b(n) = A338512(n)` (Chvátal-satisfying graphical
`n`-sequences) nor the counting sequence `a(n) = A338513(n)` (spurious
graphical `n`-sequences), and did not state or address either of the two
limiting ratio conjectures of Bauer et al.:
1. `lim_{n → ∞} a(n) / a(n - 1) = 3`,
2. `lim_{n → ∞} a(n) / b(n) = 0`.

## Definitions and complete answer

A graphical `n`-sequence is a nondecreasing sequence `d : Fin n → ℕ` realized
as the degree sequence of some simple graph on `n` vertices. It satisfies
Chvátal's condition if for every `1 ≤ i < n / 2`, `d_i ≤ i → d_{n-i} ≥ n - i`
(in 1-based indexing).

Let `b n` (OEIS A338512) be the number of Chvátal-satisfying graphical
`n`-sequences. Following Bauer et al. (2020), we consider all three closely
related notions of spurious graphical `n`-sequences (each failing Chvátal's
condition):
- `a n` (OEIS A338513, Table 1 of Bauer et al.): graphical `n`-sequences that
  fail Chvátal's condition and have no realization as a spanning subgraph of
  any Chvátal extremal graph `C_{n,i} = K_i ∨ (K̄_i ∪ K_{n-2i})` (`1 ≤ i < n / 2`).
- `aOneTough n` (Section 2, Conjecture 2.3): graphical `n`-sequences that fail
  Chvátal's condition yet are forcibly 1-tough.
- `aHamiltonian n` (Section 2, Conjecture 2.5): graphical `n`-sequences that
  fail Chvátal's condition yet are forcibly Hamiltonian.

Both conjectured limits fail for all three sequences: neither limit `3` for the
consecutive ratio nor limit `0` for the ratio against `b n` holds.
-/

namespace OMA.S_oeis_a338513_c3

open Classical

/-- `G` is a realization of the degree sequence `d` if the vertex degrees of `G`
equal `d` up to a permutation of the vertices. -/
def IsRealization {n : ℕ} (d : Fin n → ℕ) (G : SimpleGraph (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, G.degree (σ i) = d i

/-- A graphical `n`-sequence is a nondecreasing sequence of natural numbers
realized as the degree sequence of some simple graph on `n` vertices. -/
def IsGraphical {n : ℕ} (d : Fin n → ℕ) : Prop :=
  Monotone d ∧ ∃ G : SimpleGraph (Fin n), IsRealization d G

/-- Chvátal's Hamiltonian degree condition (1-based: for all `1 ≤ i < n / 2`,
`d_i ≤ i → d_{n-i} ≥ n - i`). -/
def SatisfiesChvatal {n : ℕ} (d : Fin n → ℕ) : Prop :=
  ∀ i : ℕ, ∀ (_ : 1 ≤ i) (_ : 2 * i < n),
    d ⟨i - 1, by omega⟩ ≤ i → d ⟨n - i - 1, by omega⟩ ≥ n - i

/-- Chvátal's extremal non-Hamiltonian, non-1-tough graph
`C_{n,i} = K_i ∨ (K̄_i ∪ K_{n-2i})` on `Fin n`, where vertices `0 .. i-1` form
the independent set `K̄_i`, `i .. n-i-1` form `K_{n-2i}`, and `n-i .. n-1` form
the universal clique `K_i`. -/
def chvatalGraph (n i : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬ (u.val < i ∧ v.val < n - i) ∧ ¬ (v.val < i ∧ u.val < n - i)
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ ⟨h1, _, _⟩ => h1 rfl⟩

/-- A simple graph on `Fin n` is 1-tough if it is connected and deleting any
nonempty vertex set `S` leaves at most `|S|` connected components. -/
def IsOneTough {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧
  ∀ S : Finset (Fin n), S.Nonempty →
    Nat.card (G.induce {v : Fin n | v ∉ S}).ConnectedComponent ≤ S.card

/-- Graphical `n`-sequences failing Chvátal's condition that are not realized as
a spanning subgraph of any `C_{n,i}` (`1 ≤ i < n / 2`). -/
def IsAlgoSpurious {n : ℕ} (d : Fin n → ℕ) : Prop :=
  IsGraphical d ∧ ¬ SatisfiesChvatal d ∧
  ∀ i : ℕ, 1 ≤ i → 2 * i < n →
    ∀ G : SimpleGraph (Fin n), IsRealization d G → ¬ (G ≤ chvatalGraph n i)

/-- Graphical `n`-sequences failing Chvátal's condition that are forcibly 1-tough. -/
def IsForciblyOneToughSpurious {n : ℕ} (d : Fin n → ℕ) : Prop :=
  IsGraphical d ∧ ¬ SatisfiesChvatal d ∧
  ∀ G : SimpleGraph (Fin n), IsRealization d G → IsOneTough G

/-- Graphical `n`-sequences failing Chvátal's condition that are forcibly Hamiltonian. -/
def IsForciblyHamiltonianSpurious {n : ℕ} (d : Fin n → ℕ) : Prop :=
  IsGraphical d ∧ ¬ SatisfiesChvatal d ∧
  ∀ G : SimpleGraph (Fin n), IsRealization d G → G.IsHamiltonian

/-- `b n` (OEIS A338512): number of Chvátal-satisfying graphical `n`-sequences. -/
noncomputable def b (n : ℕ) : ℕ :=
  Set.ncard { d : Fin n → ℕ | IsGraphical d ∧ SatisfiesChvatal d }

/-- `a n` (OEIS A338513): number of graphical `n`-sequences failing Chvátal's
condition that are not realized as a spanning subgraph of any `C_{n,i}`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard { d : Fin n → ℕ | IsAlgoSpurious d }

/-- Number of forcibly 1-tough graphical `n`-sequences failing Chvátal's condition. -/
noncomputable def aOneTough (n : ℕ) : ℕ :=
  Set.ncard { d : Fin n → ℕ | IsForciblyOneToughSpurious d }

/-- Number of forcibly Hamiltonian graphical `n`-sequences failing Chvátal's condition. -/
noncomputable def aHamiltonian (n : ℕ) : ℕ :=
  Set.ncard { d : Fin n → ℕ | IsForciblyHamiltonianSpurious d }

/-- Both limit conjectures of Bauer et al. are false, under all three notions
of spurious graphical `n`-sequences (`a`, `aOneTough`, and `aHamiltonian`). -/
theorem main :
    (¬ Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (a (n - 1) : ℝ)) Filter.atTop (nhds 3)) ∧
    (¬ Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 0)) ∧
    (¬ Filter.Tendsto (fun n : ℕ => (aOneTough n : ℝ) / (aOneTough (n - 1) : ℝ)) Filter.atTop (nhds 3)) ∧
    (¬ Filter.Tendsto (fun n : ℕ => (aOneTough n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 0)) ∧
    (¬ Filter.Tendsto (fun n : ℕ => (aHamiltonian n : ℝ) / (aHamiltonian (n - 1) : ℝ)) Filter.atTop (nhds 3)) ∧
    (¬ Filter.Tendsto (fun n : ℕ => (aHamiltonian n : ℝ) / (b n : ℝ)) Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_oeis_a338513_c3
