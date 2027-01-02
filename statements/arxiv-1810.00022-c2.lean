-- corrects: arxiv-1810.00022
import Mathlib

/-!
Hard isogeny problems over RSA moduli and groups with infeasible inversion,
https://arxiv.org/abs/1810.00022 (Salim Ali Altuğ, Yilei Chen)

The paper's open content: "We conjecture that several variants of the neighbor-search problem
over these graphs are hard", the graphs being ℓ-isogeny graphs of elliptic curves over an RSA
modulus `N = p*q`, where a neighbour of a vertex `j` is a root `j'` of the modular polynomial
`Φ_ℓ(j, ·)` over `ZMod N`.

Background result: for every bivariate integer polynomial `Φ` (the modular polynomial being the
intended instance) and every coprime factorisation `N = m*n`, the neighbour relation
`Φ(j, j') = 0` over `ZMod N` is exactly the conjunction of the two reduced relations over
`ZMod m` and `ZMod n`, and every pair of neighbours mod `m` together with every pair of
neighbours mod `n` lifts to a unique pair of neighbours mod `N`. So the neighbour relation over
an RSA modulus is the fibre product of the neighbour relations at the prime factors: a
factorisation of `N` turns one neighbour-search instance mod `N` into independent instances mod
`p` and mod `q`, which is why the conjecture needs `N` of unknown factorisation.

What stays open: the hardness conjecture itself. It is a statement about computational cost
(no polynomial-time algorithm), which is not expressible as a Lean proposition here, and nothing
below says anything about the difficulty of finding a neighbour modulo a prime.

Modelling: vertices of the graph are elements of `ZMod N` (`j`-invariants); `Nb Φ N j j'` is
`Φ(j, j') = 0` in `ZMod N`, with `Φ : MvPolynomial (Fin 2) ℤ` evaluated through
`Int.castRingHom (ZMod N)`; reduction `ZMod (m*n) →+* ZMod m` is `ZMod.castHom`. No
irreducibility, smoothness or modular-polynomial-specific input is used: the result is about the
defining equation of the graph, so it holds for the relation cut out by any `Φ`.

The parent statement formalised Lemma 5.2 of the paper (Γ₀(ℓ) is maximal in SL₂(ℤ)), a classical
auxiliary lemma from the cryptanalysis section that the paper itself proves, not the conjecture.

The Chinese remainder decomposition of the isogeny graph over `ZMod N` is standard and used
informally in the paper (Section 3); we did not check whether this exact statement is in the
literature.

Credit: @pankajarm
-/

namespace OMA.S_arxiv_1810_00022_c2

open MvPolynomial

/-- Reduction `ZMod (m * n) →+* ZMod m`. -/
abbrev redFst (m n : ℕ) : ZMod (m * n) →+* ZMod m := ZMod.castHom (dvd_mul_right m n) (ZMod m)

/-- Reduction `ZMod (m * n) →+* ZMod n`. -/
abbrev redSnd (m n : ℕ) : ZMod (m * n) →+* ZMod n := ZMod.castHom (dvd_mul_left n m) (ZMod n)

/-- `j'` is a `Φ`-neighbour of `j` over `ZMod N`, i.e. `Φ (j, j') = 0`. -/
def Nb (Φ : MvPolynomial (Fin 2) ℤ) (N : ℕ) (j j' : ZMod N) : Prop :=
  eval₂ (Int.castRingHom (ZMod N)) ![j, j'] Φ = 0

theorem main :
    ∀ (Φ : MvPolynomial (Fin 2) ℤ) (m n : ℕ), Nat.Coprime m n →
      (∀ j j' : ZMod (m * n),
          Nb Φ (m * n) j j' ↔
            Nb Φ m (redFst m n j) (redFst m n j') ∧ Nb Φ n (redSnd m n j) (redSnd m n j')) ∧
      (∀ (a a' : ZMod m) (b b' : ZMod n), Nb Φ m a a' → Nb Φ n b b' →
          ∃! p : ZMod (m * n) × ZMod (m * n),
            Nb Φ (m * n) p.1 p.2 ∧
              (redFst m n p.1 = a ∧ redFst m n p.2 = a') ∧
                redSnd m n p.1 = b ∧ redSnd m n p.2 = b') := by sorry

end OMA.S_arxiv_1810_00022_c2
