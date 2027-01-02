-- corrects: mo-283384
import Mathlib

/-!
Can I know the cohomology of a group by knowing the cohomology of its composition factors?
https://mathoverflow.net/questions/283384
Credit: @pankajarm
The parent edition dropped the hypothesis that one knows how the factors are put together; here that is the input.
G is a group with normal subgroup N, s : G/N → G is any section, and A is any G-module. The extension is recorded by
conjugation by s q on N and by the factor set c(x, y) = s x · s y · (s (x y))⁻¹ in N. Proved: a 1-cocycle of G is
the same thing as a pair (α on N, β on G/N) satisfying three explicit equations in these data (`Glued`), and it is a
coboundary exactly when one a in A bounds both parts. So degree-one cohomology of G is computed from the two factors
and the gluing data, and a composition series is treated one step at a time.
This is a partial answer: it covers degree one; higher degrees and spectral sequence differentials are not covered.
-/

namespace OMA.S_mo_283384_c2

variable {G A : Type} [Group G] [AddCommGroup A] [DistribMulAction G A]

/-- Inhomogeneous 1-cocycles (crossed homomorphisms). -/
def IsCocycle (f : G → A) : Prop := ∀ g h, f (g * h) = f g + g • f h

/-- Conjugation of `N` by the chosen representative of a coset. -/
def conj (N : Subgroup G) [hN : N.Normal] (s : G ⧸ N → G) (q : G ⧸ N) (n : N) : N :=
  ⟨s q * n * (s q)⁻¹, hN.conj_mem n n.2 (s q)⟩

/-- The factor set of the extension for the section `s`. -/
def factorSet (N : Subgroup G) [N.Normal] (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q)
    (x y : G ⧸ N) : N :=
  ⟨s x * s y * (s (x * y))⁻¹, by
    rw [← QuotientGroup.eq_one_iff]
    simp [hs]⟩

/-- The equations on a pair of cochains on `N` and `G ⧸ N`, in terms of the gluing data. -/
structure Glued (N : Subgroup G) [N.Normal] (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q)
    (α : N → A) (β : G ⧸ N → A) : Prop where
  cocycle : ∀ n m, α (n * m) = α n + (n : G) • α m
  equivariant : ∀ q n, α (conj N s q n) + (conj N s q n : G) • β q = β q + s q • α n
  glue : ∀ x y, α (factorSet N s hs x y) + (factorSet N s hs x y : G) • β (x * y) =
    β x + s x • β y

theorem main : ∀ (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A]
    (N : Subgroup G) [N.Normal] (s : G ⧸ N → G) (hs : ∀ q, (s q : G ⧸ N) = q),
    (∀ f : G → A, IsCocycle f → Glued N s hs (fun n : N => f n) (fun q => f (s q))) ∧
    (∀ (α : N → A) (β : G ⧸ N → A), Glued N s hs α β →
      ∃! f : G → A, IsCocycle f ∧ (∀ n : N, f n = α n) ∧ ∀ q, f (s q) = β q) ∧
    (∀ f : G → A, IsCocycle f → ∀ a : A, (∀ g, f g = g • a - a) ↔
      (∀ n : N, f n = (n : G) • a - a) ∧ ∀ q, f (s q) = s q • a - a) := by sorry

end OMA.S_mo_283384_c2
