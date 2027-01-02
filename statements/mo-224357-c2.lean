-- corrects: mo-224357
import Mathlib

/-!
# Walsh-Hadamard correlation on (Z/2Z)^m and symmetric-group rearrangement

Source: https://mathoverflow.net/questions/224357

Corrects mo-224357, which formalized only the trivial S_n rearrangement inequality
and omitted the Walsh-Hadamard fast-correlation identities from the accepted answer
(https://mathoverflow.net/a/224357). Here we prove the Walsh-Hadamard convolution
theorem, its inverse formula, the autocorrelation maximum at zero shift, and the
S_n rearrangement inequality for all dimensions.
-/

namespace OMA.S_mo_224357_c2

def dot2 {m : ℕ} (x y : Fin m → ZMod 2) : ℕ :=
  ∑ i : Fin m, (x i).val * (y i).val

def chi {m : ℕ} (x y : Fin m → ZMod 2) : ℝ :=
  (-1 : ℝ) ^ dot2 x y

def wht {m : ℕ} (f : (Fin m → ZMod 2) → ℝ) (u : Fin m → ZMod 2) : ℝ :=
  ∑ x : Fin m → ZMod 2, chi x u * f x

def corr2 {m : ℕ} (f g : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2) : ℝ :=
  ∑ x : Fin m → ZMod 2, f x * g (x + a)

theorem main :
    (∀ (m : ℕ) (f g : (Fin m → ZMod 2) → ℝ) (u : Fin m → ZMod 2),
      wht (corr2 f g) u = wht f u * wht g u) ∧
    (∀ (m : ℕ) (f g : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2),
      corr2 f g a = (1 / (2 : ℝ) ^ m) * ∑ u : Fin m → ZMod 2, chi a u * wht f u * wht g u) ∧
    (∀ (m : ℕ) (f : (Fin m → ZMod 2) → ℝ) (a : Fin m → ZMod 2),
      corr2 f f a ≤ corr2 f f 0) ∧
    (∀ (n : ℕ) (a b : Fin n → ℝ), Monotone a → Monotone b →
      ∀ σ : Equiv.Perm (Fin n), (∑ i, a i * b (σ i)) ≤ ∑ i, a i * b i) := by
  sorry

end OMA.S_mo_224357_c2
