import OMAStatements.S_arxiv_2202_05706_c2
import Mathlib

/-!
Proof of arxiv-2202.05706-c2. The theorem is Theorem 4.5 of D'Adderio, Iraci, Le Borgne, Romero and Vanden Wyngaerd,
Tiered trees and Theta operators, https://arxiv.org/abs/2202.05706. The argument here is a direct one.

1. `D_0`, `D_0^*` and multiplication by `p_1` satisfy `[D_0, p_1] = M D_1` and `[D_0^*, D_1] = M' p_1`. Comparing
   coefficients on eigenvectors, if `H_ν` occurs in `p_1 H_μ` then `(B_ν - B_μ)(q,t) (B_ν - B_μ)(1/q,1/t) = 1`, so
   `ν` is `μ` plus one cell, and `Π p_1 Π⁻¹ = p_1 + D_1`. Hence `Θ_{e_1} = (p_1 + D_1) / M` in positive degree.
2. At `t = 1` this operator becomes the derivation `p_k ↦ k [k]_q (-1)^(k+1) e_(k+1)`.
3. With `R_n = ∑_w q^(inv w) x^w` over words, `R_(n+1) = p_1 R_n + (q-1) D R_n`, so the iterates `D^n p_1` are the
   connected part of `R` in the sense of the exponential formula.
4. Gessel's theorem (the `κ`-inversion enumerator of spanning trees does not depend on the root and is the connected
   part of `q^(number of edges)`), proved by removing the branch of a vertex from a rooted tree, identifies this
   connected part with the sum over rooted fully tiered trees.
-/

open OMA.S_arxiv_2202_05706_c2

namespace TT

section series
open PowerSeries

lemma ode_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (a : ℕ → R) (F : PowerSeries R)
    (h0 : coeff 0 F = 0) (h : d⁄dX R F = F * mk a) : F = 0 := by
  ext n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · exact h0
    · have h1 := congrArg (coeff n) h
      rw [coeff_derivative, coeff_mul, Finset.sum_eq_zero] at h1
      · have h2 : ((n : R) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        exact (mul_eq_zero.mp h1).resolve_right h2
      · intro x hx
        have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [ih x.1 (by omega), zero_mul]

noncomputable def newton {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => algebraMap ℚ R (1 / ((n : ℚ) + 1)) * ∑ k : Fin (n + 1), a (k : ℕ) * newton a (n - (k : ℕ))

lemma newton_zero {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) : newton a 0 = 1 := by
  rw [newton]

lemma newton_succ {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) (n : ℕ) :
    ((n : R) + 1) * newton a (n + 1) = ∑ k ∈ Finset.range (n + 1), a k * newton a (n - k) := by
  rw [newton, ← mul_assoc, Finset.sum_range (fun k => a k * newton a (n - k))]
  have h : ((n : R) + 1) * algebraMap ℚ R (1 / ((n : ℚ) + 1)) = 1 := by
    have h1 : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
    rw [h1, ← map_mul, mul_one_div_cancel (by positivity), map_one]
  rw [h, one_mul]

lemma newton_map {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (a : ℕ → R) (n : ℕ) : f (newton a n) = newton (fun k => f (a k)) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [newton_zero, newton_zero, map_one]
    · rw [newton, newton, map_mul, map_sum]
      congr 1
      · exact RingHom.congr_fun (Subsingleton.elim (f.comp (algebraMap ℚ R)) (algebraMap ℚ S)) _
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, ih _ (by omega)]

lemma newton_scale {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (a : ℕ → R) (n : ℕ) :
    newton (fun k => c ^ (k + 1) * a k) n = c ^ n * newton a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [newton_zero, newton_zero, pow_zero, one_mul]
    · rw [newton, newton, mul_left_comm, Finset.mul_sum (a := c ^ (n + 1))]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ih _ (by omega)]
      have : c ^ (n + 1) = c ^ ((k : ℕ) + 1) * c ^ (n - (k : ℕ)) := by
        rw [← pow_add]; congr 1; omega
      rw [this]; ring

lemma nser_deriv {R : Type*} [CommRing R] [Algebra ℚ R] (a : ℕ → R) :
    d⁄dX R (mk (newton a)) = mk (newton a) * mk a := by
  ext n
  rw [coeff_derivative, coeff_mk, mul_comm (newton a (n + 1)), newton_succ, mul_comm (mk (newton a)), coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

lemma nser_unique {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R] (a : ℕ → R) (F : PowerSeries R)
    (h0 : coeff 0 F = 1) (h : d⁄dX R F = F * mk a) : F = mk (newton a) := by
  have := ode_zero a (F - mk (newton a)) (by rw [map_sub, h0, coeff_mk, newton_zero, sub_self])
    (by rw [map_sub, h, nser_deriv, sub_mul])
  exact sub_eq_zero.mp this

lemma newton_add {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R] (a b : ℕ → R) :
    mk (newton fun k => a k + b k) = mk (newton a) * mk (newton b) := by
  symm
  apply nser_unique
  · rw [coeff_mul]; simp [newton_zero]
  · have h : mk (fun k => a k + b k) = mk a + mk b := by ext; simp
    rw [Derivation.leibniz, nser_deriv, nser_deriv, h, smul_eq_mul, smul_eq_mul]; ring

noncomputable def geo {R : Type*} [CommRing R] (c : R) : PowerSeries R := mk fun k => c ^ (k + 1)

lemma geo_eq {R : Type*} [CommRing R] (c : R) : (1 - C c * X) * geo c = C c := by
  ext n
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, geo]
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_mk, coeff_mk, coeff_C, if_neg (Nat.succ_ne_zero n)]; ring

lemma one_sub_ne {R : Type*} [CommRing R] [IsDomain R] (c : R) : (1 - C c * X : PowerSeries R) ≠ 0 := by
  intro h
  have := congrArg (coeff 0) h
  simp at this

lemma newton_M {k : Type*} [Field k] [CharZero k] (a b : k) (hab : a * b ≠ 1) (n : ℕ) :
    newton (fun j => (1 - a ^ (j + 1)) * (1 - b ^ (j + 1))) n =
      (if n = 0 then 1 else 0) + (1 - a) * (1 - b) / (1 - a * b) * (1 - (a * b) ^ n) := by
  have hab' : (1 - a * b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  set al := (1 - a) * (1 - b) / (1 - a * b) with hal
  have hal' : al * (1 - a * b) = (1 - a) * (1 - b) := div_mul_cancel₀ _ hab'
  set Ph : PowerSeries k := 1 + C al * (X * (geo 1 - geo (a * b))) with hPh
  have h1 := geo_eq (1 : k)
  have hs := geo_eq (a * b)
  have ha := geo_eq a
  have hb := geo_eq b
  have hC : (C al : PowerSeries k) * (1 - C a * C b) = (1 - C a) * (1 - C b) := by
    have := congrArg (C : k →+* PowerSeries k) hal'
    simpa using this
  have hDen : (1 - C 1 * X) * (1 - C (a * b) * X) * Ph = (1 - C a * X) * (1 - C b * X) := by
    rw [hPh]
    rw [map_mul] at *
    rw [map_one] at *
    linear_combination (C al * X * (1 - C a * C b * X)) * h1 - (C al * X * (1 - 1 * X)) * hs + X * hC
  have hmk : mk (fun j => (1 - a ^ (j + 1)) * (1 - b ^ (j + 1))) = geo 1 - geo a - geo b + geo (a * b) := by
    ext j; simp [geo]; ring
  have hder := congrArg (d⁄dX k) hDen
  have dC : ∀ c : k, d⁄dX k (1 - C c * X) = - C c := by
    intro c
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz]
    simp [smul_eq_mul]
  rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, dC, dC, dC, dC] at hder
  simp only [smul_eq_mul] at hder
  have hode : d⁄dX k Ph = Ph * mk (fun j => (1 - a ^ (j + 1)) * (1 - b ^ (j + 1))) := by
    rw [hmk]
    have hne : ((1 - C 1 * X) * (1 - C (a * b) * X) : PowerSeries k) ≠ 0 := mul_ne_zero (one_sub_ne _) (one_sub_ne _)
    apply mul_left_cancel₀ hne
    linear_combination hder - (Ph * (1 - C (a * b) * X)) * h1 - (Ph * (1 - C 1 * X)) * hs
      + ((1 - C b * X)) * ha + ((1 - C a * X)) * hb + (geo a + geo b) * hDen
  have hc0 : coeff 0 Ph = 1 := by rw [hPh]; simp
  have := congrArg (coeff n) (nser_unique _ Ph hc0 hode)
  rw [coeff_mk] at this
  rw [← this, hPh]
  rcases n with _ | n
  · simp
  · rw [map_add, coeff_C_mul, coeff_succ_X_mul, map_sub, geo, geo, coeff_mk, coeff_mk, coeff_one]
    simp

end series

section comb
open Finset

lemma pow_sum {R V : Type*} [CommRing R] [DecidableEq V] (L : R → R) (hadd : ∀ x y, L (x + y) = L x + L y)
    (hmul : ∀ x y, L (x * y) = L x * y + x * L y) (h00 : L 0 = 0) (p : R) (r : ℕ → R)
    (h0 : r 0 = 1) (h1 : L 1 = 0) (hr : ∀ n, r (n + 1) = p * r n + L (r n)) (S : Finset V) :
    ∑ B ∈ S.powerset, L^[B.card] p * r (S \ B).card = r (S.card + 1) := by
  have hsum : ∀ (T : Finset (Finset V)) (f : Finset V → R), L (∑ B ∈ T, f B) = ∑ B ∈ T, L (f B) := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp [h00]
    | insert a s ha ih => rw [sum_insert ha, sum_insert ha, hadd, ih]
  induction S using Finset.induction_on with
  | empty => simp [hr, h0, h1]
  | insert a S ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, hr (S.card + 1), ← ih, hsum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun B hB => ?_
    have hBS := mem_powerset.mp hB
    have haB : a ∉ B := fun h => ha (hBS h)
    rw [insert_sdiff_of_notMem _ haB, card_insert_of_notMem (fun h => ha (mem_sdiff.mp h).1),
      card_insert_of_notMem haB, insert_sdiff_insert, sdiff_insert_of_notMem ha, hr, hmul, Function.iterate_succ_apply']
    ring

noncomputable def cc {V R : Type*} [LinearOrder V] [CommRing R] (W : Finset V → R) (S : Finset V) : R :=
  if h : S.Nonempty then
    W S - ∑ B ∈ (S.powerset.filter fun B => S.min' h ∈ B ∧ B ≠ S).attach, cc W B.1 * W (S \ B.1)
  else 0
termination_by S.card
decreasing_by
  have := (mem_filter.mp B.2)
  exact card_lt_card (lt_of_le_of_ne (mem_powerset.mp this.1) this.2.2)

lemma cc_min {V R : Type*} [LinearOrder V] [CommRing R] (W : Finset V → R) (hW : W ∅ = 1) (S : Finset V)
    (h : S.Nonempty) : W S = ∑ B ∈ S.powerset.filter (fun B => S.min' h ∈ B), cc W B * W (S \ B) := by
  have h1 := cc.eq_1 W S
  rw [dif_pos h, sum_attach _ (fun B => cc W B * W (S \ B))] at h1
  have h2 : S.powerset.filter (fun B => S.min' h ∈ B) =
      insert S (S.powerset.filter fun B => S.min' h ∈ B ∧ B ≠ S) := by
    ext B
    simp only [mem_filter, mem_powerset, mem_insert]
    constructor
    · rintro ⟨a, b⟩
      by_cases hB : B = S
      · exact Or.inl hB
      · exact Or.inr ⟨a, b, hB⟩
    · rintro (rfl | ⟨a, b, _⟩)
      · exact ⟨subset_rfl, min'_mem _ _⟩
      · exact ⟨a, b⟩
  rw [h2, sum_insert (by simp), sdiff_self, Finset.bot_eq_empty, hW, h1]
  ring

lemma cc_congr {V R : Type*} [LinearOrder V] [CommRing R] (W W' : Finset V → R) (S : Finset V)
    (h : ∀ B ⊆ S, W B = W' B) : cc W S = cc W' S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    rw [cc.eq_1, cc.eq_1]
    split_ifs with hS
    · rw [h S subset_rfl]
      congr 1
      refine sum_congr rfl fun B _ => ?_
      have hB := (mem_filter.mp B.2)
      have hBS := mem_powerset.mp hB.1
      rw [ih B.1.card (hn ▸ card_lt_card (lt_of_le_of_ne hBS hB.2.2)) B.1 (fun C hC => h C (hC.trans hBS)) rfl,
        h _ sdiff_subset]
    · rfl

lemma cc_any {V R : Type*} [LinearOrder V] [CommRing R] (W : Finset V → R) (hW : W ∅ = 1) (S : Finset V)
    (r : V) (hr : r ∈ S) : W S = ∑ B ∈ S.powerset.filter (fun B => r ∈ B), cc W B * W (S \ B) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S r with
  | _ n ih =>
    have hne : S.Nonempty := ⟨r, hr⟩
    have hmin := cc_min W hW S hne
    set m := S.min' hne with hm
    have hmS : m ∈ S := min'_mem _ _
    rw [hmin]
    rw [← sum_filter_add_sum_filter_not (S.powerset.filter (fun B => m ∈ B)) (fun B => r ∈ B),
      ← sum_filter_add_sum_filter_not (S.powerset.filter (fun B => r ∈ B)) (fun B => m ∈ B)]
    congr 1
    · rw [filter_filter, filter_filter]
      refine sum_congr (filter_congr fun B _ => and_comm) fun _ _ => rfl
    · have e1 : ∀ B ∈ (S.powerset.filter (fun B => m ∈ B)).filter (fun B => ¬ r ∈ B), cc W B * W (S \ B) =
          ∑ C ∈ (S \ B).powerset.filter (fun C => r ∈ C), cc W B * (cc W C * W ((S \ B) \ C)) := by
        intro B hB
        simp only [mem_filter, mem_powerset] at hB
        rw [← mul_sum, ← ih (S \ B).card (hn ▸ card_lt_card (sdiff_ssubset hB.1.1 ⟨m, hB.1.2⟩)) (S \ B) r
          (mem_sdiff.mpr ⟨hr, hB.2⟩) rfl]
      have e2 : ∀ B ∈ (S.powerset.filter (fun B => r ∈ B)).filter (fun B => ¬ m ∈ B), cc W B * W (S \ B) =
          ∑ C ∈ (S \ B).powerset.filter (fun C => m ∈ C), cc W B * (cc W C * W ((S \ B) \ C)) := by
        intro B hB
        simp only [mem_filter, mem_powerset] at hB
        rw [← mul_sum, ← ih (S \ B).card (hn ▸ card_lt_card (sdiff_ssubset hB.1.1 ⟨r, hB.1.2⟩)) (S \ B) m
          (mem_sdiff.mpr ⟨hmS, hB.2⟩) rfl]
      rw [sum_congr rfl e1, sum_congr rfl e2]
      rw [sum_comm' (t' := (S.powerset.filter (fun B => r ∈ B)).filter (fun B => ¬ m ∈ B))
        (s' := fun C => (S \ C).powerset.filter (fun B => m ∈ B))]
      · refine sum_congr rfl fun B _ => sum_congr rfl fun C _ => ?_
        rw [sdiff_sdiff_comm]; ring
      · intro B C
        simp only [mem_filter, mem_powerset, subset_sdiff]
        constructor
        · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, f⟩
          exact ⟨⟨⟨a, e.symm⟩, b⟩, ⟨d, f⟩, fun hh => disjoint_left.mp e hh b⟩
        · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, f⟩
          exact ⟨⟨⟨a, c⟩, fun hh => disjoint_left.mp b hh e⟩, ⟨d, b.symm⟩, e⟩

lemma cc_rec {V R : Type*} [LinearOrder V] [CommRing R] (W : Finset V → R) (hW : W ∅ = 1) (r : V)
    (g : Finset V → R) (hg : ∀ S, r ∉ S → W (insert r S) = g S * W S)
    (hgm : ∀ B C, Disjoint B C → g (B ∪ C) = g B * g C) (m : V) (hmr : m ≠ r) (S : Finset V)
    (hr : r ∈ S) (hm : m ∈ S) :
    cc W S = ∑ B ∈ (S.erase r).powerset.filter (fun B => m ∈ B), (g B - 1) * cc W B * cc W (S \ B) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    set RHS : Finset V → R := fun S =>
      ∑ B ∈ (S.erase r).powerset.filter (fun B => m ∈ B), (g B - 1) * cc W B * cc W (S \ B) with hRHS
    change cc W S = RHS S
    have h1 := cc_any W hW S r hr
    rw [← sum_filter_add_sum_filter_not (S.powerset.filter (fun B => r ∈ B)) (fun B => m ∈ B)] at h1
    have key : ∑ A ∈ (S.powerset.filter (fun B => r ∈ B)).filter (fun B => m ∈ B), RHS A * W (S \ A) +
        ∑ A ∈ (S.powerset.filter (fun B => r ∈ B)).filter (fun B => ¬ m ∈ B), cc W A * W (S \ A) = W S := by
      have e1 : ∑ A ∈ (S.powerset.filter (fun B => r ∈ B)).filter (fun B => m ∈ B), RHS A * W (S \ A) =
          ∑ B ∈ (S.erase r).powerset.filter (fun B => m ∈ B), (g B - 1) * cc W B * W (S \ B) := by
        simp only [hRHS, sum_mul]
        rw [sum_comm' (t' := (S.erase r).powerset.filter (fun B => m ∈ B))
          (s' := fun B => S.powerset.filter (fun A => r ∈ A ∧ B ⊆ A))]
        · refine sum_congr rfl fun B hB => ?_
          simp only [mem_filter, mem_powerset, subset_erase] at hB
          rw [cc_any W hW (S \ B) r (mem_sdiff.mpr ⟨hr, hB.1.2⟩), mul_sum]
          refine sum_bij' (fun A _ => A \ B) (fun A _ => A ∪ B) ?_ ?_ ?_ ?_ ?_
          · intro A hA
            simp only [mem_filter, mem_powerset] at hA ⊢
            exact ⟨sdiff_subset_sdiff hA.1 subset_rfl, mem_sdiff.mpr ⟨hA.2.1, hB.1.2⟩⟩
          · intro A hA
            simp only [mem_filter, mem_powerset, subset_sdiff] at hA ⊢
            exact ⟨union_subset hA.1.1 hB.1.1, mem_union_left _ hA.2, subset_union_right⟩
          · intro A hA
            simp only [mem_filter, mem_powerset] at hA
            exact sdiff_union_of_subset hA.2.2
          · intro A hA
            simp only [mem_filter, mem_powerset, subset_sdiff] at hA
            exact union_sdiff_cancel_right hA.1.2
          · intro A hA
            simp only [mem_filter, mem_powerset] at hA
            have : (S \ B) \ (A \ B) = S \ A := by
              ext x
              simp only [mem_sdiff, not_and, not_not]
              constructor
              · rintro ⟨⟨a, b⟩, c⟩
                exact ⟨a, fun h => b (c h)⟩
              · rintro ⟨a, b⟩
                exact ⟨⟨a, fun h => b (hA.2.2 h)⟩, fun h => absurd h b⟩
            rw [this]; ring
        · intro A B
          simp only [mem_filter, mem_powerset, subset_erase]
          constructor
          · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, f⟩
            exact ⟨⟨a, b, d⟩, ⟨d.trans a, e⟩, f⟩
          · rintro ⟨⟨a, b, c⟩, ⟨d, e⟩, f⟩
            exact ⟨⟨⟨a, b⟩, c f⟩, ⟨c, e⟩, f⟩
      have e2 : ∑ A ∈ (S.powerset.filter (fun B => r ∈ B)).filter (fun B => ¬ m ∈ B), cc W A * W (S \ A) =
          ∑ B ∈ (S.erase r).powerset.filter (fun B => m ∈ B), cc W B * W (S \ B) := by
        have e3 : ∀ A ∈ (S.powerset.filter (fun B => r ∈ B)).filter (fun B => ¬ m ∈ B), cc W A * W (S \ A) =
            ∑ C ∈ (S \ A).powerset.filter (fun C => m ∈ C), cc W A * (cc W C * W ((S \ A) \ C)) := by
          intro A hA
          simp only [mem_filter, mem_powerset] at hA
          rw [← mul_sum, ← cc_any W hW (S \ A) m (mem_sdiff.mpr ⟨hm, hA.2⟩)]
        rw [sum_congr rfl e3]
        rw [sum_comm' (t' := (S.erase r).powerset.filter (fun B => m ∈ B))
          (s' := fun B => (S \ B).powerset.filter (fun A => r ∈ A))]
        · refine sum_congr rfl fun B hB => ?_
          simp only [mem_filter, mem_powerset, subset_erase] at hB
          rw [cc_any W hW (S \ B) r (mem_sdiff.mpr ⟨hr, hB.1.2⟩), mul_sum]
          refine sum_congr rfl fun A _ => ?_
          rw [sdiff_sdiff_comm]; ring
        · intro A B
          simp only [mem_filter, mem_powerset, subset_sdiff, subset_erase]
          constructor
          · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, f⟩
            exact ⟨⟨⟨a, e.symm⟩, b⟩, ⟨d, fun hh => disjoint_left.mp e hh b⟩, f⟩
          · rintro ⟨⟨⟨a, b⟩, c⟩, ⟨d, e⟩, f⟩
            exact ⟨⟨⟨a, c⟩, fun hh => disjoint_left.mp b hh f⟩, ⟨d, b.symm⟩, f⟩
      rw [e1, e2, ← sum_add_distrib]
      have hS : W S = g (S.erase r) * W (S.erase r) := by
        rw [← hg _ (notMem_erase r S), insert_erase hr]
      rw [hS, cc_any W hW (S.erase r) m (mem_erase.mpr ⟨hmr, hm⟩), mul_sum]
      refine sum_congr rfl fun B hB => ?_
      simp only [mem_filter, mem_powerset] at hB
      have hBe := subset_erase.mp hB.1
      have h3 : S \ B = insert r ((S.erase r) \ B) := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase]
        constructor
        · rintro ⟨a, b⟩
          by_cases hx : x = r
          · exact Or.inl hx
          · exact Or.inr ⟨⟨hx, a⟩, b⟩
        · rintro (rfl | ⟨⟨_, a⟩, b⟩)
          · exact ⟨hr, hBe.2⟩
          · exact ⟨a, b⟩
      have h4 : g (S.erase r) = g B * g ((S.erase r) \ B) := by
        rw [← hgm _ _ disjoint_sdiff, union_sdiff_of_subset hB.1]
      rw [h3, hg _ (by simp), h4]; ring
    have h2 : ∑ A ∈ (S.powerset.filter (fun B => r ∈ B)).filter (fun B => m ∈ B),
        (RHS A - cc W A) * W (S \ A) = 0 := by
      simp only [sub_mul, sum_sub_distrib]
      linear_combination key + h1
    rw [sum_eq_single S] at h2
    · rw [sdiff_self, Finset.bot_eq_empty, hW, mul_one] at h2
      exact (sub_eq_zero.mp h2).symm
    · intro A hA hAS
      simp only [mem_filter, mem_powerset] at hA
      rw [ih A.card (hn ▸ card_lt_card (lt_of_le_of_ne hA.1.1 hAS)) A hA.1.2 hA.2 rfl, sub_self, zero_mul]
    · intro h
      exact absurd (by simp [hr, hm]) h

/-- labellings supported on `S` -/
noncomputable def PP {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] (d : L) (S : Finset V) :
    Finset (V → L) := univ.filter fun w => ∀ v, v ∉ S → w v = d

lemma PP_split {V L R : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] [CommRing R] (d : L)
    (B C : Finset V) (hBC : Disjoint B C) (f : (V → L) → R) :
    ∑ w ∈ PP d (B ∪ C), f w = ∑ a ∈ PP d B, ∑ b ∈ PP d C, f (B.piecewise a b) := by
  rw [← sum_product']
  symm
  refine sum_bij' (fun ab _ => B.piecewise ab.1 ab.2)
    (fun w _ => (B.piecewise w (fun _ => d), C.piecewise w (fun _ => d))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_product, PP, mem_filter, mem_univ, true_and, mem_union, not_or] at h ⊢
    intro v hv
    rw [piecewise_eq_of_notMem _ _ _ hv.1, h.2 v hv.2]
  · intro w h
    simp only [mem_product, PP, mem_filter, mem_univ, true_and]
    exact ⟨fun v hv => piecewise_eq_of_notMem _ _ _ hv, fun v hv => piecewise_eq_of_notMem _ _ _ hv⟩
  · rintro ⟨a, b⟩ h
    simp only [mem_product, PP, mem_filter, mem_univ, true_and] at h
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · by_cases hv : v ∈ B
      · simp [hv]
      · simp [hv, h.1 v hv]
    · by_cases hv : v ∈ C
      · simp [hv, disjoint_right.mp hBC hv]
      · simp [hv, h.2 v hv]
  · intro w h
    simp only [PP, mem_filter, mem_univ, true_and, mem_union, not_or] at h
    funext v
    by_cases hv : v ∈ B
    · simp [hv]
    · by_cases hv' : v ∈ C
      · simp [hv, hv']
      · simp [hv, hv', h v ⟨hv, hv'⟩]
  · intro _ _; rfl

/-- compatible pairs inside `S` -/
noncomputable def ec {V L : Type*} [LinearOrder V] [LinearOrder L] (w : V → L) (S : Finset V) : ℕ :=
  ((S ×ˢ S).filter fun ij => ij.1 < ij.2 ∧ w ij.1 < w ij.2).card

lemma ec_congr {V L : Type*} [LinearOrder V] [LinearOrder L] (w w' : V → L) (S : Finset V)
    (h : ∀ v ∈ S, w v = w' v) : ec w S = ec w' S := by
  unfold ec
  congr 1
  refine filter_congr fun ij hij => ?_
  rw [h _ (mem_product.mp hij).1, h _ (mem_product.mp hij).2]

lemma ec_insert {V L : Type*} [LinearOrder V] [LinearOrder L] (w : V → L) (S : Finset V) (r : V) (hr : r ∉ S) :
    ec w (insert r S) = (S.filter fun j => (r < j ∧ w r < w j) ∨ (j < r ∧ w j < w r)).card + ec w S := by
  unfold ec
  have h1 : ((insert r S ×ˢ insert r S).filter fun ij => ij.1 < ij.2 ∧ w ij.1 < w ij.2) =
      ((S.filter fun j => (r < j ∧ w r < w j) ∨ (j < r ∧ w j < w r)).image
        fun j => if r < j then (r, j) else (j, r)) ∪
      ((S ×ˢ S).filter fun ij => ij.1 < ij.2 ∧ w ij.1 < w ij.2) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_insert, mem_union, mem_image]
    constructor
    · rintro ⟨⟨hi | hi, hj | hj⟩, h, h'⟩
      · subst hi; subst hj; exact absurd h (lt_irrefl _)
      · subst hi
        exact Or.inl ⟨j, ⟨hj, Or.inl ⟨h, h'⟩⟩, by simp [h]⟩
      · subst hj
        exact Or.inl ⟨i, ⟨hi, Or.inr ⟨h, h'⟩⟩, by simp [not_lt_of_gt h]⟩
      · exact Or.inr ⟨⟨hi, hj⟩, h, h'⟩
    · rintro (⟨x, ⟨hx, h⟩, he⟩ | ⟨⟨hi, hj⟩, h⟩)
      · rcases h with h | h
        · rw [if_pos h.1, Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨⟨Or.inl rfl, Or.inr hx⟩, h⟩
        · rw [if_neg (not_lt_of_gt h.1), Prod.mk.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          exact ⟨⟨Or.inr hx, Or.inl rfl⟩, h⟩
      · exact ⟨⟨Or.inr hi, Or.inr hj⟩, h⟩
  rw [h1, card_union_of_disjoint, card_image_of_injOn]
  · intro x hx y hy hxy
    simp only [coe_filter, Set.mem_ofPred_eq] at hx hy
    have hxr : x ≠ r := fun h => hr (h ▸ hx.1)
    have hyr : y ≠ r := fun h => hr (h ▸ hy.1)
    dsimp only at hxy
    split_ifs at hxy <;> simp_all
  · rw [disjoint_left]
    rintro ⟨i, j⟩ h1 h2
    simp only [mem_image, mem_filter, mem_product] at h1 h2
    obtain ⟨x, _, hx⟩ := h1
    split_ifs at hx
    · exact hr ((Prod.mk.inj hx).1 ▸ h2.1.1)
    · exact hr ((Prod.mk.inj hx).2 ▸ h2.1.2)

lemma words {V R : Type*} {N : ℕ} [LinearOrder V] [Fintype V] [CommRing R] (d : Fin N) (q : R)
    (rx : (Fin N → R) → ℕ → R) (h0 : ∀ y, rx y 0 = 1)
    (hrx : ∀ y n, rx y (n + 1) = ∑ a, y a * rx (fun b => if a < b then q * y b else y b) n) (S : Finset V) :
    ∀ y : Fin N → R, ∑ w ∈ PP d S, q ^ ec w S * ∏ v ∈ S, y (w v) = rx y S.card := by
  induction S using Finset.induction_on_min with
  | empty =>
    intro y
    have : PP d (∅ : Finset V) = {fun _ => d} := by
      ext w
      simp only [PP, mem_filter, mem_univ, true_and, mem_singleton, notMem_empty, not_false_eq_true, forall_true_left]
      exact ⟨fun h => funext h, fun h v => by rw [h]⟩
    rw [this]
    simp [h0, ec]
  | insert m S hm ih =>
    intro y
    have hmS : m ∉ S := fun h => lt_irrefl _ (hm m h)
    rw [card_insert_of_notMem hmS, hrx, insert_eq, PP_split d _ _ (disjoint_singleton_left.mpr hmS)]
    have hP : PP d ({m} : Finset V) = univ.image (fun a : Fin N => Function.update (fun _ : V => d) m a) := by
      ext w
      simp only [PP, mem_filter, mem_univ, true_and, mem_singleton, mem_image]
      constructor
      · intro h
        refine ⟨w m, funext fun v => ?_⟩
        by_cases hv : v = m
        · subst hv; simp
        · rw [Function.update_of_ne hv, h v hv]
      · rintro ⟨a, rfl⟩ v hv
        rw [Function.update_of_ne hv]
    rw [hP, sum_image]
    · refine sum_congr rfl fun a _ => ?_
      rw [← ih, mul_sum]
      refine sum_congr rfl fun b _ => ?_
      set w := piecewise {m} (Function.update (fun _ : V => d) m a) b with hw
      have hwm : w m = a := by simp [hw]
      have hwS : ∀ v ∈ S, w v = b v := by
        intro v hv
        have : v ≠ m := fun h => hmS (h ▸ hv)
        simp [hw, this]
      rw [← insert_eq, prod_insert hmS, hwm, ec_insert w S m hmS, ec_congr w b S hwS]
      have h1 : (S.filter fun j => (m < j ∧ w m < w j) ∨ (j < m ∧ w j < w m)) = S.filter fun j => a < b j := by
        refine filter_congr fun j hj => ?_
        rw [hwm, hwS j hj]
        have := hm j hj
        constructor
        · rintro (h | h)
          · exact h.2
          · exact absurd h.1 (not_lt_of_gt this)
        · intro h; exact Or.inl ⟨this, h⟩
      rw [h1]
      have h2 : ∏ v ∈ S, (if a < b v then q * y (b v) else y (b v)) =
          q ^ (S.filter fun j => a < b j).card * ∏ v ∈ S, y (w v) := by
        rw [← prod_const, prod_filter, ← prod_mul_distrib]
        refine prod_congr rfl fun v hv => ?_
        rw [hwS v hv]
        split_ifs <;> simp
      rw [h2, pow_add]; ring
    · intro a _ b _ hab
      have := congrFun hab m
      simpa using this

lemma filter_insert_sum {V R : Type*} [DecidableEq V] [CommRing R] (m : V) (S : Finset V) (hm : m ∉ S)
    (f : Finset V → R) :
    ∑ B ∈ (insert m S).powerset.filter (fun B => m ∈ B), f B = ∑ B ∈ S.powerset, f (insert m B) := by
  symm
  refine sum_bij' (fun B _ => insert m B) (fun B _ => B.erase m) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    simp only [mem_filter, mem_powerset] at hB ⊢
    exact ⟨insert_subset_insert _ hB, mem_insert_self _ _⟩
  · intro B hB
    simp only [mem_filter, mem_powerset] at hB ⊢
    exact (erase_subset_erase m hB.1).trans (by rw [erase_insert hm])
  · intro B hB
    exact erase_insert (fun h => hm (mem_powerset.mp hB h))
  · intro B hB
    exact insert_erase (mem_filter.mp hB).2
  · intro _ _; rfl

/-- the labelled sum of the connected weights is determined by the word enumerator -/
lemma csum {V R : Type*} {N : ℕ} [LinearOrder V] [Fintype V] [CommRing R] (d : Fin N) (q : R) (y : Fin N → R)
    (rr : ℕ → R) (h0 : rr 0 = 1)
    (hw : ∀ S : Finset V, ∑ w ∈ PP d S, q ^ ec w S * ∏ v ∈ S, y (w v) = rr S.card)
    (lp : ℕ → R) (hl : ∀ S : Finset V, ∑ B ∈ S.powerset, lp B.card * rr (S \ B).card = rr (S.card + 1))
    (m : V) (S : Finset V) (hm : m ∉ S) :
    ∑ w ∈ PP d (insert m S), cc (fun T => q ^ ec w T) (insert m S) * ∏ v ∈ insert m S, y (w v) = lp S.card := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    have h1 := hw (insert m S)
    have h2 : ∑ w ∈ PP d (insert m S), q ^ ec w (insert m S) * ∏ v ∈ insert m S, y (w v) =
        ∑ B ∈ S.powerset, (∑ w ∈ PP d (insert m B), cc (fun T => q ^ ec w T) (insert m B) *
          ∏ v ∈ insert m B, y (w v)) * rr (S \ B).card := by
      have h3 : ∀ w ∈ PP d (insert m S), q ^ ec w (insert m S) * ∏ v ∈ insert m S, y (w v) =
          ∑ B ∈ S.powerset, cc (fun T => q ^ ec w T) (insert m B) * q ^ ec w (insert m S \ insert m B) *
            ∏ v ∈ insert m S, y (w v) := by
        intro w _
        rw [← sum_mul, ← filter_insert_sum m S hm (fun B => cc (fun T => q ^ ec w T) B * q ^ ec w (insert m S \ B)),
          ← cc_any (fun T => q ^ ec w T) (by simp [ec]) (insert m S) m (mem_insert_self _ _)]
      rw [sum_congr rfl h3, sum_comm]
      refine sum_congr rfl fun B hB => ?_
      have hBS := mem_powerset.mp hB
      have hdis : Disjoint (insert m B) (S \ B) := by
        rw [disjoint_left]
        intro x hx hx'
        rcases mem_insert.mp hx with rfl | h
        · exact hm (mem_sdiff.mp hx').1
        · exact (mem_sdiff.mp hx').2 h
      have hun : insert m S = insert m B ∪ S \ B := by
        rw [insert_union, union_sdiff_of_subset hBS]
      have hsd : insert m S \ insert m B = S \ B := by
        rw [insert_sdiff_insert, sdiff_insert_of_notMem hm]
      rw [hsd, hun, PP_split d _ _ hdis, sum_mul]
      refine sum_congr rfl fun a _ => ?_
      rw [← hw (S \ B), mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have ha : ∀ v ∈ insert m B, (insert m B).piecewise a b v = a v := fun v hv => piecewise_eq_of_mem _ _ _ hv
      have hb : ∀ v ∈ S \ B, (insert m B).piecewise a b v = b v :=
        fun v hv => piecewise_eq_of_notMem _ _ _ (fun h => disjoint_left.mp hdis h hv)
      rw [prod_union hdis, prod_congr rfl (fun v hv => by rw [ha v hv]),
        prod_congr (rfl : S \ B = S \ B) (fun v hv => by rw [hb v hv]), ec_congr _ b (S \ B) hb,
        cc_congr (fun T => q ^ ec ((insert m B).piecewise a b) T) (fun T => q ^ ec a T) (insert m B)
          (fun T hT => by rw [ec_congr _ a T (fun v hv => ha v (hT hv))])]
      ring
    rw [h2, card_insert_of_notMem hm, ← hl S] at h1
    have h4 : ∑ B ∈ S.powerset, ((∑ w ∈ PP d (insert m B), cc (fun T => q ^ ec w T) (insert m B) *
          ∏ v ∈ insert m B, y (w v)) - lp B.card) * rr (S \ B).card = 0 := by
      simp only [sub_mul, sum_sub_distrib]
      rw [h1, sub_self]
    rw [sum_eq_single S] at h4
    · rw [sdiff_self, Finset.bot_eq_empty, card_empty, h0, mul_one] at h4
      rw [← hn]; exact sub_eq_zero.mp h4
    · intro B hB hBS
      have hB' := mem_powerset.mp hB
      rw [ih B.card (hn ▸ card_lt_card (lt_of_le_of_ne hB' hBS)) B (fun h => hm (hB' h)) rfl, sub_self, zero_mul]
    · intro h; exact absurd (mem_powerset.mpr subset_rfl) h

end comb

section trees
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

def IsT (adj : V → V → Prop) (S : Finset V) (r : V) (p : V → V) : Prop :=
  (∀ v, v ∉ S → p v = v) ∧ p r = r ∧ (∀ v ∈ S, v ≠ r → p v ∈ S ∧ adj v (p v)) ∧ ∀ v ∈ S, ∃ k : ℕ, p^[k] v = r

noncomputable def kset (adj : V → V → Prop) (φ : V → ℕ) (S : Finset V) (r : V) (p : V → V) : Finset (V × V) :=
  (S ×ˢ S).filter fun ij => ij.1 ≠ r ∧ (∃ k > 0, p^[k] ij.2 = ij.1) ∧ adj ij.2 (p ij.1) ∧ φ ij.2 < φ ij.1

lemma mem_kset (adj : V → V → Prop) (φ : V → ℕ) (S : Finset V) (r : V) (p : V → V) (ij : V × V) :
    ij ∈ kset adj φ S r p ↔ ij ∈ S ×ˢ S ∧ ij.1 ≠ r ∧ (∃ k > 0, p^[k] ij.2 = ij.1) ∧ adj ij.2 (p ij.1) ∧
      φ ij.2 < φ ij.1 := by
  rw [kset, mem_filter]

noncomputable def Tr {R : Type*} [CommRing R] (q : R) (adj : V → V → Prop) (φ : V → ℕ) (S : Finset V) (r : V) : R :=
  ∑ p ∈ univ.filter (IsT adj S r), q ^ (kset adj φ S r p).card

noncomputable def glue (B : Finset V) (i r : V) (p1 p2 : V → V) (v : V) : V :=
  if v = i then r else if v ∈ B then p1 v else p2 v

lemma iter_fix {p : V → V} {r : V} (h : p r = r) (k : ℕ) : p^[k] r = r := Function.iterate_fixed h k

section gl
variable {adj : V → V → Prop} {φ : V → ℕ} {S B : Finset V} {i r : V} {p1 p2 : V → V}
  (hr : r ∈ S) (hBS : B ⊆ S) (hrB : r ∉ B) (hi : i ∈ B) (hir : adj i r)
  (h1 : IsT adj B i p1) (h2 : IsT adj (S \ B) r p2)

include hBS hrB hi h1 h2 in
lemma glue_in {v : V} (hv : v ∈ B) (hvi : v ≠ i) : glue B i r p1 p2 v = p1 v ∧ p1 v ∈ B := by
  refine ⟨by rw [glue, if_neg hvi, if_pos hv], (h1.2.2.1 v hv hvi).1⟩

include hBS hrB hi h1 h2 in
lemma glue_out {v : V} (hv : v ∉ B) : glue B i r p1 p2 v = p2 v ∧ p2 v ∉ B := by
  refine ⟨by rw [glue, if_neg (show v ≠ i from fun h => hv (h ▸ hi)), if_neg hv], ?_⟩
  by_cases hvS : v ∈ S
  · by_cases hvr : v = r
    · rw [hvr, h2.2.1]; exact hrB
    · exact (mem_sdiff.mp (h2.2.2.1 v (mem_sdiff.mpr ⟨hvS, hv⟩) hvr).1).2
  · rw [h2.1 v (fun h => hvS (mem_sdiff.mp h).1)]; exact hv

include hBS hrB hi h1 h2 in
lemma glue_out_iter (k : ℕ) : ∀ {v : V}, v ∉ B → (glue B i r p1 p2)^[k] v = p2^[k] v ∧ p2^[k] v ∉ B := by
  induction k with
  | zero => intro v hv; exact ⟨rfl, hv⟩
  | succ k ih =>
    intro v hv
    obtain ⟨a, b⟩ := glue_out hBS hrB hi h1 h2 hv
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a]
    exact ih b

include hBS hrB hi h1 h2 in
lemma glue_in_fwd (k : ℕ) : ∀ {v x : V}, v ∈ B → x ∈ B → (glue B i r p1 p2)^[k] v = x → p1^[k] v = x := by
  induction k with
  | zero => intro v x _ _ h; exact h
  | succ k ih =>
    intro v x hv hx h
    rw [Function.iterate_succ_apply] at h ⊢
    by_cases hvi : v = i
    · rw [show glue B i r p1 p2 v = r by rw [glue, if_pos hvi]] at h
      have := glue_out_iter hBS hrB hi h1 h2 k hrB
      rw [h] at this
      exact absurd hx (this.1 ▸ this.2)
    · obtain ⟨a, b⟩ := glue_in hBS hrB hi h1 h2 hv hvi
      rw [a] at h
      exact ih b hx h

include hBS hrB hi h1 h2 in
lemma glue_in_bwd (k : ℕ) : ∀ {v x : V}, v ∈ B → x ≠ i → p1^[k] v = x → (glue B i r p1 p2)^[k] v = x := by
  induction k with
  | zero => intro v x _ _ h; exact h
  | succ k ih =>
    intro v x hv hx h
    rw [Function.iterate_succ_apply] at h ⊢
    by_cases hvi : v = i
    · rw [hvi, h1.2.1, iter_fix h1.2.1] at h
      exact absurd h.symm hx
    · obtain ⟨a, b⟩ := glue_in hBS hrB hi h1 h2 hv hvi
      rw [a]
      exact ih b hx h

include hBS hrB hi h1 h2 in
lemma glue_to_i (k : ℕ) : ∀ {v : V}, v ∈ B → p1^[k] v = i → ∃ k', (glue B i r p1 p2)^[k'] v = i := by
  induction k with
  | zero => intro v _ h; exact ⟨0, h⟩
  | succ k ih =>
    intro v hv h
    by_cases hvi : v = i
    · exact ⟨0, hvi⟩
    · rw [Function.iterate_succ_apply] at h
      obtain ⟨a, b⟩ := glue_in hBS hrB hi h1 h2 hv hvi
      obtain ⟨k', hk'⟩ := ih b h
      exact ⟨k' + 1, by rw [Function.iterate_succ_apply, a, hk']⟩

include hBS hrB hi h1 h2 in
lemma glue_reach {v : V} (hv : v ∈ B) : ∃ k, (glue B i r p1 p2)^[k] v = i := by
  obtain ⟨k, hk⟩ := h1.2.2.2 v hv
  exact glue_to_i hBS hrB hi h1 h2 k hv hk

include hBS hrB hi h1 h2 in
lemma glue_in_or (k : ℕ) : ∀ {v : V}, v ∈ B →
    (glue B i r p1 p2)^[k] v ∈ B ∨ (glue B i r p1 p2)^[k] v = r := by
  induction k with
  | zero => intro v hv; exact Or.inl hv
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply]
    by_cases hvi : v = i
    · rw [show glue B i r p1 p2 v = r by rw [glue, if_pos hvi]]
      right
      apply iter_fix
      rw [(glue_out hBS hrB hi h1 h2 hrB).1, h2.2.1]
    · obtain ⟨a, b⟩ := glue_in hBS hrB hi h1 h2 hv hvi
      rw [a]; exact ih b

include hr hBS hrB hi hir h1 h2 in
lemma glue_isT : IsT adj S r (glue B i r p1 p2) := by
  have hgr : glue B i r p1 p2 r = r := by rw [(glue_out hBS hrB hi h1 h2 hrB).1, h2.2.1]
  refine ⟨?_, hgr, ?_, ?_⟩
  · intro v hv
    rw [(glue_out hBS hrB hi h1 h2 (fun h => hv (hBS h))).1]
    exact h2.1 v (fun h => hv (mem_sdiff.mp h).1)
  · intro v hv hvr
    by_cases hvB : v ∈ B
    · by_cases hvi : v = i
      · rw [show glue B i r p1 p2 v = r by rw [glue, if_pos hvi], hvi]
        exact ⟨hr, hir⟩
      · rw [(glue_in hBS hrB hi h1 h2 hvB hvi).1]
        have := h1.2.2.1 v hvB hvi
        exact ⟨hBS this.1, this.2⟩
    · rw [(glue_out hBS hrB hi h1 h2 hvB).1]
      have := h2.2.2.1 v (mem_sdiff.mpr ⟨hv, hvB⟩) hvr
      exact ⟨(mem_sdiff.mp this.1).1, this.2⟩
  · intro v hv
    by_cases hvB : v ∈ B
    · obtain ⟨k, hk⟩ := glue_reach hBS hrB hi h1 h2 hvB
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hk, glue, if_pos rfl]⟩
    · obtain ⟨k, hk⟩ := h2.2.2.2 v (mem_sdiff.mpr ⟨hv, hvB⟩)
      exact ⟨k, by rw [(glue_out_iter hBS hrB hi h1 h2 k hvB).1, hk]⟩

include hr hBS hrB hi hir h1 h2 in
lemma glue_kset : (kset adj φ S r (glue B i r p1 p2)).card =
    (B.filter fun j => adj j r ∧ φ j < φ i).card + (kset adj φ B i p1).card + (kset adj φ (S \ B) r p2).card := by
  have hgi : glue B i r p1 p2 i = r := by rw [glue, if_pos rfl]
  have e : kset adj φ S r (glue B i r p1 p2) =
      (((B.filter fun j => adj j r ∧ φ j < φ i).image fun j => (i, j)) ∪ kset adj φ B i p1) ∪
        kset adj φ (S \ B) r p2 := by
    ext ⟨x, v⟩
    simp only [kset, mem_filter, mem_product, mem_union, mem_image, Prod.mk.injEq, mem_sdiff]
    constructor
    · rintro ⟨⟨hx, hv⟩, hxr, ⟨k, hk, hkv⟩, hadj, hφ⟩
      by_cases hxB : x ∈ B
      · have hvB : v ∈ B := by
          by_contra hvB
          have := glue_out_iter hBS hrB hi h1 h2 k hvB
          rw [hkv] at this
          exact (this.1 ▸ this.2) hxB
        left
        by_cases hxi : x = i
        · left
          subst hxi
          rw [hgi] at hadj
          exact ⟨v, ⟨hvB, hadj, hφ⟩, rfl, rfl⟩
        · right
          rw [(glue_in hBS hrB hi h1 h2 hxB hxi).1] at hadj
          exact ⟨⟨hxB, hvB⟩, hxi, ⟨k, hk, glue_in_fwd hBS hrB hi h1 h2 k hvB hxB hkv⟩, hadj, hφ⟩
      · right
        have hvB : v ∉ B := by
          intro hvB
          rcases glue_in_or hBS hrB hi h1 h2 k hvB with h | h
          · exact hxB (hkv ▸ h)
          · exact hxr (hkv ▸ h)
        rw [(glue_out hBS hrB hi h1 h2 hxB).1] at hadj
        rw [(glue_out_iter hBS hrB hi h1 h2 k hvB).1] at hkv
        exact ⟨⟨⟨hx, hxB⟩, hv, hvB⟩, hxr, ⟨k, hk, hkv⟩, hadj, hφ⟩
    · rintro ((⟨j, ⟨hj, hadj, hφ⟩, rfl, rfl⟩ | ⟨⟨hx, hv⟩, hxi, ⟨k, hk, hkv⟩, hadj, hφ⟩) |
        ⟨⟨⟨hx, hxB⟩, hv, hvB⟩, hxr, ⟨k, hk, hkv⟩, hadj, hφ⟩)
      · refine ⟨⟨hBS hi, hBS hj⟩, fun h => hrB (h ▸ hi), ?_, by rw [hgi]; exact hadj, hφ⟩
        obtain ⟨k, hk⟩ := glue_reach hBS hrB hi h1 h2 hj
        refine ⟨k, Nat.pos_of_ne_zero ?_, hk⟩
        rintro rfl
        have : j = i := hk
        rw [this] at hφ
        exact lt_irrefl _ hφ
      · refine ⟨⟨hBS hx, hBS hv⟩, fun h => hrB (h ▸ hx), ⟨k, hk, glue_in_bwd hBS hrB hi h1 h2 k hv hxi hkv⟩, ?_, hφ⟩
        rw [(glue_in hBS hrB hi h1 h2 hx hxi).1]; exact hadj
      · refine ⟨⟨hx, hv⟩, hxr, ⟨k, hk, by rw [(glue_out_iter hBS hrB hi h1 h2 k hvB).1, hkv]⟩, ?_, hφ⟩
        rw [(glue_out hBS hrB hi h1 h2 hxB).1]; exact hadj
  rw [e, card_union_of_disjoint, card_union_of_disjoint, card_image_of_injective]
  · intro a b h; exact (Prod.mk.inj h).2
  · rw [disjoint_left]
    rintro ⟨x, v⟩ ha hb
    simp only [kset, mem_filter, mem_image, Prod.mk.injEq] at ha hb
    obtain ⟨_, _, h, _⟩ := ha
    exact hb.2.1 h.symm
  · rw [disjoint_left]
    rintro ⟨x, v⟩ ha hb
    simp only [kset, mem_filter, mem_image, Prod.mk.injEq, mem_union, mem_product, mem_sdiff] at ha hb
    rcases ha with ⟨_, _, h, _⟩ | ha
    · exact hb.1.1.2 (h ▸ hi)
    · exact hb.1.1.2 ha.1.1

end gl

lemma child_unique {p : V → V} {r m i i' : V} (hpr : p r = r) (hi : p i = r) (hi' : p i' = r) (hir : i ≠ r)
    (hir' : i' ≠ r) (k k' : ℕ) (hk : p^[k] m = i) (hk' : p^[k'] m = i') : i = i' := by
  wlog hle : k ≤ k' generalizing k k' i i'
  · exact (this hi' hi hir' hir k' k hk' hk (le_of_not_ge hle)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply, hk] at hk'
  rcases d with _ | d
  · exact hk'
  · rw [Function.iterate_succ_apply, hi, iter_fix hpr] at hk'
    exact absurd hk'.symm hir'

lemma child_exists {adj : V → V → Prop} {S : Finset V} {r : V} {p : V → V} (h : IsT adj S r p) (k : ℕ) :
    ∀ v ∈ S, v ≠ r → p^[k] v = r → ∃ i ∈ S, i ≠ r ∧ p i = r ∧ ∃ k, p^[k] v = i := by
  induction k with
  | zero => intro v _ hvr hk; exact absurd hk hvr
  | succ k ih =>
    intro v hv hvr hk
    by_cases hpv : p v = r
    · exact ⟨v, hv, hvr, hpv, 0, rfl⟩
    · obtain ⟨i, hi, hir, hpi, k', hk'⟩ := ih (p v) (h.2.2.1 v hv hvr).1 hpv hk
      exact ⟨i, hi, hir, hpi, k' + 1, hk'⟩

lemma Tr_rec {R : Type*} [CommRing R] (q : R) (adj : V → V → Prop) (φ : V → ℕ) (S : Finset V) (r m : V)
    (hr : r ∈ S) (hm : m ∈ S) (hmr : m ≠ r) :
    Tr q adj φ S r = ∑ B ∈ (S.erase r).powerset.filter (fun B => m ∈ B), ∑ i ∈ B.filter (fun i => adj i r),
      q ^ (B.filter fun j => adj j r ∧ φ j < φ i).card * Tr q adj φ B i * Tr q adj φ (S \ B) r := by
  set T : Finset (Σ _ : Finset V, Σ _ : V, Σ _ : V → V, V → V) :=
    ((S.erase r).powerset.filter (fun B => m ∈ B)).sigma fun B => (B.filter (fun i => adj i r)).sigma fun i =>
      (univ.filter (IsT adj B i)).sigma fun _ => univ.filter (IsT adj (S \ B) r) with hT
  have e : ∑ B ∈ (S.erase r).powerset.filter (fun B => m ∈ B), ∑ i ∈ B.filter (fun i => adj i r),
      q ^ (B.filter fun j => adj j r ∧ φ j < φ i).card * Tr q adj φ B i * Tr q adj φ (S \ B) r =
      ∑ x ∈ T, q ^ ((x.1.filter fun j => adj j r ∧ φ j < φ x.2.1).card + (kset adj φ x.1 x.2.1 x.2.2.1).card +
        (kset adj φ (S \ x.1) r x.2.2.2).card) := by
    rw [hT, sum_sigma]
    refine sum_congr rfl fun B _ => ?_
    rw [sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_sigma, Tr, Tr, mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun p1 _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun p2 _ => ?_
    rw [pow_add, pow_add, mul_assoc]
  rw [e, Tr]
  symm
  have hmem : ∀ x ∈ T, (x.1 ⊆ S ∧ r ∉ x.1 ∧ m ∈ x.1) ∧ (x.2.1 ∈ x.1 ∧ adj x.2.1 r) ∧ IsT adj x.1 x.2.1 x.2.2.1 ∧
      IsT adj (S \ x.1) r x.2.2.2 := by
    intro x hx
    simp only [hT, mem_sigma, mem_filter, mem_powerset, subset_erase, mem_univ, true_and] at hx
    exact ⟨⟨hx.1.1.1, hx.1.1.2, hx.1.2⟩, hx.2.1, hx.2.2.1, hx.2.2.2⟩
  refine sum_bij (fun x _ => glue x.1 x.2.1 r x.2.2.1 x.2.2.2) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨a, b, c⟩, ⟨d, e⟩, f, g⟩ := hmem x hx
    exact mem_filter.mpr ⟨mem_univ _, glue_isT hr a b d e f g⟩
  · intro x hx y hy hxy
    obtain ⟨⟨a, b, c⟩, ⟨d, e⟩, f, g⟩ := hmem x hx
    obtain ⟨⟨a', b', c'⟩, ⟨d', e'⟩, f', g'⟩ := hmem y hy
    obtain ⟨B, i, p1, p2⟩ := x
    obtain ⟨B', i', p1', p2'⟩ := y
    dsimp only at *
    have hpr : glue B i r p1 p2 r = r := (glue_isT hr a b d e f g).2.1
    have hpi : glue B i r p1 p2 i = r := by rw [glue, if_pos rfl]
    have hpi' : glue B i r p1 p2 i' = r := by rw [hxy, glue, if_pos rfl]
    obtain ⟨k, hk⟩ := glue_reach a b d f g c
    obtain ⟨k', hk'⟩ := glue_reach a' b' d' f' g' c'
    rw [← hxy] at hk'
    have hii : i = i' := child_unique hpr hpi hpi' (fun h => b (h ▸ d)) (fun h => b' (h ▸ d')) k k' hk hk'
    subst hii
    have hBB : B = B' := by
      ext v
      constructor
      · intro hv
        by_contra hv'
        obtain ⟨l, hl⟩ := glue_reach a b d f g hv
        rw [hxy] at hl
        have := glue_out_iter a' b' d' f' g' l hv'
        rw [hl] at this
        exact (this.1 ▸ this.2) d'
      · intro hv
        by_contra hv'
        obtain ⟨l, hl⟩ := glue_reach a' b' d' f' g' hv
        rw [← hxy] at hl
        have := glue_out_iter a b d f g l hv'
        rw [hl] at this
        exact (this.1 ▸ this.2) d
    subst hBB
    have h1 : p1 = p1' := by
      funext v
      by_cases hv : v ∈ B
      · by_cases hvi : v = i
        · rw [hvi, f.2.1, f'.2.1]
        · rw [← (glue_in a b d f g hv hvi).1, ← (glue_in a' b' d' f' g' hv hvi).1, hxy]
      · rw [f.1 v hv, f'.1 v hv]
    have h2 : p2 = p2' := by
      funext v
      by_cases hv : v ∈ B
      · have : v ∉ S \ B := fun h => (mem_sdiff.mp h).2 hv
        rw [g.1 v this, g'.1 v this]
      · rw [← (glue_out a b d f g hv).1, ← (glue_out a' b' d' f' g' hv).1, hxy]
    rw [h1, h2]
  · intro p hp
    have h := (mem_filter.mp hp).2
    obtain ⟨k0, hk0⟩ := h.2.2.2 m hm
    obtain ⟨i, hi, hir, hpi, km, hkm⟩ := child_exists h k0 m hm hmr hk0
    set B := S.filter fun v => ∃ k, p^[k] v = i with hB
    have hrB : r ∉ B := by
      intro hh
      obtain ⟨_, k, hk⟩ := mem_filter.mp hh
      rw [iter_fix h.2.1] at hk
      exact hir hk.symm
    have hiB : i ∈ B := mem_filter.mpr ⟨hi, 0, rfl⟩
    have hmB : m ∈ B := mem_filter.mpr ⟨hm, km, hkm⟩
    have hBS : B ⊆ S := filter_subset _ _
    have hadj : adj i r := by
      have := (h.2.2.1 i hi hir).2
      rwa [hpi] at this
    have hstep : ∀ v ∈ B, v ≠ i → p v ∈ B := by
      intro v hv hvi
      obtain ⟨hvS, k, hk⟩ := mem_filter.mp hv
      have hvr : v ≠ r := fun hh => hrB (hh ▸ hv)
      rcases k with _ | k
      · exact absurd hk hvi
      · exact mem_filter.mpr ⟨(h.2.2.1 v hvS hvr).1, k, hk⟩
    have hstep' : ∀ v ∈ S \ B, p v ∈ S \ B := by
      intro v hv
      obtain ⟨hvS, hvB⟩ := mem_sdiff.mp hv
      by_cases hvr : v = r
      · rw [hvr, h.2.1]; exact mem_sdiff.mpr ⟨hr, hrB⟩
      · refine mem_sdiff.mpr ⟨(h.2.2.1 v hvS hvr).1, fun hh => hvB ?_⟩
        obtain ⟨_, k, hk⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨hvS, k + 1, hk⟩
    have hT1 : IsT adj B i (fun v => if v ∈ B ∧ v ≠ i then p v else v) := by
      refine ⟨fun v hv => if_neg (fun hh => hv hh.1), if_neg (fun hh => hh.2 rfl), ?_, ?_⟩
      · intro v hv hvi
        beta_reduce
        rw [if_pos ⟨hv, hvi⟩]
        exact ⟨hstep v hv hvi, (h.2.2.1 v (hBS hv) (fun hh => hrB (hh ▸ hv))).2⟩
      · intro v hv
        obtain ⟨k, hk⟩ := (mem_filter.mp hv).2
        induction k generalizing v with
        | zero => exact ⟨0, hk⟩
        | succ k ih =>
          by_cases hvi : v = i
          · exact ⟨0, hvi⟩
          · obtain ⟨k', hk'⟩ := ih (p v) (hstep v hv hvi) hk
            exact ⟨k' + 1, by rw [Function.iterate_succ_apply, if_pos ⟨hv, hvi⟩, hk']⟩
    have hT2 : IsT adj (S \ B) r (fun v => if v ∈ S \ B then p v else v) := by
      refine ⟨fun v hv => if_neg hv, ?_, ?_, ?_⟩
      · dsimp only; split_ifs
        · exact h.2.1
        · rfl
      · intro v hv hvr
        beta_reduce
        rw [if_pos hv]
        exact ⟨hstep' v hv, (h.2.2.1 v (mem_sdiff.mp hv).1 hvr).2⟩
      · intro v hv
        obtain ⟨k, hk⟩ := h.2.2.2 v (mem_sdiff.mp hv).1
        induction k generalizing v with
        | zero => exact ⟨0, hk⟩
        | succ k ih =>
          obtain ⟨k', hk'⟩ := ih (p v) (hstep' v hv) hk
          exact ⟨k' + 1, by rw [Function.iterate_succ_apply, if_pos hv, hk']⟩
    refine ⟨⟨B, i, (fun v => if v ∈ B ∧ v ≠ i then p v else v), (fun v => if v ∈ S \ B then p v else v)⟩, ?_, ?_⟩
    · simp only [hT, mem_sigma, mem_filter, mem_powerset, subset_erase, mem_univ, true_and]
      exact ⟨⟨⟨hBS, hrB⟩, hmB⟩, ⟨hiB, hadj⟩, hT1, hT2⟩
    · funext v
      dsimp only
      by_cases hvi : v = i
      · rw [glue, if_pos hvi, hvi, hpi]
      · by_cases hvB : v ∈ B
        · rw [glue, if_neg hvi, if_pos hvB, if_pos ⟨hvB, hvi⟩]
        · rw [glue, if_neg hvi, if_neg hvB]
          split_ifs with hh
          · rfl
          · exact (h.1 v (fun hS => hh (mem_sdiff.mpr ⟨hS, hvB⟩))).symm
  · intro x hx
    obtain ⟨⟨a, b, c⟩, ⟨d, e⟩, f, g⟩ := hmem x hx
    rw [glue_kset hr a b d e f g]

lemma rank_sum {R W : Type*} [CommRing R] (q : R) (φ : W → ℕ) (hφ : Function.Injective φ) (T : Finset W) :
    (q - 1) * ∑ i ∈ T, q ^ (T.filter fun j => φ j < φ i).card = q ^ T.card - 1 := by
  induction hn : T.card generalizing T with
  | zero => rw [card_eq_zero.mp hn]; simp
  | succ n ih =>
    have hne : T.Nonempty := card_pos.mp (by omega)
    obtain ⟨x, hx, hmax⟩ := exists_max_image T φ hne
    have hlt : ∀ y ∈ T.erase x, φ y < φ x := fun y hy =>
      lt_of_le_of_ne (hmax y (mem_of_mem_erase hy)) (fun h => ne_of_mem_erase hy (hφ h))
    have hc : (T.erase x).card = n := by rw [card_erase_of_mem hx, hn]; rfl
    have h1 := ih (T.erase x) hc
    rw [← sum_erase_add _ _ hx, mul_add]
    have h2 : (T.filter fun j => φ j < φ x) = T.erase x := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨a, b⟩; exact ⟨fun h => lt_irrefl _ (h ▸ b), a⟩
      · rintro ⟨a, b⟩; exact ⟨b, hlt y (mem_erase.mpr ⟨a, b⟩)⟩
    have h3 : ∑ i ∈ T.erase x, q ^ (T.filter fun j => φ j < φ i).card =
        ∑ i ∈ T.erase x, q ^ ((T.erase x).filter fun j => φ j < φ i).card := by
      refine sum_congr rfl fun i hi => ?_
      congr 2
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨a, b⟩
        exact ⟨⟨fun h => absurd (hlt i hi) (not_lt_of_gt (h ▸ b)), a⟩, b⟩
      · rintro ⟨⟨_, a⟩, b⟩; exact ⟨a, b⟩
    rw [h3, h1, h2, hc]; ring

end trees

section gessel
open Finset

/-- Gessel: the `κ`-inversion enumerator of spanning trees is the connected part of `q^(edges)`. -/
lemma Tr_eq_cc {V R : Type*} [LinearOrder V] [Fintype V] [CommRing R] (q : R) (adj : V → V → Prop)
    (φ : V → ℕ) (hφ : Function.Injective φ) (W : Finset V → R) (hW : W ∅ = 1)
    (hg : ∀ r S, r ∉ S → W (insert r S) = q ^ (@Finset.filter V (fun j => adj j r) (Classical.decPred _) S).card * W S)
    (S : Finset V) (r : V) (hr : r ∈ S) :
    (q - 1) ^ S.card * Tr q adj φ S r = (q - 1) * cc W S := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S r with
  | _ n ih =>
    by_cases hS : ∃ m ∈ S, m ≠ r
    · obtain ⟨m, hm, hmr⟩ := hS
      rw [cc_rec W hW r (fun S => q ^ (S.filter fun j => adj j r).card)
        (fun S hrS => by rw [hg r S hrS])
        (fun B C hBC => by
          rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hBC), pow_add]) m hmr S hr hm,
        Tr_rec q adj φ S r m hr hm hmr, mul_sum, mul_sum]
      refine sum_congr rfl fun B hB => ?_
      simp only [mem_filter, mem_powerset, subset_erase] at hB
      have h1 : S.card = B.card + (S \ B).card := by
        rw [card_sdiff_of_subset hB.1.1]; have := card_le_card hB.1.1; omega
      have hlt1 : B.card < n := hn ▸ card_lt_card (lt_of_le_of_ne hB.1.1 (fun h => hB.1.2 (h ▸ hr)))
      have hlt2 : (S \ B).card < n := hn ▸ card_lt_card (sdiff_ssubset hB.1.1 ⟨m, hB.2⟩)
      have e2 := ih _ hlt2 (S \ B) r (mem_sdiff.mpr ⟨hr, hB.1.2⟩) rfl
      have e3 := rank_sum q φ hφ (B.filter fun i => adj i r)
      have e4 : (q - 1) ^ B.card * ∑ i ∈ B.filter (fun i => adj i r),
          q ^ (B.filter fun j => adj j r ∧ φ j < φ i).card * Tr q adj φ B i * Tr q adj φ (S \ B) r =
          (q ^ (B.filter fun j => adj j r).card - 1) * cc W B * Tr q adj φ (S \ B) r := by
        rw [← e3, mul_sum, mul_sum, sum_mul, sum_mul]
        refine sum_congr rfl fun i hi => ?_
        have e1 := ih _ hlt1 B i (mem_filter.mp hi).1 rfl
        rw [filter_filter]
        linear_combination (q ^ (B.filter fun j => adj j r ∧ φ j < φ i).card * Tr q adj φ (S \ B) r) * e1
      rw [← hn, h1, pow_add]
      linear_combination ((q - 1) ^ (S \ B).card) * e4 +
        ((q ^ (B.filter fun j => adj j r).card - 1) * cc W B) * e2
    · push Not at hS
      have hS1 : S = {r} := by
        ext x; rw [mem_singleton]; exact ⟨hS x, fun h => h ▸ hr⟩
      subst hS1
      have h1 : cc W {r} = 1 := by
        have := cc_any W hW {r} r (mem_singleton_self r)
        have h2 : ({r} : Finset V).powerset.filter (fun B => r ∈ B) = {{r}} := by
          ext B
          simp only [mem_filter, mem_powerset, subset_singleton_iff, mem_singleton]
          constructor
          · rintro ⟨rfl | h, h'⟩
            · simp at h'
            · exact h
          · rintro rfl; simp
        rw [h2, sum_singleton, sdiff_self, Finset.bot_eq_empty, hW, mul_one] at this
        rw [← this]
        have h3 := hg r ∅ (notMem_empty r)
        rw [hW] at h3
        simpa using h3
      have h2 : Tr q adj φ {r} r = 1 := by
        have h3 : univ.filter (IsT adj ({r} : Finset V) r) = {id} := by
          ext p
          simp only [mem_filter, mem_univ, true_and, mem_singleton, IsT]
          constructor
          · rintro ⟨a, b, _⟩
            funext v
            by_cases hv : v = r
            · rw [hv, b]; rfl
            · exact a v hv
          · rintro rfl
            exact ⟨fun _ _ => rfl, rfl, fun v hv hv' => absurd hv hv', fun v hv => ⟨0, hv⟩⟩
        have h4 : kset adj φ {r} r id = ∅ := by
          ext ⟨a, b⟩
          simp only [kset, mem_filter, mem_product, mem_singleton, notMem_empty, iff_false]
          rintro ⟨⟨rfl, _⟩, h, _⟩
          exact h rfl
        rw [Tr]
        refine (sum_congr (by convert h3) (fun _ _ => rfl)).trans ?_
        rw [sum_singleton, h4]; simp
      rw [h1, h2, ← hn]; simp

end gessel

section pside
open Finset

noncomputable def ep (R : Type*) [CommRing R] [Algebra ℚ R] (n : ℕ) : MvPolynomial ℕ R :=
  newton (fun j => -MvPolynomial.X j) n

noncomputable def Dn {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) (b : ℕ) :
    Derivation R (MvPolynomial ℕ R) (MvPolynomial ℕ R) :=
  MvPolynomial.mkDerivation R fun j => MvPolynomial.C (((j : R) + 1) * ∑ i ∈ Finset.range (j + 1), q ^ i) * ep R (b + j + 1)

lemma ep_map {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S) (n : ℕ) :
    MvPolynomial.map f (ep R n) = ep S n := by
  rw [ep, newton_map (MvPolynomial.map f)]
  simp [ep]

lemma Dn_X {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) (b j : ℕ) : Dn q b (MvPolynomial.X j) =
    MvPolynomial.C (((j : R) + 1) * ∑ i ∈ Finset.range (j + 1), q ^ i) * ep R (b + j + 1) := by
  rw [Dn, MvPolynomial.mkDerivation_X]

lemma Dn_C_mul {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) (b : ℕ) (c : R) (F : MvPolynomial ℕ R) :
    Dn q b (MvPolynomial.C c * F) = MvPolynomial.C c * Dn q b F := by
  rw [MvPolynomial.C_mul', Derivation.map_smul, MvPolynomial.C_mul']

lemma Dn_C {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) (b : ℕ) (c : R) :
    Dn q b (MvPolynomial.C c) = 0 := by
  exact (Dn q b).map_algebraMap c

lemma Dn_map {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] (f : R →+* S) (q : R) (b : ℕ)
    (F : MvPolynomial ℕ R) : MvPolynomial.map f (Dn q b F) = Dn (f q) b (MvPolynomial.map f F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [Dn_C, MvPolynomial.map_C, Dn_C, map_zero]
  | add p q' hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul, hp, Dn_X,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPolynomial.map_X, Dn_X, map_mul, MvPolynomial.map_C, ep_map]
    simp

variable {k : Type*} [Field k] [CharZero k]

noncomputable def hh (q : k) (n : ℕ) : MvPolynomial ℕ k :=
  newton (fun j => MvPolynomial.C (1 / (1 - q ^ (j + 1))) * MvPolynomial.X j) n

lemma hh_ep (q : k) (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) :
    PowerSeries.mk (hh q) * PowerSeries.mk (ep k) = PowerSeries.mk fun n => MvPolynomial.C q ^ n * hh q n := by
  have h1 := newton_add (fun j => MvPolynomial.C (1 / (1 - q ^ (j + 1))) * MvPolynomial.X j)
    (fun j => -(MvPolynomial.X j : MvPolynomial ℕ k))
  have h2 : (fun j => MvPolynomial.C (1 / (1 - q ^ (j + 1))) * MvPolynomial.X j + -(MvPolynomial.X j : MvPolynomial ℕ k))
      = fun j => MvPolynomial.C q ^ (j + 1) * (MvPolynomial.C (1 / (1 - q ^ (j + 1))) * MvPolynomial.X j) := by
    funext j
    have h3 : (1 : k) - q ^ (j + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq j))
    have h4 : 1 / (1 - q ^ (j + 1)) - 1 = q ^ (j + 1) * (1 / (1 - q ^ (j + 1))) := by field_simp; ring
    have h5 := congrArg (MvPolynomial.C : k →+* MvPolynomial ℕ k) h4
    rw [map_sub, map_mul, map_one, map_pow] at h5
    linear_combination (MvPolynomial.X j) * h5
  rw [h2] at h1
  change PowerSeries.mk (newton _) * PowerSeries.mk (newton _) = _
  rw [← h1]
  congr 1
  funext n
  rw [newton_scale]; rfl

lemma D_hh (q : k) (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (n : ℕ) :
    MvPolynomial.C (1 - q) * Dn q 1 (hh q n) =
      (MvPolynomial.C q ^ (n + 1) - 1) * hh q (n + 1) + MvPolynomial.X 0 * hh q n := by
  have hq1 : (1 : k) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm (by simpa using hq 0))
  set a : ℕ → MvPolynomial ℕ k := fun j => MvPolynomial.C (1 / (1 - q ^ (j + 1))) * MvPolynomial.X j with ha
  set Y : PowerSeries (MvPolynomial ℕ k) := PowerSeries.mk fun n => Dn q 1 (hh q n) with hY
  set Q : PowerSeries (MvPolynomial ℕ k) :=
    PowerSeries.mk fun n => if n = 0 then 0 else MvPolynomial.C (1 / (1 - q)) * ep k (n + 1) with hQ
  have hH : PowerSeries.derivative (MvPolynomial ℕ k) (PowerSeries.mk (hh q)) = PowerSeries.mk (hh q) * PowerSeries.mk a := nser_deriv a
  have dY : PowerSeries.derivative (MvPolynomial ℕ k) Y = Y * PowerSeries.mk a + PowerSeries.mk (hh q) * PowerSeries.mk (fun j => Dn q 1 (a j)) := by
    ext1 n
    have h1 := congrArg (Dn q 1) (newton_succ a n)
    rw [Derivation.leibniz, map_add, Derivation.map_natCast, Derivation.map_one_eq_zero, map_sum] at h1
    simp only [Derivation.leibniz, smul_eq_mul, add_zero, mul_zero] at h1
    rw [PowerSeries.coeff_derivative, map_add, mul_comm Y, mul_comm (PowerSeries.mk (hh q)), PowerSeries.coeff_mul,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_add_distrib, hY, PowerSeries.coeff_mk, mul_comm]
    refine h1.trans (sum_congr rfl fun j _ => ?_)
    simp only [PowerSeries.coeff_mk]
    change _ = a j * Dn q 1 (newton a (n - j)) + Dn q 1 (a j) * newton a (n - j)
    ring
  have dQ : PowerSeries.derivative (MvPolynomial ℕ k) Q = PowerSeries.mk (fun j => Dn q 1 (a j)) := by
    ext1 j
    rw [PowerSeries.coeff_derivative, hQ, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero j), ha]
    dsimp only
    rw [Dn_C_mul, Dn_X]
    have h3 : (1 : k) - q ^ (j + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq j))
    have h4 : 1 / (1 - q) * ((j : k) + 1) = 1 / (1 - q ^ (j + 1)) * (((j : k) + 1) * ∑ i ∈ Finset.range (j + 1), q ^ i) := by
      have := geom_sum_mul q (j + 1)
      field_simp
      linear_combination this
    have h5 := congrArg (MvPolynomial.C : k →+* MvPolynomial ℕ k) h4
    rw [map_mul, map_mul, map_add, map_one, map_natCast] at h5
    rw [show 1 + j + 1 = j + 1 + 1 by ring]
    linear_combination (ep k (j + 1 + 1)) * h5
  have hYQ : Y = PowerSeries.mk (hh q) * Q := by
    refine sub_eq_zero.mp (ode_zero a _ ?_ ?_)
    · rw [map_sub, PowerSeries.coeff_mul, hY, hQ, PowerSeries.coeff_mk]
      have : hh q 0 = MvPolynomial.C 1 := by rw [hh, newton_zero, map_one]
      rw [this, Dn_C]; simp
    · rw [map_sub, dY, Derivation.leibniz, dQ, hH, smul_eq_mul, smul_eq_mul]; ring
  have hXQ : PowerSeries.X * (PowerSeries.C (MvPolynomial.C (1 - q)) * Q) =
      PowerSeries.mk (ep k) - 1 + PowerSeries.X * PowerSeries.C (MvPolynomial.X 0) := by
    ext1 n
    rcases n with _ | n
    · simp [ep, newton_zero]
    · rw [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_succ_X_mul, map_sub (PowerSeries.coeff (n + 1)),
        PowerSeries.coeff_C_mul, hQ]
      simp only [PowerSeries.coeff_mk]
      rw [PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero n), PowerSeries.coeff_C]
      rcases n with _ | n
      · simp [ep, newton]
      · rw [if_neg (Nat.succ_ne_zero n), if_neg (Nat.succ_ne_zero n), ← mul_assoc, ← map_mul,
          mul_one_div_cancel hq1]; simp
  have h6 : PowerSeries.X * (PowerSeries.C (MvPolynomial.C (1 - q)) * Y) =
      (PowerSeries.mk fun n => MvPolynomial.C q ^ n * hh q n) - PowerSeries.mk (hh q) +
        PowerSeries.X * (PowerSeries.C (MvPolynomial.X 0) * PowerSeries.mk (hh q)) := by
    rw [← hh_ep q hq, hYQ]
    linear_combination (PowerSeries.mk (hh q)) * hXQ
  have h7 := congrArg (PowerSeries.coeff (n + 1)) h6
  rw [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_succ_X_mul, map_sub (PowerSeries.coeff (n + 1)),
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, hY] at h7
  simp only [PowerSeries.coeff_mk] at h7
  rw [h7]; ring

noncomputable def RR (q : k) (n : ℕ) : MvPolynomial ℕ k :=
  MvPolynomial.C (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) * hh q n

lemma RR_succ (q : k) (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (n : ℕ) :
    RR q (n + 1) = MvPolynomial.X 0 * RR q n + MvPolynomial.C (q - 1) * Dn q 1 (RR q n) := by
  rw [RR, RR, Dn_C_mul, prod_range_succ]
  have h := D_hh q hq n
  simp only [map_mul, map_sub, map_one, map_pow] at h ⊢
  linear_combination (MvPolynomial.C (∏ i ∈ Finset.range n, (1 - q ^ (i + 1)))) * h

noncomputable def rx {S : Type*} [CommRing S] [Algebra ℚ S] [Algebra k S] {N : ℕ} (q : k) (y : Fin N → S) (n : ℕ) : S :=
  algebraMap k S (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) *
    newton (fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, y b ^ (j + 1)) n

lemma rx_eq {S : Type*} [CommRing S] [Algebra ℚ S] [Algebra k S] {N : ℕ} (q : k) (y : Fin N → S) (n : ℕ) :
    MvPolynomial.aeval (fun j => ∑ b, y b ^ (j + 1)) (RR q n) = rx q y n := by
  rw [RR, rx, map_mul, MvPolynomial.aeval_C, hh]
  congr 1
  have := newton_map (MvPolynomial.aeval (fun j => ∑ b, y b ^ (j + 1)) : MvPolynomial ℕ k →ₐ[k] S).toRingHom
    (fun j => MvPolynomial.C (1 / (1 - q ^ (j + 1))) * MvPolynomial.X j) n
  refine this.trans ?_
  congr 1
  funext j
  simp

lemma rx_step {S : Type*} [CommRing S] [IsDomain S] [CharZero S] [Algebra ℚ S] [Algebra k S] {N : ℕ} (q : k)
    (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (y y' : Fin N → S) (a : Fin N) (ha : y' a = algebraMap k S q * y a)
    (hb : ∀ b, b ≠ a → y' b = y b) :
    PowerSeries.mk (newton fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, y' b ^ (j + 1)) =
      (1 - PowerSeries.C (y a) * PowerSeries.X) *
        PowerSeries.mk (newton fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, y b ^ (j + 1)) := by
  symm
  apply nser_unique
  · rw [PowerSeries.coeff_mul]; simp [newton_zero]
  · have h1 : PowerSeries.mk (fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, y' b ^ (j + 1)) =
        PowerSeries.mk (fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, y b ^ (j + 1)) - geo (y a) := by
      ext1 j
      have s1 : ∀ z : Fin N → S, ∑ b, z b ^ (j + 1) = ∑ b ∈ univ.erase a, z b ^ (j + 1) + z a ^ (j + 1) :=
        fun z => (sum_erase_add _ _ (mem_univ a)).symm
      have s2 : ∑ b ∈ univ.erase a, y' b ^ (j + 1) = ∑ b ∈ univ.erase a, y b ^ (j + 1) :=
        sum_congr rfl (fun b hb' => by rw [hb b (ne_of_mem_erase hb')])
      rw [map_sub, geo, PowerSeries.coeff_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mk, s1 y', s1 y, s2, ha]
      have h3 : (1 : k) - q ^ (j + 1) ≠ 0 := sub_ne_zero.mpr (Ne.symm (hq j))
      have h4 : 1 / (1 - q ^ (j + 1)) * (1 - q ^ (j + 1)) = 1 := one_div_mul_cancel h3
      have h5 := congrArg (algebraMap k S) h4
      rw [map_mul, map_sub, map_one, map_pow] at h5
      linear_combination (-(y a ^ (j + 1))) * h5
    have h2 := geo_eq (y a)
    have dC : PowerSeries.derivative S (1 - PowerSeries.C (y a) * PowerSeries.X) = - PowerSeries.C (y a) := by
      rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz]
      simp [smul_eq_mul]
    rw [h1, Derivation.leibniz, nser_deriv, dC, smul_eq_mul, smul_eq_mul]
    linear_combination (PowerSeries.mk (newton fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, y b ^ (j + 1))) * h2

lemma rx_succ {S : Type*} [CommRing S] [IsDomain S] [CharZero S] [Algebra ℚ S] [Algebra k S] {N : ℕ} (q : k)
    (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (y : Fin N → S) (n : ℕ) :
    rx q y (n + 1) = ∑ a, y a * rx q (fun b => if a < b then algebraMap k S q * y b else y b) n := by
  set yy : ℕ → Fin N → S := fun m b => if (b : ℕ) < m then y b else algebraMap k S q * y b with hyy
  set HH : (Fin N → S) → PowerSeries S := fun y =>
    PowerSeries.mk (newton fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, y b ^ (j + 1)) with hHH
  have h1 : ∀ a : Fin N, PowerSeries.X * (PowerSeries.C (y a) * HH (yy (a + 1))) = HH (yy (a + 1)) - HH (yy a) := by
    intro a
    have h2 : yy (a + 1) a = y a := by simp [hyy]
    have := rx_step q hq (yy (a + 1)) (yy a) a (by rw [h2]; simp [hyy]) (by
      intro b hb
      have hb' : (b : ℕ) ≠ a := fun h => hb (Fin.ext h)
      simp only [hyy]
      by_cases h : (b : ℕ) < a
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)])
    rw [h2] at this
    simp only [hHH]
    rw [this]; ring
  have h3 : PowerSeries.X * ∑ a : Fin N, PowerSeries.C (y a) * HH (yy (a + 1)) = HH y - HH (fun b => algebraMap k S q * y b) := by
    rw [mul_sum, sum_congr rfl fun a _ => h1 a, Fin.sum_univ_eq_sum_range (fun i => HH (yy (i + 1)) - HH (yy i)) N,
      sum_range_sub (fun i => HH (yy i)) N]
    congr 2
    all_goals (funext b; simp [hyy])
  have h4 := congrArg (PowerSeries.coeff (n + 1)) h3
  have h5 : (fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, (algebraMap k S q * y b) ^ (j + 1)) =
      fun j => algebraMap k S q ^ (j + 1) * (algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, y b ^ (j + 1)) := by
    funext j; simp only [mul_pow, ← mul_sum]; ring
  simp only [hHH] at h4
  rw [PowerSeries.coeff_succ_X_mul, map_sum, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk, h5, newton_scale] at h4
  simp only [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk] at h4
  have h6 : ∀ a : Fin N, (fun b => if a < b then algebraMap k S q * y b else y b) = yy (a + 1) := by
    intro a; funext b
    simp only [hyy]
    by_cases h : a < b
    · rw [if_pos h, if_neg (by have : (a : ℕ) < b := h; omega)]
    · rw [if_neg h, if_pos (by have : ¬ (a : ℕ) < b := h; omega)]
  simp only [h6]
  simp only [rx]
  rw [prod_range_succ, map_mul, map_sub, map_one, map_pow]
  have h7 : ∑ a : Fin N, y a * (algebraMap k S (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) *
      newton (fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, yy (a + 1) b ^ (j + 1)) n) =
      algebraMap k S (∏ i ∈ Finset.range n, (1 - q ^ (i + 1))) * ∑ a : Fin N, y a *
      newton (fun j => algebraMap k S (1 / (1 - q ^ (j + 1))) * ∑ b, yy (a + 1) b ^ (j + 1)) n := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [h7, h4]; ring

/-- the tree enumerator is the evaluation of the iterated derivation -/
lemma trees_eq {V S : Type*} [LinearOrder V] [Fintype V] [CommRing S] [IsDomain S] [CharZero S] [Algebra ℚ S]
    [Algebra k S] {N : ℕ} (q : k) (hq : ∀ n : ℕ, q ^ (n + 1) ≠ 1) (y : Fin N → S) (d : Fin N) (r : V)
    (φ : (V → Fin N) → V → ℕ) (hφ : ∀ w, Function.Injective (φ w)) :
    ∑ w : V → Fin N, Tr (algebraMap k S q) (fun i j => (i < j ∧ w i < w j) ∨ (j < i ∧ w j < w i)) (φ w) univ r *
      ∏ v, y (w v) = MvPolynomial.aeval (fun j => ∑ b, y b ^ (j + 1)) ((Dn q 1)^[Fintype.card V - 1] (MvPolynomial.X 0)) := by
  classical
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hq 0)
  have hQ1 : algebraMap k S q - 1 ≠ 0 := by
    rw [← map_one (algebraMap k S), ← map_sub]
    exact (map_ne_zero_iff _ (algebraMap k S).injective).mpr hq1
  set ev : MvPolynomial ℕ k →ₐ[k] S := MvPolynomial.aeval (fun j => ∑ b, y b ^ (j + 1)) with hev
  set L : MvPolynomial ℕ k → MvPolynomial ℕ k := fun f => MvPolynomial.C (q - 1) * Dn q 1 f with hL
  have hLit : ∀ n, L^[n] (MvPolynomial.X 0) = MvPolynomial.C ((q - 1) ^ n) * (Dn q 1)^[n] (MvPolynomial.X 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hL]
      dsimp only
      rw [Dn_C_mul, pow_succ, map_mul]; ring
  have hR0 : RR q 0 = 1 := by simp [RR, hh, newton_zero]
  have hwords := fun (T : Finset V) => words d (algebraMap k S q) (fun y n => rx q y n)
    (fun y => by simp [rx, newton_zero]) (fun y n => rx_succ q hq y n) T y
  have hps := fun (T : Finset V) => pow_sum L (fun x y => by simp [hL, mul_add])
    (fun x y => by simp only [hL, Derivation.leibniz, smul_eq_mul]; ring) (by simp [hL]) (MvPolynomial.X 0) (RR q) hR0
    (by simp [hL]) (fun n => RR_succ q hq n) T
  have key := csum d (algebraMap k S q) y (fun n => rx q y n) (by simp [rx, newton_zero]) hwords
    (fun n => ev (L^[n] (MvPolynomial.X 0))) (fun T => by
      have := congrArg ev (hps T)
      simp only [map_sum, map_mul, hev, rx_eq] at this ⊢
      exact this) r (univ.erase r) (notMem_erase r univ)
  have hV : (univ.erase r).card = Fintype.card V - 1 := card_erase_of_mem (mem_univ r)
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  rw [insert_erase (mem_univ r), hV, hLit, map_mul, hev, MvPolynomial.aeval_C, ← hev, map_pow, map_sub, map_one] at key
  have hPP : PP d (univ : Finset V) = univ := by
    ext w; simp [PP]
  rw [hPP] at key
  apply mul_left_cancel₀ (pow_ne_zero (Fintype.card V) hQ1)
  rw [mul_sum]
  have h1 : ∀ w : V → Fin N, (algebraMap k S q - 1) ^ Fintype.card V *
      (Tr (algebraMap k S q) (fun i j => (i < j ∧ w i < w j) ∨ (j < i ∧ w j < w i)) (φ w) univ r * ∏ v, y (w v)) =
      (algebraMap k S q - 1) * (cc (fun T => algebraMap k S q ^ ec w T) univ * ∏ v, y (w v)) := by
    intro w
    have := Tr_eq_cc (algebraMap k S q) (fun i j => (i < j ∧ w i < w j) ∨ (j < i ∧ w j < w i)) (φ w) (hφ w)
      (fun T => algebraMap k S q ^ ec w T) (by simp [ec]) (by
        intro r T hr
        beta_reduce
        rw [ec_insert w T r hr, pow_add]
        congr 3
        ext j
        simp only [mem_filter]
        tauto) univ r (mem_univ r)
    rw [card_univ] at this
    linear_combination (∏ v, y (w v)) * this
  rw [sum_congr rfl fun w _ => h1 w, ← mul_sum, key]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hm, Nat.succ_sub_one, pow_succ]; ring

end pside

section mac
open MvPolynomial

noncomputable def sumg (g : ℕ → Sym K) (P : Polynomial (Sym K)) : Sym K := P.sum fun i c => c * g i

lemma sumg_add (g : ℕ → Sym K) (P Q : Polynomial (Sym K)) : sumg g (P + Q) = sumg g P + sumg g Q :=
  Polynomial.sum_add_index P Q _ (fun i => zero_mul _) (fun i a b => add_mul _ _ _)

lemma sumg_monomial (g : ℕ → Sym K) (n : ℕ) (c : Sym K) : sumg g (Polynomial.monomial n c) = c * g n :=
  Polynomial.sum_monomial_index c _ (zero_mul _)

lemma sumg_C_mul (g : ℕ → Sym K) (c : Sym K) (P : Polynomial (Sym K)) : sumg g (Polynomial.C c * P) = c * sumg g P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, sumg_add, sumg_add, hp, hq, mul_add]
  | monomial n a => rw [Polynomial.C_mul_monomial, sumg_monomial, sumg_monomial, mul_assoc]

lemma sumg_mul_X (g : ℕ → Sym K) (m : ℕ) (P : Polynomial (Sym K)) :
    sumg g (P * Polynomial.X ^ m) = sumg (fun i => g (i + m)) P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, sumg_add, sumg_add, hp, hq]
  | monomial n a => rw [Polynomial.monomial_mul_X_pow, sumg_monomial, sumg_monomial]

noncomputable def op (a : ℕ → K) (g : ℕ → Sym K) (F : Sym K) : Sym K := sumg g (shift a F)

lemma op_add (a : ℕ → K) (g : ℕ → Sym K) (F G : Sym K) : op a g (F + G) = op a g F + op a g G := by
  rw [op, map_add, sumg_add]; rfl

lemma op_C_mul (a : ℕ → K) (g : ℕ → Sym K) (c : K) (F : Sym K) : op a g (C c * F) = C c * op a g F := by
  have : shift a (C c) = Polynomial.C (C c) := by rw [shift, aeval_C]; rfl
  rw [op, map_mul, this, sumg_C_mul]; rfl

lemma op_X_mul (a : ℕ → K) (g : ℕ → Sym K) (k : ℕ) (F : Sym K) :
    op a g (X k * F) = X k * op a g F + C (a k) * op a (fun i => g (i + (k + 1))) F := by
  have : shift a (X k) = Polynomial.C (X k) + Polynomial.C (C (a k)) * Polynomial.X ^ (k + 1) := by
    rw [shift, aeval_X]
  rw [op, map_mul, this, add_mul, sumg_add, sumg_C_mul, mul_assoc, sumg_C_mul, mul_comm (Polynomial.X ^ (k + 1)),
    sumg_mul_X]; rfl

lemma op_one (a : ℕ → K) (g : ℕ → Sym K) : op a g 1 = g 0 := by
  rw [op, map_one, ← Polynomial.C_1, ← Polynomial.monomial_zero_left, sumg_monomial, one_mul]

lemma op_C (a : ℕ → K) (g : ℕ → Sym K) (c : K) : op a g (C c) = C c * g 0 := by
  have := op_C_mul a g c 1
  rwa [mul_one, op_one] at this

noncomputable def opL (a : ℕ → K) (g : ℕ → Sym K) : Sym K →ₗ[K] Sym K where
  toFun := op a g
  map_add' := op_add a g
  map_smul' := by intro c F; rw [← C_mul', op_C_mul, C_mul']; rfl

noncomputable def hp (n : ℕ) : Sym K := newton (fun j => X j) n

lemma elem_ep (R : Type) [CommRing R] [Algebra ℚ R] (n : ℕ) : (-1) ^ n * elem R n = ep R n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [elem, ep, newton_zero]; simp
    · rw [elem, ep, newton, mul_left_comm]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 := ih (n - (k : ℕ)) (by omega)
      have h2 : ((-1 : Sym R) ^ (n + 1)) = - ((-1) ^ (k : ℕ) * (-1) ^ (n - (k : ℕ))) := by
        rw [← pow_add, pow_succ]
        have : (k : ℕ) + (n - (k : ℕ)) = n := by omega
        rw [this]; ring
      have h3 : ((-1 : Sym R) ^ (k : ℕ)) * (-1) ^ (k : ℕ) = 1 := by
        rw [← mul_pow]; simp
      change _ = -X (k : ℕ) * ep R (n - (k : ℕ))
      rw [← h1, h2]
      linear_combination (-(X (k : ℕ)) * (-1) ^ (n - (k : ℕ)) * elem R (n - (k : ℕ))) * h3

lemma homog_hp (n : ℕ) : homog K n = hp n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [homog, hp, newton_zero]
    · rw [homog, hp, newton]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by rw [ih _ (by omega)]; rfl

noncomputable def aM (k : ℕ) : K := (1 - q ^ (k + 1)) * (1 - t ^ (k + 1))
noncomputable def aS (k : ℕ) : K := -((1 - q⁻¹ ^ (k + 1)) * (1 - t⁻¹ ^ (k + 1)))
noncomputable def Db (b : ℕ) (F : Sym K) : Sym K := op aM (fun i => ep K (i + b)) F
noncomputable def Ls (a : ℕ) (F : Sym K) : Sym K := op aS (fun i => hp (i + a)) F

lemma D0_eq (F : Sym K) : D0 F = Db 0 F := by
  simp only [D0, elem_ep]; rfl

lemma D0star_eq (F : Sym K) : D0star F = Ls 0 F := by
  simp only [D0star, homog_hp]; rfl

lemma Db_X_mul (b k : ℕ) (F : Sym K) : Db b (X k * F) = X k * Db b F + C (aM k) * Db (b + k + 1) F := by
  rw [Db, op_X_mul, Db, Db]
  congr 3
  funext i; congr 1; ring

lemma Ls_X_mul (b k : ℕ) (F : Sym K) : Ls b (X k * F) = X k * Ls b F + C (aS k) * Ls (b + k + 1) F := by
  rw [Ls, op_X_mul, Ls, Ls]
  congr 3
  funext i; congr 1; ring

lemma Db_C_mul (b : ℕ) (c : K) (F : Sym K) : Db b (C c * F) = C c * Db b F := op_C_mul _ _ _ _
lemma Ls_C_mul (b : ℕ) (c : K) (F : Sym K) : Ls b (C c * F) = C c * Ls b F := op_C_mul _ _ _ _
lemma Db_add (b : ℕ) (F G : Sym K) : Db b (F + G) = Db b F + Db b G := op_add _ _ _ _
lemma Ls_add (b : ℕ) (F G : Sym K) : Ls b (F + G) = Ls b F + Ls b G := op_add _ _ _ _

lemma op_newton (a : ℕ → K) (g : ℕ → Sym K) (s : ℕ → Sym K) (m : ℕ → K)
    (h : ∀ j, shift a (s j) = Polynomial.C (s j) + Polynomial.X ^ (j + 1) * Polynomial.C (C (m j))) (b : ℕ) :
    op a g (newton s b) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal b, newton s ij.1 * C (newton m ij.2) * g ij.2 := by
  have h1 : shift a (newton s b) = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal b,
      Polynomial.C (newton s ij.1 * C (newton m ij.2)) * Polynomial.X ^ ij.2 := by
    have h2 := newton_map (shift a).toRingHom s b
    have h3 : (fun k => (shift a).toRingHom (s k)) =
        fun j => Polynomial.C (s j) + Polynomial.X ^ (j + 1) * Polynomial.C (C (m j)) := funext h
    rw [h3] at h2
    have h4 := congrArg (PowerSeries.coeff b) (newton_add (fun j => Polynomial.C (s j))
      (fun j => Polynomial.X ^ (j + 1) * Polynomial.C (C (m j))))
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul] at h4
    refine h2.trans (h4.trans (Finset.sum_congr rfl fun ij _ => ?_))
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk, newton_scale, ← newton_map Polynomial.C s]
    have h5 := newton_map ((Polynomial.C : Sym K →+* Polynomial (Sym K)).comp (C : K →+* Sym K)) m ij.2
    simp only [RingHom.comp_apply] at h5
    rw [← h5, map_mul]; ring
  rw [op, h1]
  have h6 : ∀ (T : Finset (ℕ × ℕ)) (f : ℕ × ℕ → Polynomial (Sym K)), sumg g (∑ x ∈ T, f x) = ∑ x ∈ T, sumg g (f x) := by
    intro T f
    induction T using Finset.induction_on with
    | empty => simp [sumg]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sumg_add, ih]
  rw [h6]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [Polynomial.C_mul_X_pow_eq_monomial, sumg_monomial]

lemma iota_inj : Function.Injective (algebraMap Coef K) := IsFractionRing.injective Coef K

/-- exponent vector of a cell -/
noncomputable def ex (c : ℕ × ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 c.2 + Finsupp.single 1 c.1

lemma ex_zero (c : ℕ × ℕ) : ex c 0 = c.2 := by simp [ex]
lemma ex_one (c : ℕ × ℕ) : ex c 1 = c.1 := by simp [ex]

lemma cell_mono (c : ℕ × ℕ) : q ^ c.2 * t ^ c.1 = algebraMap Coef K (monomial (ex c) 1) := by
  rw [q, t, ← map_pow, ← map_pow, ← map_mul, ex, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]

lemma cell_ne_one (c : ℕ × ℕ) (hc : c ≠ (0, 0)) : q ^ c.2 * t ^ c.1 ≠ 1 := by
  intro h
  rw [cell_mono, ← map_one (algebraMap Coef K)] at h
  have h1 := iota_inj h
  rw [show (1 : Coef) = monomial 0 1 from rfl] at h1
  have h2 := (monomial_left_injective (one_ne_zero)) h1
  apply hc
  have a := DFunLike.congr_fun h2 0
  have b := DFunLike.congr_fun h2 1
  rw [ex_zero] at a; rw [ex_one] at b
  exact Prod.ext b a

lemma q_ne : q ≠ 0 := by
  rw [q, map_ne_zero_iff _ iota_inj]; exact X_ne_zero 0
lemma t_ne : t ≠ 0 := by
  rw [t, map_ne_zero_iff _ iota_inj]; exact X_ne_zero 1
lemma q_ne_one : q ≠ 1 := by simpa using cell_ne_one (0, 1) (by simp)
lemma t_ne_one : t ≠ 1 := by simpa using cell_ne_one (1, 0) (by simp)
lemma qt_ne_one : q * t ≠ 1 := by simpa using cell_ne_one (1, 1) (by simp)

noncomputable def al : K := (1 - q⁻¹) * (1 - t⁻¹) / (1 - q⁻¹ * t⁻¹)
noncomputable def gg (n : ℕ) : Sym K := ∑ i ∈ Finset.range (n + 1), C ((q * t) ^ i) * ep K i * hp (n - i)

lemma newton_nul {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) : newton (fun _ => (0 : R)) (n + 1) = 0 := by
  rw [newton]; simp

lemma ep_hp (n : ℕ) : ∑ i ∈ Finset.range (n + 1 + 1), ep K i * hp (n + 1 - i) = 0 := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (newton_add (fun j => -(X j : Sym K)) (fun j => X j))
  simp only [neg_add_cancel] at h
  rw [PowerSeries.coeff_mk, newton_nul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [PowerSeries.coeff_mk] at h
  exact h.symm

lemma base_id (a b : ℕ) : Ls a (ep K (b + 1)) - Db (b + 1) (hp a) =
    C (-al * (q⁻¹ * t⁻¹) ^ (b + 1)) * gg (a + (b + 1)) := by
  have hqt' : q⁻¹ * t⁻¹ ≠ 1 := by
    rw [← mul_inv]; exact fun h => qt_ne_one (inv_eq_one.mp h)
  have hq := q_ne
  have ht := t_ne
  have hal2 : (1 - q) * (1 - t) / (1 - q * t) = -al := by
    have h1 : (1 : K) - q * t ≠ 0 := sub_ne_zero.mpr (Ne.symm qt_ne_one)
    have h2 : (1 : K) - q⁻¹ * t⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm hqt')
    rw [al, div_eq_iff h1, neg_mul, div_mul_eq_mul_div, eq_comm, neg_eq_iff_eq_neg, div_eq_iff h2]
    field_simp
    ring
  have e1 : Ls a (ep K (b + 1)) = ∑ i ∈ Finset.range (b + 1 + 1), ep K i *
      C ((if b + 1 - i = 0 then 1 else 0) + al * (1 - (q⁻¹ * t⁻¹) ^ (b + 1 - i))) * hp (b + 1 - i + a) := by
    have := op_newton aS (fun i => hp (i + a)) (fun j => -X j)
      (fun j => (1 - q⁻¹ ^ (j + 1)) * (1 - t⁻¹ ^ (j + 1))) (fun j => by
        rw [map_neg, shift, aeval_X, aS]; simp only [map_neg]; ring) (b + 1)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at this
    refine this.trans (Finset.sum_congr rfl fun i _ => ?_)
    dsimp only
    rw [newton_M _ _ hqt']; rfl
  have e2 : Db (b + 1) (hp a) = ∑ i ∈ Finset.range (a + 1), hp (a - i) *
      C ((if i = 0 then 1 else 0) + -al * (1 - (q * t) ^ i)) * ep K (i + (b + 1)) := by
    have := op_newton aM (fun i => ep K (i + (b + 1))) (fun j => X j)
      (fun j => (1 - q ^ (j + 1)) * (1 - t ^ (j + 1))) (fun j => by
        rw [shift, aeval_X, aM]; ring) a
    rw [← Finset.sum_range_reflect, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at *
    refine this.trans (Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    dsimp only
    rw [newton_M _ _ qt_ne_one, hal2, show a + 1 - 1 - i = a - i by omega, show a - (a - i) = i by omega]; rfl
  have e3 : ∑ i ∈ Finset.range (a + (b + 1) + 1), C (al * (1 - (q⁻¹ * t⁻¹) ^ (b + 1) * (q * t) ^ i)) * ep K i *
      hp (a + (b + 1) - i) = C (-al * (q⁻¹ * t⁻¹) ^ (b + 1)) * gg (a + (b + 1)) := by
    have h := ep_hp (a + b)
    rw [gg, Finset.mul_sum]
    rw [show a + b + 1 = a + (b + 1) by ring] at h
    have h' := congrArg (fun z => C al * z) h
    simp only [mul_zero, Finset.mul_sum] at h'
    rw [← sub_eq_zero, ← h', ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_sub, map_neg, map_one]; ring
  rw [← e3, e1, e2, show a + (b + 1) + 1 = (b + 1 + 1) + a by ring, Finset.sum_range_add _ (b + 1 + 1) a,
    Finset.sum_range_succ' (n := a), Finset.sum_range_succ (n := b + 1), Finset.sum_range_succ (n := b + 1)]
  have hinv : q⁻¹ * t⁻¹ * (q * t) = 1 := by field_simp
  have f1 : ∀ i ∈ Finset.range (b + 1), ep K i *
      C ((if b + 1 - i = 0 then 1 else 0) + al * (1 - (q⁻¹ * t⁻¹) ^ (b + 1 - i))) * hp (b + 1 - i + a) =
      C (al * (1 - (q⁻¹ * t⁻¹) ^ (b + 1) * (q * t) ^ i)) * ep K i * hp (a + (b + 1) - i) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have g1 : (q⁻¹ * t⁻¹) ^ (b + 1) * (q * t) ^ i = (q⁻¹ * t⁻¹) ^ (b + 1 - i) := by
      have : (q⁻¹ * t⁻¹) ^ (b + 1) = (q⁻¹ * t⁻¹) ^ (b + 1 - i) * (q⁻¹ * t⁻¹) ^ i := by
        rw [← pow_add]; congr 1; omega
      rw [this, mul_assoc, ← mul_pow, hinv, one_pow, mul_one]
    rw [g1, if_neg (by omega), zero_add, show b + 1 - i + a = a + (b + 1) - i by omega]; ring
  have f2 : ∀ i ∈ Finset.range a, hp (a - (i + 1)) *
      C ((if i + 1 = 0 then 1 else 0) + -al * (1 - (q * t) ^ (i + 1))) * ep K (i + 1 + (b + 1)) =
      - (C (al * (1 - (q⁻¹ * t⁻¹) ^ (b + 1) * (q * t) ^ (b + 1 + 1 + i))) * ep K (b + 1 + 1 + i) *
        hp (a + (b + 1) - (b + 1 + 1 + i))) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have g1 : (q⁻¹ * t⁻¹) ^ (b + 1) * (q * t) ^ (b + 1 + 1 + i) = (q * t) ^ (i + 1) := by
      rw [show b + 1 + 1 + i = (b + 1) + (i + 1) by ring, pow_add (q * t) (b + 1) (i + 1), ← mul_assoc, ← mul_pow, hinv,
        one_pow, one_mul]
    rw [g1, if_neg (Nat.succ_ne_zero i), zero_add, show a + (b + 1) - (b + 1 + 1 + i) = a - (i + 1) by omega,
      show i + 1 + (b + 1) = b + 1 + 1 + i by ring]
    simp only [map_mul, map_neg]; ring
  have g3 : (q⁻¹ * t⁻¹) ^ (b + 1) * (q * t) ^ (b + 1) = 1 := by rw [← mul_pow, hinv, one_pow]
  rw [Finset.sum_congr rfl f1, Finset.sum_congr rfl f2, g3, Finset.sum_neg_distrib]
  simp
  ring

lemma comm_ab (F : Sym K) : ∀ a b : ℕ, Ls a (Db (b + 1) F) - Db (b + 1) (Ls a F) =
    C (-al * (q⁻¹ * t⁻¹) ^ (b + 1)) * gg (a + (b + 1)) * F := by
  have hq := q_ne
  have ht := t_ne
  induction F using MvPolynomial.induction_on with
  | C c =>
    intro a b
    have h1 : Db (b + 1) (C c) = C c * ep K (b + 1) := by rw [Db, op_C, zero_add]
    have h2 : Ls a (C c) = C c * hp a := by rw [Ls, op_C, zero_add]
    rw [h1, h2, Ls_C_mul, Db_C_mul]
    linear_combination (C c) * base_id a b
  | add F G hF hG =>
    intro a b
    rw [Db_add, Ls_add, Ls_add, Db_add]
    linear_combination hF a b + hG a b
  | mul_X F k hF =>
    intro a b
    have h1 := hF a b
    have h2 := hF (a + k + 1) b
    have h3 := hF a (b + 1 + k)
    rw [mul_comm F, Db_X_mul, Ls_X_mul, Ls_add, Db_add, Ls_X_mul, Db_X_mul, Ls_C_mul, Db_C_mul]
    have e1 : a + k + 1 + (b + 1) = a + (b + 1 + k + 1) := by ring
    rw [e1] at h2
    have e2 : aS k * (-al * (q⁻¹ * t⁻¹) ^ (b + 1)) + aM k * (-al * (q⁻¹ * t⁻¹) ^ (b + 1 + k + 1)) = 0 := by
      have : aM k * (q⁻¹ * t⁻¹) ^ (k + 1) = - aS k := by
        rw [aM, aS, mul_pow, inv_pow, inv_pow]; field_simp; ring
      rw [show b + 1 + k + 1 = (b + 1) + (k + 1) by ring, pow_add]
      linear_combination (-al * (q⁻¹ * t⁻¹) ^ (b + 1)) * this
    have e3 := congrArg (C : K →+* Sym K) e2
    rw [map_add, map_mul, map_mul (C : K →+* Sym K) (aM k), map_zero] at e3
    linear_combination (X k) * h1 + C (aS k) * h2 + C (aM k) * h3 + (gg (a + (b + 1 + k + 1)) * F) * e3

lemma ep_zero (R : Type*) [CommRing R] [Algebra ℚ R] : ep R 0 = 1 := newton_zero _
lemma ep_one (R : Type*) [CommRing R] [Algebra ℚ R] : ep R 1 = -X 0 := by rw [ep, newton]; simp [newton_zero]
lemma hp_one : hp 1 = X 0 := by rw [hp, newton]; simp [newton_zero]

lemma comm0 (F : Sym K) : Ls 0 (Db 1 F) - Db 1 (Ls 0 F) = C ((1 - q⁻¹) * (1 - t⁻¹)) * (X 0 * F) := by
  have h := comm_ab F 0 0
  have hq := q_ne
  have ht := t_ne
  have h1 : gg (0 + (0 + 1)) = C (1 - q * t) * X 0 := by
    rw [gg, zero_add, zero_add, Finset.sum_range_succ, Finset.sum_range_one, ep_zero, ep_one, Nat.sub_zero, hp_one,
      Nat.sub_self, hp, newton_zero, pow_zero, pow_one, map_sub, map_one]; ring
  have h2 : -al * (q⁻¹ * t⁻¹) ^ (0 + 1) * (1 - q * t) = (1 - q⁻¹) * (1 - t⁻¹) := by
    have h3 : (1 : K) - q⁻¹ * t⁻¹ ≠ 0 := by
      rw [← mul_inv]; exact sub_ne_zero.mpr (fun h => qt_ne_one (inv_eq_one.mp h.symm))
    have h4 : (q⁻¹ * t⁻¹) * (1 - q * t) = -(1 - q⁻¹ * t⁻¹) := by field_simp; ring
    have h5 : al * (1 - q⁻¹ * t⁻¹) = (1 - q⁻¹) * (1 - t⁻¹) := div_mul_cancel₀ _ h3
    rw [zero_add, pow_one]
    linear_combination (-al) * h4 + h5
  rw [h1] at h
  rw [show (1 : ℕ) = 0 + 1 from rfl, h, ← h2, map_mul (C : K →+* Sym K) (-al * _)]; ring

end mac

section mac2
open MvPolynomial

lemma ex_inj {c c' : ℕ × ℕ} (h : ex c = ex c') : c = c' := by
  have a := DFunLike.congr_fun h 0
  have b := DFunLike.congr_fun h 1
  rw [ex_zero, ex_zero] at a; rw [ex_one, ex_one] at b
  exact Prod.ext b a

/-- two signed sums of distinct monomials inverse to each other are a single monomial -/
lemma cells_lemma (A B : Finset (ℕ × ℕ)) (hcard : A.card = B.card + 1)
    (h : (∑ c ∈ A, q ^ c.2 * t ^ c.1 - ∑ c ∈ B, q ^ c.2 * t ^ c.1) *
      (∑ c ∈ A, q⁻¹ ^ c.2 * t⁻¹ ^ c.1 - ∑ c ∈ B, q⁻¹ ^ c.2 * t⁻¹ ^ c.1) = 1) :
    ∃ c, c ∉ B ∧ A = insert c B := by
  classical
  set U := A ∪ B with hU
  set f : ℕ × ℕ → ℚ := fun c => (if c ∈ A then 1 else 0) - (if c ∈ B then 1 else 0) with hf
  obtain ⟨N, hN⟩ : ∃ N, ∀ c ∈ U, c.1 ≤ N ∧ c.2 ≤ N :=
    ⟨U.sup (fun c => c.1 + c.2), fun c hc => by
      have := Finset.le_sup (f := fun c : ℕ × ℕ => c.1 + c.2) hc
      omega⟩
  have hsum : ∀ g : ℕ × ℕ → K, ∑ c ∈ A, g c - ∑ c ∈ B, g c = ∑ c ∈ U, algebraMap Coef K (C (f c)) * g c := by
    intro g
    have h1 : ∑ c ∈ A, g c = ∑ c ∈ U, (if c ∈ A then g c else 0) := by
      rw [← Finset.sum_filter]; congr 1; ext x; simp [hU]
    have h2 : ∑ c ∈ B, g c = ∑ c ∈ U, (if c ∈ B then g c else 0) := by
      rw [← Finset.sum_filter]; congr 1; ext x; simp [hU]
    rw [h1, h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [hf]
    split_ifs <;> simp
  rw [hsum, hsum] at h
  have hq := q_ne
  have ht := t_ne
  have h3 : (∑ c ∈ U, (C (f c) : Coef) * monomial (ex c) 1) * (∑ c ∈ U, (C (f c) : Coef) * monomial (ex (N - c.1, N - c.2)) 1)
      = monomial (ex (N, N)) 1 := by
    apply iota_inj
    rw [map_mul, map_sum, map_sum]
    simp only [map_mul, ← cell_mono]
    have h4 : ∑ c ∈ U, algebraMap Coef K (C (f c)) * (q ^ (N - c.2) * t ^ (N - c.1)) =
        (q ^ N * t ^ N) * ∑ c ∈ U, algebraMap Coef K (C (f c)) * (q⁻¹ ^ c.2 * t⁻¹ ^ c.1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => ?_
      obtain ⟨a, b⟩ := hN c hc
      have e1 : q ^ (N - c.2) = q ^ N * q⁻¹ ^ c.2 := by rw [pow_sub₀ _ hq b, inv_pow]
      have e2 : t ^ (N - c.1) = t ^ N * t⁻¹ ^ c.1 := by rw [pow_sub₀ _ ht a, inv_pow]
      rw [e1, e2]; ring
    rw [h4, mul_left_comm, h, mul_one]
  have mm : ∀ a b : Fin 2 →₀ ℕ, (monomial (a + b) (1 : ℚ) : Coef) = monomial a 1 * monomial b 1 := fun a b => by
    rw [monomial_mul, one_mul]
  have h5 := congrArg (coeff (ex (N, N))) h3
  rw [Finset.sum_mul_sum, coeff_sum, coeff_monomial, if_pos rfl] at h5
  have h6 : ∀ c ∈ U, coeff (ex (N, N)) (∑ c' ∈ U, (C (f c) : Coef) * monomial (ex c) 1 *
      ((C (f c') : Coef) * monomial (ex (N - c'.1, N - c'.2)) 1)) = f c * f c := by
    intro c hc
    rw [coeff_sum, Finset.sum_eq_single c]
    · have : (C (f c) : Coef) * monomial (ex c) 1 * ((C (f c) : Coef) * monomial (ex (N - c.1, N - c.2)) 1) =
          C (f c * f c) * monomial (ex c + ex (N - c.1, N - c.2)) 1 := by
        rw [mm, map_mul (C : ℚ →+* Coef)]; ring
      rw [this, coeff_C_mul, coeff_monomial, if_pos, mul_one]
      obtain ⟨a, b⟩ := hN c hc
      ext i
      fin_cases i
      · change (ex c + _) 0 = ex (N, N) 0
        rw [Finsupp.add_apply, ex_zero, ex_zero, ex_zero]; dsimp only; omega
      · change (ex c + _) 1 = ex (N, N) 1
        rw [Finsupp.add_apply, ex_one, ex_one, ex_one]; dsimp only; omega
    · intro c' hc' hne
      have : (C (f c) : Coef) * monomial (ex c) 1 * ((C (f c') : Coef) * monomial (ex (N - c'.1, N - c'.2)) 1) =
          C (f c * f c') * monomial (ex c + ex (N - c'.1, N - c'.2)) 1 := by
        rw [mm, map_mul (C : ℚ →+* Coef)]; ring
      rw [this, coeff_C_mul, coeff_monomial, if_neg, mul_zero]
      intro hh
      apply hne
      obtain ⟨a, b⟩ := hN c hc
      obtain ⟨a', b'⟩ := hN c' hc'
      have x := DFunLike.congr_fun hh 0
      have y := DFunLike.congr_fun hh 1
      rw [Finsupp.add_apply, ex_zero, ex_zero, ex_zero] at x
      rw [Finsupp.add_apply, ex_one, ex_one, ex_one] at y
      dsimp only at x y
      exact Prod.ext (by omega) (by omega)
    · intro h; exact absurd hc h
  rw [Finset.sum_congr rfl h6] at h5
  have h7 : ∑ c ∈ U, f c = 1 := by
    simp only [hf, Finset.sum_sub_distrib, Finset.sum_ite_mem]
    have e1 : U ∩ A = A := by ext x; simp [hU]
    have e2 : U ∩ B = B := by ext x; simp [hU]
    rw [e1, e2]; simp [hcard]
  have h8 : ∑ c ∈ U, (f c * f c - f c) = 0 := by rw [Finset.sum_sub_distrib, h5, h7, sub_self]
  have h9 := (Finset.sum_eq_zero_iff_of_nonneg (fun c _ => by
    simp only [hf]; split_ifs <;> norm_num)).mp h8
  have hBA : B ⊆ A := by
    intro c hc
    by_contra hcA
    have := h9 c (Finset.mem_union_right _ hc)
    simp only [hf, if_neg hcA, if_pos hc] at this
    norm_num at this
  have h10 : (A \ B).card = 1 := by rw [Finset.card_sdiff_of_subset hBA]; omega
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h10
  refine ⟨c, ?_, ?_⟩
  · have : c ∈ A \ B := by rw [hc]; exact Finset.mem_singleton_self c
    exact (Finset.mem_sdiff.mp this).2
  · rw [← Finset.sdiff_union_of_subset hBA, hc]; rfl

noncomputable def Tp (F : Sym K) : Sym K := C (1 / ((1 - q) * (1 - t))) * (X 0 * F + Db 1 F)

lemma cc_ep (n : ℕ) : constantCoeff (ep K (n + 1)) = 0 := by
  have h := newton_map (constantCoeff : Sym K →+* K) (fun j => -X j) (n + 1)
  rw [ep, h]
  simp only [map_neg, constantCoeff_X, neg_zero]
  exact newton_nul n

lemma cc_Db (F : Sym K) : constantCoeff (Db 1 F) = 0 := by
  rw [Db, op, sumg, Polynomial.sum_def, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul, cc_ep, mul_zero]

lemma cc_Tp (F : Sym K) : constantCoeff (Tp F) = 0 := by
  rw [Tp, map_mul, map_add, cc_Db, map_mul, constantCoeff_X]; ring

lemma elem_one : elem K 1 = X 0 := by
  have := elem_ep K 1
  rw [ep_one] at this
  linear_combination -this

lemma cc_iter (n : ℕ) : constantCoeff (Tp^[n] (X 0 : Sym K)) = 0 := by
  rcases n with _ | n
  · simp
  · rw [Function.iterate_succ_apply']; exact cc_Tp _

lemma lin_ext (H : Module.Basis YoungDiagram K (Sym K)) (T1 T2 : Sym K →ₗ[K] Sym K) (F : Sym K)
    (h : ∀ μ, H.repr F μ ≠ 0 → T1 (H μ) = T2 (H μ)) : T1 F = T2 F := by
  have h1 := H.linearCombination_repr F
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at h1
  have h2 := congrArg T1 h1
  have h3 := congrArg T2 h1
  rw [map_sum] at h2 h3
  rw [← h2, ← h3]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [map_smul, map_smul, h μ (Finsupp.mem_support_iff.mp hμ)]

variable (H : Module.Basis YoungDiagram K (Sym K))

lemma repr_eigen (T : Sym K →ₗ[K] Sym K) (c : YoungDiagram → K) (hT : ∀ μ, T (H μ) = c μ • H μ) (F : Sym K)
    (ν : YoungDiagram) : H.repr (T F) ν = c ν * H.repr F ν := by
  classical
  have h : (H.coord ν).comp T = c ν • H.coord ν := by
    apply H.ext
    intro μ
    rw [LinearMap.comp_apply, hT, map_smul, LinearMap.smul_apply, Module.Basis.coord_apply, H.repr_self,
      Finsupp.single_apply, smul_eq_mul, smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp
  have := LinearMap.congr_fun h F
  simpa [Module.Basis.coord_apply] using this

lemma diag_H (c : YoungDiagram → K) (μ : YoungDiagram) : diag H c (H μ) = c μ • H μ := by
  rw [diag, H.constr_basis]

lemma repr_diag (c : YoungDiagram → K) (F : Sym K) (ν : YoungDiagram) :
    H.repr (diag H c F) ν = c ν * H.repr F ν := repr_eigen H _ c (diag_H H c) F ν

variable {H} (hM : IsMacdonald H)
include hM

lemma repr_homog (F : Sym K) (d : ℕ) (hF : IsWeightedHomogeneous (fun k : ℕ => k + 1) F d) (ν : YoungDiagram)
    (hν : ν.card ≠ d) : H.repr F ν = 0 := by
  have h := repr_eigen H (weightedHomogeneousComponent (fun k : ℕ => k + 1) d)
    (fun μ => if μ.card = d then 1 else 0) (fun μ => by
      split_ifs with h
      · rw [one_smul]; exact (h ▸ (hM μ).1).weightedHomogeneousComponent_same
      · rw [zero_smul]; exact (hM μ).1.weightedHomogeneousComponent_ne d (fun h' => h (by first | exact h' | exact h'.symm))) F ν
  rw [hF.weightedHomogeneousComponent_same, if_neg hν, zero_mul] at h
  exact h

lemma repr_const (F : Sym K) (hF : constantCoeff F = 0) (ν : YoungDiagram) (hν : ν.card = 0) : H.repr F ν = 0 := by
  have h := repr_eigen H (weightedHomogeneousComponent (fun k : ℕ => k + 1) 0)
    (fun μ => if μ.card = 0 then 1 else 0) (fun μ => by
      split_ifs with h
      · rw [one_smul]; exact (h ▸ (hM μ).1).weightedHomogeneousComponent_same
      · rw [zero_smul]; exact (hM μ).1.weightedHomogeneousComponent_ne 0 (fun h' => h (by first | exact h' | exact h'.symm))) F ν
  rw [weightedHomogeneousComponent_zero _ (fun i => Nat.succ_ne_zero i), ← constantCoeff_eq, hF, if_pos hν, one_mul] at h
  simpa using h.symm

lemma eig_D (μ : YoungDiagram) : opL aM (fun i => ep K (i + 0)) (H μ) = (1 - (1 - q) * (1 - t) * B q t μ) • H μ := by
  have h := (hM μ).2.1
  rw [D0_eq, C_mul'] at h; exact h

lemma eig_S (μ : YoungDiagram) :
    opL aS (fun i => hp (i + 0)) (H μ) = (1 - (1 - q⁻¹) * (1 - t⁻¹) * B q⁻¹ t⁻¹ μ) • H μ := by
  have h := (hM μ).2.2.1
  rw [D0star_eq, C_mul'] at h; exact h

/-- coefficients of `D_1 H_μ` and the Pieri rule for `p_1` -/
lemma pieri (μ ν : YoungDiagram) :
    H.repr (Db 1 (H μ)) ν = -(B q t ν - B q t μ) * H.repr (X 0 * H μ) ν ∧
    (H.repr (X 0 * H μ) ν ≠ 0 → ∃ c, c ∉ μ.cells ∧ ν.cells = insert c μ.cells) := by
  have hq1 : (1 : K) - q ≠ 0 := sub_ne_zero.mpr (Ne.symm q_ne_one)
  have ht1 : (1 : K) - t ≠ 0 := sub_ne_zero.mpr (Ne.symm t_ne_one)
  have hq2 : (1 : K) - q⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => q_ne_one (inv_eq_one.mp h.symm))
  have ht2 : (1 : K) - t⁻¹ ≠ 0 := sub_ne_zero.mpr (fun h => t_ne_one (inv_eq_one.mp h.symm))
  set c := H.repr (X 0 * H μ) ν with hc
  set d := H.repr (Db 1 (H μ)) ν with hd
  have e1 := repr_eigen H _ _ (eig_D hM) (X 0 * H μ) ν
  have e2 : opL aM (fun i => ep K (i + 0)) (X 0 * H μ) =
      (1 - (1 - q) * (1 - t) * B q t μ) • (X 0 * H μ) + ((1 - q) * (1 - t)) • Db 1 (H μ) := by
    have h1 : opL aM (fun i => ep K (i + 0)) (X 0 * H μ) = Db 0 (X 0 * H μ) := rfl
    have h2 : Db 0 (H μ) = (1 - (1 - q) * (1 - t) * B q t μ) • H μ := eig_D hM μ
    rw [h1, Db_X_mul, h2, aM, mul_smul_comm, C_mul']; simp
  rw [e2, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    smul_eq_mul, ← hc, ← hd] at e1
  have hd' : d = -(B q t ν - B q t μ) * c := by
    apply mul_left_cancel₀ (mul_ne_zero hq1 ht1)
    linear_combination e1
  refine ⟨hd', fun hne => ?_⟩
  have e3 := repr_eigen H _ _ (eig_S hM) (Db 1 (H μ)) ν
  have e4 : opL aS (fun i => hp (i + 0)) (Db 1 (H μ)) =
      (1 - (1 - q⁻¹) * (1 - t⁻¹) * B q⁻¹ t⁻¹ μ) • Db 1 (H μ) + ((1 - q⁻¹) * (1 - t⁻¹)) • (X 0 * H μ) := by
    have h1 : opL aS (fun i => hp (i + 0)) (Db 1 (H μ)) = Ls 0 (Db 1 (H μ)) := rfl
    have h2 : Ls 0 (H μ) = (1 - (1 - q⁻¹) * (1 - t⁻¹) * B q⁻¹ t⁻¹ μ) • H μ := eig_S hM μ
    have h3 := comm0 (H μ)
    rw [h2, ← C_mul', Db_C_mul, C_mul', C_mul'] at h3
    rw [h1, ← h3]; abel
  rw [e4, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul,
    smul_eq_mul, ← hc, ← hd] at e3
  have hxy : (B q t ν - B q t μ) * (B q⁻¹ t⁻¹ ν - B q⁻¹ t⁻¹ μ) = 1 := by
    apply mul_right_cancel₀ hne
    apply mul_left_cancel₀ (mul_ne_zero hq2 ht2)
    rw [hd'] at e3
    linear_combination -e3
  refine cells_lemma ν.cells μ.cells ?_ hxy
  by_contra hcard
  apply hne
  refine repr_homog hM _ (1 + μ.card) ?_ ν (fun h => hcard (by rw [YoungDiagram.card, YoungDiagram.card] at h; omega))
  have h1 : IsWeightedHomogeneous (fun k : ℕ => k + 1) (X 0 : Sym K) 1 := isWeightedHomogeneous_X K _ 0
  exact h1.mul (hM μ).1

omit hM in
lemma PiCoef_ne (μ : YoungDiagram) : PiCoef μ ≠ 0 := by
  rw [PiCoef, Finset.prod_ne_zero_iff]
  intro c hc
  exact sub_ne_zero.mpr (Ne.symm (cell_ne_one c (Finset.ne_of_mem_erase hc)))

omit hM in
lemma corner_mem (μ : YoungDiagram) (h : μ.card ≠ 0) : (0, 0) ∈ μ.cells := by
  obtain ⟨⟨i, j⟩, hc⟩ := Finset.card_ne_zero.mp h
  exact (YoungDiagram.mem_cells _).mpr (μ.up_left_mem (Nat.zero_le i) (Nat.zero_le j) ((YoungDiagram.mem_cells _).mp hc))

lemma diag_step (μ : YoungDiagram) (hμ : μ.card ≠ 0) :
    diag H PiCoef (X 0 * H μ) = PiCoef μ • (X 0 * H μ + Db 1 (H μ)) := by
  apply H.repr.injective
  ext ν
  obtain ⟨h1, h2⟩ := pieri hM μ ν
  rw [repr_diag, map_smul, map_add, Finsupp.smul_apply, Finsupp.add_apply, h1, smul_eq_mul]
  by_cases hc : H.repr (X 0 * H μ) ν = 0
  · rw [hc]; ring
  · obtain ⟨c, hcμ, hν⟩ := h2 hc
    have hz := corner_mem μ hμ
    have hc0 : (0, 0) ≠ c := fun h => hcμ (h ▸ hz)
    have e1 : B q t ν = q ^ c.2 * t ^ c.1 + B q t μ := by rw [B, B, hν, Finset.sum_insert hcμ]
    have e2 : PiCoef ν = (1 - q ^ c.2 * t ^ c.1) * PiCoef μ := by
      rw [PiCoef, PiCoef, hν, Finset.erase_insert_of_ne (Ne.symm hc0),
        Finset.prod_insert (fun h => hcμ (Finset.mem_of_mem_erase h))]
    rw [e1, e2]; ring

lemma theta_step (F : Sym K) (hF : constantCoeff F = 0) :
    diag H PiCoef (X 0 * diag H (fun μ => (PiCoef μ)⁻¹) F) = X 0 * F + Db 1 F := by
  have h := lin_ext H ((diag H PiCoef).comp ((LinearMap.mulLeft K (X 0)).comp (diag H (fun μ => (PiCoef μ)⁻¹))))
    (LinearMap.mulLeft K (X 0) + opL aM (fun i => ep K (i + 1))) F (fun μ hμ => by
      have hμ' : μ.card ≠ 0 := fun h => hμ (repr_const hM F hF μ h)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulLeft_apply, diag_H, mul_smul_comm, map_smul, diag_step hM μ hμ', smul_smul,
        inv_mul_cancel₀ (PiCoef_ne μ), one_smul]
      rfl)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.mulLeft_apply,
    LinearMap.mulLeft_apply] at h
  exact h

lemma theta_iter (n : ℕ) : Theta H (elem K 1 ^ n) (elem K 1) = Tp^[n] (X 0) := by
  rw [Theta, elem_one, constantCoeff_X, map_zero, sub_zero, mul_zero, map_zero, add_zero, map_pow]
  have hp1 : plethM (X 0) = C (1 / ((1 - q) * (1 - t))) * X 0 := by
    rw [plethM, aeval_X]; simp
  rw [hp1]
  set P1 := diag H (fun μ => (PiCoef μ)⁻¹) with hP1
  have hinv : ∀ Y : Sym K, P1 (diag H PiCoef Y) = Y := by
    intro Y
    apply H.repr.injective
    ext ν
    rw [hP1, repr_diag, repr_diag, ← mul_assoc, inv_mul_cancel₀ (PiCoef_ne ν), one_mul]
  have hinv' : ∀ Y : Sym K, diag H PiCoef (P1 Y) = Y := by
    intro Y
    apply H.repr.injective
    ext ν
    rw [hP1, repr_diag, repr_diag, ← mul_assoc, mul_inv_cancel₀ (PiCoef_ne ν), one_mul]
  induction n with
  | zero => rw [pow_zero, one_mul, hinv']; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih, pow_succ', mul_assoc]
    have h2 : ∀ Z : Sym K, diag H PiCoef (C (1 / ((1 - q) * (1 - t))) * X 0 * Z) =
        C (1 / ((1 - q) * (1 - t))) * diag H PiCoef (X 0 * Z) := by
      intro Z
      rw [mul_assoc, C_mul', map_smul, C_mul']
    have h1 := theta_step hM (diag H PiCoef ((C (1 / ((1 - q) * (1 - t))) * X 0) ^ n * P1 (X 0))) (by rw [ih]; exact cc_iter n)
    rw [← hP1, hinv] at h1
    rw [Tp, ← h1, h2]

end mac2

section lift
open MvPolynomial

noncomputable def Nj (j : ℕ) : Coef := (∑ i ∈ Finset.range (j + 1), X 0 ^ i) * ∑ i ∈ Finset.range (j + 1), X 1 ^ i

lemma Nj_eq (j : ℕ) : aM j = algebraMap Coef K (Nj j) * ((1 - q) * (1 - t)) := by
  have h1 := geom_sum_mul q (j + 1)
  have h2 := geom_sum_mul t (j + 1)
  have e1 : algebraMap Coef K (Nj j) = (∑ i ∈ Finset.range (j + 1), q ^ i) * ∑ i ∈ Finset.range (j + 1), t ^ i := by
    rw [Nj, map_mul, map_sum, map_sum]; simp only [map_pow]; rfl
  rw [e1, aM]
  linear_combination (1 - t ^ (j + 1)) * h1 + ((∑ i ∈ Finset.range (j + 1), q ^ i) * (1 - q)) * h2

lemma atOne_q : atOne (X 0) = Polynomial.X := by simp [atOne]
lemma atOne_t : atOne (X 1) = 1 := by simp [atOne]

lemma atOne_Nj (j : ℕ) : atOne (Nj j) = ((j : Polynomial ℚ) + 1) * ∑ i ∈ Finset.range (j + 1), Polynomial.X ^ i := by
  rw [Nj, map_mul, map_sum, map_sum]
  simp only [map_pow, atOne_q, atOne_t, one_pow]
  simp; ring

lemma lift_ex (G : Sym Coef) : ∀ b : ℕ, ∃ G' : Sym Coef,
    C ((1 - q) * (1 - t)) * map (algebraMap Coef K) G' =
      Db b (map (algebraMap Coef K) G) - ep K b * map (algebraMap Coef K) G ∧
    map atOne G' = Dn (Polynomial.X : Polynomial ℚ) b (map atOne G) := by
  induction G using MvPolynomial.induction_on with
  | C c =>
    intro b
    refine ⟨0, ?_, ?_⟩
    · rw [map_C, Db, op_C, map_zero, zero_add]; ring
    · rw [map_C, Dn_C, map_zero]
  | add F G hF hG =>
    intro b
    obtain ⟨F', h1, h2⟩ := hF b
    obtain ⟨G', h3, h4⟩ := hG b
    refine ⟨F' + G', ?_, ?_⟩
    · rw [map_add, map_add, Db_add]; linear_combination h1 + h3
    · rw [map_add, map_add, map_add, h2, h4]
  | mul_X F j hF =>
    intro b
    obtain ⟨F', h1, h2⟩ := hF b
    obtain ⟨G', h3, h4⟩ := hF (b + j + 1)
    refine ⟨X j * F' + C (Nj j) * (C ((1 - X 0) * (1 - X 1)) * G' + ep Coef (b + j + 1) * F), ?_, ?_⟩
    · have e1 : algebraMap Coef K ((1 - X 0) * (1 - X 1)) = (1 - q) * (1 - t) := by
        rw [map_mul, map_sub, map_sub, map_one]; rfl
      have m1 : map (algebraMap Coef K) (X j * F' + C (Nj j) * (C ((1 - X 0) * (1 - X 1)) * G' + ep Coef (b + j + 1) * F)) =
          X j * map (algebraMap Coef K) F' + C (algebraMap Coef K (Nj j)) * (C ((1 - q) * (1 - t)) *
            map (algebraMap Coef K) G' + ep K (b + j + 1) * map (algebraMap Coef K) F) := by
        have hz : ∀ z : Coef, map (algebraMap Coef K) (X j * F' + C (Nj j) * (C z * G' + ep Coef (b + j + 1) * F)) =
            X j * map (algebraMap Coef K) F' + C (algebraMap Coef K (Nj j)) * (C (algebraMap Coef K z) *
              map (algebraMap Coef K) G' + ep K (b + j + 1) * map (algebraMap Coef K) F) := by
          intro z
          rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul, map_X, map_C, map_C, ep_map]
        rw [hz, e1]
      have m2 : map (algebraMap Coef K) (F * X j) = X j * map (algebraMap Coef K) F := by
        rw [map_mul, map_X, mul_comm]
      have e2 : (C (algebraMap Coef K (Nj j) * ((1 - q) * (1 - t))) : Sym K) =
          C (algebraMap Coef K (Nj j)) * C ((1 - q) * (1 - t)) := map_mul _ _ _
      rw [m1, m2, Db_X_mul, Nj_eq]
      linear_combination (X j) * h1 + (C (algebraMap Coef K (Nj j)) * C ((1 - q) * (1 - t))) * h3 -
        (Db (b + j + 1) (map (algebraMap Coef K) F)) * e2
    · have e1 : atOne ((1 - X 0) * (1 - X 1)) = 0 := by
        rw [map_mul, map_sub, map_sub, map_one, atOne_t, sub_self, mul_zero]
      have m1 : map atOne (X j * F' + C (Nj j) * (C ((1 - X 0) * (1 - X 1)) * G' + ep Coef (b + j + 1) * F)) =
          X j * map atOne F' + C (atOne (Nj j)) * (ep (Polynomial ℚ) (b + j + 1) * map atOne F) := by
        have hz : ∀ z : Coef, map atOne (X j * F' + C (Nj j) * (C z * G' + ep Coef (b + j + 1) * F)) =
            X j * map atOne F' + C (atOne (Nj j)) * (C (atOne z) *
              map atOne G' + ep (Polynomial ℚ) (b + j + 1) * map atOne F) := by
          intro z
          rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul, map_X, map_C, map_C, ep_map]
        rw [hz, e1, map_zero, zero_mul, zero_add]
      have m2 : map atOne (F * X j) = X j * map atOne F := by
        rw [map_mul, map_X, mul_comm]
      rw [m1, m2, Derivation.leibniz, smul_eq_mul, smul_eq_mul, Dn_X, atOne_Nj, h2]
      ring

lemma lift_iter (n : ℕ) : ∃ G : Sym Coef, map (algebraMap Coef K) G = Tp^[n] (X 0) ∧
    map atOne G = (Dn (Polynomial.X : Polynomial ℚ) 1)^[n] (X 0) := by
  induction n with
  | zero => exact ⟨X 0, map_X _ _, map_X _ _⟩
  | succ n ih =>
    obtain ⟨G, h1, h2⟩ := ih
    obtain ⟨G', h3, h4⟩ := lift_ex G 1
    refine ⟨G', ?_, ?_⟩
    · rw [Function.iterate_succ_apply', ← h1, Tp]
      have hne : (1 - q) * (1 - t) ≠ 0 :=
        mul_ne_zero (sub_ne_zero.mpr (Ne.symm q_ne_one)) (sub_ne_zero.mpr (Ne.symm t_ne_one))
      have h5 : X 0 * map (algebraMap Coef K) G + Db 1 (map (algebraMap Coef K) G) =
          C ((1 - q) * (1 - t)) * map (algebraMap Coef K) G' := by
        rw [h3, ep_one]; ring
      rw [h5, ← mul_assoc, ← map_mul, one_div_mul_cancel hne, map_one, one_mul]
    · rw [Function.iterate_succ_apply', ← h2, h4]

end lift

section fin
open MvPolynomial

abbrev Fq : Type := FractionRing (Polynomial ℚ)

lemma fq_pow (n : ℕ) : (algebraMap (Polynomial ℚ) Fq Polynomial.X) ^ (n + 1) ≠ 1 := by
  intro h
  rw [← map_pow, ← map_one (algebraMap (Polynomial ℚ) Fq)] at h
  have h1 := IsFractionRing.injective (Polynomial ℚ) Fq h
  have h2 := congrArg Polynomial.natDegree h1
  rw [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at h2
  exact Nat.succ_ne_zero n h2

/-- the tie-breaking key: larger label first, then smaller level -/
noncomputable def key {n N : ℕ} (w : Fin (n + 1) → Fin N) (v : Fin (n + 1)) : ℕ := (w v : ℕ) * (n + 1) + (n - (v : ℕ))

lemma key_lt {n N : ℕ} (w : Fin (n + 1) → Fin N) (i j : Fin (n + 1)) :
    key w j < key w i ↔ (w j < w i ∨ (w j = w i ∧ i < j)) := by
  have hi := i.isLt
  have hj := j.isLt
  unfold key
  rw [Fin.lt_def, Fin.ext_iff, Fin.lt_def]
  rcases lt_trichotomy (w j : ℕ) (w i : ℕ) with h | h | h
  · have : ((w j : ℕ) + 1) * (n + 1) ≤ (w i : ℕ) * (n + 1) := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    constructor
    · intro _; exact Or.inl h
    · intro _; omega
  · rw [h]
    constructor
    · intro hh; exact Or.inr ⟨rfl, by omega⟩
    · rintro (hh | ⟨_, hh⟩)
      · exact absurd hh (lt_irrefl _)
      · omega
  · have : ((w i : ℕ) + 1) * (n + 1) ≤ (w j : ℕ) * (n + 1) := Nat.mul_le_mul_right _ h
    rw [add_mul, one_mul] at this
    constructor
    · intro hh; omega
    · rintro (hh | ⟨hh, _⟩) <;> omega

lemma key_inj {n N : ℕ} (w : Fin (n + 1) → Fin N) : Function.Injective (key w) := by
  intro i j h
  by_contra hne
  have h1 := (not_congr (key_lt w i j)).mp (by rw [h]; exact lt_irrefl _)
  have h2 := (not_congr (key_lt w j i)).mp (by rw [h]; exact lt_irrefl _)
  push Not at h1 h2
  have h3 : w j = w i := le_antisymm h2.1 h1.1
  exact hne (le_antisymm (h2.2 h3.symm) (h1.2 h3))

lemma treeSum_eq (n N : ℕ) : treeSum n N = ∑ w : Fin (n + 1) → Fin N,
    C (Tr (Polynomial.X : Polynomial ℚ) (fun i j => (i < j ∧ w i < w j) ∨ (j < i ∧ w j < w i)) (key w) Finset.univ 0) *
      ∏ v, X (w v) := by
  classical
  rw [treeSum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Tr, map_sum, Finset.sum_mul]
  refine Finset.sum_congr ?_ fun p hp => ?_
  · ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨h0, h1, h2, h3⟩
      exact ⟨h0, fun v hv => absurd (Finset.mem_univ v) hv, h1, fun v _ hv => ⟨Finset.mem_univ _, h3 v hv⟩,
        fun v _ => h2 v⟩
    · rintro ⟨h0, _, h1, h2, h3⟩
      exact ⟨h0, h1, fun v => h3 v (Finset.mem_univ v), fun v hv => (h2 v (Finset.mem_univ v) hv).2⟩
  · congr 3
    rw [inv, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext ⟨i, j⟩
    refine Iff.trans Finset.mem_filter (Iff.trans ?_ (mem_kset _ _ _ _ _ _).symm)
    constructor
    · rintro ⟨_, a, _, c, d, e⟩
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, a, c, d, (key_lt w i j).mpr e⟩
    · rintro ⟨_, a, ⟨k, hk, hkj⟩, d, e⟩
      refine ⟨Finset.mem_univ _, a, ?_, ⟨k, hk, hkj⟩, d, (key_lt w i j).mp e⟩
      dsimp only at hkj a ⊢
      rintro rfl
      rw [iter_fix (Finset.mem_filter.mp hp).2.2.1] at hkj
      exact a hkj.symm

lemma map_inVars (N : ℕ) (F : Sym (Polynomial ℚ)) : map (algebraMap (Polynomial ℚ) Fq) (inVars N F) =
    aeval (fun j => ∑ b : Fin N, (X b : MvPolynomial (Fin N) Fq) ^ (j + 1)) (map (algebraMap (Polynomial ℚ) Fq) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [inVars, aeval_C, map_C, aeval_C]; exact map_C _ _
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, map_mul, map_mul, map_mul, hp, map_X, aeval_X, inVars, aeval_X, map_sum]
    simp only [map_pow, map_X]

lemma map_iter (n : ℕ) : map (algebraMap (Polynomial ℚ) Fq) ((Dn (Polynomial.X : Polynomial ℚ) 1)^[n] (X 0)) =
    (Dn (algebraMap (Polynomial ℚ) Fq Polynomial.X) 1)^[n] (X 0) := by
  induction n with
  | zero => exact map_X _ _
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Dn_map, ih]

lemma Tr_map {V R S : Type*} [Fintype V] [DecidableEq V] [CommRing R] [CommRing S] (f : R →+* S) (q : R)
    (adj : V → V → Prop) (φ : V → ℕ) (T : Finset V) (r : V) : f (Tr q adj φ T r) = Tr (f q) adj φ T r := by
  rw [Tr, Tr, map_sum]
  exact Finset.sum_congr rfl fun p _ => map_pow _ _ _

lemma solution' : ∀ H : Module.Basis YoungDiagram K (Sym K), IsMacdonald H → ∀ n : ℕ,
    ∃ G : Sym Coef, map (algebraMap Coef K) G = Theta H (elem K 1 ^ n) (elem K 1) ∧
      ∀ N : ℕ, inVars N (map atOne G) = treeSum n N := by
  intro H hM n
  obtain ⟨G, h1, h2⟩ := lift_iter n
  refine ⟨G, by rw [h1, theta_iter hM], fun N => ?_⟩
  rcases N with _ | N
  · have h3 : constantCoeff (map atOne G) = 0 := by
      have h4 := congrArg constantCoeff h1
      rw [cc_iter, constantCoeff_map, ← map_zero (algebraMap Coef K)] at h4
      rw [constantCoeff_map, iota_inj h4, map_zero]
    have h5 : ∀ F : Sym (Polynomial ℚ), inVars 0 F = C (constantCoeff F) := by
      intro F
      induction F using MvPolynomial.induction_on with
      | C a => rw [inVars, aeval_C, constantCoeff_C]; rfl
      | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
      | mul_X p j hp => rw [map_mul, map_mul, constantCoeff_X, inVars, aeval_X]; simp
    rw [h5, h3, map_zero, treeSum]
    exact (Finset.sum_eq_zero fun w _ => (w 0).elim0).symm
  · rw [h2]
    apply map_injective _ (IsFractionRing.injective (Polynomial ℚ) Fq)
    rw [map_inVars, map_iter, treeSum_eq, map_sum]
    have h3 := trees_eq (V := Fin (n + 1)) (S := MvPolynomial (Fin (N + 1)) Fq) (N := N + 1)
      (algebraMap (Polynomial ℚ) Fq Polynomial.X) fq_pow (fun b => X b) 0 0 key key_inj
    rw [Fintype.card_fin, Nat.add_sub_cancel] at h3
    rw [← h3]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, map_C, Tr_map, map_prod]
    have h6 := Tr_map (C : Fq →+* MvPolynomial (Fin (N + 1)) Fq) (algebraMap (Polynomial ℚ) Fq Polynomial.X)
      (fun i j => (i < j ∧ w i < w j) ∨ (j < i ∧ w j < w i)) (key w) Finset.univ 0
    rw [h6]
    congr 1
    exact Finset.prod_congr rfl fun v _ => (map_X _ _).symm

end fin

end TT

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706_c2.main := by
  exact TT.solution'
