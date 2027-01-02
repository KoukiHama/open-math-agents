import OMAStatements.S_mo_243932
import Mathlib

namespace OMA.Mo243932

open Nat

variable {x y u v : ℤ} {i k n : ℕ}

def G (x : ℤ) : Lex (ℕ → ℤ) := fun n => x.bmod (n + 3)!

lemma agree : G x n = G y n ↔ ↑(n + 3)! ∣ x - y := by
  rw [G, G, Int.bmod_eq_bmod_iff_bmod_sub_eq_zero, ← Int.dvd_iff_bmod_eq_zero]

lemma down (h : i ≤ k) (e : G x k = G y k) : G x i = G y i :=
  agree.2 <| (Int.ofNat_dvd.2 <| factorial_dvd_factorial <| by omega).trans <| agree.1 e

lemma stable (h : ∀ i < k, G x i = G y i) (hl : G x k < G y k)
    (hx : G u k = G x k) (hy : G v k = G y k) : G u < G v :=
  ⟨k, fun i hi => (down hi.le hx).trans <| (h i hi).trans (down hi.le hy).symm,
    hx.trans_lt <| hl.trans_eq hy.symm⟩

lemma nbr (x : ℤ) (k : ℕ) : ∃ a b : ℤ, G a < G x ∧ G x < G b ∧
    G a k = G x k ∧ G b k = G x k := by
  set n := x.natAbs + k with hn
  have h1 := self_le_factorial (n + 3)
  have h2 : 4 * (n + 3)! ≤ (n + 1 + 3)! := Nat.mul_le_mul_right _ (by omega)
  have h3 (y : ℤ) (h : y.natAbs ≤ x.natAbs + (n + 3)!) : G y (n + 1) = y :=
    Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  have ha : G (x - (n + 3)!) n = G x n := agree.2 (by simp)
  have hb : G (x + (n + 3)!) n = G x n := agree.2 (by simp)
  refine ⟨_, _,
    ⟨n + 1, fun i hi => down (by omega) ha, ?_⟩,
    ⟨n + 1, fun i hi => (down (by omega) hb).symm, ?_⟩,
    down (by omega) ha, down (by omega) hb⟩
  all_goals
    simp (disch := omega) only [h3]
    omega

lemma cvx (hab : G y k = G x k) (haz : G x < G u)
    (hzb : G u < G y) : G u k = G x k := by
  obtain ⟨i, he, hl⟩ := haz
  by_contra h
  exact hzb.asymm <| stable he hl (down (not_lt.1 fun c => h (he k c).symm) hab) rfl

def Z := ℤ deriving Countable, Nonempty

noncomputable instance : LinearOrder Z :=
  LinearOrder.lift' G fun (x y : ℤ) h =>
    Int.sub_eq_zero.1 <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (agree.1 (congrFun h (x - y).natAbs)) <| by
        have := self_le_factorial ((x - y).natAbs + 3)
        omega

noncomputable instance : TopologicalSpace Z := Preorder.topology Z

instance : OrderTopology Z := ⟨rfl⟩

instance : NoMinOrder Z := ⟨fun x => let ⟨a, _, h, _⟩ := nbr x 0; ⟨a, h⟩⟩

instance : NoMaxOrder Z := ⟨fun x => let ⟨_, b, _, h, _⟩ := nbr x 0; ⟨b, h⟩⟩

instance : DenselyOrdered Z := ⟨fun x _ ⟨k, he, hl⟩ =>
  let ⟨_, b, _, hb, _, hd⟩ := nbr x k; ⟨b, hb, stable he hl hd rfl⟩⟩

end OMA.Mo243932

open OMA.Mo243932 Nat in
theorem OMA.solution : type_of% @OMA.S_mo_243932.main := by
  intro t
  obtain ⟨e⟩ := Order.iso_of_countable_dense Z ℚ
  refine ⟨.trans (Y := Z) ⟨Equiv.refl ℤ, ?_, ?_⟩ e.toHomeomorph⟩
  · refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨a, rfl | rfl⟩ <;> refine isOpen_iff_forall_mem_open.2 fun x ⟨k, he, hl⟩ =>
      ⟨{y | ↑(k + 3)! ∣ y - x}, fun y hy => ?_, .basic _ ⟨x, _, by positivity, rfl⟩, by simp⟩
    exacts [stable he hl rfl (agree.2 hy), stable he hl (agree.2 hy) rfl]
  · refine continuous_generateFrom_iff.2 ?_
    rintro _ ⟨a, b, hb, rfl⟩
    refine isOpen_iff_forall_mem_open.2 fun (x : ℤ) (hx : b ∣ x - a) => ?_
    obtain ⟨l, r, hl, hr, hlx, hrx⟩ := nbr x b.natAbs
    refine ⟨Set.Ioo (α := Z) l r, fun (z : ℤ) ⟨h1, h2⟩ => ?_, isOpen_Ioo, hl, hr⟩
    show b ∣ z - a
    simpa using dvd_add ((Int.natAbs_dvd.1 (Int.ofNat_dvd.2 (dvd_factorial (by omega) (by omega)))).trans
      (agree.1 ((cvx (hrx.trans hlx.symm) h1 h2).trans hlx))) hx
