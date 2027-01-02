import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R2
import Mathlib

/-!
Constructs a finite family of representatives `R : Fin (Erdos1160.g n) → FiniteGrp.{0}`
covering every isomorphism class of finite groups of order `n` in universe `0`.

The quotient of `{G : FiniteGrp.{0} | Nat.card G = n}` by categorical isomorphism is finite
because every group of order `n` embeds injectively into the finite type of binary operations
`Fin n → Fin n → Fin n` via a bijection `G ≃ Fin n`. Indexing that finite quotient by
`Fin (Erdos1160.g n)` and picking a representative from each class yields `R`.
-/

open CategoryTheory

private def mulEquivToIso {X Y : FiniteGrp.{0}} (e : X ≃* Y) : X ≅ Y where
  hom := ConcreteCategory.ofHom (C := FiniteGrp.{0}) e.toMonoidHom
  inv := ConcreteCategory.ofHom (C := FiniteGrp.{0}) e.symm.toMonoidHom
  hom_inv_id := by
    apply ConcreteCategory.hom_ext
    intro x
    change e.symm (e x) = x
    exact e.symm_apply_apply x
  inv_hom_id := by
    apply ConcreteCategory.hom_ext
    intro y
    change e (e.symm y) = y
    exact e.apply_symm_apply y

private def isoToMulEquiv {X Y : FiniteGrp.{0}} (i : X ≅ Y) : X ≃* Y where
  toFun := ConcreteCategory.hom i.hom
  invFun := ConcreteCategory.hom i.inv
  left_inv x := by
    have h := ConcreteCategory.congr_hom i.hom_inv_id x
    exact h
  right_inv y := by
    have h := ConcreteCategory.congr_hom i.inv_hom_id y
    exact h
  map_mul' x y := (ConcreteCategory.hom i.hom).map_mul x y

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H1_R2.H2 := by
  intro n
  classical
  let s : Setoid FiniteGrp.{0} := CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}
  let S : Set (Quotient s) := Quotient.mk s '' {G : FiniteGrp.{0} | Nat.card G = n}
  let rep : ↥S → FiniteGrp.{0} := fun q => Classical.choose q.2
  have hcard : ∀ q : ↥S, Nat.card (rep q) = n := fun q => (Classical.choose_spec q.2).1
  have hmk : ∀ q : ↥S, Quotient.mk s (rep q) = q.1 := fun q => (Classical.choose_spec q.2).2
  let eqv : ∀ q : ↥S, rep q ≃ Fin n := fun q => Finite.equivFinOfCardEq (hcard q)
  let code : ↥S → (Fin n → Fin n → Fin n) :=
    fun q a b => eqv q ((eqv q).symm a * (eqv q).symm b)
  have hcode_inj : Function.Injective code := by
    intro q1 q2 h
    have hmul : ∀ x y : rep q1,
        (eqv q2).symm (eqv q1 (x * y)) =
          (eqv q2).symm (eqv q1 x) * (eqv q2).symm (eqv q1 y) := by
      intro x y
      have heq := congrFun (congrFun h (eqv q1 x)) (eqv q1 y)
      dsimp only [code] at heq
      rw [(eqv q1).symm_apply_apply x, (eqv q1).symm_apply_apply y] at heq
      have harg := congrArg (eqv q2).symm heq
      rwa [(eqv q2).symm_apply_apply] at harg
    let φ : rep q1 ≃* rep q2 := {
      toEquiv := (eqv q1).trans (eqv q2).symm
      map_mul' := hmul
    }
    have hq : Quotient.mk s (rep q1) = Quotient.mk s (rep q2) :=
      Quotient.sound ⟨mulEquivToIso φ⟩
    exact Subtype.ext ((hmk q1).symm.trans (hq.trans (hmk q2)))
  have hfin : Finite ↥S := Finite.of_injective code hcode_inj
  have hncard : Nat.card ↥S = Erdos1160.g n := Nat.card_coe_set_eq S
  let enum : Fin (Erdos1160.g n) ≃ ↥S := (Finite.equivFinOfCardEq hncard).symm
  refine ⟨fun j => rep (enum j), fun j => hcard (enum j), ?_⟩
  intro B hB
  let qB : ↥S := ⟨Quotient.mk s B, ⟨B, hB, rfl⟩⟩
  let j : Fin (Erdos1160.g n) := enum.symm qB
  have hqeq : Quotient.mk s (rep (enum j)) = Quotient.mk s B := by
    calc
      Quotient.mk s (rep (enum j)) = (enum j).1 := hmk (enum j)
      _ = qB.1 := congrArg Subtype.val (enum.apply_symm_apply qB)
      _ = Quotient.mk s B := rfl
  obtain ⟨iso⟩ := Quotient.exact hqeq
  exact ⟨j, ⟨isoToMulEquiv iso.symm⟩⟩
