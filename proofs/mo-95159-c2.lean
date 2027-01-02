import OMAStatements.S_mo_95159_c2

open OMA.S_mo_95159_c2
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_95159_c2

private noncomputable def diag : ℕ ⥤ CommAlgCat.{0} ℝ where
  obj i := CommAlgCat.of ℝ (MvPolynomial (Fin i) ℝ)
  map {i j} f := CommAlgCat.ofHom (MvPolynomial.rename (Fin.castLE (leOfHom f)))
  map_id i := by ext x; simp
  map_comp {i j k} f g := by ext x; simp

private noncomputable def colimCocone : Cocone diag where
  pt := CommAlgCat.of ℝ (MvPolynomial ℕ ℝ)
  ι :=
    { app := fun i => CommAlgCat.ofHom (MvPolynomial.rename (Fin.val : Fin i → ℕ))
      naturality := fun {i j} f => by
        apply CommAlgCat.hom_ext
        apply MvPolynomial.algHom_ext
        intro k
        simp [diag] }

private noncomputable def colimIsColimit : IsColimit colimCocone where
  desc s :=
    CommAlgCat.ofHom
      (MvPolynomial.aeval fun n : ℕ =>
        (s.ι.app (n + 1)).hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩))
  fac s i := by
    apply CommAlgCat.hom_ext
    apply MvPolynomial.algHom_ext
    intro k
    have hw := congrArg (fun g => g.hom (MvPolynomial.X ⟨k.val, Nat.lt_succ_self k.val⟩))
      (s.w (homOfLE (Nat.succ_le_of_lt k.isLt)))
    change (s.ι.app i).hom (MvPolynomial.rename (Fin.castLE (Nat.succ_le_of_lt k.isLt))
      (MvPolynomial.X ⟨k.val, Nat.lt_succ_self k.val⟩)) =
      (s.ι.app (k.val + 1)).hom (MvPolynomial.X ⟨k.val, Nat.lt_succ_self k.val⟩) at hw
    rw [MvPolynomial.rename_X] at hw
    change MvPolynomial.aeval (fun n : ℕ =>
      (s.ι.app (n + 1)).hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩))
      (MvPolynomial.rename Fin.val (MvPolynomial.X k)) = (s.ι.app i).hom (MvPolynomial.X k)
    rw [MvPolynomial.rename_X, MvPolynomial.aeval_X, ← hw]
    rfl
  uniq s m hm := by
    apply CommAlgCat.hom_ext
    apply MvPolynomial.algHom_ext
    intro n
    have hmn := congrArg (fun g => g.hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩)) (hm (n + 1))
    change m.hom (MvPolynomial.rename Fin.val (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩)) =
      (s.ι.app (n + 1)).hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩) at hmn
    rw [MvPolynomial.rename_X] at hmn
    change m.hom (MvPolynomial.X n) = MvPolynomial.aeval (fun n : ℕ =>
      (s.ι.app (n + 1)).hom (MvPolynomial.X ⟨n, Nat.lt_succ_self n⟩)) (MvPolynomial.X n)
    rw [MvPolynomial.aeval_X]
    exact hmn

private lemma not_discrete_real : ¬ DiscreteTopology ℝ := by
  intro h
  have hopen : IsOpen ({(0 : ℝ)} : Set ℝ) := isOpen_discrete _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 rfl
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  have hzero : ε / 2 = 0 := hball hmem
  linarith

private lemma not_isRegularRing_mvPolynomial_nat : ¬ IsRegularRing (MvPolynomial ℕ ℝ) := by
  intro hreg
  have : IsNoetherianRing (MvPolynomial ℕ ℝ) := hreg.toIsNoetherian
  let f : ℕ →o Ideal (MvPolynomial ℕ ℝ) :=
    ⟨fun n => Ideal.span {p | ∃ k < n, p = MvPolynomial.X k}, fun m n hmn =>
      Ideal.span_mono fun p ⟨k, hk, hp⟩ => ⟨k, lt_of_lt_of_le hk hmn, hp⟩⟩
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr this f
  have hmem : MvPolynomial.X n ∈ f n := by
    rw [hn (n + 1) (Nat.le_succ n)]
    exact Ideal.subset_span ⟨n, Nat.lt_succ_self n, rfl⟩
  let ev : MvPolynomial ℕ ℝ →+* ℝ := MvPolynomial.eval (fun k => if k = n then (1 : ℝ) else 0)
  have hle : f n ≤ RingHom.ker ev := by
    show Ideal.span {p | ∃ k < n, p = MvPolynomial.X k} ≤ RingHom.ker ev
    rw [Ideal.span_le]
    rintro p ⟨k, hk, rfl⟩
    change ev (MvPolynomial.X k) = 0
    simp [ev, Nat.ne_of_lt hk]
  have hzero : ev (MvPolynomial.X n) = 0 := hle hmem
  simp [ev] at hzero

private def seqRel {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K)
    (x y : Σ i : ℕ, A.obj i) : Prop :=
  ∃ (k : ℕ) (hx : x.1 ≤ k) (hy : y.1 ≤ k),
    A.map (homOfLE hx) x.2 = A.map (homOfLE hy) y.2

private lemma seqRel_equiv {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) :
    Equivalence (seqRel A) where
  refl x := ⟨x.1, le_rfl, le_rfl, rfl⟩
  symm := fun ⟨k, hx, hy, h⟩ => ⟨k, hy, hx, h.symm⟩
  trans := fun {x y z} ⟨k₁, hx, hy₁, h₁⟩ ⟨k₂, hy₂, hz, h₂⟩ => by
    let k := max k₁ k₂
    refine ⟨k, le_trans hx (le_max_left _ _), le_trans hz (le_max_right _ _), ?_⟩
    have hcomp : ∀ {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (u : A.obj a),
        A.map (homOfLE (le_trans hab hbc)) u = A.map (homOfLE hbc) (A.map (homOfLE hab) u) := by
      intro a b c hab hbc u
      have : homOfLE (le_trans hab hbc) = homOfLE hab ≫ homOfLE hbc := Subsingleton.elim _ _
      rw [this, A.map_comp]; rfl
    rw [hcomp hx (le_max_left _ _), h₁, ← hcomp hy₁ (le_max_left _ _)]
    have hmid : le_trans hy₁ (le_max_left k₁ k₂) = le_trans hy₂ (le_max_right k₁ k₂) := rfl
    rw [hcomp hy₂ (le_max_right _ _), h₂, ← hcomp hz (le_max_right _ _)]

private def seqSetoid {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) :
    Setoid (Σ i : ℕ, A.obj i) :=
  ⟨seqRel A, seqRel_equiv A⟩

private def SeqColim {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) : Type :=
  Quotient (seqSetoid A)

private def seqMk {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} (i : ℕ) (a : A.obj i) :
    SeqColim A :=
  Quotient.mk (seqSetoid A) ⟨i, a⟩

private lemma seqMk_map {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} {i j : ℕ} (h : i ≤ j)
    (a : A.obj i) : seqMk j (A.map (homOfLE h) a) = seqMk i a :=
  Quotient.sound ⟨j, le_rfl, h, by rw [show homOfLE (le_rfl : j ≤ j) = 𝟙 j from Subsingleton.elim _ _, A.map_id]; rfl⟩

private lemma seqMap_comp {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K}
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (u : A.obj a) :
    A.map (homOfLE (le_trans hab hbc)) u = A.map (homOfLE hbc) (A.map (homOfLE hab) u) := by
  have : homOfLE (le_trans hab hbc) = homOfLE hab ≫ homOfLE hbc := Subsingleton.elim _ _
  rw [this, A.map_comp]; rfl

private noncomputable def seqAdd {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} :
    SeqColim A → SeqColim A → SeqColim A :=
  Quotient.lift₂ (fun x y =>
      seqMk (max x.1 y.1) (A.map (homOfLE (le_max_left _ _)) x.2 + A.map (homOfLE (le_max_right _ _)) y.2))
    (fun x₁ y₁ x₂ y₂ ⟨kx, hx₁, hx₂, hx⟩ ⟨ky, hy₁, hy₂, hy⟩ => by
      let k := max (max kx ky) (max (max x₁.1 y₁.1) (max x₂.1 y₂.1))
      refine Quotient.sound ⟨k, by dsimp only; omega, by dsimp only; omega, ?_⟩
      simp only [map_add, ← seqMap_comp]
      have h1 : A.map (homOfLE (by omega : x₁.1 ≤ k)) x₁.2 =
          A.map (homOfLE (by omega : x₂.1 ≤ k)) x₂.2 := by
        rw [seqMap_comp hx₁ (by omega : kx ≤ k), hx, ← seqMap_comp]
      have h2 : A.map (homOfLE (by omega : y₁.1 ≤ k)) y₁.2 =
          A.map (homOfLE (by omega : y₂.1 ≤ k)) y₂.2 := by
        rw [seqMap_comp hy₁ (by omega : ky ≤ k), hy, ← seqMap_comp]
      exact congrArg₂ (· + ·) h1 h2)

private noncomputable def seqMul {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} :
    SeqColim A → SeqColim A → SeqColim A :=
  Quotient.lift₂ (fun x y =>
      seqMk (max x.1 y.1) (A.map (homOfLE (le_max_left _ _)) x.2 * A.map (homOfLE (le_max_right _ _)) y.2))
    (fun x₁ y₁ x₂ y₂ ⟨kx, hx₁, hx₂, hx⟩ ⟨ky, hy₁, hy₂, hy⟩ => by
      let k := max (max kx ky) (max (max x₁.1 y₁.1) (max x₂.1 y₂.1))
      refine Quotient.sound ⟨k, by dsimp only; omega, by dsimp only; omega, ?_⟩
      simp only [map_mul, ← seqMap_comp]
      have h1 : A.map (homOfLE (by omega : x₁.1 ≤ k)) x₁.2 =
          A.map (homOfLE (by omega : x₂.1 ≤ k)) x₂.2 := by
        rw [seqMap_comp hx₁ (by omega : kx ≤ k), hx, ← seqMap_comp]
      have h2 : A.map (homOfLE (by omega : y₁.1 ≤ k)) y₁.2 =
          A.map (homOfLE (by omega : y₂.1 ≤ k)) y₂.2 := by
        rw [seqMap_comp hy₁ (by omega : ky ≤ k), hy, ← seqMap_comp]
      exact congrArg₂ (· * ·) h1 h2)

private noncomputable def seqNeg {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} :
    SeqColim A → SeqColim A :=
  Quotient.lift (fun x => seqMk x.1 (-x.2)) (fun x y ⟨k, hx, hy, h⟩ =>
    Quotient.sound ⟨k, hx, hy, by simp only [map_neg, h]⟩)

private noncomputable instance seqCommRing {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) :
    CommRing (SeqColim A) :=
  letI : Zero (SeqColim A) := ⟨seqMk 0 0⟩
  letI : One (SeqColim A) := ⟨seqMk 0 1⟩
  letI : Add (SeqColim A) := ⟨seqAdd⟩
  letI : Mul (SeqColim A) := ⟨seqMul⟩
  letI : Neg (SeqColim A) := ⟨seqNeg⟩
  { zero := seqMk 0 0
    one := seqMk 0 1
    add := seqAdd
    mul := seqMul
    neg := seqNeg
    add_assoc := fun x y z => by
      induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
      induction z using Quotient.inductionOn with | h z =>
      refine Quotient.sound ⟨max (max (max x.1 y.1) z.1) (max x.1 (max y.1 z.1)),
        le_max_left _ _, le_max_right _ _, ?_⟩
      simp only [map_add, ← seqMap_comp, add_assoc]
    zero_add := fun x => by
      induction x using Quotient.inductionOn with | h x =>
      refine Quotient.sound ⟨max 0 x.1, le_rfl, le_max_right _ _, ?_⟩
      simp [map_zero]
    add_zero := fun x => by
      induction x using Quotient.inductionOn with | h x =>
      refine Quotient.sound ⟨max x.1 0, le_rfl, le_max_left _ _, ?_⟩
      simp [map_zero]
    nsmul := nsmulRec
    zsmul := zsmulRec
    neg_add_cancel := fun x => by
      induction x using Quotient.inductionOn with | h x =>
      refine Quotient.sound ⟨max x.1 x.1, le_rfl, Nat.zero_le _, ?_⟩
      simp [map_neg, map_zero]
    add_comm := fun x y => by
      induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
      refine Quotient.sound ⟨max (max x.1 y.1) (max y.1 x.1), le_max_left _ _, le_max_right _ _, ?_⟩
      simp only [map_add, ← seqMap_comp, add_comm]
    mul_assoc := fun x y z => by
      induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
      induction z using Quotient.inductionOn with | h z =>
      refine Quotient.sound ⟨max (max (max x.1 y.1) z.1) (max x.1 (max y.1 z.1)),
        le_max_left _ _, le_max_right _ _, ?_⟩
      simp only [map_mul, ← seqMap_comp, mul_assoc]
    one_mul := fun x => by
      induction x using Quotient.inductionOn with | h x =>
      refine Quotient.sound ⟨max 0 x.1, le_rfl, le_max_right _ _, ?_⟩
      simp [map_one]
    mul_one := fun x => by
      induction x using Quotient.inductionOn with | h x =>
      refine Quotient.sound ⟨max x.1 0, le_rfl, le_max_left _ _, ?_⟩
      simp [map_one]
    left_distrib := fun x y z => by
      induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
      induction z using Quotient.inductionOn with | h z =>
      refine Quotient.sound ⟨max (max x.1 (max y.1 z.1)) (max (max x.1 y.1) (max x.1 z.1)),
        le_max_left _ _, le_max_right _ _, ?_⟩
      simp only [map_add, map_mul, ← seqMap_comp, left_distrib]
    right_distrib := fun x y z => by
      induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
      induction z using Quotient.inductionOn with | h z =>
      refine Quotient.sound ⟨max (max (max x.1 y.1) z.1) (max (max x.1 z.1) (max y.1 z.1)),
        le_max_left _ _, le_max_right _ _, ?_⟩
      simp only [map_add, map_mul, ← seqMap_comp, right_distrib]
    zero_mul := fun x => by
      induction x using Quotient.inductionOn with | h x =>
      refine Quotient.sound ⟨max 0 x.1, le_rfl, Nat.zero_le _, ?_⟩
      simp [map_zero]
    mul_zero := fun x => by
      induction x using Quotient.inductionOn with | h x =>
      refine Quotient.sound ⟨max x.1 0, le_rfl, Nat.zero_le _, ?_⟩
      simp [map_zero]
    mul_comm := fun x y => by
      induction x using Quotient.inductionOn with | h x =>
      induction y using Quotient.inductionOn with | h y =>
      refine Quotient.sound ⟨max (max x.1 y.1) (max y.1 x.1), le_max_left _ _, le_max_right _ _, ?_⟩
      simp only [map_mul, ← seqMap_comp, mul_comm] }

private noncomputable instance seqAlgebra {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) :
    Algebra K (SeqColim A) :=
  RingHom.toAlgebra
    { toFun := fun r => seqMk 0 (algebraMap K (A.obj 0) r)
      map_one' := by simp [map_one]; rfl
      map_mul' := fun r s => Quotient.sound ⟨0, le_rfl, by simp, by simp [map_mul]; rfl⟩
      map_zero' := by simp [map_zero]; rfl
      map_add' := fun r s => Quotient.sound ⟨0, le_rfl, by simp, by simp [map_add]; rfl⟩ }

private noncomputable def seqHom {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) (i : ℕ) :
    A.obj i →ₐ[K] SeqColim A where
  toFun := seqMk i
  map_one' := Quotient.sound ⟨i, le_rfl, Nat.zero_le i, by simp [map_one]⟩
  map_mul' a b := Quotient.sound ⟨i, le_rfl, by simp, by simp only [map_mul, ← seqMap_comp]⟩
  map_zero' := Quotient.sound ⟨i, le_rfl, Nat.zero_le i, by simp [map_zero]⟩
  map_add' a b := Quotient.sound ⟨i, le_rfl, by simp, by simp only [map_add, ← seqMap_comp]⟩
  commutes' r := Quotient.sound ⟨i, le_rfl, Nat.zero_le i, by
    change A.map (homOfLE le_rfl) (algebraMap K (A.obj i) r) =
      A.map (homOfLE (Nat.zero_le i)) (algebraMap K (A.obj 0) r)
    rw [show homOfLE (le_rfl : i ≤ i) = 𝟙 i from Subsingleton.elim _ _, A.map_id]
    exact ((A.map (homOfLE (Nat.zero_le i))).hom.commutes r).symm⟩

private noncomputable def directCocone {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) :
    Cocone A where
  pt := CommAlgCat.of K (SeqColim A)
  ι :=
    { app := fun i => CommAlgCat.ofHom (seqHom A i)
      naturality := fun {i j} f => by
        apply CommAlgCat.hom_ext
        ext x
        have hle := leOfHom f
        have hf : f = homOfLE hle := Subsingleton.elim _ _
        rw [hf]
        exact seqMk_map hle x }

private noncomputable def directIsColimit {K : Type} [Field K] (A : ℕ ⥤ CommAlgCat.{0} K) :
    IsColimit (directCocone A) where
  desc s :=
    let si (k : ℕ) : A.obj k →ₐ[K] s.pt := (s.ι.app k).hom
    CommAlgCat.ofHom
      { toFun := Quotient.lift (fun x => si x.1 x.2) (fun x y ⟨k, hx, hy, h⟩ => by
          have hwx := congrArg (fun g => g.hom x.2) (s.w (homOfLE hx))
          have hwy := congrArg (fun g => g.hom y.2) (s.w (homOfLE hy))
          change si k (A.map (homOfLE hx) x.2) = si x.1 x.2 at hwx
          change si k (A.map (homOfLE hy) y.2) = si y.1 y.2 at hwy
          rw [← hwx, ← hwy, h])
        map_one' := map_one (si 0)
        map_mul' := fun x y => by
          induction x using Quotient.inductionOn with | h x =>
          induction y using Quotient.inductionOn with | h y =>
          change si (max x.1 y.1) _ = si x.1 x.2 * si y.1 y.2
          rw [map_mul]
          have hwx : si (max x.1 y.1) (A.map (homOfLE (le_max_left x.1 y.1)) x.2) = si x.1 x.2 :=
            congrArg (fun g => g.hom x.2) (s.w (homOfLE (le_max_left x.1 y.1)))
          have hwy : si (max x.1 y.1) (A.map (homOfLE (le_max_right x.1 y.1)) y.2) = si y.1 y.2 :=
            congrArg (fun g => g.hom y.2) (s.w (homOfLE (le_max_right x.1 y.1)))
          exact congrArg₂ (· * ·) hwx hwy
        map_zero' := map_zero (si 0)
        map_add' := fun x y => by
          induction x using Quotient.inductionOn with | h x =>
          induction y using Quotient.inductionOn with | h y =>
          change si (max x.1 y.1) _ = si x.1 x.2 + si y.1 y.2
          rw [map_add]
          have hwx : si (max x.1 y.1) (A.map (homOfLE (le_max_left x.1 y.1)) x.2) = si x.1 x.2 :=
            congrArg (fun g => g.hom x.2) (s.w (homOfLE (le_max_left x.1 y.1)))
          have hwy : si (max x.1 y.1) (A.map (homOfLE (le_max_right x.1 y.1)) y.2) = si y.1 y.2 :=
            congrArg (fun g => g.hom y.2) (s.w (homOfLE (le_max_right x.1 y.1)))
          exact congrArg₂ (· + ·) hwx hwy
        commutes' := fun r => (si 0).commutes r }
  fac s i := by apply CommAlgCat.hom_ext; ext x; rfl
  uniq s m hm := by
    apply CommAlgCat.hom_ext
    ext x
    induction x using Quotient.inductionOn with | h x =>
    exact congrArg (fun g => g.hom x.2) (hm x.1)

private lemma colimit_surj {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} {c : Cocone A}
    (hc : IsColimit c) (x : c.pt) :
    ∃ (i : ℕ) (a : A.obj i), c.ι.app i a = x := by
  let e := hc.coconePointUniqueUpToIso (directIsColimit A)
  obtain ⟨⟨i, a⟩, ha⟩ := Quotient.exists_rep (e.hom x)
  refine ⟨i, a, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  have hw : e.hom (c.ι.app i a) = seqMk i a :=
    congrArg (fun g => g.hom a) (hc.comp_coconePointUniqueUpToIso_hom (directIsColimit A) i)
  exact hw.trans ha

private lemma colimit_eq_iff {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} {c : Cocone A}
    (hc : IsColimit c) {i : ℕ} (a b : A.obj i) :
    c.ι.app i a = c.ι.app i b ↔
      ∃ (j : ℕ) (h : i ≤ j), A.map (homOfLE h) a = A.map (homOfLE h) b := by
  let e := hc.coconePointUniqueUpToIso (directIsColimit A)
  have hwi : ∀ x : A.obj i, e.hom (c.ι.app i x) = seqMk i x := fun x =>
    congrArg (fun g => g.hom x) (hc.comp_coconePointUniqueUpToIso_hom (directIsColimit A) i)
  constructor
  · intro hab
    have h1 : seqMk i a = seqMk i b := by rw [← hwi a, ← hwi b, hab]
    obtain ⟨j, h, _, hj⟩ := Quotient.exact h1
    exact ⟨j, h, hj⟩
  · rintro ⟨j, h, hab⟩
    have hwa := congrArg (fun g => g.hom a) (c.w (homOfLE h))
    have hwb := congrArg (fun g => g.hom b) (c.w (homOfLE h))
    change c.ι.app j (A.map (homOfLE h) a) = c.ι.app i a at hwa
    change c.ι.app j (A.map (homOfLE h) b) = c.ι.app i b at hwb
    rw [← hwa, ← hwb, hab]

private lemma colimit_ι_injective {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} {c : Cocone A}
    (hc : IsColimit c) (hinj : ∀ (i j : ℕ) (f : i ⟶ j), Function.Injective (A.map f)) (i : ℕ) :
    Function.Injective (c.ι.app i) := by
  intro a b hab
  obtain ⟨j, h, hj⟩ := (colimit_eq_iff hc a b).mp hab
  exact hinj i j (homOfLE h) hj

private lemma isReduced_colimit {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} {c : Cocone A}
    (hc : IsColimit c) (hred : ∀ i : ℕ, IsReduced (A.obj i)) : IsReduced c.pt := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨n, hxn⟩ := hx
  obtain ⟨i, a, rfl⟩ := colimit_surj hc x
  have h0 : c.ι.app i (a ^ n) = c.ι.app i 0 := by
    rw [map_pow, map_zero]; exact hxn
  obtain ⟨j, h, hj⟩ := (colimit_eq_iff hc (a ^ n) 0).mp h0
  rw [map_pow, map_zero] at hj
  have hja : A.map (homOfLE h) a = 0 := (hred j).eq_zero _ ⟨n, hj⟩
  have := (colimit_eq_iff hc a 0).mpr ⟨j, h, by rw [hja, map_zero]⟩
  rwa [map_zero] at this

private lemma isDomain_colimit {K : Type} [Field K] {A : ℕ ⥤ CommAlgCat.{0} K} {c : Cocone A}
    (hc : IsColimit c) (hdom : ∀ i : ℕ, IsDomain (A.obj i)) : IsDomain c.pt := by
  have hnt : Nontrivial c.pt := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have h0 : c.ι.app 0 (0 : A.obj 0) = c.ι.app 0 1 := by
      rw [map_zero, map_one]; exact h01
    obtain ⟨j, h, hj⟩ := (colimit_eq_iff hc (0 : A.obj 0) 1).mp h0
    rw [map_zero, map_one] at hj
    exact zero_ne_one hj
  have hnz : NoZeroDivisors c.pt := by
    refine ⟨fun {x y} hxy => ?_⟩
    obtain ⟨i, a, rfl⟩ := colimit_surj hc x
    obtain ⟨k, b, rfl⟩ := colimit_surj hc y
    let m := max i k
    let a' : A.obj m := A.map (homOfLE (le_max_left i k)) a
    let b' : A.obj m := A.map (homOfLE (le_max_right i k)) b
    have ha : c.ι.app m a' = c.ι.app i a := by
      change (A.map (homOfLE (le_max_left i k)) ≫ c.ι.app m) a = c.ι.app i a
      rw [c.w]
    have hb : c.ι.app m b' = c.ι.app k b := by
      change (A.map (homOfLE (le_max_right i k)) ≫ c.ι.app m) b = c.ι.app k b
      rw [c.w]
    have h0 : c.ι.app m (a' * b') = c.ι.app m 0 := by
      rw [map_mul, map_zero, ha, hb]; exact hxy
    obtain ⟨j, h, hj⟩ := (colimit_eq_iff hc (a' * b') 0).mp h0
    rw [map_mul, map_zero] at hj
    have := hdom j
    rcases mul_eq_zero.mp hj with hja | hjb
    · left
      rw [← ha]
      have := (colimit_eq_iff hc a' 0).mpr ⟨j, h, by rw [hja, map_zero]⟩
      rwa [map_zero] at this
    · right
      rw [← hb]
      have := (colimit_eq_iff hc b' 0).mpr ⟨j, h, by rw [hjb, map_zero]⟩
      rwa [map_zero] at this
  exact NoZeroDivisors.to_isDomain c.pt

end OMA.P_mo_95159_c2

theorem OMA.solution : type_of% @OMA.S_mo_95159_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hiff := h ℝ OMA.P_mo_95159_c2.not_discrete_real OMA.P_mo_95159_c2.diag
      OMA.P_mo_95159_c2.colimCocone
      (fun i => (inferInstance : Algebra.FiniteType ℝ (MvPolynomial (Fin i) ℝ)))
      OMA.P_mo_95159_c2.colimIsColimit
    have hall : ∀ i : ℕ, IsRegularRing (OMA.P_mo_95159_c2.diag.obj i) :=
      fun i => (inferInstance : IsRegularRing (MvPolynomial (Fin i) ℝ))
    exact OMA.P_mo_95159_c2.not_isRegularRing_mvPolynomial_nat (hiff.mpr hall)
  · intro K _ A c hc
    refine ⟨OMA.P_mo_95159_c2.isReduced_colimit hc, fun hinj => ?_⟩
    refine ⟨fun hred i => ?_, OMA.P_mo_95159_c2.isReduced_colimit hc⟩
    have hι := OMA.P_mo_95159_c2.colimit_ι_injective hc hinj i
    refine ⟨fun x ⟨n, hxn⟩ => hι ?_⟩
    rw [map_zero]
    exact hred.eq_zero _ ⟨n, by rw [← map_pow, hxn, map_zero]⟩
  · intro K _ A c hc
    refine ⟨OMA.P_mo_95159_c2.isDomain_colimit hc, fun hinj => ?_⟩
    refine ⟨fun hdom i => ?_, OMA.P_mo_95159_c2.isDomain_colimit hc⟩
    have hι := OMA.P_mo_95159_c2.colimit_ι_injective hc hinj i
    have hnt : Nontrivial (A.obj i) := ⟨⟨0, 1, fun h01 => by
      have : (0 : c.pt) = 1 := by
        calc (0 : c.pt) = c.ι.app i 0 := (map_zero _).symm
          _ = c.ι.app i 1 := congrArg (c.ι.app i) h01
          _ = 1 := map_one _
      exact hdom.exists_pair_ne.elim fun x hx => hx.elim fun y hxy =>
        hxy (by calc x = x * 1 := (mul_one x).symm
          _ = x * 0 := by rw [← this]
          _ = 0 := mul_zero x
          _ = y * 0 := (mul_zero y).symm
          _ = y * 1 := by rw [this]
          _ = y := mul_one y)⟩⟩
    have hnz : NoZeroDivisors (A.obj i) := ⟨fun {a b} hab => by
      let f : A.obj i →+* c.pt := (c.ι.app i).hom.toRingHom
      have hmul : f a * f b = 0 := by rw [← map_mul, hab, map_zero]
      have := hdom
      rcases mul_eq_zero.mp hmul with ha | hb
      · left; exact hι (ha.trans (map_zero f).symm)
      · right; exact hι (hb.trans (map_zero f).symm)⟩
    exact @NoZeroDivisors.to_isDomain _ _ hnt hnz
