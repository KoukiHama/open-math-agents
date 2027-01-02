import OMAStatements.S_mo_357196_c2
import Mathlib

namespace Deform357196

open OMA.S_mo_357196_c2 AlgebraicGeometry CategoryTheory

section pull
variable {X Y : Scheme.{0}} {m n o : Type}

/-- Restriction commutes with pullback. -/
lemma res_pull (f : Y ⟶ X) {V W : X.Opens} (h : W ≤ V) (M : Matrix m n Γ(X, V)) :
    res (f.preimage_mono h) (pull f le_rfl M) = pull f le_rfl (res h M) := by
  ext i j
  exact congr($((f.appLE_map le_rfl _).trans (f.map_appLE le_rfl (homOfLE h).op).symm) (M i j))

lemma res_add {V W : X.Opens} (h : W ≤ V) (M N : Matrix m n Γ(X, V)) :
    res h (M + N) = res h M + res h N := by
  ext i j; simp [res]

lemma res_smul {V W : X.Opens} (h : W ≤ V) (a : Γ(X, V)) (M : Matrix m n Γ(X, V)) :
    res h (a • M) = (X.presheaf.map (homOfLE h).op).hom a • res h M := by
  ext i j; simp [res]

lemma pull_mul [Fintype n] (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    (M : Matrix m n Γ(X, V)) (N : Matrix n o Γ(X, V)) : pull f h (M * N) = pull f h M * pull f h N :=
  Matrix.map_mul

lemma pull_add (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V)
    (M N : Matrix m n Γ(X, V)) : pull f h (M + N) = pull f h M + pull f h N := by
  ext i j; simp [pull]

lemma pull_smul (f : Y ⟶ X) {V : X.Opens} {W : Y.Opens} (h : W ≤ f ⁻¹ᵁ V) (a : Γ(X, V))
    (M : Matrix m n Γ(X, V)) : pull f h (a • M) = (f.appLE V W h).hom a • pull f h M := by
  ext i j; simp [pull]

lemma pull_cocycle [Fintype m] [DecidableEq m] {ι : Type} {U : ι → X.Opens}
    {g : ∀ i j, Matrix m m Γ(X, U i ⊓ U j)} (hg : IsCocycle U g) (f : Y ⟶ X) :
    IsCocycle (fun i => f ⁻¹ᵁ U i) (fun i j => pull f le_rfl (g i j)) := by
  refine ⟨fun i => by simp [pull, hg.1]; rfl, fun i j k => ?_⟩
  have h := congrArg (pull f (W := f ⁻¹ᵁ (U i ⊓ U j ⊓ U k)) le_rfl) (hg.2 i j k)
  rw [pull_mul, ← res_pull, ← res_pull, ← res_pull] at h
  exact h

end pull

/-- The cocycle condition of a block triangular system, block by block. -/
lemma cocycle_iff {X : Scheme.{0}} {ι : Type} (U : ι → X.Opens) {p q : ℕ}
    (a : ∀ i j, Matrix (Fin p) (Fin p) Γ(X, U i ⊓ U j)) (c : ∀ i j, Matrix (Fin q) (Fin q) Γ(X, U i ⊓ U j))
    (u : ∀ i j, Matrix (Fin p) (Fin q) Γ(X, U i ⊓ U j)) :
    IsCocycle U (fun i j => Matrix.fromBlocks (a i j) (u i j) 0 (c i j)) ↔
      IsCocycle U a ∧ IsCocycle U c ∧ (∀ i, u i i = 0) ∧ ∀ i j k,
        res (W := U i ⊓ U j ⊓ U k) inf_le_left (a i j) *
          res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (u j k) +
        res (W := U i ⊓ U j ⊓ U k) inf_le_left (u i j) *
          res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (c j k) =
        res (W := U i ⊓ U j ⊓ U k) (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (u i k) := by
  simp [IsCocycle, res, Matrix.fromBlocks_map, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one,
    Matrix.fromBlocks_inj, forall_and]
  tauto

lemma combine {R : Type} [CommRing R] {m n : Type} [Fintype m] [Fintype n] (t : R) (A : Matrix m m R)
    (C : Matrix n n R) (U₁ U₂ V₁ V₂ W₁ W₂ : Matrix m n R) (h₁ : A * U₁ + V₁ * C = W₁)
    (h₂ : A * U₂ + V₂ * C = W₂) :
    A * ((1 - t) • U₁ + t • U₂) + ((1 - t) • V₁ + t • V₂) * C = (1 - t) • W₁ + t • W₂ := by
  subst h₁ h₂
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  module

section main
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {p q : ℕ}

/-- The coordinate of `𝔸¹`, restricted to an open set. -/
noncomputable def tt (W : (Cyl X).Opens) : Γ(Cyl X, W) :=
  ((Cyl X).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom (AffineSpace.coord X ())

lemma tt_res {V W : (Cyl X).Opens} (h : W ≤ V) :
    ((Cyl X).presheaf.map (homOfLE h).op).hom (tt V) = tt W := by
  have : (Cyl X).presheaf.map (homOfLE (le_top : V ≤ ⊤)).op ≫ (Cyl X).presheaf.map (homOfLE h).op =
      (Cyl X).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op := by
    rw [← Functor.map_comp]; rfl
  exact congrArg (fun φ => φ.hom (AffineSpace.coord X ())) this

lemma slice_proj (e : ℕ) : slice X e ≫ proj X = 𝟙 X := AffineSpace.homOfVector_over _ _

lemma slice_le (e : ℕ) (i j : ι) :
    U i ⊓ U j ≤ slice X e ⁻¹ᵁ (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) := by
  show _ ≤ (slice X e ≫ proj X) ⁻¹ᵁ U i ⊓ (slice X e ≫ proj X) ⁻¹ᵁ U j
  rw [slice_proj]; rfl

lemma tt_slice (e : ℕ) {V : (Cyl X).Opens} {W : X.Opens} (h : W ≤ slice X e ⁻¹ᵁ V) :
    ((slice X e).appLE V W h).hom (tt V) = e := by
  refine (congr($((slice X e).map_appLE h (homOfLE le_top).op) (AffineSpace.coord X ()))).trans ?_
  exact (congrArg (X.presheaf.map (homOfLE le_top).op).hom
    (AffineSpace.homOfVector_appTop_coord _ _ _)).trans (map_natCast _ e)

/-- The straight line from `E` to `E'` in the affine space of extensions. -/
noncomputable def line (E E' : Extension X U p q) (ha : E.sub = E'.sub) (hc : E.quo = E'.quo) :
    Extension (Cyl X) (fun i => proj X ⁻¹ᵁ U i) p q where
  sub i j := pull (proj X) le_rfl (E.sub i j)
  quo i j := pull (proj X) le_rfl (E.quo i j)
  glue i j := (1 - tt (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j)) • pull (proj X) (W := proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) le_rfl (E.glue i j) +
    tt (proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) • pull (proj X) (W := proj X ⁻¹ᵁ U i ⊓ proj X ⁻¹ᵁ U j) le_rfl (E'.glue i j)
  cocycle := by
    obtain ⟨a1, c1, z1, u1⟩ := (cocycle_iff U _ _ _).1 E.cocycle
    obtain ⟨-, -, z2, u2⟩ := (cocycle_iff U _ _ _).1 E'.cocycle
    rw [← ha, ← hc] at u2
    refine (cocycle_iff _ _ _ _).2 ⟨pull_cocycle a1 _, pull_cocycle c1 _, fun i => by simp [pull, z1, z2],
      fun i j k => ?_⟩
    have h := congrArg (pull (proj X) (W := proj X ⁻¹ᵁ (U i ⊓ U j ⊓ U k)) le_rfl) (u1 i j k)
    have h' := congrArg (pull (proj X) (W := proj X ⁻¹ᵁ (U i ⊓ U j ⊓ U k)) le_rfl) (u2 i j k)
    simp only [pull_add, pull_mul, ← res_pull] at h h'
    simp only [res_add, res_smul, map_sub, map_one, tt_res]
    exact combine _ _ _ _ _ _ _ _ _ h h'

lemma pull_slice_proj (e : ℕ) {m n : Type} {V : X.Opens} {T : (Cyl X).Opens} (hT : T ≤ proj X ⁻¹ᵁ V)
    (h : V ≤ slice X e ⁻¹ᵁ T) (M : Matrix m n Γ(X, V)) :
    pull (slice X e) h (pull (proj X) hT M) = M := by
  ext i j
  change ((proj X).appLE V T hT ≫ (slice X e).appLE T V h).hom (M i j) = M i j
  simp only [Scheme.Hom.appLE_comp_appLE, slice_proj]
  simp [Scheme.Hom.appLE]
  exact congr($(X.presheaf.map_id _) (M i j))

variable (E E' : Extension X U p q) (ha : E.sub = E'.sub) (hc : E.quo = E'.quo)

lemma line_zero : RestrictsTo (line E E' ha hc) 0 E := by
  intro i j h
  refine ⟨pull_slice_proj 0 _ h _, ?_, pull_slice_proj 0 _ h _⟩
  simp [line, pull_add, pull_smul, tt_slice]
  exact pull_slice_proj _ _ h _

lemma line_one : RestrictsTo (line E E' ha hc) 1 E' := by
  intro i j h
  refine ⟨(pull_slice_proj 1 _ h _).trans (congrFun (congrFun ha i) j), ?_,
    (pull_slice_proj 1 _ h _).trans (congrFun (congrFun hc i) j)⟩
  simp [line, pull_add, pull_smul, tt_slice]
  exact pull_slice_proj _ _ h _

/-- The split extension with the same ends. -/
def split : Extension X U p q where
  sub := E.sub
  quo := E.quo
  glue _ _ := 0
  cocycle := by
    obtain ⟨a1, c1, -, -⟩ := (cocycle_iff U _ _ _).1 E.cocycle
    exact (cocycle_iff U _ _ _).2 ⟨a1, c1, fun _ => rfl, fun i j k => by simp [res]⟩

end main
end Deform357196

open Deform357196 OMA.S_mo_357196_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_357196_c2.main := by
  intro X ι U _ p q E E' ha hc
  refine ⟨fun e i j => slice_le e i j, ⟨line E E' ha hc, fun _ _ => ⟨rfl, rfl⟩, line_zero _ _ _ _, line_one _ _ _ _⟩,
    line E (split E) rfl rfl, line E' (split E) ha.symm hc.symm, split E, fun _ _ => ⟨rfl, rfl⟩,
    fun i j => ⟨?_, ?_⟩, fun _ _ => rfl, line_zero _ _ _ _, line_zero _ _ _ _, line_one _ _ _ _, line_one _ _ _ _⟩
  · exact congrArg (pull (proj X) le_rfl) (congrFun (congrFun ha.symm i) j)
  · exact congrArg (pull (proj X) le_rfl) (congrFun (congrFun hc.symm i) j)
