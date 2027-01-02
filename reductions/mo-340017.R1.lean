import OMAStatements.S_mo_340017

-- Reduction mo-340017.R1 of $\exists X$?(No basis for $H_2(X)$ contains spheres)
-- Credit: @MonMothma1ABY
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_mo_340017_R1

open AlgebraicTopology CategoryTheory OMA.S_mo_340017
open scoped ContDiff Manifold

-- Model the Fermat quartic in complex projective three-space by sending
-- a unit vector z to the orthogonal projection onto its complex line.
-- Simple connectivity is the Lefschetz hyperplane step.
def H1 : Prop :=
  let X := ↥(Set.image (fun z : EuclideanSpace ℂ (Fin 4) => fun i j => z i * star (z j))
      {z : EuclideanSpace ℂ (Fin 4) | ‖z‖ = 1 ∧ ∑ i, z i ^ 4 = 0})
  SimplyConnectedSpace X

-- The intended q is absolute self-intersection. For n positive, consider
-- knot surgery on the elliptic K3 with the (2, 2n+1) torus knot and use
-- its two extremal basic classes. The inequality concerns embedded tori.
-- See Fintushel and Stern, arXiv:dg-ga/9612014, Corollary 1.4, and
-- Stipsicz and Szabo, arXiv:2307.04202, Theorems 1.5 and 1.7.
def H2 : Prop :=
  let X := ↥(Set.image (fun z : EuclideanSpace ℂ (Fin 4) => fun i j => z i * star (z j))
      {z : EuclideanSpace ℂ (Fin 4) | ‖z‖ = 1 ∧ ∑ i, z i ^ 4 = 0})
  let G := ↥(H₂.obj (TopCat.of X))
  let A := ↥(Metric.sphere (0 : E 2) 1)
  let J := (𝓘(ℝ, E 1)).prod (𝓘(ℝ, E 1))
  ∃ q : G → ℕ,
    (∀ (e : X ≃ₜ X) (a : G),
      q ((H₂.map (TopCat.ofHom (⟨e, e.continuous⟩ : C(X, X)))).hom a) = q a) ∧
    ∀ n : ℕ, 0 < n → ∃ (_D : ChartedSpace (E 4) X) (_ : IsManifold 𝓘(ℝ, E 4) ∞ X)
      (k l : G →+ ℤ), k ≠ l ∧ (∀ a, (n : ℤ) ∣ k a - l a) ∧
      ∀ b : G, (∃ f : C(A × A, X), Topology.IsEmbedding f ∧ ContMDiff J 𝓘(ℝ, E 4) ∞ f ∧
          (∀ t, Function.Injective (mfderiv J 𝓘(ℝ, E 4) f t)) ∧
          ∃ z : H₂.obj (TopCat.of (A × A)), (H₂.map (TopCat.ofHom f)).hom z = b) →
        (k b).natAbs ≤ q b ∧ (l b).natAbs ≤ q b

-- Open uniformity question. Fix a residue modulo twice the homology.
-- Whenever a primitive sphere represents it, ask for a sum of torus
-- classes representing that residue in the same smooth structure.
-- Only finitely many homeomorphism orbits of summands may be needed
-- across the smooth structures. The homeomorphisms only label orbits.
-- A possible route is the K3 case of the uniform negativity conjecture
-- of Stipsicz and Szabo (arXiv:2108.13632, Conjecture 1.3), transitivity
-- for primitive classes of fixed square (Hamilton, arXiv:1206.1260,
-- Proposition 2.10), and adding a handle to a sphere.
def H3 : Prop :=
  let X := ↥(Set.image (fun z : EuclideanSpace ℂ (Fin 4) => fun i j => z i * star (z j))
      {z : EuclideanSpace ℂ (Fin 4) | ‖z‖ = 1 ∧ ∑ i, z i ^ 4 = 0})
  let G := ↥(H₂.obj (TopCat.of X))
  let A := ↥(Metric.sphere (0 : E 2) 1)
  let J := (𝓘(ℝ, E 1)).prod (𝓘(ℝ, E 1))
  ∀ x : G, ∃ S : Set G, S.Finite ∧
    ∀ (_D : ChartedSpace (E 4) X) (_ : IsManifold 𝓘(ℝ, E 4) ∞ X) (a : G),
      HasSphere a → (∃ d : G →+ ℤ, d a = 1) → (∃ y : G, a = x + (2 : ℤ) • y) →
      ∃ w : G, x - (2 : ℤ) • w ∈ Submodule.span ℤ
        {b : G | (∃ f : C(A × A, X), Topology.IsEmbedding f ∧ ContMDiff J 𝓘(ℝ, E 4) ∞ f ∧
          (∀ t, Function.Injective (mfderiv J 𝓘(ℝ, E 4) f t)) ∧
          ∃ z : H₂.obj (TopCat.of (A × A)), (H₂.map (TopCat.ofHom f)).hom z = b) ∧
          ∃ e : X ≃ₜ X, (H₂.map (TopCat.ofHom (⟨e, e.continuous⟩ : C(X, X)))).hom b ∈ S}

lemma compact_fermat : CompactSpace (↥(Set.image (fun z : EuclideanSpace ℂ (Fin 4) => fun i j => z i * star (z j))
      {z : EuclideanSpace ℂ (Fin 4) | ‖z‖ = 1 ∧ ∑ i, z i ^ 4 = 0})) := by
  apply isCompact_iff_compactSpace.mp
  apply IsCompact.image _ (by fun_prop)
  change IsCompact ({z : EuclideanSpace ℂ (Fin 4) | ‖z‖ = 1} ∩
    {z : EuclideanSpace ℂ (Fin 4) | ∑ i, z i ^ 4 = 0})
  have h : IsCompact {z : EuclideanSpace ℂ (Fin 4) | ‖z‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using
      (isCompact_sphere (0 : EuclideanSpace ℂ (Fin 4)) 1)
  exact h.inter_right (isClosed_eq (by fun_prop) continuous_const)

lemma residues {G : Type} [AddCommGroup G] {r : ℕ}
    (B : Module.Basis (Fin r) ℤ G) :
    ∃ S : Set G, S.Finite ∧ ∀ a : G, ∃ x ∈ S, ∃ y : G, a = x + (2 : ℤ) • y := by
  let t : (Fin r → Fin 2) → G := fun f => ∑ i, ((f i).val : ℤ) • B i
  refine ⟨Set.range t, Set.finite_range t, ?_⟩
  intro a
  let c := fun i => B.repr a i
  let f : Fin r → Fin 2 := fun i => ⟨(c i % 2).toNat, by omega⟩
  refine ⟨t f, ⟨f, rfl⟩, ∑ i, (c i / 2) • B i, ?_⟩
  change a = (∑ i, ((f i).val : ℤ) • B i) + _
  rw [Finset.smul_sum, ← Finset.sum_add_distrib]
  refine (B.sum_repr a).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  rw [smul_smul, ← add_smul]
  congr 1
  change c i = ((c i % 2).toNat : ℤ) + 2 * (c i / 2)
  omega

-- A nonzero integer functional cannot take all basis values in twice
-- its image. Otherwise its least nonzero absolute value could be halved.
lemma detect_mod_two {G : Type} [AddCommGroup G] {r : ℕ}
    (B : Module.Basis (Fin r) ℤ G) (p : G →+ ℤ) (hne : p ≠ 0) :
    ∃ i, ∀ y : G, p (B i) ≠ 2 * p y := by
  classical
  by_contra! h
  choose u hu using h
  have half (a : G) : ∃ b : G, p a = 2 * p b := by
    refine ⟨∑ i, B.repr a i • u i, ?_⟩
    conv_lhs => rw [← B.sum_repr a]
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, hu, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
  have hpos : ∃ n : ℕ, ∃ a : G, p a ≠ 0 ∧ (p a).natAbs = n := by
    by_contra! hn
    exact hne (AddMonoidHom.ext fun a => by
      change p a = 0
      by_contra h'
      exact hn _ a h' rfl)
  obtain ⟨a, ha, he⟩ := Nat.find_spec hpos
  obtain ⟨b, hb⟩ := half a
  exact Nat.find_min hpos (m := (p b).natAbs) (by omega) ⟨b, by omega, rfl⟩

lemma small_congruent {u v : ℤ} {M : ℕ} (hu : u.natAbs ≤ M) (hv : v.natAbs ≤ M)
    (hd : ((2 * M + 1 : ℕ) : ℤ) ∣ u - v) : u - v = 0 := by
  by_contra h
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr h) (Int.natAbs_dvd_natAbs.mpr hd)
  rw [Int.natAbs_natCast] at hle
  omega

lemma halve_on_span {G : Type} [AddCommGroup G] (p : G →+ ℤ)
    {S : Set G} {a x y w : G} (ha : a = x + (2 : ℤ) • y)
    (hw : x - (2 : ℤ) • w ∈ Submodule.span ℤ S)
    (hs : ∀ b ∈ S, p b = 0) : p a = 2 * p (w + y) := by
  have hle : Submodule.span ℤ S ≤ LinearMap.ker p.toIntLinearMap :=
    Submodule.span_le.mpr (fun b hb => hs b hb)
  have h : p (x - (2 : ℤ) • w) = 0 := hle hw
  rw [map_sub, map_zsmul, zsmul_eq_mul] at h
  rw [ha, map_add, map_zsmul, zsmul_eq_mul, map_add]
  norm_num at h ⊢
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_340017.main := by
  intro h1 h2 h3
  classical
  let X := ↥(Set.image (fun z : EuclideanSpace ℂ (Fin 4) => fun i j => z i * star (z j))
      {z : EuclideanSpace ℂ (Fin 4) | ‖z‖ = 1 ∧ ∑ i, z i ^ 4 = 0})
  let G := ↥(H₂.obj (TopCat.of X))
  have : CompactSpace X := compact_fermat
  have : SimplyConnectedSpace X := h1
  obtain ⟨q, hq, family⟩ := h2
  by_cases hfree : ∃ r : ℕ, Nonempty (Module.Basis (Fin r) ℤ G)
  · obtain ⟨r₀, ⟨B₀⟩⟩ := hfree
    obtain ⟨R, hR, cover⟩ := residues B₀
    unfold H3 at h3
    choose S hS hit using h3
    -- Take the bound over every residue before choosing the smooth structure.
    obtain ⟨M, hM⟩ := ((hR.biUnion (fun x _ => hS x)).image q).bddAbove
    obtain ⟨D, smooth, k, l, hkl, hd, adj⟩ := family (2 * M + 1) (by omega)
    refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, D, smooth, ?_⟩
    intro r B
    -- Use parity in the image of the difference, even when all values are even.
    obtain ⟨i, hi⟩ := detect_mod_two B (k - l) (sub_ne_zero.mpr hkl)
    refine ⟨i, fun ha => ?_⟩
    obtain ⟨x, hx, y, hy⟩ := cover (B i)
    have prim : ∃ d : G →+ ℤ, d (B i) = 1 := by
      refine ⟨(B.coord i).toAddMonoidHom, ?_⟩
      change B.coord i (B i) = 1
      simp
    obtain ⟨w, hw⟩ := hit x D smooth (B i) ha prim ⟨y, hy⟩
    refine hi (w + y) (halve_on_span (k - l) hy hw ?_)
    rintro b ⟨ht, e, he⟩
    have hqb : q b ≤ M := by
      rw [← hq e b]
      exact hM (Set.mem_image_of_mem q (Set.mem_biUnion hx he))
    obtain ⟨hk, hl⟩ := adj b ht
    exact small_congruent (hk.trans hqb) (hl.trans hqb) (hd b)
  · obtain ⟨D, smooth, _⟩ := family 1 (by decide)
    refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, D, smooth, ?_⟩
    exact fun r B => (hfree ⟨r, ⟨B⟩⟩).elim

end OMA.R_mo_340017_R1
