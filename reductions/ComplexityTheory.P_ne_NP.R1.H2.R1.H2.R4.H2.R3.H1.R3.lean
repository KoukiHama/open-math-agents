import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R1.H2.R4.H2.R3.H1
-- Credit: @Zauberio

/-!
# Blow-up + Universal Clique Reduction: `Eighth-Clique ≤_p Quarter-Clique` (`R1.H2.R1.H2.R4.H2.R3.H1.R3`)

Reduces one-sided polynomial-time hardness of `Quarter-Clique` (`m ≤ 4 * |s|`)
(`R1.H2.R1.H2.R4.H2.R3.H1`) to one-sided polynomial-time hardness of `Eighth-Clique`
(`m ≤ 8 * |s|`) (`H1`) via the graph construction `G' := (G ⊠ K_6) + K_m` on `7 * m` vertices:
- Vertices `0 .. 6*m - 1` consist of six pairwise-adjacent copies of each vertex of `G`, with
  edges between distinct vertex blocks `u ≠ v` inherited from `G`.
- Vertices `6*m .. 7*m - 1` form a universal clique `K_m` adjacent to every vertex of `G'`.
- Hence `ω(G') = 6 * ω(G) + m`, and `7 * m ≤ 4 * (6 * ω(G) + m) ↔ 3 * m ≤ 24 * ω(G) ↔ m ≤ 8 * ω(G)`.
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3_H1_R3

open ComplexityTheory Finset

private lemma card_div6_bound (A : Finset ℕ) : A.card ≤ 6 * (A.image (· / 6)).card := by
  have hsub : A ⊆ (A.image (· / 6)).biUnion (fun u => {6 * u, 6 * u + 1, 6 * u + 2, 6 * u + 3, 6 * u + 4, 6 * u + 5}) := by
    intro a ha
    rw [mem_biUnion]
    refine ⟨a / 6, mem_image_of_mem _ ha, ?_⟩
    have hmod : a % 6 < 6 := Nat.mod_lt a (by decide)
    have hdiv : 6 * (a / 6) + a % 6 = a := Nat.div_add_mod a 6
    interval_cases h : a % 6 <;> simp <;> omega
  calc A.card
      ≤ ((A.image (· / 6)).biUnion (fun u => {6 * u, 6 * u + 1, 6 * u + 2, 6 * u + 3, 6 * u + 4, 6 * u + 5})).card :=
        card_le_card hsub
    _ ≤ ∑ u ∈ A.image (· / 6), ({6 * u, 6 * u + 1, 6 * u + 2, 6 * u + 3, 6 * u + 4, 6 * u + 5} : Finset ℕ).card :=
        card_biUnion_le
    _ ≤ ∑ _u ∈ A.image (· / 6), 6 := by
        refine sum_le_sum fun u _ => ?_
        calc ({6 * u, 6 * u + 1, 6 * u + 2, 6 * u + 3, 6 * u + 4, 6 * u + 5} : Finset ℕ).card
            ≤ ({6 * u + 1, 6 * u + 2, 6 * u + 3, 6 * u + 4, 6 * u + 5} : Finset ℕ).card + 1 := card_insert_le _ _
          _ ≤ ({6 * u + 2, 6 * u + 3, 6 * u + 4, 6 * u + 5} : Finset ℕ).card + 1 + 1 := by linarith [card_insert_le (6 * u + 1) {6 * u + 2, 6 * u + 3, 6 * u + 4, 6 * u + 5}]
          _ ≤ ({6 * u + 3, 6 * u + 4, 6 * u + 5} : Finset ℕ).card + 1 + 1 + 1 := by linarith [card_insert_le (6 * u + 2) {6 * u + 3, 6 * u + 4, 6 * u + 5}]
          _ ≤ ({6 * u + 4, 6 * u + 5} : Finset ℕ).card + 1 + 1 + 1 + 1 := by linarith [card_insert_le (6 * u + 3) {6 * u + 4, 6 * u + 5}]
          _ ≤ ({6 * u + 5} : Finset ℕ).card + 1 + 1 + 1 + 1 + 1 := by linarith [card_insert_le (6 * u + 4) {6 * u + 5}]
          _ = 6 := by simp
    _ = 6 * (A.image (· / 6)).card := by simp [mul_comm]

private lemma card_blow6_clique (s : List ℕ) (hnd : s.Nodup) (m : ℕ) (hlt : ∀ u ∈ s, u < m) :
    let B := s.toFinset.biUnion (fun u => Finset.Ico (6 * u) (6 * u + 6))
    let U := Finset.Ico (6 * m) (7 * m)
    (B ∪ U).card = 6 * s.length + m := by
  intro B U
  have hdisj : Disjoint B U := by
    rw [Finset.disjoint_left]
    intro a haB haU
    rw [mem_biUnion] at haB
    obtain ⟨u, hu, ha⟩ := haB
    have hum := hlt u (List.mem_toFinset.mp hu)
    rw [mem_Ico] at ha haU
    omega
  have hBcard : B.card = 6 * s.length := by
    have hpw : Set.PairwiseDisjoint (s.toFinset : Set ℕ) (fun u => Finset.Ico (6 * u) (6 * u + 6)) := by
      intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro a hau hav
      rw [mem_Ico] at hau hav
      omega
    rw [card_biUnion hpw]
    simp only [Nat.card_Ico, show ∀ u : ℕ, 6 * u + 6 - 6 * u = 6 by intro u; omega, sum_const,
      smul_eq_mul, List.toFinset_card_of_nodup hnd]
    ring
  rw [card_union_of_disjoint hdisj, hBcard, Nat.card_Ico]
  omega

/-- One-sided polynomial-time hardness of `Eighth-Clique`: every sound polynomial-time detector
for `m`-vertex graphs containing a clique of size at least `m / 8` misses at least one positive
instance. -/
def H1 : Prop :=
  let eclique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 8 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  ∀ D : List Bool → Bool, IsPolyTime D →
    (∀ x, D x = true → eclique x) → ∃ x, eclique x ∧ D x = false

/-- Polynomial-time `(G ⊠ K_6) + K_m` compiler from any `Quarter-Clique` detector `D` to an
`Eighth-Clique` detector `D'`. -/
def H2 : Prop :=
  ∀ D : List Bool → Bool, IsPolyTime D →
    ∃ D' : List Bool → Bool, IsPolyTime D' ∧
    ∀ x : List Bool,
      (∀ m : ℕ, 0 < m → x.length = m * m →
        ∃ y : List Bool, y.length = (7 * m) * (7 * m) ∧
          (∀ i < 7 * m, ∀ j < 7 * m, i < j →
            (y[i * (7 * m) + j]? = some true ↔
              6 * m ≤ j ∨ i / 6 = j / 6 ∨ x[(i / 6) * m + (j / 6)]? = some true)) ∧
          D' x = D y) ∧
      ((¬ ∃ m : ℕ, 0 < m ∧ x.length = m * m) → D' x = false)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3.H1 := by
  intro hEC hComp D hD hDsound
  obtain ⟨D', hD', hDspec⟩ := hComp D hD
  let qclique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 4 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  let eclique : List Bool → Prop := fun x =>
    ∃ (m : ℕ) (s : List ℕ), 0 < m ∧ x.length = m * m ∧
      s.Nodup ∧ m ≤ 8 * s.length ∧ (∀ i ∈ s, i < m) ∧
      ∀ i ∈ s, ∀ j ∈ s, i < j → x[i * m + j]? = some true
  have hEquiv : ∀ (x y : List Bool) (m : ℕ), 0 < m → x.length = m * m →
      y.length = (7 * m) * (7 * m) →
      (∀ i < 7 * m, ∀ j < 7 * m, i < j →
        (y[i * (7 * m) + j]? = some true ↔
          6 * m ≤ j ∨ i / 6 = j / 6 ∨ x[(i / 6) * m + (j / 6)]? = some true)) →
      (eclique x ↔ qclique y) := by
    intro x y m hm hxlen hylen hyspec
    constructor
    · rintro ⟨m', s, _, hxlen', hnd, h8, hlt, hedge⟩
      have hm' : m' = m := by nlinarith
      subst m'
      let B := s.toFinset.biUnion (fun u => Finset.Ico (6 * u) (6 * u + 6))
      let U := Finset.Ico (6 * m) (7 * m)
      let sFin := B ∪ U
      let s' := sFin.toList
      have hcard : s'.length = 6 * s.length + m := by
        rw [Finset.length_toList]
        exact card_blow6_clique s hnd m hlt
      refine ⟨7 * m, s', by omega, hylen, Finset.nodup_toList sFin, by omega, ?_, ?_⟩
      · intro a ha
        rcases mem_union.mp (Finset.mem_toList.mp ha) with haB | haU
        · obtain ⟨u, hu, haI⟩ := mem_biUnion.mp haB
          have hum := hlt u (List.mem_toFinset.mp hu)
          rw [mem_Ico] at haI; omega
        · rw [mem_Ico] at haU; omega
      · intro a ha b hb hab
        have ha7 : a < 7 * m := by
          rcases mem_union.mp (Finset.mem_toList.mp ha) with haB | haU
          · obtain ⟨u, hu, haI⟩ := mem_biUnion.mp haB
            have hum := hlt u (List.mem_toFinset.mp hu)
            rw [mem_Ico] at haI; omega
          · rw [mem_Ico] at haU; omega
        have hb7 : b < 7 * m := by
          rcases mem_union.mp (Finset.mem_toList.mp hb) with hbB | hbU
          · obtain ⟨u, hu, hbI⟩ := mem_biUnion.mp hbB
            have hum := hlt u (List.mem_toFinset.mp hu)
            rw [mem_Ico] at hbI; omega
          · rw [mem_Ico] at hbU; omega
        rw [hyspec a ha7 b hb7 hab]
        by_cases hbm : 6 * m ≤ b
        · exact Or.inl hbm
        · right
          by_cases hdiv : a / 6 = b / 6
          · exact Or.inl hdiv
          · right
            have haB : a ∈ B := by
              rcases mem_union.mp (Finset.mem_toList.mp ha) with h | h
              · exact h
              · rw [mem_Ico] at h; omega
            have hbB : b ∈ B := by
              rcases mem_union.mp (Finset.mem_toList.mp hb) with h | h
              · exact h
              · rw [mem_Ico] at h; omega
            obtain ⟨u, hu, haI⟩ := mem_biUnion.mp haB
            obtain ⟨v, hv, hbI⟩ := mem_biUnion.mp hbB
            rw [mem_Ico] at haI hbI
            have hau : a / 6 = u := by omega
            have hbv : b / 6 = v := by omega
            rw [hau, hbv]
            exact hedge u (List.mem_toFinset.mp hu) v (List.mem_toFinset.mp hv) (by omega)
    · rintro ⟨m', s', _, hylen', hnd, h4, hlt, hedge⟩
      have hm' : m' = 7 * m := by nlinarith
      subst hm'
      let S' := s'.toFinset
      let A := S'.filter (fun a => a < 6 * m)
      let B := S'.filter (fun a => 6 * m ≤ a)
      have hAB : A.card + B.card = s'.length := by
        have hun : A ∪ B = S' := by
          ext a; simp only [A, B, mem_union, mem_filter]
          constructor
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          · intro h; by_cases hlt' : a < 6 * m
            · exact Or.inl ⟨h, hlt'⟩
            · exact Or.inr ⟨h, by omega⟩
        have hdj : Disjoint A B := by
          rw [Finset.disjoint_left]; intro a ha hb
          simp only [A, B, mem_filter] at ha hb; omega
        rw [← card_union_of_disjoint hdj, hun, List.toFinset_card_of_nodup hnd]
      have hB_le : B.card ≤ m := by
        have hsub : B ⊆ Finset.Ico (6 * m) (7 * m) := by
          intro a ha
          simp only [B, S', mem_filter, List.mem_toFinset] at ha
          rw [mem_Ico]; exact ⟨ha.2, hlt a ha.1⟩
        have hc := card_le_card hsub
        rw [Nat.card_Ico] at hc; omega
      let sFin := A.image (· / 6)
      let s := sFin.toList
      have hAsz : A.card ≤ 6 * s.length := by
        have h1 := card_div6_bound A
        have h2 : s.length = sFin.card := Finset.length_toList sFin
        dsimp only [sFin] at h2; omega
      refine ⟨m, s, hm, hxlen, Finset.nodup_toList sFin, by omega, ?_, ?_⟩
      · intro u hu
        obtain ⟨a, ha, rfl⟩ := mem_image.mp (Finset.mem_toList.mp hu)
        have halt := (mem_filter.mp ha).2; omega
      · intro u hu v hv huv
        obtain ⟨a, ha, hau⟩ := mem_image.mp (Finset.mem_toList.mp hu)
        obtain ⟨b, hb, hbv⟩ := mem_image.mp (Finset.mem_toList.mp hv)
        have haS : a ∈ s' := List.mem_toFinset.mp (mem_filter.mp ha).1
        have hbS : b ∈ s' := List.mem_toFinset.mp (mem_filter.mp hb).1
        have halt : a < 6 * m := (mem_filter.mp ha).2
        have hblt : b < 6 * m := (mem_filter.mp hb).2
        have hab : a < b := by omega
        have he := (hyspec a (by omega) b (by omega) hab).mp (hedge a haS b hbS hab)
        rcases he with h1 | h2 | h3
        · omega
        · omega
        · rwa [hau, hbv] at h3
  have hD'sound : ∀ x : List Bool, D' x = true → eclique x := by
    intro x hx
    by_cases hsq : ∃ m : ℕ, 0 < m ∧ x.length = m * m
    · obtain ⟨m, hm, hxlen⟩ := hsq
      obtain ⟨y, hylen, hyspec, hDeq⟩ := (hDspec x).1 m hm hxlen
      rw [hDeq] at hx
      exact (hEquiv x y m hm hxlen hylen hyspec).mpr (hDsound y hx)
    · have hfalse := (hDspec x).2 hsq
      rw [hfalse] at hx
      cases hx
  obtain ⟨x, hxEC, hxMiss⟩ := hEC D' hD' hD'sound
  have ⟨m, _, hm, hxlen, _⟩ := hxEC
  obtain ⟨y, hylen, hyspec, hDeq⟩ := (hDspec x).1 m hm hxlen
  refine ⟨y, (hEquiv x y m hm hxlen hylen hyspec).mp hxEC, ?_⟩
  rw [← hDeq]
  exact hxMiss

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R1_H2_R4_H2_R3_H1_R3
