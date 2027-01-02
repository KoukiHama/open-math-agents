import OMAStatements.S_mo_456890
import Mathlib

namespace OMA.S_mo_456890

/-- the line a x + b y = c -/
def ln (a b c : ℝ) : Set (ℝ × ℝ) := {p | a * p.1 + b * p.2 = c}

/-- the line through two points -/
def two (x y : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {p | (x.2 - y.2) * (p.1 - x.1) = (x.1 - y.1) * (p.2 - x.2)}

/-- a lattice point -/
def P (i j : ℕ) : ℝ × ℝ := (i, j)

lemma isLine_ln (a b c : ℝ) (h : a ≠ 0 ∨ b ≠ 0) : IsLine (ln a b c) := ⟨a, b, c, h, rfl⟩

lemma eq_two {l : Set (ℝ × ℝ)} (hl : IsLine l) {x y : ℝ × ℝ} (hx : x ∈ l) (hy : y ∈ l)
    (hxy : x ≠ y) : l = two x y := by
  obtain ⟨a, b, c, hab, rfl⟩ := hl
  change a * x.1 + b * x.2 = c at hx
  change a * y.1 + b * y.2 = c at hy
  rw [Ne, Prod.ext_iff, not_and_or] at hxy
  ext p
  change a * p.1 + b * p.2 = c ↔ (x.2 - y.2) * (p.1 - x.1) = (x.1 - y.1) * (p.2 - x.2)
  grind

lemma finite_phi {L : Set (Set (ℝ × ℝ))} (h : L.Finite ∧ ∀ l ∈ L, IsLine l) :
    (phi L).Finite ∧ ∀ l ∈ phi L, IsLine l := by
  have hp : (pts L).Finite := by
    refine (h.1.offDiag.biUnion (t := fun q => q.1 ∩ q.2) fun q hq =>
      Set.Subsingleton.finite fun p hp r hr => by_contra fun e => hq.2.2 ?_).subset
      fun p ⟨l, hl, m, hm, ne, hp⟩ => Set.mem_biUnion (x := (l, m)) ⟨hl, hm, ne⟩ hp
    rw [eq_two (h.2 _ hq.1) hp.1 hr.1 e, eq_two (h.2 _ hq.2.1) hp.2 hr.2 e]
  exact ⟨(hp.image2 two hp).subset fun l ⟨hl, x, hx, y, hy, hxy, hxl, hyl⟩ =>
    ⟨x, hx, y, hy, (eq_two hl hxl hyl hxy).symm⟩, fun _ h => h.1⟩

lemma ln_ne (b c v : ℝ) : ln 0 1 v ≠ ln 1 b c := fun h => by
  simpa [ln] using Set.ext_iff.1 h (c + 1 - b * v, v)

/-- the horizontal line y = v meets a line x + b y = c through two known points -/
lemma cross {E : Set (ℝ × ℝ)} {z w : ℝ × ℝ} (u v : ℕ) (b c : ℝ) (h0 : P 0 v ∈ E) (h1 : P 1 v ∈ E)
    (hz : z ∈ E) (hw : w ∈ E) (h : z ≠ w ∧ z ∈ ln 1 b c ∧ w ∈ ln 1 b c ∧ P u v ∈ ln 1 b c) :
    P u v ∈ pts (lns E) :=
  ⟨ln 0 1 v, ⟨isLine_ln _ _ _ (.inr one_ne_zero), _, h0, _, h1, by simp [P, ln]⟩,
    ln 1 b c, ⟨isLine_ln _ _ _ (.inl one_ne_zero), _, hz, _, hw, h.1, h.2.1, h.2.2.1⟩,
    ln_ne _ _ _, by simp [P, ln], h.2.2.2⟩

/-- the grid of points (i, j) with i ≤ k and j ≤ 2 lies in E -/
def G (k : ℕ) (E : Set (ℝ × ℝ)) : Prop :=
  ∀ i j : ℕ, i ≤ k → j ≤ 2 → P i j ∈ E

/-- the grid persists -/
lemma persist {k : ℕ} {E : Set (ℝ × ℝ)} (hG : G k E) (hk : 1 ≤ k) : G k (pts (lns E)) :=
  fun i j hi hj => cross i j 0 i (hG 0 j (by omega) hj) (hG 1 j hk hj) (hG i 0 hi (by omega))
    (hG i 1 hi (by omega)) (by simp [P, ln])

lemma step (k : ℕ) (E : Set (ℝ × ℝ)) (hG : G (k + 1) E) :
    G (k + 2) (pts (lns (pts (lns E)))) := by
  have hG1 := persist hG (by omega)
  intro i j hi hj
  rcases hi.lt_or_eq with hlt | rfl
  · exact persist hG1 (by omega) i j (by omega) hj
  refine cross (k + 2) j 0 (k + 2 : ℕ) (hG1 0 j (by omega) hj) (hG1 1 j (by omega) hj)
    (cross (k + 2) 0 1 (k + 2) (hG 0 0 (by omega) (by omega)) (hG 1 0 (by omega) (by omega))
      (hG k 2 (by omega) le_rfl) (hG (k + 1) 1 le_rfl (by omega)) ?_)
    (cross (k + 2) 2 (-1) k (hG 0 2 (by omega) le_rfl) (hG 1 2 (by omega) le_rfl)
      (hG k 0 (by omega) (by omega)) (hG (k + 1) 1 le_rfl (by omega)) ?_) ?_
  all_goals simp [P, ln] <;> ring

/-- the starting configuration -/
def L0 : Set (Set (ℝ × ℝ)) := {ln 0 1 0, ln 0 1 1, ln 0 1 2, ln 1 0 0, ln 1 0 1}

lemma grid0 : G 1 (pts L0) := fun i j hi hj =>
  ⟨ln 0 1 j, by interval_cases j <;> simp [L0], ln 1 0 i, by interval_cases i <;> simp [L0],
    ln_ne _ _ _, by simp [P, ln]⟩

lemma grid_iter : ∀ j, G (j + 1) (pts (phi^[2 * j] L0))
  | 0 => grid0
  | j + 1 => by
    rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step j _ (grid_iter j)

end OMA.S_mo_456890

open OMA.S_mo_456890 in
theorem OMA.solution : type_of% @OMA.S_mo_456890.main := by
  have hL : ∀ l ∈ L0, IsLine l := by
    rintro l (rfl | rfl | rfl | rfl | rfl) <;> exact isLine_ln _ _ _ (by simp)
  refine ⟨L0, by simp [L0], hL, fun ⟨K, hK⟩ => ?_⟩
  refine Set.infinite_of_injective_forall_mem (s := phi^[K] L0) (f := fun i : ℕ => ln 1 0 i)
    (fun a b h => by simpa [ln] using Set.ext_iff.1 h (a, 0)) (fun i => ?_)
    (Function.Iterate.rec (fun L => L.Finite ∧ ∀ l ∈ L, IsLine l) ⟨by simp [L0], hL⟩
      (fun _ => finite_phi) K).1
  rw [← hK (2 * (i + K) + 1) (by omega), Function.iterate_succ_apply']
  exact ⟨isLine_ln _ _ _ (.inl one_ne_zero), _, grid_iter (i + K) i 0 (by omega) (by omega), _,
    grid_iter (i + K) i 1 (by omega) (by omega), by simp [P, ln]⟩
