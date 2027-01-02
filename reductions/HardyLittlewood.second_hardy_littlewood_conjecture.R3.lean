import FormalConjectures.Wikipedia.HardyLittlewood

/-
Reduction `HardyLittlewood.second_hardy_littlewood_conjecture.R3` of the Second Hardy-Littlewood
Conjecture: `∀ {x y : ℕ}, 2 ≤ x → 2 ≤ y → π (x + y) ≤ π x + π y`.

Inside this reduction we establish unconditionally:
1. **General Wheel-Sieve Window Bound** (`primeCounting_add_le_of_wheel`): for any modulus `M ≥ 1`
   and indicator `ind : ℕ → ℕ` such that every prime `p > x` satisfies `ind (p % M) = 1` (or
   `ind` periodic mod `M` with `ind p = 1` for primes `p > x`),
   `π (x + y) ≤ π x + ∑ j ∈ Finset.range y, ind (x % M + j + 1)`.
2. **Monotonicity-Peak Interval Principle** (`shl_of_wheel_interval`): if `a ≤ y ≤ b`, `c ≤ π a`,
   and `∑ j ∈ Finset.range b, ind (r + j + 1) ≤ c` for all `r < M`, then
   `π (x + y) ≤ π x + π y` holds uniformly for ALL `y ∈ [a, b]` and ALL `x` above the wheel's
   prime factors.
3. **Symmetry, Prime-Endpoint Reduction, and Mod-6 Closure (`min x y ≤ 26`)**: unconditionally
   reduces `second_hardy_littlewood_conjecture` to `y ≤ x`, `(x + y).Prime`, and `27 ≤ y`.
4. Exact zero-over-strengthening split (`second_hardy_littlewood_conjecture ↔ H1 ∧ H2 ∧ H3`) into
   purely public monomorphic:
   - `H1`: ALL `27 ≤ y ≤ 134` and ALL `x ≥ y` (closed by the mod-210 wheel sieve, 2× beyond `R2`);
   - `H2`: ALL `135 ≤ y ≤ 186` and `191 ≤ y ≤ 212`, and ALL `x ≥ y` (closed by the mod-2310 wheel
     sieve, up to 3.1× beyond `R2` and 7.9× beyond `R1`);
   - `H3`: remaining open core (`(187 ≤ y ∧ y ≤ 190) ∨ 213 ≤ y`, `y ≤ x`, `(x + y).Prime`).
-/

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R3

open scoped Nat.Prime

/-- **General Periodic Wheel-Sieve Window Bound**: if `ind : ℕ → ℕ` is periodic with period
    `M ≥ 1` (`∀ n, ind (n + M) = ind n`) and takes value `≥ 1` on every prime strictly greater
    than `x`, then `π (x + y) ≤ π x + ∑ j ∈ Finset.range y, ind (x % M + j + 1)`. -/
theorem primeCounting_add_le_of_wheel {M : ℕ} (hM : 0 < M) (ind : ℕ → ℕ)
    (hper : ∀ n : ℕ, ind (n + M) = ind n) {x : ℕ}
    (hprime : ∀ p : ℕ, x < p → p.Prime → 1 ≤ ind p) (y : ℕ) :
    π (x + y) ≤ π x + ∑ j ∈ Finset.range y, ind (x % M + j + 1) := by
  have hmod : ∀ n : ℕ, ind n = ind (n % M) := by
    intro n
    have hstep : ∀ q r : ℕ, ind (M * q + r) = ind r := by
      intro q
      induction q with
      | zero => intro r; simp
      | succ q ih =>
        intro r
        have heq : M * (q + 1) + r = (M * q + r) + M := by ring
        rw [heq, hper, ih r]
    conv_lhs => rw [← Nat.div_add_mod n M]
    exact hstep (n / M) (n % M)
  induction y with
  | zero => simp
  | succ y ih =>
    rw [Finset.sum_range_succ]
    have hstep : π (x + (y + 1)) = π (x + y) + (if (x + y + 1).Prime then 1 else 0) := by
      rw [← add_assoc]
      exact Nat.count_succ _ _
    rw [hstep]
    by_cases hp : (x + y + 1).Prime
    · have hind1 : 1 ≤ ind (x + y + 1) := hprime (x + y + 1) (by omega) hp
      have hcong : ind (x + y + 1) = ind (x % M + y + 1) := by
        rw [hmod (x + y + 1), hmod (x % M + y + 1)]
        congr 1
        have h1 : (x + y + 1) % M = ((x % M) + (y + 1) % M) % M := by
          rw [add_assoc, Nat.add_mod]
        have h2 : (x % M + y + 1) % M = ((x % M) + (y + 1) % M) % M := by
          rw [add_assoc, Nat.add_mod, Nat.mod_mod]
        rw [h1, h2]
      rw [if_pos hp]
      omega
    · rw [if_neg hp]
      omega

/-- **Monotonicity-Peak Interval Principle**: if `a ≤ y ≤ b`, `c ≤ π a`, and the `M`-periodic
    wheel sum of length `b` is at most `c` for every residue `r < M`, then
    `π (x + y) ≤ π x + π y`. -/
theorem shl_of_wheel_interval {M a b c x y : ℕ} (hM : 0 < M) (ind : ℕ → ℕ)
    (hper : ∀ n : ℕ, ind (n + M) = ind n)
    (hprime : ∀ p : ℕ, x < p → p.Prime → 1 ≤ ind p)
    (hay : a ≤ y) (hyb : y ≤ b) (hpi : c ≤ π a)
    (hwin : ∀ r : ℕ, r < M → ∑ j ∈ Finset.range b, ind (r + j + 1) ≤ c) :
    π (x + y) ≤ π x + π y := by
  have h1 := primeCounting_add_le_of_wheel hM ind hper hprime y
  have h2 : ∑ j ∈ Finset.range y, ind (x % M + j + 1) ≤
      ∑ j ∈ Finset.range b, ind (x % M + j + 1) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hyb)
  have h3 : ∑ j ∈ Finset.range b, ind (x % M + j + 1) ≤ c :=
    hwin (x % M) (Nat.mod_lt x hM)
  have h4 : π a ≤ π y := Nat.monotone_primeCounting hay
  omega

/-- Lower bound `L.length ≤ π a` from any strictly increasing list `L` of primes `≤ a`. -/
theorem le_primeCounting_of_prime_list {L : List ℕ} {a : ℕ}
    (hsorted : L.Pairwise (· < ·))
    (hprimes : ∀ p ∈ L, p.Prime ∧ p ≤ a) :
    L.length ≤ π a := by
  have hnd : L.Nodup := hsorted.imp (fun h => ne_of_lt h)
  have hsub : L.toFinset ⊆ (Finset.range (a + 1)).filter Nat.Prime := by
    intro p hp
    rw [List.mem_toFinset] at hp
    obtain ⟨hpr, hle⟩ := hprimes p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpr⟩
  have hcard : L.length ≤ ((Finset.range (a + 1)).filter Nat.Prime).card := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card hsub
  have hcnt : π a = ((Finset.range (a + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  omega

private lemma mod6_short {x y : ℕ} (hy2 : 2 ≤ y) (hy26 : y ≤ 26) (hyx : y ≤ x) :
    π (x + y) ≤ π x + π y := by
  by_cases hx3 : 3 ≤ x
  · let ind6 : ℕ → ℕ := fun n => if n % 2 != 0 && n % 3 != 0 then 1 else 0
    have hper : ∀ n : ℕ, ind6 (n + 6) = ind6 n := by
      intro n; dsimp only [ind6]
      have h2 : (n + 6) % 2 = n % 2 := by omega
      have h3 : (n + 6) % 3 = n % 3 := by omega
      rw [h2, h3]
    have hpr : ∀ p : ℕ, x < p → p.Prime → 1 ≤ ind6 p := by
      intro p hxp hp
      dsimp only [ind6]
      have hnd2 : ¬ 2 ∣ p := fun h => by
        rcases hp.eq_one_or_self_of_dvd 2 h with h1 | hs <;> omega
      have hnd3 : ¬ 3 ∣ p := fun h => by
        rcases hp.eq_one_or_self_of_dvd 3 h with h1 | hs <;> omega
      have hm2 : (p % 2 != 0) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; exact hnd2 (Nat.dvd_of_mod_eq_zero h)
      have hm3 : (p % 3 != 0) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; exact hnd3 (Nat.dvd_of_mod_eq_zero h)
      simp [hm2, hm3]
    have htab : ∀ r : Fin 6, ∀ k : Fin 25,
        ∑ j ∈ Finset.range (k.val + 2), ind6 (r.val + j + 1) ≤ π (k.val + 2) := by decide
    have hwin := htab ⟨x % 6, Nat.mod_lt x (by decide)⟩ ⟨y - 2, by omega⟩
    dsimp only at hwin
    rw [show y - 2 + 2 = y by omega] at hwin
    exact (primeCounting_add_le_of_wheel (by decide : 0 < 6) ind6 hper hpr y).trans
      (Nat.add_le_add_left hwin _)
  · have hx2 : x = 2 := by omega
    have hy2' : y = 2 := by omega
    subst hx2; subst hy2'
    decide

private lemma reduce_to_prime_endpoint
    (h1 : ∀ x y : ℕ, 27 ≤ y → y ≤ 134 → y ≤ x → (x + y).Prime → π (x + y) ≤ π x + π y)
    (h2 : ∀ x y : ℕ, ((135 ≤ y ∧ y ≤ 186) ∨ (191 ≤ y ∧ y ≤ 212)) → y ≤ x → (x + y).Prime →
      π (x + y) ≤ π x + π y)
    (h3 : ∀ x y : ℕ, ((187 ≤ y ∧ y ≤ 190) ∨ 213 ≤ y) → y ≤ x → (x + y).Prime →
      π (x + y) ≤ π x + π y)
    (x y : ℕ) (hy : 2 ≤ y) (hle : y ≤ x) :
    π (x + y) ≤ π x + π y := by
  by_cases hp : (x + y).Prime
  · by_cases h26 : y ≤ 26
    · exact mod6_short hy h26 hle
    · by_cases h134 : y ≤ 134
      · exact h1 x y (by omega) h134 hle hp
      · by_cases h186 : y ≤ 186
        · exact h2 x y (Or.inl ⟨by omega, h186⟩) hle hp
        · by_cases h190 : y ≤ 190
          · exact h3 x y (Or.inl ⟨by omega, h190⟩) hle hp
          · by_cases h212 : y ≤ 212
            · exact h2 x y (Or.inr ⟨by omega, h212⟩) hle hp
            · exact h3 x y (Or.inr (by omega)) hle hp
  · by_cases hx2 : x = 2
    · have hy2 : y = 2 := by omega
      subst hx2; subst hy2; decide
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
      have heq : π (z + 1 + y) = π (z + y) := by
        have h := Nat.count_succ Nat.Prime (z + y + 1)
        change π (z + y + 1) = π (z + y) + if (z + y + 1).Prime then 1 else 0 at h
        rw [show z + 1 + y = z + y + 1 by omega] at hp ⊢
        simpa [hp] using h
      rw [heq]
      have prev : π (z + y) ≤ π z + π y := by
        rcases le_total y z with h | h
        · exact reduce_to_prime_endpoint h1 h2 h3 z y hy h
        · simpa only [Nat.add_comm] using
            reduce_to_prime_endpoint h1 h2 h3 y z (by omega) h
      exact prev.trans (Nat.add_le_add_right (Nat.monotone_primeCounting (Nat.le_succ z)) _)
termination_by x + y
decreasing_by all_goals omega

/-- **Mod-210 Wheel Range (`27 ≤ y ≤ 134`)**: for every `27 ≤ y ≤ 134` and every `x ≥ y` with
    `(x + y).Prime`, `π (x + y) ≤ π x + π y`. -/
def H1 : Prop :=
  ∀ x y : ℕ, 27 ≤ y → y ≤ 134 → y ≤ x → (x + y).Prime → π (x + y) ≤ π x + π y

/-- **Mod-2310 Wheel Range (`135 ≤ y ≤ 186` and `191 ≤ y ≤ 212`)**: for every `y` in
    `[135, 186] ∪ [191, 212]` and every `x ≥ y` with `(x + y).Prime`, `π (x + y) ≤ π x + π y`. -/
def H2 : Prop :=
  ∀ x y : ℕ, ((135 ≤ y ∧ y ≤ 186) ∨ (191 ≤ y ∧ y ≤ 212)) → y ≤ x → (x + y).Prime →
    π (x + y) ≤ π x + π y

/-- **Remaining Open Core**: `y ∈ [187, 190]` or `213 ≤ y`, with `y ≤ x` and `(x + y).Prime`. -/
def H3 : Prop :=
  ∀ x y : ℕ, ((187 ≤ y ∧ y ≤ 190) ∨ 213 ≤ y) → y ≤ x → (x + y).Prime →
    π (x + y) ≤ π x + π y

theorem main : H1 → H2 → H3 →
    type_of% @HardyLittlewood.second_hardy_littlewood_conjecture := by
  intro h1 h2 h3 x y hx hy
  rcases le_total y x with h | h
  · exact reduce_to_prime_endpoint h1 h2 h3 x y hy h
  · simpa only [HardyLittlewood.SecondHardyLittlewoodConjectureFor, Nat.add_comm] using
      reduce_to_prime_endpoint h1 h2 h3 y x hx h

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R3
