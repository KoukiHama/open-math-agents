import OMAStatements.S_oeis_a143515

-- Problem: oeis-a143515
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a143515.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace A143515
open Real goldenRatio Function

noncomputable def num (q : ℕ) : ℕ := ⌊q * φ⌋₊ + 1

noncomputable def err (x : ℕ × ℕ) : ℝ := x.2 - x.1 * φ

noncomputable def beta : ℝ := 2 - φ

theorem beta_pos : 0 < beta := sub_pos.2 goldenRatio_lt_two

theorem beta_lt : beta < 1 := by unfold beta; linarith [one_lt_goldenRatio]

theorem num_valid (q : ℕ) : err (q,num q) ≤ 1 := by
  have := Nat.floor_le (by positivity : 0 ≤ q * φ)
  simp [err, num]; linarith

theorem num_err_pos (q : ℕ) : 0 < err (q,num q) :=
  sub_pos.2 (by simpa [num] using Nat.lt_floor_add_one (q * φ))

def T : AddHom (ℕ × ℕ) (ℕ × ℕ) :=
  ⟨fun x => (x.1+x.2, x.1+2*x.2), fun _ _ => by ext <;> simp <;> ring⟩

theorem err_trans (x) : err (T x) = beta * err x := by
  simp [err, T, beta]; linear_combination -(x.1:ℝ) * goldenRatio_sq

theorem err_lift (j x) : err (T^[j] x) = beta^j * err x := by
  induction j <;> simp [iterate_succ_apply', err_trans, pow_succ', mul_assoc, *]

def basePt (n t : ℕ) : ℕ × ℕ := (n+2*t, 2*n+3*t)

def pt (n l : ℕ) : ℕ × ℕ := T^[l/n] (basePt n (l%n))

theorem err_base (r s : ℕ) : err (basePt r s) = (r-s)*beta + s*beta^2 := by
  simp [err, basePt, beta]; linear_combination -(s:ℝ) * goldenRatio_sq

theorem at_index {n : ℕ} (hn : 0 < n) (j : ℕ) {t : ℕ} (ht : t < n) :
    pt n (t+n*j) = T^[j] (basePt n t) := by
  simp [pt, Nat.add_mul_div_left, hn, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht]

theorem aligned {n : ℕ} (hn : 0 < n) (l : ℕ) :
    pt n (l+1) = T^[l/n] (basePt n (l%n+1)) := by
  have := Nat.mod_add_div l n
  obtain h | h : l%n+1 < n ∨ l%n+1 = n := Nat.lt_or_eq_of_le (Nat.mod_lt l hn)
  · rw [← at_index hn _ h]; congr 1; omega
  · rw [h, show l+1 = 0+n*(l/n+1) by rw [Nat.mul_succ]; omega, at_index hn _ hn, iterate_succ_apply]
    congr 1
    ext <;> simp [T, basePt] <;> omega

theorem step_pt {n : ℕ} (hn : 0 < n) (l : ℕ) : pt n (l+1) = pt n l + T^[l/n] (2,3) := by
  rw [aligned hn, pt, ← iterate_map_add]; rfl

theorem diff_fib (j : ℕ) : T^[j] (2,3) = (Nat.fib (2*j+3), Nat.fib (2*j+4)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply', ih]
    simp [T, Nat.fib_add_two, mul_add]; omega

theorem qmono {n : ℕ} (hn : 0 < n) : StrictMono fun l => (pt n l).1 :=
  strictMono_nat_of_lt_succ fun l => by
    rw [step_pt hn, diff_fib]
    exact Nat.lt_add_of_pos_right (Nat.fib_pos.2 (by omega))

theorem qpos {n : ℕ} (hn : 0 < n) (l : ℕ) : 0 < (pt n l).1 :=
  hn.trans_le (by simpa [pt, basePt] using (qmono hn).monotone l.zero_le)

theorem emono {n : ℕ} (hn : 0 < n) : StrictAnti fun l => err (pt n l) :=
  strictAnti_nat_of_succ_lt fun l => by
    rw [aligned hn, pt, err_lift, err_lift, err_base, err_base]
    have := mul_lt_mul_of_pos_left beta_lt beta_pos
    exact mul_lt_mul_of_pos_left (by push_cast; linarith) (pow_pos beta_pos _)

theorem epos {n : ℕ} (hn : 0 < n) (l : ℕ) : 0 < err (pt n l) := by
  have := sub_pos.2 (Nat.cast_lt.2 (Nat.mod_lt l hn) : ((l%n : ℕ):ℝ) < n)
  have := beta_pos
  rw [pt, err_lift, err_base]
  positivity

theorem point_num {n l : ℕ} (hn : 0 < n) (h : err (pt n l) ≤ 1) :
    num (pt n l).1 = (pt n l).2 := by
  have := epos hn l
  have := num_valid (pt n l).1
  have := num_err_pos (pt n l).1
  simp only [err] at *
  exact le_antisymm (Nat.lt_add_one_iff.1 (by rify; linarith))
    (Nat.lt_add_one_iff.1 (by rify; linarith))

theorem eventual {n : ℕ} (hn : 0 < n) : ∃ l, err (pt n l) ≤ 1 := by
  have h : 0 < n*beta := mul_pos (Nat.cast_pos.2 hn) beta_pos
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (inv_pos.2 h) beta_lt
  refine ⟨0+n*j, ?_⟩
  rw [inv_eq_one_div, lt_div_iff₀ h] at hj
  rw [at_index hn j hn, err_lift, err_base]
  simpa using hj.le

theorem shrink {n m : ℕ} (hn : 0 < n) (hm : n ≤ m) (l : ℕ) :
    ∃ k, (pt n k).1 ≤ (pt m l).1 ∧ err (pt n k) ≤ err (pt m l) := by
  have := Nat.mod_lt l (hn.trans_le hm)
  obtain ⟨c, hc, hcb, ha⟩ : ∃ c < n, c ≤ l%m ∧ n+l%m ≤ m+c :=
    ⟨min (l%m) (n-1), by omega, by omega, by omega⟩
  refine ⟨c+n*(l/m), ?_⟩
  rw [at_index hn _ hc, pt, err_lift, err_lift, err_base, err_base]
  constructor
  · obtain ⟨z, hz⟩ := exists_add_of_le (show basePt n c ≤ basePt m (l%m) from
      ⟨by dsimp [basePt]; omega, by dsimp [basePt]; omega⟩)
    rw [hz, iterate_map_add]
    exact Nat.le_add_right _ _
  · have := beta_pos
    have : (c:ℝ) ≤ (l%m : ℕ) := mod_cast hcb
    have : (n:ℝ)-c ≤ m-(l%m : ℕ) := by
      have : (n:ℝ)+(l%m : ℕ) ≤ m+c := mod_cast ha
      linarith
    gcongr

theorem cone_bound (j n t : ℕ) : (T^[j] (basePt n t)).2 ≤ 2*(T^[j] (basePt n t)).1 := by
  cases j <;> simp [iterate_succ_apply', T, basePt] <;> omega

theorem trans_injective : Injective T := fun x y e => by
  simp [T, Prod.ext_iff] at e ⊢; omega

theorem cone_unique {n t m s j k : ℕ} (ht : t < n) (hs : s < m)
    (e : T^[j] (basePt n t) = T^[k] (basePt m s)) : n = m := by
  wlog h : j ≤ k generalizing n t m s j k
  · exact (this hs ht e.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [iterate_add_apply] at e
  replace e := trans_injective.iterate j e
  cases d with
  | zero => simp [basePt] at e; omega
  | succ d =>
    have := cone_bound d m s
    rw [iterate_succ_apply'] at e
    generalize T^[d] (basePt m s) = y at e this
    simp [basePt, T] at e
    omega

theorem cone_rep (q : ℕ) : ∀ p : ℕ, 0 < q → 0 < err (q,p) → p ≤ 2*q →
    ∃ n t j : ℕ, t < n ∧ T^[j] (basePt n t) = (q,p) := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro p hq he hu
    by_cases hs : 5*q < 3*p
    · refine ⟨2*p-3*q, 2*q-p, 0, by omega, ?_⟩
      ext <;> dsimp [basePt] <;> omega
    · have : q < p := mod_cast
        (le_mul_of_one_le_right q.cast_nonneg one_lt_goldenRatio.le).trans_lt (sub_pos.1 he)
      have inv : T (2*q-p,p-q) = (q,p) := by
        ext <;> dsimp [T] <;> omega
      rw [← inv, err_trans] at he
      obtain ⟨n,t,j,ht,hy⟩ := ih (2*q-p) (by omega) (p-q) (by omega)
        (pos_of_mul_pos_right he beta_pos.le) (by omega)
      exact ⟨n,t,j+1,ht,by rw [iterate_succ_apply', hy, inv]⟩

theorem cover {q : ℕ} (hq : 0 < q) : ∃ n l, 0 < n ∧ pt n l = (q,num q) := by
  have : num q ≤ 2*q := (Nat.floor_lt (by positivity)).2 (by
    push_cast; nlinarith [(Nat.cast_pos.2 hq : (0:ℝ) < q), goldenRatio_lt_two])
  obtain ⟨n,t,j,ht,h⟩ := cone_rep q (num q) hq (num_err_pos q) this
  exact ⟨n,t+n*j,by omega,(at_index (by omega) j ht).trans h⟩

noncomputable def headIndex (n : ℕ) : ℕ := sInf {l | err (pt n l) ≤ 1}

theorem tail_valid {n : ℕ} (hn : 0 < n) (k : ℕ) : err (pt n (headIndex n + k)) ≤ 1 :=
  ((emono hn).antitone (Nat.le_add_right _ _)).trans (Nat.sInf_mem (eventual hn))

theorem fract_num (q : ℕ) : Int.fract (q * φ) = 1 - err (q,num q) := by
  have := natCast_floor_eq_intCast_floor (by positivity : 0 ≤ q * φ)
  simp [Int.fract, err, num, ← this]; ring

theorem tail_fract {n : ℕ} (hn : 0 < n) (k : ℕ) :
    Int.fract ((pt n (headIndex n + k)).1 * φ) = 1 - err (pt n (headIndex n + k)) := by
  rw [fract_num, point_num hn (tail_valid hn k)]

def Fresh (D : ℕ → ℕ → ℕ) (n q : ℕ) : Prop :=
  ∀ m, 1 ≤ m → m < n → ∀ j, 1 ≤ j → D m j ≠ q

def Row (D : ℕ → ℕ → ℕ) (n : ℕ) : Prop := ∀ k, D n (k+1) = (pt n (headIndex n + k)).1

theorem fresh_layer {D : ℕ → ℕ → ℕ} {n i : ℕ} (hn : 0 < n)
    (prev : ∀ m < n, 0 < m → Row D m)
    (hv : err (pt n i) ≤ 1) : Fresh D n (pt n i).1 := by
  intro m hm hmn j hj he
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [prev m hmn hm k] at he
  have hp := (point_num hm (tail_valid hm k)).symm.trans ((congrArg num he).trans (point_num hn hv))
  exact hmn.ne (cone_unique (Nat.mod_lt _ hm) (Nat.mod_lt _ hn) (Prod.ext he hp))

theorem reduce_fresh {D : ℕ → ℕ → ℕ} {n q : ℕ} (hn : 0 < n)
    (prev : ∀ m < n, 0 < m → Row D m)
    (hq : 0 < q) (hf : Fresh D n q) :
    ∃ i, headIndex n ≤ i ∧ (pt n i).1 ≤ q ∧ err (pt n i) ≤ err (q, num q) := by
  obtain ⟨m, l, hm, hp⟩ := cover hq
  have hv : err (pt m l) ≤ 1 := by rw [hp]; exact num_valid q
  have hnm : n ≤ m := by
    by_contra! hmn
    have hl : headIndex m ≤ l := Nat.sInf_le hv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
    apply hf m hm hmn (k+1) (by omega)
    rw [prev m hmn hm k, hp]
  obtain ⟨i, hiq, hie⟩ := shrink hn hnm l
  rw [hp] at hiq hie
  exact ⟨i, Nat.sInf_le (hie.trans (num_valid q)), hiq, hie⟩

theorem enumerate_rows (D : ℕ → ℕ → ℕ)
    (hfirst : ∀ n, 1 ≤ n → D n 1 = sInf {q : ℕ | 0 < q ∧ Fresh D n q})
    (hnext : ∀ n k, 1 ≤ n → 1 ≤ k → D n (k+1) = sInf {q : ℕ | 0 < q ∧
      Fresh D n q ∧ Int.fract (q * φ) > Int.fract (D n k * φ)}) :
    ∀ n, 0 < n → Row D n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n prev =>
    intro hn k
    induction k with
    | zero =>
      refine (hfirst n hn).trans (IsLeast.csInf_eq ⟨⟨qpos hn _, fresh_layer hn prev (tail_valid hn 0)⟩, ?_⟩)
      rintro q ⟨hq, hf⟩
      obtain ⟨i, hi, hq', _⟩ := reduce_fresh hn prev hq hf
      exact ((qmono hn).monotone hi).trans hq'
    | succ k ih =>
      rw [hnext n (k+1) hn (by omega), ih]
      refine IsLeast.csInf_eq ⟨⟨qpos hn _, fresh_layer hn prev (tail_valid hn (k+1)), ?_⟩, ?_⟩
      · rw [tail_fract hn (k+1), tail_fract hn k]
        exact sub_lt_sub_left (emono hn (Nat.lt_add_one (headIndex n + k))) _
      · rintro q ⟨hq, hf, hfrac⟩
        obtain ⟨i, _, hiq, hie⟩ := reduce_fresh hn prev hq hf
        rw [fract_num q, tail_fract hn k] at hfrac
        have hlt : headIndex n + k < i := by
          by_contra! hle
          have := (emono hn).antitone hle
          linarith
        exact ((qmono hn).monotone hlt).trans hiq

end A143515

open A143515 in
theorem OMA.solution : type_of% @OMA.S_oeis_a143515.main := by
  intro D hfirst hnext n k hn hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have row := enumerate_rows D hfirst hnext n hn
  have hp (j) : OMA.S_oeis_a143515.N D n (j+1) = (pt n (headIndex n+j)).2 :=
    (congrArg num (row j)).trans (point_num hn (tail_valid hn j))
  rw [hp, hp, row, row, ← add_assoc, step_pt hn]
  generalize headIndex n+j = i
  refine ⟨⟨2*(i/n)+3, by omega, by simp [diff_fib]⟩, ?_⟩
  unfold pt
  generalize i/n = a
  induction a with
  | zero => simp [basePt]; ring
  | succ a ih =>
    rw [← ih]
    simp [Function.iterate_succ_apply', T]
    ring
