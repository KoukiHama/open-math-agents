import OMAStatements.S_mo_436622_c2
import Mathlib.Tactic.Abel

open OMA.S_mo_436622_c2

theorem OMA.solution : type_of% @OMA.S_mo_436622_c2.main := by
  classical
  intro G A _ _ H _ f j ρ compat cover action identity
  let d (g : G) (z : A) := ρ g z - z
  have dsub (g : G) (v w : A) : d g (v - w) = d g v - d g w := by
    dsimp [d]
    rw [map_sub]
    abel
  have liftStage {n m : ℕ} (h : n ≤ m) (x : H n) :
      ∃ y : H m, j m y = j n x := by
    induction h with
    | refl => exact ⟨x, rfl⟩
    | step h ih =>
      obtain ⟨y, hy⟩ := ih
      exact ⟨f _ y, (compat _ y).trans hy⟩
  constructor
  · intro b
    constructor
    · intro fixed
      let a : ℕ → A := fun n => Nat.rec 0 (fun k v => v - b k) n
      have step (n : ℕ) : a (n + 1) = a n - b n := rfl
      have stable {n m : ℕ} (h : n ≤ m) (x : H n) :
          d (j n x) (a m) = d (j n x) (a n) := by
        induction h with
        | refl => rfl
        | @step k h ih =>
          obtain ⟨y, hy⟩ := liftStage h x
          have zero : d (j n x) (b k) = 0 := by
            rw [← hy]
            exact sub_eq_zero.mpr (fixed k y)
          rw [step, dsub, zero, sub_zero, ih]
      choose stage rep hrep using cover
      let c (g : G) : A := d g (a (stage g))
      have localEq (n : ℕ) (x : H n) : c (j n x) = d (j n x) (a n) := by
        let g := j n x
        change d g (a (stage g)) = d g (a n)
        rcases le_total (stage g) n with h | h
        · have eq := stable h (rep g)
          rw [hrep g] at eq
          exact eq.symm
        · exact stable h x
      refine ⟨c, a, ?_, localEq, ?_⟩
      · intro g k
        let m := max (stage g) (stage k)
        obtain ⟨x, hx⟩ := liftStage (le_max_left (stage g) (stage k)) (rep g)
        obtain ⟨y, hy⟩ := liftStage (le_max_right (stage g) (stage k)) (rep k)
        have gx : j m x = g := hx.trans (hrep g)
        have ky : j m y = k := hy.trans (hrep k)
        have prod : j m (x * y) = g * k := by rw [map_mul, gx, ky]
        have cg := localEq m x
        have ck := localEq m y
        have cprod := localEq m (x * y)
        rw [gx] at cg
        rw [ky] at ck
        rw [prod] at cprod
        rw [cg, ck, cprod]
        dsimp [d]
        rw [action, map_sub]
        abel
      · intro n
        rw [step]
        abel
    · rintro ⟨c, a, _, ha, hb⟩ n x
      have left : c (j n x) = d (j n x) (a n) := ha n x
      have right : c (j n x) = d (j n x) (a (n + 1)) := by
        have eq : c (j (n + 1) (f n x)) = d (j (n + 1) (f n x)) (a (n + 1)) :=
          ha (n + 1) (f n x)
        rwa [compat] at eq
      apply sub_eq_zero.mp
      change d (j n x) (b n) = 0
      rw [hb, dsub, ← left, ← right, sub_self]
  · intro c a ha
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨fun n => a n - z, ?_, ?_⟩
      · intro n x
        have hlocal : c (j n x) = d (j n x) (a n) := ha n x
        have hglobal : c (j n x) = d (j n x) z := hz (j n x)
        apply sub_eq_zero.mp
        change d (j n x) (a n - z) = 0
        rw [dsub, ← hlocal, ← hglobal, sub_self]
      · intro n
        change a n - a (n + 1) = (a n - z) - (a (n + 1) - z)
        abel
    · rintro ⟨u, hu, diff⟩
      have const (n : ℕ) : a n - u n = a 0 - u 0 := by
        induction n with
        | zero => rfl
        | succ n ih =>
          calc
            a (n + 1) - u (n + 1) =
                (a n - u n) - ((a n - a (n + 1)) - (u n - u (n + 1))) := by abel
            _ = a 0 - u 0 := by rw [diff n, sub_self, sub_zero, ih]
      refine ⟨a 0 - u 0, ?_⟩
      intro g
      obtain ⟨n, x, rfl⟩ := cover g
      have zero : d (j n x) (u n) = 0 := sub_eq_zero.mpr (hu n x)
      change c (j n x) = d (j n x) (a 0 - u 0)
      rw [← const n, dsub, zero, sub_zero]
      exact ha n x
