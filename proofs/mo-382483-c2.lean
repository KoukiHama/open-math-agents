import OMAStatements.S_mo_382483_c2
import Mathlib

/-!
Refutation of both claims of the completing edition of MathOverflow 382483, on one chain.

The chain is the three-state chain of the parent's disproof on main (@xor2k, PR #93128) with the
fast rates lowered from 200 to 100: R(0,1) = R(2,1) = 1, R(1,0) = R(1,2) = 100,
pi = (100, 1, 100)/201. With u = e^{-t} the density is f_t = q u, where
  q u = (1 - 49u/50 + 9u^201/5000, 1 - 9u^201/25, 1 + 49u/50 + 9u^201/5000).
Both D(sqrt f_t) and E(f_t) are larger at t = log(100/99) than at t = 0: D by bounding the square
roots (`sb`), E by bounding the logarithms against powers of 2 (`lg`).
-/

noncomputable def OMA.P_mo_382483_c2.q (u : ℝ) (x : Fin 3) : ℝ :=
  1 + ![-49, 0, 49] x / 50 * u + ![9, -1800, 9] x / 5000 * u ^ 201

theorem OMA.P_mo_382483_c2.sb (a b u : ℝ) (x : Fin 3)
    (h : 0 ≤ b ∧ a ^ 2 ≤ OMA.P_mo_382483_c2.q u x ∧ OMA.P_mo_382483_c2.q u x ≤ b ^ 2 := by
      simp [OMA.P_mo_382483_c2.q] <;> norm_num) :
    a ≤ √(OMA.P_mo_382483_c2.q u x) ∧ √(OMA.P_mo_382483_c2.q u x) ≤ b :=
  ⟨Real.le_sqrt_of_sq_le h.2.1, Real.sqrt_le_iff.2 ⟨h.1, h.2.2⟩⟩

theorem OMA.P_mo_382483_c2.lg (n : ℤ) (u : ℝ) (x : Fin 3)
    (h : 0 < OMA.P_mo_382483_c2.q u x := by simp [OMA.P_mo_382483_c2.q] <;> norm_num) :
    n * Real.log 2 + (1 - 2 ^ n / OMA.P_mo_382483_c2.q u x) ≤ Real.log (OMA.P_mo_382483_c2.q u x) ∧
      Real.log (OMA.P_mo_382483_c2.q u x) ≤ n * Real.log 2 + (OMA.P_mo_382483_c2.q u x / 2 ^ n - 1) := by
  have h' : 0 < OMA.P_mo_382483_c2.q u x / 2 ^ n := by positivity
  have a := Real.one_sub_inv_le_log_of_pos h'
  have b := Real.log_le_sub_one_of_pos h'
  simp only [Real.log_div h.ne' (zpow_ne_zero n two_ne_zero), Real.log_zpow, inv_div] at a b
  constructor <;> linarith

open OMA.P_mo_382483_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382483_c2.main) := by
  let w : Fin 3 → ℝ := ![100 / 201, 1 / 201, 100 / 201]
  have ht : (0 : ℝ) ≤ Real.log (100 / 99) := Real.log_nonneg (by norm_num)
  rintro (h | h)
  all_goals
    refine (h (Fin 3) ![![0, 1, 0], ![100, 0, 100], ![0, 1, 0]] w (fun t x => w x * q (Real.exp (-t)) x) ?_
      (fun x y => by refine .trans (b := 1) ?_ ?_ <;> [fin_cases x; fin_cases y] <;> first | rfl | exact .single (by simp))
      ?_ ?_ ?_ ?_ ?_
      (fun t _ x => by
        have d := (hasDerivAt_neg t).exp
        refine ((((d.const_mul _).const_add 1).add ((d.pow 201).const_mul _)).const_mul _).congr_deriv ?_ |>.hasDerivWithinAt
        fin_cases x <;> simp [q, w, Fin.sum_univ_succ] <;> ring)
      Set.self_mem_Ici ht ht).not_gt ?_
    iterate 6 norm_num [w, q, Fin.forall_fin_succ, Fin.sum_univ_succ]
    simp (disch := norm_num [w]) only [Fin.sum_univ_succ, mul_div_cancel_left₀, Real.exp_neg, Real.exp_log]
    simp [w]
  · obtain ⟨_, _⟩ := sb (1 / 7) (1 / 6) 1 0
    obtain ⟨_, _⟩ := sb (4 / 5) (4 / 5) 1 1
    obtain ⟨_, _⟩ := sb (7 / 5) (141 / 100) 1 2
    obtain ⟨_, _⟩ := sb 0 (7 / 40) (99 / 100) 0
    obtain ⟨_, _⟩ := sb (39 / 40) (49 / 50) (99 / 100) 1
    obtain ⟨_, _⟩ := sb (7 / 5) 2 (99 / 100) 2
    nlinarith
  · have a := (lg (-5) 1 0).1
    have b := (lg 0 1 1).1
    have c := (lg 1 1 2).2
    have d := (lg (-5) (99 / 100) 0).2
    have e := (lg 0 (99 / 100) 1).2
    have f := (lg 1 (99 / 100) 2).1
    norm_num [q, Matrix.cons_val_two] at a b c d e f ⊢
    linarith [Real.log_two_gt_d9]
