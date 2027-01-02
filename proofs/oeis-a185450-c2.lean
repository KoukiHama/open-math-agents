import OMAStatements.S_oeis_a185450_c2
import Mathlib.Tactic

open OMA.S_oeis_a185450_c2


private theorem oddPower (n : Nat) : ((5 : Int)^n) % 2 = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem stepScale (n : Nat) (x : Int) :
    step (n+1) (5*x) = 5 * step n x := by
  have he : (5*x) % 2 = 0 ↔ x % 2 = 0 := by omega
  unfold step
  rw [if_congr he rfl rfl]
  split
  · omega
  · have h := oddPower n
    rw [pow_succ]
    omega

private theorem closeScale (n : Nat) (r : Int) (t : Nat) (x : Int)
    (h : closes n r t x = true) :
    closes (n+1) (5*r) t (5*x) = true := by
  induction t generalizing x with
  | zero =>
    simp [closes] at h ⊢
    rw [h]
  | succ t ih =>
    simp only [closes, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    rw [stepScale]
    exact ⟨by omega, ih _ h.2⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_oeis_a185450_c2.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r ⟨t, ht, h⟩
    exact ⟨t, ht, closeScale n r t r h⟩
  · refine ⟨[-136, -10, -1, 0, 1], by decide, rfl, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
  · refine ⟨[-680, -50, -5, 0, 1, 5, 19, 23, 187, 347], by decide, rfl, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
  · refine ⟨[-3400, -3004, -250, -25, 0, 5, 7, 17, 25, 95, 115, 935, 1735], by decide, rfl, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨34, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨16, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
  · refine ⟨[-17000, -15020, -1250, -125, 0, 1, 25, 35, 47, 85, 125, 143, 475, 575, 899, 4675, 8675], by decide, rfl, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨34, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨16, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨118, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
  · refine ⟨[-85000, -75100, -6250, -625, 0, 5, 29, 125, 175, 235, 425, 569, 625, 715, 2375, 2875, 4495, 23375, 43375], by decide, rfl, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨34, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨101, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨16, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨118, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
  · refine ⟨[-425000, -375500, -31250, -3125, 0, 25, 71, 145, 625, 875, 1163, 1175, 2125, 2845, 3125, 3575, 11875, 14375, 22475, 116875, 216875], by decide, rfl, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨34, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨134, by decide, by decide⟩
    · exact ⟨101, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨16, by decide, by decide⟩
    · exact ⟨165, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨118, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
  · refine ⟨[-2125000, -1877500, -156250, -15625, 0, 125, 227, 355, 479, 725, 3125, 4375, 5815, 5875, 10625, 14225, 15625, 17875, 59375, 71875, 112375, 584375, 1084375], by decide, rfl, ?_⟩
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨34, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨7, by decide, by decide⟩
    · exact ⟨433, by decide, by decide⟩
    · exact ⟨134, by decide, by decide⟩
    · exact ⟨433, by decide, by decide⟩
    · exact ⟨101, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨16, by decide, by decide⟩
    · exact ⟨165, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨8, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨33, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨5, by decide, by decide⟩
    · exact ⟨118, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
    · exact ⟨27, by decide, by decide⟩
