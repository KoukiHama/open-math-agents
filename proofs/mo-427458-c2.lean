import OMAStatements.S_mo_427458_c2
import Mathlib.Init

open OMA.S_mo_427458_c2

private def expand (f : Coeff) : Coeff
  | [] => false
  | true :: w => f w
  | false :: w => expand f w

private def writeBits (f : Coeff) : Small := by
  refine ⟨expand f, ?_, fun _ => rfl⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, expand]
    exact ih

private theorem recover (v : Small) : writeBits (read v) = v := by
  apply Subtype.ext
  funext w
  change expand (read v) w = v.val w
  induction w with
  | nil => exact (v.property.1 0).symm
  | cons b w ih =>
    cases b
    · exact ih.trans (v.property.2 w).symm
    · rfl

theorem OMA.solution : type_of% @OMA.S_mo_427458_c2.main := by
  refine ⟨⟨writeBits, fun _ => rfl, recover⟩, ?_⟩
  rintro ⟨F,hF⟩
  let u := writeBits (fun _ => true)
  let v := writeBits (fun _ => false)
  have he : F u = F v := by
    apply Subtype.ext
    funext n
    exact ((F u).property.1 n).trans ((F v).property.1 n).symm
  have h : true = false := congrArg (fun s => read s []) (hF u v he)
  contradiction
