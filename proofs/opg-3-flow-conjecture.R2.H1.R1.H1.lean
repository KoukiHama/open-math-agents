import OMAReductions.R_opg_3_flow_conjecture_R2_H1_R1
import Mathlib

/-!
# A modulo 3 orientation gives a nowhere-zero 3-flow

Credit: @mht77

This proves step `H1` of `opg-3-flow-conjecture.R2.H1.R1`: a finite multigraph (loops allowed)
with an orientation in which out-degree and in-degree agree modulo 3 at every vertex has a
nowhere-zero integer 3-flow.

Literature. This is the case k = 3 of Tutte's theorem that a multigraph with a nowhere-zero flow
modulo k has a nowhere-zero integer k-flow (R. Diestel, Graph Theory, Theorem 6.3.3, attributed
there to Tutte 1950). It is a known result.

Proof. Call `f : E → ℤ` admissible if every value is one of 1, 2, -1, -2 and the net outflow
`net f v` is divisible by 3 at every vertex. The orientation gives an admissible `f`; take one
minimising the sum of `|net f v|`. If some `x` has positive net outflow, the vertices reachable
from `x` along edges in the direction of positive flow have total net outflow at most 0, so one
of them, `w`, has negative net outflow (`exists_neg`). By induction along the walk, 3 units of net
outflow can be moved from `x` to any reachable vertex, changing `f` only on edges inside the set of
vertices treated so far (`shift`). Moving them to `w` lowers the sum.
-/

namespace OMA.Flow3Tutte

open Finset Relation

variable {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V) (f : E → ℤ)

/-- Net outflow of `f` at `v`. -/
def net (v : V) : ℤ :=
  ∑ e, f e * ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0))

/-- Values in `{1, 2, -1, -2}` and net outflow divisible by 3 everywhere. -/
def Adm : Prop := (∀ e, f e ≠ 0 ∧ -3 < f e ∧ f e < 3) ∧ ∀ v, 3 ∣ net tail head f v

/-- Some edge carries positive flow from `u` to `w`. -/
def Stp (u w : V) : Prop :=
  ∃ e, (0 < f e ∧ tail e = u ∧ head e = w) ∨ (f e < 0 ∧ head e = u ∧ tail e = w)

lemma exists_neg [Fintype V] (x : V) (hx : 0 < net tail head f x) :
    ∃ w, ReflTransGen (Stp tail head f) x w ∧ net tail head f w < 0 := by
  classical
  by_contra! h
  refine (sum_pos' (s := univ.filter (ReflTransGen (Stp tail head f) x))
    (f := net tail head f) (by simpa using h) ⟨x, by simp [ReflTransGen.refl], hx⟩).not_ge ?_
  unfold net
  rw [sum_comm]
  refine sum_nonpos fun e _ => ?_
  simp [← mul_sum]
  split_ifs with ht hh hh
  · simp
  · have : ¬0 < f e := fun h => hh (ht.tail ⟨e, .inl ⟨h, rfl, rfl⟩⟩)
    omega
  · have : ¬f e < 0 := fun h => ht (hh.tail ⟨e, .inr ⟨h, rfl, rfl⟩⟩)
    omega
  · simp

/-- Three units of net outflow can be moved from `x` to any vertex reachable from `x`. -/
lemma shift [DecidableEq E] (hf : Adm tail head f) (x w : V)
    (hw : ReflTransGen (Stp tail head f) x w) :
    ∃ T : Set V, w ∈ T ∧ ∀ z ∈ T, ∃ g, Adm tail head g ∧
      (∀ e, tail e ∉ T ∨ head e ∉ T → g e = f e) ∧
      ∀ v, net tail head g v =
        net tail head f v - (if x = v then 3 else 0) + (if z = v then 3 else 0) := by
  induction hw with
  | refl =>
    exact ⟨{x}, rfl, fun z hz => ⟨f, hf, fun _ _ => rfl, fun v => by rw [hz]; ring⟩⟩
  | @tail u w _ hs ih =>
    obtain ⟨T, hu, hT⟩ := ih
    by_cases hw : w ∈ T
    · exact ⟨T, hw, hT⟩
    refine ⟨insert w T, .inl rfl, Set.forall_mem_insert.2 ⟨?_, fun z hz => ?_⟩⟩
    · obtain ⟨g, hg, hgf, hnet⟩ := hT u hu
      obtain ⟨e, he⟩ := hs
      have hge : g e = f e := hgf e (by rcases he with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [hw])
      rw [← hge] at he
      have h' : ∀ d v, net tail head (g + Pi.single e d) v =
          net tail head g v + d * ((if tail e = v then 1 else 0) - (if head e = v then 1 else 0)) := by
        intro d v
        simp [net, add_mul, sum_add_distrib, Pi.single_apply]
      refine ⟨g + Pi.single e (if 0 < g e then -3 else 3), ⟨fun a => ?_, fun v => ?_⟩,
        fun a ha => ?_, fun v => ?_⟩
      · obtain rfl | h := eq_or_ne a e
        · have := hg.1 a
          simp
          split_ifs <;> omega
        · simpa [h] using hg.1 a
      · have := hg.2 v
        rw [h']
        split_ifs <;> omega
      · have h : a ≠ e := by
          rintro rfl
          rcases he with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ <;> simp [hu] at ha
        simpa [h] using hgf a (ha.imp (mt .inr) (mt .inr))
      · rw [h', hnet]
        rcases he with ⟨h0, rfl, rfl⟩ | ⟨h0, rfl, rfl⟩
        all_goals split_ifs <;> omega
    · obtain ⟨g, hg, hgf, hnet⟩ := hT z hz
      exact ⟨g, hg, fun a ha => hgf a (ha.imp (mt .inr) (mt .inr)), hnet⟩

end OMA.Flow3Tutte

open OMA.Flow3Tutte Finset in
theorem OMA.solution : OMA.R_opg_3_flow_conjecture_R2_H1_R1.H1 := by
  intro V E _ _ _ tail head ⟨o, ho⟩
  classical
  obtain ⟨f, hf, hmin⟩ := (measure fun f : E → ℤ => ∑ v, (net tail head f v).natAbs).wf.has_min
    {f | Adm tail head f} ⟨fun e => if o e then 1 else -1, fun e => by cases h : o e <;> simp [h],
    fun v => by
      refine (Int.modEq_iff_dvd.1 (Int.natCast_modEq_iff.2 (ho v)).symm).trans (dvd_of_eq ?_)
      simp only [net, natCast_card_filter, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by cases o e <;> simp⟩
  have hle : ∀ x, net tail head f x ≤ 0 := by
    intro x
    by_contra hx
    obtain ⟨w, hw, hneg⟩ := exists_neg tail head f x (by omega)
    obtain ⟨T, hwT, hT⟩ := shift tail head f hf x w hw
    obtain ⟨g, hg, -, hnet⟩ := hT w hwT
    have hxw : w ≠ x := by rintro rfl; omega
    apply hmin g hg
    show (∑ v, (net tail head g v).natAbs) < ∑ v, (net tail head f v).natAbs
    refine sum_lt_sum (fun v _ => ?_) ⟨x, mem_univ _, ?_⟩
    · have := hf.2 v
      rw [hnet]
      split_ifs <;> subst_vars <;> omega
    · have := hf.2 x
      rw [hnet, if_pos rfl, if_neg hxw]
      omega
  refine ⟨f, fun e => ⟨abs_pos.2 (hf.1 e).1, abs_lt.2 (hf.1 e).2⟩, fun v => ?_⟩
  have h0 : ∑ v, net tail head f v = 0 := by
    unfold net
    rw [sum_comm]
    simp [← mul_sum]
  have := (sum_eq_zero_iff_of_nonpos fun v _ => hle v).1 h0 v (mem_univ v)
  simp [net, mul_sub, sum_sub_distrib, sub_eq_zero] at this
  simp [sum_filter, this]
