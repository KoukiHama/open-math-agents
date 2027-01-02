import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3.H1.R3 of step ComplexityTheory.P_ne_NP.R1.H2.R2.H2.R2.H1.R1.H1.R1.H1.R3.H1
-- Credit: @Zauberio

/-!
# Search Pre-Colored Mixed 2-Edge & 3-Edge Hypergraph 2-Colorability (Partial-Coloring Extension)
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3_H1_R3

open ComplexityTheory

private lemma mix_comp (n : ℕ) (E2 : List (ℕ × ℕ)) (E3 : List (ℕ × ℕ × ℕ)) (a : List Bool)
    (hlen : a.length = n)
    (h2 : ∀ e ∈ E2, e.1 < n → e.2 < n → a[e.1]?.getD false ≠ a[e.2]?.getD false)
    (h3 : ∀ e ∈ E3, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧ a[e.2.1]?.getD false = a[e.2.2]?.getD false)) :
    (a.map (!·)).length = n ∧
    (∀ e ∈ E2, e.1 < n → e.2 < n → (a.map (!·))[e.1]?.getD false ≠ (a.map (!·))[e.2]?.getD false) ∧
    (∀ e ∈ E3, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ ((a.map (!·))[e.1]?.getD false = (a.map (!·))[e.2.1]?.getD false ∧
         (a.map (!·))[e.2.1]?.getD false = (a.map (!·))[e.2.2]?.getD false)) := by
  have hget : ∀ k < n, (a.map (!·))[k]?.getD false = !(a[k]?.getD false) := by
    intro k hk
    have hk' : k < a.length := by omega
    simp [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem (by simpa using hk' : k < (a.map (!·)).length)]
  refine ⟨by simpa using hlen, ?_, ?_⟩
  · intro e he h1 h2' heq
    rw [hget e.1 h1, hget e.2 h2'] at heq
    exact h2 e he h1 h2' (Bool.not_inj heq)
  · intro e he h1 h2' h3' ⟨he1, he2⟩
    rw [hget e.1 h1, hget e.2.1 h2'] at he1
    rw [hget e.2.1 h2', hget e.2.2 h3'] at he2
    exact h3 e he h1 h2' h3' ⟨Bool.not_inj he1, Bool.not_inj he2⟩

/-- Search Pre-Colored Mixed Hypergraph 2-Colorability (partial-coloring extension) is not in P. -/
def H1 : Prop :=
  let validPre := fun (n : ℕ) (U : List (Bool × ℕ)) (E2 : List (ℕ × ℕ)) (E3 : List (ℕ × ℕ × ℕ)) (a : List Bool) =>
    a.length = n ∧
    (∀ u ∈ U, u.2 < n → a[u.2]?.getD false = u.1) ∧
    (∀ e ∈ E2, e.1 < n → e.2 < n → a[e.1]?.getD false ≠ a[e.2]?.getD false) ∧
    (∀ e ∈ E3, e.1 < n → e.2.1 < n → e.2.2 < n →
      ¬ (a[e.1]?.getD false = a[e.2.1]?.getD false ∧
         a[e.2.1]?.getD false = a[e.2.2]?.getD false))
  ¬ ∃ A : (List Bool × List (Bool × ℕ)) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A ∧
    ∀ p : (List Bool × List (Bool × ℕ)) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ),
      (∃ a : List Bool, validPre p.1.1.length p.1.2 p.2.1 p.2.2 a) →
      validPre p.1.1.length p.1.2 p.2.1 p.2.2 (A p)

/-- Polynomial-time closure of 2-anchor pre-coloring encoding and normalized `.tail.tail` decoding. -/
def H2 : Prop :=
  ∀ A : List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) → List Bool, IsPolyTime A →
    IsPolyTime (fun p : (List Bool × List (Bool × ℕ)) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) =>
      let a0 := A (false :: false :: p.1.1,
        (0, 1) :: ((p.2.1.map fun e => (e.1 + 2, e.2 + 2)) ++
                   (p.1.2.map fun u => if u.1 then (0, u.2 + 2) else (1, u.2 + 2))),
        p.2.2.map fun e => (e.1 + 2, e.2.1 + 2, e.2.2 + 2))
      (if a0.headD false then a0.map (!·) else a0).tail.tail)

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3.H1 := by
  intro hPre hComp ⟨A, hA, hSol⟩
  apply hPre
  let enc : (List Bool × List (Bool × ℕ)) × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) →
      List Bool × List (ℕ × ℕ) × List (ℕ × ℕ × ℕ) := fun p =>
    (false :: false :: p.1.1,
      (0, 1) :: ((p.2.1.map fun e => (e.1 + 2, e.2 + 2)) ++
                 (p.1.2.map fun u => if u.1 then (0, u.2 + 2) else (1, u.2 + 2))),
      p.2.2.map fun e => (e.1 + 2, e.2.1 + 2, e.2.2 + 2))
  refine ⟨fun p => let a0 := A (enc p); (if a0.headD false then a0.map (!·) else a0).tail.tail,
    hComp A hA, fun p ⟨a, hlen, hu, h2, h3⟩ => ?_⟩
  have hEx : ∃ a' : List Bool, a'.length = (enc p).1.length ∧
      (∀ e ∈ (enc p).2.1, e.1 < (enc p).1.length → e.2 < (enc p).1.length → a'[e.1]?.getD false ≠ a'[e.2]?.getD false) ∧
      (∀ e ∈ (enc p).2.2, e.1 < (enc p).1.length → e.2.1 < (enc p).1.length → e.2.2 < (enc p).1.length →
        ¬ (a'[e.1]?.getD false = a'[e.2.1]?.getD false ∧ a'[e.2.1]?.getD false = a'[e.2.2]?.getD false)) := by
    refine ⟨false :: true :: a, by simp [enc, hlen], ?_, ?_⟩
    · intro e he h1 h2'
      rcases List.mem_cons.mp he with rfl | hmem
      · simp
      · rcases List.mem_append.mp hmem with he2 | hu2
        · rcases List.mem_map.mp he2 with ⟨e0, he0, rfl⟩
          simp only [enc, List.length_cons] at h1 h2'
          simpa only [List.getElem?_cons_succ] using h2 e0 he0 (by omega) (by omega)
        · rcases List.mem_map.mp hu2 with ⟨u0, hu0, rfl⟩
          cases huf : u0.1
          · simp only [huf, Bool.false_eq_true, ↓reduceIte, enc, List.length_cons] at h1 h2' ⊢
            have hval := hu u0 hu0 (by omega)
            simp only [huf] at hval
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hval]
            decide
          · simp only [huf, ↓reduceIte, enc, List.length_cons] at h1 h2' ⊢
            have hval := hu u0 hu0 (by omega)
            simp only [huf] at hval
            simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hval]
            decide
    · intro e he h1 h2' h3'
      rcases List.mem_map.mp he with ⟨e0, he0, rfl⟩
      simp only [enc, List.length_cons] at h1 h2' h3'
      simpa only [List.getElem?_cons_succ] using h3 e0 he0 (by omega) (by omega) (by omega)
  obtain ⟨hlen0, h2_0, h3_0⟩ := hSol (enc p) hEx
  set a0 := A (enc p)
  set a1 := if a0.headD false then a0.map (!·) else a0
  have ha1_hd : a1.headD false = false := by
    dsimp only [a1]
    by_cases hh : a0.headD false = true
    · simp only [hh, ↓reduceIte]
      cases ha0 : a0 with
      | nil => simp [ha0] at hh
      | cons b tl => simp [ha0] at hh; subst hh; rfl
    · simp only [hh, ↓reduceIte]; exact Bool.eq_false_iff.mpr hh
  have ha1_ok : a1.length = (enc p).1.length ∧
      (∀ e ∈ (enc p).2.1, e.1 < (enc p).1.length → e.2 < (enc p).1.length → a1[e.1]?.getD false ≠ a1[e.2]?.getD false) ∧
      (∀ e ∈ (enc p).2.2, e.1 < (enc p).1.length → e.2.1 < (enc p).1.length → e.2.2 < (enc p).1.length →
        ¬ (a1[e.1]?.getD false = a1[e.2.1]?.getD false ∧ a1[e.2.1]?.getD false = a1[e.2.2]?.getD false)) := by
    dsimp only [a1]; split_ifs
    · exact mix_comp (enc p).1.length (enc p).2.1 (enc p).2.2 a0 hlen0 h2_0 h3_0
    · exact ⟨hlen0, h2_0, h3_0⟩
  obtain ⟨hlen1, h2_1, h3_1⟩ := ha1_ok
  cases ha1_eq : a1 with
  | nil => simp [ha1_eq, enc] at hlen1
  | cons x0 tl0 =>
    cases htl0 : tl0 with
    | nil => simp [ha1_eq, htl0, enc] at hlen1
    | cons x1 tl1 =>
      simp only [ha1_eq, List.headD_cons] at ha1_hd
      subst ha1_hd
      have h01 := h2_1 (0, 1) (List.mem_cons_self ..) (by simp [enc]) (by simp [enc])
      simp only [ha1_eq, htl0, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some] at h01
      have hx1 : x1 = true := by cases x1 with | false => exact absurd rfl h01 | true => rfl
      subst hx1
      have htl1_len : tl1.length = p.1.1.length := by
        simp only [ha1_eq, htl0, enc, List.length_cons] at hlen1; omega
      have htail2 : (if (A (enc p)).headD false = true then (A (enc p)).map (!·) else A (enc p)).tail.tail = tl1 := by
        change a1.tail.tail = tl1; rw [ha1_eq, htl0]; rfl
      dsimp only
      rw [htail2]
      refine ⟨htl1_len, ?_, ?_, ?_⟩
      · intro u hu hlt
        have hmu := h2_1 (if u.1 then (0, u.2 + 2) else (1, u.2 + 2))
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)))
        cases huf : u.1
        · have hmu' := hmu (by simp [huf, enc]) (by simp [huf, enc]; omega)
          simp only [huf, Bool.false_eq_true, ↓reduceIte, ha1_eq, htl0,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hmu'
          cases hv : tl1[u.2]?.getD false with
          | false => rfl
          | true => exact absurd hv.symm hmu'
        · have hmu' := hmu (by simp [huf, enc]) (by simp [huf, enc]; omega)
          simp only [huf, ↓reduceIte, ha1_eq, htl0,
            List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some] at hmu'
          cases hv : tl1[u.2]?.getD false with
          | false => exact absurd hv.symm hmu'
          | true => rfl
      · intro e he h1 h2'
        have hme := h2_1 (e.1 + 2, e.2 + 2)
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)))
          (by simp [enc]; omega) (by simp [enc]; omega)
        simpa only [ha1_eq, htl0, List.getElem?_cons_succ] using hme
      · intro e he h1 h2' h3'
        have hme := h3_1 (e.1 + 2, e.2.1 + 2, e.2.2 + 2)
          (List.mem_map.mpr ⟨e, he, rfl⟩)
          (by simp [enc]; omega) (by simp [enc]; omega) (by simp [enc]; omega)
        simpa only [ha1_eq, htl0, List.getElem?_cons_succ] using hme

end OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R2_H1_R1_H1_R1_H1_R3_H1_R3
