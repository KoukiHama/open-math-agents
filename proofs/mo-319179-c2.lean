import OMAStatements.S_mo_319179_c2

open OMA.S_mo_319179_c2

theorem OMA.solution : type_of% @OMA.S_mo_319179_c2.main := by
  intro V E A
  let M : Set V := {x | ∀ B : Set V, A ⊆ B → TransitiveSet E B → x ∈ B}
  have hM : TransitiveSet E M := by
    intro y hy x hxy B hAB hB
    exact hB y (hy B hAB hB) x hxy
  refine ⟨M, ?_, hM, ?_, ?_⟩
  · intro x hx B hAB _
    exact hAB hx
  · intro B hAB hB x hx
    exact hx B hAB hB
  intro D hMD n p
  have extendMem {k : ℕ} (s : Fin k → V) (hs : ∀ i, s i ∈ M)
      (x : V) (hx : x ∈ M) : ∀ i, extend s x i ∈ M := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [extend] using hx
    · simpa [extend] using hs j
  induction p with
  | bot => intros; rfl
  | eq => intros; rfl
  | mem => intros; rfl
  | conj p q ihp ihq =>
      intro s hs
      exact and_congr (ihp s hs) (ihq s hs)
  | disj p q ihp ihq =>
      intro s hs
      exact or_congr (ihp s hs) (ihq s hs)
  | impl p q ihp ihq =>
      intro s hs
      exact imp_congr (ihp s hs) (ihq s hs)
  | ball i p ih =>
      intro s hs
      simp only [holds]
      constructor
      · intro h x hx he
        exact (ih _ (extendMem s hs x hx)).mp (h x (hMD hx) he)
      · intro h x _ he
        have hx := hM (s i) (hs i) x he
        exact (ih _ (extendMem s hs x hx)).mpr (h x hx he)
  | bex i p ih =>
      intro s hs
      simp only [holds]
      constructor
      · rintro ⟨x, _, he, h⟩
        have hx := hM (s i) (hs i) x he
        exact ⟨x, hx, he, (ih _ (extendMem s hs x hx)).mp h⟩
      · rintro ⟨x, hx, he, h⟩
        exact ⟨x, hMD hx, he, (ih _ (extendMem s hs x hx)).mpr h⟩
