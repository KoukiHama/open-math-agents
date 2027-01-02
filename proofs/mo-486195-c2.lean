import OMAStatements.S_mo_486195_c2

section

open OMA.S_mo_486195_c2

private lemma char (e : FreeMagma ℕ × FreeMagma ℕ) (f : FreeMagma ℕ → ℕ)
    (h : ∀ (M : Type) [Mul M], Sat M e → ∀ (v : ℕ → M) t, eval v t = v (f t))
    (m : Mul ℕ) (hm : Sat ℕ e) (t u : FreeMagma ℕ) : Implies {e} (t, u) ↔ f t = f u :=
  ⟨fun H => by simpa [h ℕ hm] using H ℕ (by simpa) id,
    fun c M _ hS v => by simp only [h M (hS _ rfl), c]⟩

theorem OMA.solution : type_of% @OMA.S_mo_486195_c2.main := by
  intro x y
  have hl := char (x, x * y) leftmost
    (fun M _ hs v => DFunLike.congr_fun (FreeMagma.lift.apply_symm_apply
      ⟨v ∘ leftmost, fun a b => hs fun n => if n = 0 then v (leftmost a) else v (leftmost b)⟩))
    ⟨fun a _ => a⟩ fun _ => rfl
  have hr := char (x * y, y) rightmost
    (fun M _ hs v => DFunLike.congr_fun (FreeMagma.lift.apply_symm_apply
      ⟨v ∘ rightmost, fun a b => (hs fun n => if n = 0 then v (rightmost a) else v (rightmost b)).symm⟩))
    ⟨fun _ b => b⟩ fun _ => rfl
  exact ⟨fun M _ hS v => (hS _ (.inl rfl) v).trans (hS _ (.inr rfl) v),
    mt (hl x y).1 Nat.zero_ne_one, mt (hr x y).1 Nat.zero_ne_one, hl, hr⟩

end
