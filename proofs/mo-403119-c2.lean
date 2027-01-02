import OMAStatements.S_mo_403119_c2

open OMA.S_mo_403119_c2


private theorem preservesZero {A : Type} [AddCommGroup A] {f : A → A}
    (hf : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  apply add_left_cancel (a := f 0)
  simpa only [zero_add, add_zero] using (hf 0 0).symm

private theorem preservesNeg {A : Type} [AddCommGroup A] {f : A → A}
    (hf : ∀ x y, f (x + y) = f x + f y) (a : A) : f (-a) = -f a := by
  have hz : f (-a) + f a = 0 := by
    rw [← hf, neg_add_cancel, preservesZero hf]
  calc
    f (-a) = (f (-a) + f a) + -f a := by simp [add_assoc]
    _ = -f a := by rw [hz, zero_add]

private theorem finiteDoubles :
    ∀ u : Fin 8, (u + u) + (u + u) ≠ 0 → u + u = 2 ∨ u + u = -(2 : Fin 8) := by
  decide

private theorem baseChoice {f : Fin 8 → Fin 8} (hi : Function.Injective f)
    (hf : ∀ x y, f (x + y) = f x + f y) : f 2 = 2 ∨ f 2 = -(2 : Fin 8) := by
  have h2 : f 2 = f 1 + f 1 := hf 1 1
  have h4 : f 4 = f 2 + f 2 := hf 2 2
  have hn : f 4 ≠ 0 := by
    intro h
    exact (show (4 : Fin 8) ≠ 0 by decide) (hi (h.trans (preservesZero hf).symm))
  rw [h4, h2] at hn
  rw [h2]
  exact finiteDoubles _ hn

private theorem productChoice {B : Type} [AddCommGroup B] (hB : ∀ x : B, x + x = 0)
    {f : Fin 8 × B → Fin 8 × B} (hi : Function.Injective f)
    (hf : ∀ x y, f (x + y) = f x + f y) :
    f (2, 0) = (2, 0) ∨ f (2, 0) = -(2, 0) := by
  have h2 : f (2, 0) = f (1, 0) + f (1, 0) := by
    simpa using hf (1, 0) (1, 0)
  have h4 : f (4, 0) = f (2, 0) + f (2, 0) := by
    simpa using hf (2, 0) (2, 0)
  have hz : (f (2, 0)).2 = 0 := by
    rw [h2]
    exact hB _
  have hn : (f (4, 0)).1 ≠ 0 := by
    intro h
    have hzero : f (4, 0) = 0 := Prod.ext h (by rw [h4]; exact hB _)
    have he := congrArg Prod.fst (hi (hzero.trans (preservesZero hf).symm))
    exact (show (4 : Fin 8) ≠ 0 by decide) he
  have hu := finiteDoubles (f (1, 0)).1 (by
    rw [h4, h2] at hn
    exact hn)
  have he : (f (2, 0)).1 = 2 ∨ (f (2, 0)).1 = -(2 : Fin 8) := by
    rw [h2]
    exact hu
  rcases he with he | he
  · exact Or.inl (Prod.ext he hz)
  · exact Or.inr (Prod.ext he (by simpa using hz))

private theorem composeSign {A : Type} [AddCommGroup A]
    (a : A) (p : A → Fin 8) (hp : p a = 2) (hn : p (-a) ≠ 2)
    {f g : A → A} (hf : ∀ x y, f (x + y) = f x + f y)
    (hf' : f a = a ∨ f a = -a) (hg' : g a = a ∨ g a = -a) :
    (if p (f (g a)) = 2 then (0 : Fin 2) else 1) =
      (if p (f a) = 2 then 0 else 1) + (if p (g a) = 2 then 0 else 1) := by
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  rcases hg' with hg | hg
  · rcases hf' with he | he <;> simp [hg, he, hp, hn]
  · rw [hg, preservesNeg hf]
    rcases hf' with he | he <;> simp [he, hp, hn, h11]

theorem OMA.solution : type_of% @OMA.S_mo_403119_c2.main := by
  have hneg : Isometry base (fun x => -x) := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro x y h
      simpa using congrArg Neg.neg h
    · intro x
      exact ⟨-x, neg_neg x⟩
    · intro x y
      simp [add_comm]
    · intro x y
      exact (show ∀ u v : Fin 8, (-u) * (-v) = u * v by decide) x y
  have hchar : character (fun x => -x) = 1 := by decide
  refine ⟨⟨hneg, hchar⟩, ?_, ?_⟩
  · intro f g hf hg
    exact composeSign 2 id rfl (by decide) hf.2.1
      (baseChoice hf.1.1 hf.2.1) (baseChoice hg.1.1 hg.2.1)
  · intro B _ hB b
    have hext : ∀ f, Isometry base f → Isometry (form b) (extendMap f) ∧
        signOnDoubles (extendMap (B := B) f) = character f := by
      intro f hf
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩
      · intro x y h
        have hs := congrArg (fun z : Fin 8 × B => z.2) h
        exact Prod.ext (hf.1.1 (congrArg Prod.fst h)) hs
      · intro x
        obtain ⟨y, hy⟩ := hf.1.2 x.1
        exact ⟨(y, x.2), Prod.ext hy rfl⟩
      · intro x y
        exact Prod.ext (hf.2.1 x.1 y.1) rfl
      · intro x y
        change base (f x.1) (f y.1) + b x.2 y.2 = base x.1 y.1 + b x.2 y.2
        rw [hf.2.2]
    refine ⟨hext, ?_, ?_⟩
    · intro f g hf hg
      exact composeSign (2, 0) Prod.fst rfl (by change -(2 : Fin 8) ≠ 2; decide) hf.2.1
        (productChoice hB hf.1.1 hf.2.1) (productChoice hB hg.1.1 hg.2.1)
    · obtain ⟨hi, hs⟩ := hext (fun x => -x) hneg
      exact ⟨extendMap (fun x => -x), hi, hs.trans hchar⟩

