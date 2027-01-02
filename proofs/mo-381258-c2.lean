import OMAStatements.S_mo_381258_c2

open OMA.S_mo_381258_c2

theorem OMA.solution : type_of% @OMA.S_mo_381258_c2.main := by
  classical
  constructor
  · intro M E A P F hP hF
    have diagonal :
        ¬ ∃ D, ∀ x, E x D ↔ E x A ∧ ∃ y, E y P ∧ Maps E F x y ∧ ¬ E x y := by
      rintro ⟨D, hD⟩
      have hDP : E D P := (hP D).2 fun x hx => ((hD x).1 hx).1
      obtain ⟨a, ⟨haA, haD⟩, _⟩ := hF.2 D hDP
      obtain ⟨_, _, huniq⟩ := hF.1 a haA
      have hnot : ¬ E a D := by
        intro ha
        obtain ⟨_, y, hyP, hyF, hy⟩ := (hD a).1 ha
        have heq : y = D := (huniq y ⟨hyP, hyF⟩).trans (huniq D ⟨hDP, haD⟩).symm
        exact hy (heq.symm ▸ ha)
      exact hnot ((hD a).2 ⟨haA, D, hDP, haD, hnot⟩)
    refine ⟨diagonal, ?_⟩
    intro hp hc
    by_contra hn
    letI : Finite {x // E x A} := by
      by_contra hi
      exact hn (Set.infinite_coe_iff.mp ⟨hi⟩)
    letI := Fintype.ofFinite {x // E x A}
    let bad (x : M) : Prop := ∃ y, E y P ∧ Maps E F x y ∧ ¬ E x y
    have remove (s : Finset {x // E x A}) :
        ∃ C, ∀ x, E x C ↔ E x A ∧ ¬ ∃ a ∈ s, a.val = x := by
      induction s using Finset.induction_on with
      | empty => exact ⟨A, by simp⟩
      | insert a s _ ih =>
        obtain ⟨C, hC⟩ := ih
        obtain ⟨B, hB⟩ := hp a.val a.val
        unfold IsPair at hB
        obtain ⟨D, hD⟩ := hc C B
        refine ⟨D, fun x => ?_⟩
        simp only [hD, hC, hB, or_self, Finset.mem_insert]
        constructor
        · rintro ⟨⟨hx, hs⟩, hxa⟩
          exact ⟨hx, fun ⟨b, hb, he⟩ => hb.elim
            (fun hab => hxa (he.symm.trans (congrArg Subtype.val hab)))
            (fun hb' => hs ⟨b, hb', he⟩)⟩
        · rintro ⟨hx, hs⟩
          exact ⟨⟨hx, fun ⟨b, hb, he⟩ => hs ⟨b, Or.inr hb, he⟩⟩,
            fun he => hs ⟨a, Or.inl rfl, he.symm⟩⟩
    obtain ⟨D, hD⟩ := remove (Finset.univ.filter fun a => ¬ bad a.val)
    apply diagonal
    refine ⟨D, fun x => ?_⟩
    rw [hD]
    constructor
    · rintro ⟨hx, hn⟩
      refine ⟨hx, ?_⟩
      by_contra hb
      exact hn ⟨⟨x, hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩
    · rintro ⟨hx, hb⟩
      refine ⟨hx, ?_⟩
      rintro ⟨a, ha, he⟩
      exact (Finset.mem_filter.mp ha).2 (he.symm ▸ hb)
  · let E : Unit → Unit → Prop := fun _ _ => True
    have pair (c a b : Unit) : IsPair E c a b :=
      fun _ => ⟨fun _ => Or.inl (Subsingleton.elim _ _), fun _ => trivial⟩
    have power (P A : Unit) : IsPower E P A :=
      fun _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩
    have maps (F a b : Unit) : Maps E F a b :=
      ⟨(), trivial, (), (), pair _ _ _, pair _ _ _, pair _ _ _⟩
    refine ⟨E, fun _ _ _ => Subsingleton.elim _ _, fun a b => ⟨(), pair _ a b⟩,
      ?_, fun A => ⟨(), power _ A⟩, ?_, ?_, ?_, ?_⟩
    · intro _
      exact ⟨(), fun _ => ⟨fun _ => ⟨(), trivial, trivial⟩, fun _ => trivial⟩⟩
    · intro _ _
      exact ⟨(), fun c => ⟨fun _ => ⟨(), (), (), pair c _ _,
        ⟨(), pair _ _ _, trivial⟩, ⟨(), pair _ _ _, trivial⟩⟩, fun _ => trivial⟩⟩
    · intro _
      exact ⟨(), fun c => ⟨fun _ => ⟨(), (), pair c _ _, trivial, trivial,
        (), trivial, trivial⟩, fun _ => trivial⟩⟩
    · refine ⟨(), (), (), power _ _, ?_, ?_⟩
      · intro x _
        exact ⟨(), ⟨trivial, maps _ x _⟩, fun _ _ => Subsingleton.elim _ _⟩
      · intro y _
        exact ⟨(), ⟨trivial, maps _ _ y⟩, fun _ _ => Subsingleton.elim _ _⟩
    · intro h
      obtain ⟨C, hC⟩ := h () ()
      exact ((hC ()).1 (show E () C from trivial)).2 trivial
