import OMAStatements.S_mo_500419_c2

open OMA.S_mo_500419_c2

theorem OMA.solution : type_of% @OMA.S_mo_500419_c2.main := by
  intro G _ K
  constructor
  · intro S T U
    apply Subtype.ext
    apply Set.ext
    intro z
    change (∃ a ∈ productSet S.val T.val, ∃ c ∈ U.val, a * c = z) ↔
      (∃ a ∈ S.val, ∃ b ∈ productSet T.val U.val, a * b = z)
    constructor
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, ha, b * c, ⟨b, hb, c, hc, rfl⟩, (mul_assoc a b c).symm⟩
    · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
      exact ⟨a * b, ⟨a, ha, b, hb, rfl⟩, c, hc, mul_assoc a b c⟩
  · intro H _ f
    constructor
    · intro hf
      have genMem (g : G) : g ∈ coset K g := ⟨1, K.one_mem, mul_one g⟩
      have fibers {S : Set G} (hS : Word K S) :
          ∃ x ∈ S, ∀ y ∈ S, f y = f x := by
        induction hS with
        | single g =>
          refine ⟨g, genMem g, ?_⟩
          rintro _ ⟨k, hk, rfl⟩
          rw [map_mul, hf k hk, mul_one]
        | join _ _ ihS ihT =>
          obtain ⟨x, hx, hfx⟩ := ihS
          obtain ⟨y, hy, hfy⟩ := ihT
          refine ⟨x * y, ⟨x, hx, y, hy, rfl⟩, ?_⟩
          rintro _ ⟨a, ha, b, hb, rfl⟩
          rw [map_mul, map_mul, hfx a ha, hfy b hb]
      let pick (S : Words K) : G := Classical.choose (fibers S.property)
      have pickMem (S : Words K) : pick S ∈ S.val :=
        (Classical.choose_spec (fibers S.property)).1
      let φ (S : Words K) : H := f (pick S)
      have eval (S : Words K) (x : G) (hx : x ∈ S.val) : f x = φ S :=
        (Classical.choose_spec (fibers S.property)).2 x hx
      have gen (g : G) : φ (generator K g) = f g :=
        (eval (generator K g) g (genMem g)).symm
      have mul (S T : Words K) : φ (joinWords S T) = φ S * φ T := by
        rw [← eval (joinWords S T) (pick S * pick T)
          ⟨pick S, pickMem S, pick T, pickMem T, rfl⟩, map_mul]
      refine ⟨φ, ⟨gen, mul⟩, ?_⟩
      intro ψ hψ
      funext S
      rcases S with ⟨A, hA⟩
      induction hA with
      | single g =>
        exact (hψ.1 g).trans (gen g).symm
      | @join S T hS hT ihS ihT =>
        change ψ (joinWords ⟨S, hS⟩ ⟨T, hT⟩) = φ (joinWords ⟨S, hS⟩ ⟨T, hT⟩)
        rw [hψ.2, mul, ihS, ihT]
    · rintro ⟨φ, ⟨gen, _⟩, _⟩ k hk
      have hkgen : generator K k = generator K 1 := by
        apply Subtype.ext
        apply Set.ext
        intro z
        change (∃ a ∈ K, k * a = z) ↔ (∃ b ∈ K, 1 * b = z)
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ⟨k * a, K.mul_mem hk ha, one_mul _⟩
        · rintro ⟨b, hb, rfl⟩
          exact ⟨k⁻¹ * b, K.mul_mem (K.inv_mem hk) hb, by
            rw [← mul_assoc, mul_inv_cancel]⟩
      rw [← gen k, hkgen, gen 1, map_one]
