import OMAStatements.S_mo_470320_c2
import Mathlib

open CategoryTheory

namespace W3aMo470320

theorem right_part {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (Θ : C ⥤ D) (G : D ⥤ C) (τC : C ⥤ E) (ιC : E ⥤ C) (τD : D ⥤ E) (ιD : E ⥤ D)
    (hG : Θ ⊣ G) (hC : τC ⊣ ιC) (hD : τD ⊣ ιD) (e : Θ ⋙ τD ≅ τC) :
    Nonempty (ιD ⋙ G ≅ ιC) := by
  -- the composite `Θ ⋙ τD` has right adjoint `ιD ⋙ G`
  have h1 : Θ ⋙ τD ⊣ ιD ⋙ G := hG.comp hD
  -- transport along `Θ ⋙ τD ≅ τC`
  have h2 : τC ⊣ ιD ⋙ G := h1.ofNatIsoLeft e
  exact ⟨h2.rightAdjointUniq hC⟩

theorem left_part {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    (Θ : C ⥤ D) (L : D ⥤ C) (τC : C ⥤ E) (ιC : E ⥤ C) (τD : D ⥤ E) (ιD : E ⥤ D)
    (hL : L ⊣ Θ) (hC : τC ⊣ ιC) (hD : τD ⊣ ιD) (e : ιC ⋙ Θ ≅ ιD) :
    Nonempty (L ⋙ τC ≅ τD) := by
  -- the composite `L ⋙ τC` is left adjoint to `ιC ⋙ Θ`
  have h1 : L ⋙ τC ⊣ ιC ⋙ Θ := hL.comp hC
  have h2 : L ⋙ τC ⊣ ιD := h1.ofNatIsoRight e
  exact ⟨h2.leftAdjointUniq hD⟩

end W3aMo470320

theorem OMA.solution : type_of% @OMA.S_mo_470320_c2.main := by
  intro C D E _ _ _ Θ L G τC ιC τD ιD hL hG hC hD e1 e2
  obtain ⟨i2⟩ := W3aMo470320.left_part Θ L τC ιC τD ιD hL hC hD e2
  refine ⟨W3aMo470320.right_part Θ G τC ιC τD ιD hG hC hD e1, ⟨i2⟩, ?_⟩
  intro hF hFa
  have hiso : IsIso hD.counit := inferInstance
  refine ⟨?_⟩
  calc ιD ⋙ L ⋙ τC ≅ ιD ⋙ τD := Functor.isoWhiskerLeft ιD i2
    _ ≅ 𝟭 E := asIso hD.counit
