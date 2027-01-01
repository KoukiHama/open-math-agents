import OMAStatements.S_mo_431143_c2
import Mathlib

namespace AltWords431143

variable {M : Bool → Type} [∀ i, Monoid (M i)]

def alt (m : M false) (n : M true) : ℕ → List (Σ i, M i)
  | 0 => []
  | k + 1 => ⟨false, m⟩ :: ⟨true, n⟩ :: alt m n k

theorem alt_length (m : M false) (n : M true) (k : ℕ) : (alt m n k).length = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [alt, List.length_cons, ih]; ring

theorem alt_chain (m : M false) (n : M true) (k : ℕ) :
    (alt m n k).IsChain (fun l l' => Sigma.fst l ≠ Sigma.fst l') ∧
      (⟨true, n⟩ :: alt m n k).IsChain (fun l l' => Sigma.fst l ≠ Sigma.fst l') := by
  induction k with
  | zero => exact ⟨List.isChain_nil, List.isChain_singleton _⟩
  | succ k ih =>
    have h1 : (alt m n (k + 1)).IsChain (fun l l' => Sigma.fst l ≠ Sigma.fst l') := by
      simp only [alt]
      exact List.isChain_cons_cons.2 ⟨by simp, ih.2⟩
    exact ⟨h1, by
      refine List.isChain_cons_cons.2 ⟨?_, h1⟩
      simp [alt]⟩

theorem alt_ne_one (m : M false) (n : M true) (hm : m ≠ 1) (hn : n ≠ 1) (k : ℕ) :
    ∀ l ∈ alt m n k, Sigma.snd l ≠ 1 := by
  induction k with
  | zero => simp [alt]
  | succ k ih =>
    intro l hl
    simp only [alt, List.mem_cons] at hl
    rcases hl with rfl | rfl | hl
    · exact hm
    · exact hn
    · exact ih l hl

def altWord (m : M false) (n : M true) (hm : m ≠ 1) (hn : n ≠ 1) (k : ℕ) :
    Monoid.CoprodI.Word M :=
  ⟨alt m n k, alt_ne_one m n hm hn k, (alt_chain m n k).1⟩

theorem altWord_injective (m : M false) (n : M true) (hm : m ≠ 1) (hn : n ≠ 1) :
    Function.Injective (altWord m n hm hn) := by
  intro a b h
  have := congrArg (fun w : Monoid.CoprodI.Word M => w.toList.length) h
  simp only [altWord, alt_length] at this
  omega

end AltWords431143

theorem OMA.solution : type_of% @OMA.S_mo_431143_c2.main := by
  intro M _
  classical
  have hb : Function.Bijective (fun w : Monoid.CoprodI.Word M => w.prod) :=
    (Monoid.CoprodI.Word.equiv (M := M)).symm.bijective
  refine ⟨hb, fun hnt => ?_⟩
  obtain ⟨m, hm⟩ := exists_ne (1 : M false)
  obtain ⟨n, hn⟩ := exists_ne (1 : M true)
  have : Infinite (Monoid.CoprodI.Word M) :=
    Infinite.of_injective _ (AltWords431143.altWord_injective m n hm hn)
  exact Infinite.of_injective _ hb.1
