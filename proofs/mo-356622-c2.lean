import OMAStatements.S_mo_356622_c2
import Mathlib.Tactic

open OMA.S_mo_356622_c2

theorem OMA.solution : type_of% @OMA.S_mo_356622_c2.main := by
  intro K inst h2
  have actEquiv (a b : K) : equivariant (act a b) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      apply Prod.ext <;> simp [act] <;> ring
    · intro c x
      apply Prod.ext <;> simp [act] <;> ring
    · intro x
      apply Prod.ext <;> simp [act, shift] <;> ring
  have classify (F : K × K → K × K) :
      equivariant F ↔ ∃ a b : K, F = act a b := by
    constructor
    · rintro ⟨hadd, hscale, hshift⟩
      let u := F (1, 0)
      have hu : F (0, 1) = (u.2, u.1) := hshift (1, 0)
      refine ⟨u.1, u.2, ?_⟩
      funext v
      rcases v with ⟨x, y⟩
      have hx := hscale x (1, 0)
      have hy := hscale y (0, 1)
      simp only [mul_one, mul_zero] at hx hy
      have hxy : (x, y) = (x, 0) + (0, y) := by
        apply Prod.ext <;> simp
      calc
        F (x, y) = F (x, 0) + F (0, y) := by
          rw [← hadd, ← hxy]
        _ = act u.1 u.2 (x, y) := by
          rw [hx, hy, hu]
          change (x * u.1, x * u.2) + (y * u.2, y * u.1) = _
          apply Prod.ext <;> simp [act] <;> ring
    · rintro ⟨a, b, rfl⟩
      exact actEquiv a b
  have bij : Function.Bijective (spectrumPair (K := K)) := by
    constructor
    · intro x y h
      have hp : x.1 + x.2 = y.1 + y.2 := congrArg Prod.fst h
      have hm : x.1 - x.2 = y.1 - y.2 := congrArg Prod.snd h
      apply Prod.ext
      · apply mul_left_cancel₀ h2
        linear_combination hp + hm
      · apply mul_left_cancel₀ h2
        linear_combination hp - hm
    · rintro ⟨p, q⟩
      refine ⟨((p + q) / 2, (p - q) / 2), ?_⟩
      apply Prod.ext <;> dsimp [spectrumPair] <;> field_simp <;> ring
  have eigen (a b : K) :
      act a b (1, 1) = (a + b, a + b) ∧
      act a b (1, -1) = (a - b, -(a - b)) := by
    constructor <;> apply Prod.ext <;> simp [act] <;> ring
  have lap :
      act (1 : K) (-1) (1, 1) = (0, 0) ∧
      act (1 : K) (-1) (1, -1) = (2, -2) := by
    constructor <;> apply Prod.ext <;> dsimp [act] <;> ring
  let S : K × K → K × K := act 1 1
  let T : K × K → K × K := act 1 (-1)
  have hS : equivariant S := actEquiv _ _
  have hT : equivariant T := actEquiv _ _
  have hSn : S ≠ 0 := by
    intro h
    have e := congrArg (fun F : K × K → K × K => (F (1, 0)).1) h
    simpa [S, act] using e
  have hTn : T ≠ 0 := by
    intro h
    have e := congrArg (fun F : K × K → K × K => (F (1, 0)).1) h
    simpa [T, act] using e
  have hST : S ∘ T = 0 := by
    funext v
    apply Prod.ext <;> simp [S, T, act, Function.comp_def] <;> ring
  refine ⟨classify, bij, eigen, lap, ⟨S, T, hS, hT, hSn, hTn, hST⟩, ?_⟩
  rintro ⟨φ, hinj, hadd, hmul⟩
  have hzero : equivariant (0 : K × K → K × K) := by
    have heq : act (0 : K) 0 = 0 := by
      funext v
      apply Prod.ext <;> simp [act]
    rw [← heq]
    exact actEquiv 0 0
  have hz : φ 0 = 0 := by
    have hh := hadd 0 0 hzero hzero
    rw [zero_add] at hh
    linear_combination -hh
  have hp := hmul S T hS hT
  rw [hST, hz] at hp
  rcases mul_eq_zero.mp hp.symm with hs | ht
  · exact hSn (hinj S 0 hS hzero (hs.trans hz.symm))
  · exact hTn (hinj T 0 hT hzero (ht.trans hz.symm))
