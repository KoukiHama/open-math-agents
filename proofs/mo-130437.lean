import OMAStatements.S_mo_130437
import Mathlib

inductive H8P : Type
  | a | b | t
  | v (n i : ℕ)

namespace H8P

def tl : H8P → List H8P
  | b => [t, v 1 1]
  | v n 0 => [v n 1, v n 2]
  | _ => []

theorem mx {x y : H8P} (h : x ≠ a ∧ tl x = []) : x = a ∨ y = x ∨ y ∈ tl x → y = x := by
  simp [h]

theorem top {x y : H8P} (h : y ∈ tl x) : y ≠ a ∧ tl y = [] := by
  revert y
  rcases x with _ | _ | _ | ⟨n, _ | _⟩ <;> simp [tl]

instance : Preorder H8P where
  le x y := x = a ∨ y = x ∨ y ∈ tl x
  le_refl _ := .inr (.inl rfl)
  le_trans x y z h1 h2 := by
    rcases h1 with h | rfl | h
    exacts [.inl h, h2, mx (top h) h2 ▸ .inr (.inr h)]

instance : TopologicalSpace H8P := Topology.upperSet H8P
instance : Topology.IsUpperSet H8P := ⟨rfl⟩
open Topology

def u : H8P → H8P
  | b => v 0 0
  | t => v 0 1
  | v 0 0 => b
  | v 0 1 => t
  | v 0 2 => v 1 1
  | v 1 1 => v 0 0
  | v (n+1) i => v n i
  | x => x

def f (x : H8P) : H8P :=
  v 0 (match x with | v 0 _ => 2 | v 2 _ => 1 | _ => 0)

theorem u_cont : Continuous u := IsUpperSet.monotone_iff_continuous.1 <| by
  rintro x y (rfl | rfl | h)
  · exact .inl rfl
  · exact le_rfl
  · refine .inr ?_
    revert y
    rcases x with _ | _ | _ | ⟨_ | _ | _ | n, _ | _⟩ <;> simp [tl, u]

theorem f_cont : Continuous f := IsUpperSet.monotone_iff_continuous.1 <| by
  rintro x y (rfl | rfl | h)
  · refine .inr ?_
    unfold f
    split <;> simp [tl]
  · exact le_rfl
  · revert y
    rcases x with _ | _ | _ | ⟨_ | _ | _ | n, _ | _⟩ <;> simp [tl, f]

theorem univ (g : H8P → H8P) (hg : Continuous g) : ∃ p, g p = u p := by
  replace hg := IsUpperSet.monotone_iff_continuous.2 hg
  by_contra! hn
  have hb y : g a ≤ g y := hg (.inl rfl)
  have E y p (hp : p ∈ tl y) (h : g y ∈ tl (g a)) : g p = g y := mx (top h) (hg (.inr (.inr hp)))
  have K y (e : g a = u y) (h : u y ≠ a) : g y ∈ tl (g a) :=
    ((hb y).resolve_left (e ▸ h)).resolve_left (e ▸ hn y)
  have M p (e : g a = u p) (h : u p ≠ a ∧ tl (u p) = []) : False := hn p (mx h (e ▸ hb p))
  have V y (e : g a = u y) (h : u y ≠ a) (e2 : tl (u y) = (tl y).map u) : False := by
    obtain ⟨p, hp, hpy⟩ := List.mem_map.1 (e2 ▸ e ▸ K y e h)
    exact hn p ((E y p hp (K y e h)).trans hpy.symm)
  rcases hx : g a with _ | _ | _ | ⟨_ | n, _ | i⟩
  · exact hn a hx
  · exact V (v 0 0) hx nofun rfl
  · exact M (v 0 1) hx ⟨nofun, rfl⟩
  · have h1 := K b hx nofun
    have h2 := K (v 1 0) hx nofun
    have e1 := E b t (.head _) h1
    have e2 := E b (v 1 1) (.tail _ (.head _)) h1
    have e3 := E (v 1 0) (v 1 1) (.head _) h2
    have e4 := E (v 1 0) (v 1 2) (.tail _ (.head _)) h2
    simp [hx, tl] at h1
    rcases h1 with h | h
    · exact hn t (e1.trans h)
    · exact hn (v 1 2) (e4.trans (e3.symm.trans (e2.trans h)))
  · cases i
    · exact M t hx ⟨nofun, rfl⟩
    · exact M (v 1 (_+2)) hx ⟨nofun, rfl⟩
  · exact V (v (n+2) 0) hx nofun rfl
  · exact M (v (n+2) (i+1)) hx ⟨nofun, rfl⟩

theorem f_ne (p : H8P) : f p ≠ u (u p) := by
  rcases p with _ | _ | _ | ⟨_ | _ | _ | n, _ | _ | _ | i⟩ <;> exact nofun

end H8P

theorem OMA.solution : type_of% @OMA.S_mo_130437.main := by
  refine ⟨H8P, inferInstance, H8P.u, ⟨H8P.u_cont, H8P.univ⟩, fun h => ?_⟩
  obtain ⟨p, hp⟩ := h.2 H8P.f H8P.f_cont
  exact H8P.f_ne p hp
