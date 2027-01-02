import OMAReductions.R_mo_301039_R2_H2_R1_H2_R1

-- Credit: @vavo

-- One base-36 digit per modulus encodes two indices in base six.
private def codeAt (i : ℕ) : ℕ :=
  119998336173047247272532744706220366445448199612020695330721721987061381655775523761684460353225451876172349071245695245562464847837485074818780634799346896957637601821391489682728112341654932305901312597368336166622596904142545726069315418046710423492173348459241247821266179898119064227259529365443580795187899693735936871181158704795011429966803054820464009543696188882651176701360572714188004922821811809416536279749986163090626148375581256399011647999803469824 / 36^i % 36

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem certificate : ∀ i : Fin 300,
    let p := 301 + i.val
    p.gcd (Nat.factorial 24) = 1 →
    let g := Nat.centralBinom (codeAt i.val / 6) + Nat.centralBinom (codeAt i.val % 6)
    g < p ∧ g^(p-1) % p = 1 ∧
      ∀ j : Fin 600, j.val < p-1 → 0 < j.val → g^j.val % p ≠ 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_301039_R2_H2_R1_H2_R1.H1 := by
  intro p lo hi hp _ _
  let i : Fin 300 := ⟨p-301, by omega⟩
  have h := certificate i
  have he : 301 + i.val = p := by dsimp [i]; omega
  dsimp only at h
  rw [he] at h
  obtain ⟨hlt, hpow, hmin⟩ := h (hp.coprime_factorial_of_lt (by omega))
  let k := codeAt i.val / 6
  let m := codeAt i.val % 6
  let g := Nat.centralBinom k + Nat.centralBinom m
  have castPow (j : ℕ) : (g : ZMod p)^j = 1 ↔ g^j % p = 1 := by
    rw [← Nat.cast_pow, ← Nat.cast_one (R := ZMod p),
        ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp.one_lt]
  refine ⟨k, m, hlt, (orderOf_eq_iff (by omega : 0 < p-1)).mpr ?_⟩
  refine ⟨(castPow _).mpr hpow, ?_⟩
  intro j hj hj0 hbad
  exact hmin ⟨j, by omega⟩ hj hj0 ((castPow j).mp hbad)
