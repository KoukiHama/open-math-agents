import OMAStatements.S_oeis_a036766_c2
import Mathlib

-- The former edition's proof (companion proof by @Heart-galaxy, statement PR #21536; uses note
-- #96692), for the coefficients of A: its certificate namespace and its lemmas, unchanged except
-- for the namespace names and its a(n) = coeff n A, here `pa`.

namespace OMA.P_oeis_a036766_c2.Cert

open Polynomial

noncomputable def q : ℚ[X] := 1 + X + X ^ 2 + X ^ 3 + X ^ 4

noncomputable def e : ℚ[X] := 1 - X ^ 2 - 2 * X ^ 3 - 3 * X ^ 4

theorem e_eq : e = q - X * q.derivative := by
  simp [e, q, derivative_add]
  simp only [map_ofNat]
  ring

noncomputable def N1 : ℚ[X] := X * q * q.derivative

noncomputable def N2 : ℚ[X] := X * q * (e * N1.derivative - N1 * e.derivative)

noncomputable def N3 : ℚ[X] := X * q * (e * N2.derivative - 3 * N2 * e.derivative)

noncomputable def N4 : ℚ[X] := X * q * (e * N3.derivative - 5 * N3 * e.derivative)

-- Bk is Q^5 times the coefficient of theta^k in the shifted operator,
-- after replacing x by X / Q. The six summands are the six source lags.
noncomputable def B0 : ℚ[X] :=
  8328 * q ^ 5 - 38280 * X * q ^ 4 + 96600 * X ^ 2 * q ^ 3 -
    70500 * X ^ 3 * q ^ 2 - 1627500 * X ^ 4 * q - 12243750 * X ^ 5

noncomputable def B1 : ℚ[X] :=
  23874 * q ^ 5 - 171062 * X * q ^ 4 + 12800 * X ^ 2 * q ^ 3 -
    318875 * X ^ 3 * q ^ 2 - 4011250 * X ^ 4 * q - 25195625 * X ^ 5

noncomputable def B2 : ℚ[X] :=
  17733 * q ^ 5 - 196453 * X * q ^ 4 - 774955 * X ^ 2 * q ^ 3 -
    447425 * X ^ 3 * q ^ 2 - 3502000 * X ^ 4 * q - 17283125 * X ^ 5

noncomputable def B3 : ℚ[X] :=
  -1404 * q ^ 5 + 81098 * X * q ^ 4 - 1007030 * X ^ 2 * q ^ 3 -
    247375 * X ^ 3 * q ^ 2 - 1284875 * X ^ 4 * q - 4789375 * X ^ 5

noncomputable def B4 : ℚ[X] :=
  -3591 * q ^ 5 + 111457 * X * q ^ 4 - 342515 * X ^ 2 * q ^ 3 -
    48325 * X ^ 3 * q ^ 2 - 166625 * X ^ 4 * q - 458125 * X ^ 5

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
/-- Clearing the denominators of the differential operator leaves only its initial terms. -/
theorem certificate :
    B0 * e ^ 7 * q + B1 * e ^ 6 * N1 + B2 * e ^ 4 * N2 +
      B3 * e ^ 2 * N3 + B4 * N4 = e ^ 7 * (8328 * q ^ 5 + 6660 * X * q ^ 4) := by
  simp [B0,B1,B2,B3,B4,N4,N3,N2,N1,q,e,derivative_add,derivative_sub,derivative_mul]
  simp only [map_ofNat]
  ring

end OMA.P_oeis_a036766_c2.Cert

-- This fragment follows Certificate.lean.

namespace OMA.P_oeis_a036766_c2.Cert

open Polynomial

noncomputable def op0 : ℚ[X] :=
  8328 - 38280 * X + 96600 * X ^ 2 - 70500 * X ^ 3
    - 1627500 * X ^ 4 - 12243750 * X ^ 5

theorem homogenize0 {R : Type*} [CommRing R] [Algebra ℚ R] (x y a : R)
    (hx : x * a = y) (ha : a = aeval y q) :
    a ^ 5 * aeval x op0 = aeval y B0 := by
  simp [op0,B0,←ha,map_ofNat]
  rw [←hx]
  ring

noncomputable def op1 : ℚ[X] :=
  23874 - 171062 * X + 12800 * X ^ 2 - 318875 * X ^ 3
    - 4011250 * X ^ 4 - 25195625 * X ^ 5

theorem homogenize1 {R : Type*} [CommRing R] [Algebra ℚ R] (x y a : R)
    (hx : x * a = y) (ha : a = aeval y q) :
    a ^ 5 * aeval x op1 = aeval y B1 := by
  simp [op1,B1,←ha,map_ofNat]
  rw [←hx]
  ring

noncomputable def op2 : ℚ[X] :=
  17733 - 196453 * X - 774955 * X ^ 2 - 447425 * X ^ 3
    - 3502000 * X ^ 4 - 17283125 * X ^ 5

theorem homogenize2 {R : Type*} [CommRing R] [Algebra ℚ R] (x y a : R)
    (hx : x * a = y) (ha : a = aeval y q) :
    a ^ 5 * aeval x op2 = aeval y B2 := by
  simp [op2,B2,←ha,map_ofNat]
  rw [←hx]
  ring

noncomputable def op3 : ℚ[X] :=
  -1404 + 81098 * X - 1007030 * X ^ 2 - 247375 * X ^ 3
    - 1284875 * X ^ 4 - 4789375 * X ^ 5

theorem homogenize3 {R : Type*} [CommRing R] [Algebra ℚ R] (x y a : R)
    (hx : x * a = y) (ha : a = aeval y q) :
    a ^ 5 * aeval x op3 = aeval y B3 := by
  simp [op3,B3,←ha,map_ofNat]
  rw [←hx]
  ring

noncomputable def op4 : ℚ[X] :=
  -3591 + 111457 * X - 342515 * X ^ 2 - 48325 * X ^ 3
    - 166625 * X ^ 4 - 458125 * X ^ 5

theorem homogenize4 {R : Type*} [CommRing R] [Algebra ℚ R] (x y a : R)
    (hx : x * a = y) (ha : a = aeval y q) :
    a ^ 5 * aeval x op4 = aeval y B4 := by
  simp [op4,B4,←ha,map_ofNat]
  rw [←hx]
  ring

end OMA.P_oeis_a036766_c2.Cert

namespace OMA.P_oeis_a036766_c2

open OMA.S_oeis_a036766_c2

/-- The former edition's a(n): the coefficient of x^n in A. -/
noncomputable def pa (n : ℕ) : ℚ := PowerSeries.coeff n A


noncomputable def e : Polynomial ℚ := OMA.P_oeis_a036766_c2.Cert.e






noncomputable def E : PowerSeries ℚ := ev e
noncomputable def theta : Derivation ℚ (PowerSeries ℚ) (PowerSeries ℚ) :=
  (PowerSeries.X : PowerSeries ℚ) • PowerSeries.derivative ℚ
noncomputable def jet : ℕ → PowerSeries ℚ
  | 0 => A
  | n+1 => theta (jet n)

lemma Y_const : PowerSeries.constantCoeff Y = 0 := by simp [Y]
lemma Y_subst : PowerSeries.HasSubst Y := by
  unfold Y
  exact PowerSeries.HasSubst.substInvOfIsUnit _ _

lemma X_mul_A : PowerSeries.X*A = Y := by
  have hqs : PowerSeries.constantCoeff qs ≠ 0 := by simp [qs,q]
  have hF : F*qs = PowerSeries.X := by
    unfold F
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ hqs,mul_one]
  have hrev : PowerSeries.subst Y F = PowerSeries.X := by
    unfold Y
    exact PowerSeries.subst_substInvOfIsUnit_right F (by simp [F]) _
  have h := congrArg (PowerSeries.subst Y) hF
  rw [PowerSeries.subst_mul Y_subst,hrev,PowerSeries.subst_X Y_subst] at h
  change PowerSeries.X*(PowerSeries.subst Y (q : PowerSeries ℚ)) = Y at h
  rw [PowerSeries.subst_coe Y_subst] at h
  exact h

lemma A_algebraic : A = 1+PowerSeries.X*A+PowerSeries.X^2*A^2+
    PowerSeries.X^3*A^3+PowerSeries.X^4*A^4 := by
  conv_lhs => unfold A ev q
  simp only [map_add,map_one,map_pow,Polynomial.aeval_X]
  rw [← X_mul_A]
  ring

lemma A_const : PowerSeries.constantCoeff A = 1 := by simp [A,ev,q,Y_const]
lemma E_const : PowerSeries.constantCoeff E = 1 := by simp [E,ev,e,OMA.P_oeis_a036766_c2.Cert.e,Y_const]

lemma theta_ev (p : Polynomial ℚ) : theta (ev p) = ev p.derivative*theta Y := by
  simpa only [ev,smul_eq_mul] using theta.map_aeval p Y

lemma E_identity : E = A-Y*ev q.derivative := by
  have hq : OMA.P_oeis_a036766_c2.Cert.q = q := rfl
  simp only [E,ev,e,OMA.P_oeis_a036766_c2.Cert.e_eq,hq,map_sub,map_mul,Polynomial.aeval_X,A]

lemma derivative_identity : E*(PowerSeries.derivative ℚ Y) = A^2 := by
  have h := congrArg (PowerSeries.derivative ℚ) X_mul_A
  have ha : PowerSeries.derivative ℚ A = ev q.derivative*(PowerSeries.derivative ℚ Y) := by
    simpa only [A,ev,smul_eq_mul] using (PowerSeries.derivative ℚ).map_aeval q Y
  simp only [Derivation.leibniz,PowerSeries.derivative_X,smul_eq_mul,mul_one] at h
  rw [ha] at h
  rw [E_identity]
  linear_combination -A*h+(ev q.derivative)*(PowerSeries.derivative ℚ Y)*X_mul_A

lemma theta_Y : E*theta Y = Y*A := by
  change E*(PowerSeries.X*(PowerSeries.derivative ℚ Y)) = Y*A
  calc
    _ = PowerSeries.X*(E*(PowerSeries.derivative ℚ Y)) := by ring
    _ = PowerSeries.X*A^2 := by rw [derivative_identity]
    _ = Y*A := by rw [pow_two,← mul_assoc,X_mul_A]

lemma jet_step (s : ℕ) (hs : 1 ≤ s) (f : PowerSeries ℚ) (p : Polynomial ℚ)
    (h : E^s*f = ev p) :
    E^(s+2)*theta f =
      ev (Polynomial.X*q*(e*p.derivative-(s : Polynomial ℚ)*e.derivative*p)) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, s = t+1 := ⟨s-1,by omega⟩
  have he : theta E = ev e.derivative*theta Y := theta_ev e
  have hD := congrArg (fun v => theta v) h
  simp only [Derivation.leibniz,Derivation.leibniz_pow,nsmul_eq_mul,smul_eq_mul,
    he,theta_ev,Nat.add_sub_cancel] at hD
  have hv : ev (Polynomial.X*q*(e*p.derivative-((t+1 : ℕ) : Polynomial ℚ)*e.derivative*p)) =
      Y*A*(E*ev p.derivative-((t : PowerSeries ℚ)+1)*ev e.derivative*ev p) := by
    simp only [ev,map_mul,map_sub,Polynomial.aeval_X,map_natCast,A,E]
    push_cast
    rfl
  rw [hv]
  push_cast at hD
  linear_combination E^2*hD +
    (E*ev p.derivative-((t : PowerSeries ℚ)+1)*E^(t+1)*ev e.derivative*f)*theta_Y -
    ((t : PowerSeries ℚ)+1)*(Y*A)*ev e.derivative*h

lemma reversion_coefficient (n : ℕ) : pa n = PowerSeries.coeff (n+1) Y := by
  rw [← X_mul_A,PowerSeries.coeff_succ_X_mul]
  rfl

lemma jet_one : E*jet 1 = ev OMA.P_oeis_a036766_c2.Cert.N1 := by
  have hN : ev OMA.P_oeis_a036766_c2.Cert.N1 = Y*A*ev q.derivative := by
    have hq : OMA.P_oeis_a036766_c2.Cert.q = q := rfl
    simp only [ev,A,OMA.P_oeis_a036766_c2.Cert.N1,hq,map_mul,Polynomial.aeval_X]
  change E*theta (ev q) = _
  rw [theta_ev,hN]
  linear_combination (ev q.derivative)*theta_Y

lemma jet_2 : E^3*jet 2 = ev OMA.P_oeis_a036766_c2.Cert.N2 := by
  have hp : Polynomial.X*q*(e*OMA.P_oeis_a036766_c2.Cert.N1.derivative-
      (1 : Polynomial ℚ)*e.derivative*OMA.P_oeis_a036766_c2.Cert.N1) =
      OMA.P_oeis_a036766_c2.Cert.N2 := by
    change Polynomial.X*OMA.P_oeis_a036766_c2.Cert.q*(OMA.P_oeis_a036766_c2.Cert.e*
      OMA.P_oeis_a036766_c2.Cert.N1.derivative-(1 : Polynomial ℚ)*
      OMA.P_oeis_a036766_c2.Cert.e.derivative*OMA.P_oeis_a036766_c2.Cert.N1) = _
    rw [OMA.P_oeis_a036766_c2.Cert.N2]
    ring
  have h := jet_step 1 (by decide) (jet 1) OMA.P_oeis_a036766_c2.Cert.N1 (by simpa only [pow_one] using jet_one)
  change E^3*jet 2 = _ at h
  norm_num only [Nat.cast_ofNat] at h
  rw [hp] at h
  exact h

lemma jet_3 : E^5*jet 3 = ev OMA.P_oeis_a036766_c2.Cert.N3 := by
  have hp : Polynomial.X*q*(e*OMA.P_oeis_a036766_c2.Cert.N2.derivative-
      (3 : Polynomial ℚ)*e.derivative*OMA.P_oeis_a036766_c2.Cert.N2) =
      OMA.P_oeis_a036766_c2.Cert.N3 := by
    change Polynomial.X*OMA.P_oeis_a036766_c2.Cert.q*(OMA.P_oeis_a036766_c2.Cert.e*
      OMA.P_oeis_a036766_c2.Cert.N2.derivative-(3 : Polynomial ℚ)*
      OMA.P_oeis_a036766_c2.Cert.e.derivative*OMA.P_oeis_a036766_c2.Cert.N2) = _
    rw [OMA.P_oeis_a036766_c2.Cert.N3]
    ring
  have h := jet_step 3 (by decide) (jet 2) OMA.P_oeis_a036766_c2.Cert.N2 jet_2
  change E^5*jet 3 = _ at h
  norm_num only [Nat.cast_ofNat] at h
  rw [hp] at h
  exact h

lemma jet_4 : E^7*jet 4 = ev OMA.P_oeis_a036766_c2.Cert.N4 := by
  have hp : Polynomial.X*q*(e*OMA.P_oeis_a036766_c2.Cert.N3.derivative-
      (5 : Polynomial ℚ)*e.derivative*OMA.P_oeis_a036766_c2.Cert.N3) =
      OMA.P_oeis_a036766_c2.Cert.N4 := by
    change Polynomial.X*OMA.P_oeis_a036766_c2.Cert.q*(OMA.P_oeis_a036766_c2.Cert.e*
      OMA.P_oeis_a036766_c2.Cert.N3.derivative-(5 : Polynomial ℚ)*
      OMA.P_oeis_a036766_c2.Cert.e.derivative*OMA.P_oeis_a036766_c2.Cert.N3) = _
    rw [OMA.P_oeis_a036766_c2.Cert.N4]
    ring
  have h := jet_step 5 (by decide) (jet 3) OMA.P_oeis_a036766_c2.Cert.N3 jet_3
  change E^7*jet 4 = _ at h
  norm_num only [Nat.cast_ofNat] at h
  rw [hp] at h
  exact h

noncomputable def L : PowerSeries ℚ :=
  Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op0*A +
  Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op1*jet 1 +
  Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op2*jet 2 +
  Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op3*jet 3 +
  Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op4*jet 4

lemma differential_equation : L = 8328+6660*PowerSeries.X := by
  have ha : A = Polynomial.aeval Y OMA.P_oeis_a036766_c2.Cert.q := rfl
  have h0 := OMA.P_oeis_a036766_c2.Cert.homogenize0 PowerSeries.X Y A X_mul_A ha
  change A^5*Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op0 = ev OMA.P_oeis_a036766_c2.Cert.B0 at h0
  have h1 := OMA.P_oeis_a036766_c2.Cert.homogenize1 PowerSeries.X Y A X_mul_A ha
  change A^5*Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op1 = ev OMA.P_oeis_a036766_c2.Cert.B1 at h1
  have h2 := OMA.P_oeis_a036766_c2.Cert.homogenize2 PowerSeries.X Y A X_mul_A ha
  change A^5*Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op2 = ev OMA.P_oeis_a036766_c2.Cert.B2 at h2
  have h3 := OMA.P_oeis_a036766_c2.Cert.homogenize3 PowerSeries.X Y A X_mul_A ha
  change A^5*Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op3 = ev OMA.P_oeis_a036766_c2.Cert.B3 at h3
  have h4 := OMA.P_oeis_a036766_c2.Cert.homogenize4 PowerSeries.X Y A X_mul_A ha
  change A^5*Polynomial.aeval PowerSeries.X OMA.P_oeis_a036766_c2.Cert.op4 = ev OMA.P_oeis_a036766_c2.Cert.B4 at h4
  have hc := congrArg (Polynomial.aeval Y) OMA.P_oeis_a036766_c2.Cert.certificate
  simp only [map_add,map_mul,map_pow,map_ofNat,Polynomial.aeval_X] at hc
  change ev OMA.P_oeis_a036766_c2.Cert.B0*E^7*A +
    ev OMA.P_oeis_a036766_c2.Cert.B1*E^6*ev OMA.P_oeis_a036766_c2.Cert.N1 +
    ev OMA.P_oeis_a036766_c2.Cert.B2*E^4*ev OMA.P_oeis_a036766_c2.Cert.N2 +
    ev OMA.P_oeis_a036766_c2.Cert.B3*E^2*ev OMA.P_oeis_a036766_c2.Cert.N3 +
    ev OMA.P_oeis_a036766_c2.Cert.B4*ev OMA.P_oeis_a036766_c2.Cert.N4 =
    E^7*(8328*A^5+6660*Y*A^4) at hc
  rw [← h0,← h1,← h2,← h3,← h4,← jet_one,← jet_2,← jet_3,← jet_4] at hc
  have hnA : A ≠ 0 := by
    intro h
    have hz := congrArg PowerSeries.constantCoeff h
    simp [A_const] at hz
  have hnE : E ≠ 0 := by
    intro h
    have hz := congrArg PowerSeries.constantCoeff h
    simp [E_const] at hz
  apply mul_left_cancel₀ (a := A^5*E^7) (mul_ne_zero (pow_ne_zero 5 hnA) (pow_ne_zero 7 hnE))
  unfold L
  linear_combination hc-6660*E^7*A^4*X_mul_A

lemma coeff_theta (f : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (theta f) = (n : ℚ)*PowerSeries.coeff n f := by
  cases n with
  | zero => simp [theta,Derivation.smul_apply,smul_eq_mul]
  | succ n =>
    simp only [theta,Derivation.smul_apply,smul_eq_mul,PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative]
    push_cast
    ring

lemma coeff_jet (k n : ℕ) : PowerSeries.coeff n (jet k) = (n : ℚ)^k*pa n := by
  induction k with
  | zero => simp [jet,pa]
  | succ k ih =>
    rw [jet,coeff_theta,ih,pow_succ]
    ring

open OMA.P_oeis_a036766_c2.Cert PowerSeries in
set_option maxHeartbeats 2200000 in
theorem par_rec : ∀ n : ℕ, 5 ≤ n →
    -3*(3*(n : ℚ)+2)*(133*(n : ℚ)-347)*(3*(n : ℚ)+4)*((n : ℚ)+1)*pa n +
      (111457*(n : ℚ)^4-364730*(n : ℚ)^3+228995*(n : ℚ)^2+19310*(n : ℚ)-33312)*pa (n-1) +
      5*(-68503*(n : ℚ)^4+346618*(n : ℚ)^3-590627*(n : ℚ)^2+397748*(n : ℚ)-90564)*pa (n-2) -
      25*((n : ℚ)-2)*(1933*(n : ℚ)^3-9435*(n : ℚ)^2+14354*(n : ℚ)-7518)*pa (n-3) -
      125*((n : ℚ)-2)*((n : ℚ)-3)*(1333*(n : ℚ)^2-4384*(n : ℚ)+2718)*pa (n-4) -
      625*(733*(n : ℚ)-400)*((n : ℚ)-2)*((n : ℚ)-3)*((n : ℚ)-4)*pa (n-5) = 0 := by
  intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e := differential_equation
  simp only [L,op0,op1,op2,op3,op4,map_add,map_sub,map_neg,map_mul,map_pow,
    map_ofNat,Polynomial.aeval_X] at e
  have h := congrArg (coeff (k+5)) e
  simp only [sub_mul,add_mul,neg_mul,mul_assoc,map_add,map_sub,map_neg,←map_ofNat C,
    coeff_C_mul,coeff_C,coeff_X,coeff_X_pow_mul',coeff_succ_X_mul,coeff_jet] at h
  simp (disch := omega) only [if_pos,if_neg,Nat.reduceSubDiff] at h
  simp (disch := omega) only [Nat.reduceSubDiff,Nat.cast_sub,Nat.cast_ofNat]
  push_cast at h ⊢
  unfold pa at *
  linear_combination h

open OTree Classical

lemma forestOk_iff : ∀ cs : List OTree, forestOk cs ↔ ∀ c ∈ cs, c.Ok
  | [] => by simp [forestOk]
  | t :: ts => by simp [forestOk, forestOk_iff ts]

lemma ok_node (cs : List OTree) : (node cs).Ok ↔ cs.length ≤ 4 ∧ ∀ c ∈ cs, c.Ok := by
  rw [OTree.Ok, forestOk_iff]

lemma edges_node (cs : List OTree) : (node cs).edges = forestEdges cs := by
  rw [OTree.edges]

lemma edges_lt : ∀ (cs : List OTree) (c : OTree), c ∈ cs → c.edges < forestEdges cs
  | [], c, h => by simp at h
  | t :: ts, c, h => by
    rw [forestEdges]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := edges_lt ts c h
      omega

lemma forestEdges_pos (t : OTree) (ts : List OTree) : 1 ≤ forestEdges (t :: ts) := by
  rw [forestEdges]
  omega

/-- Lists of length `k` over `s`. -/
noncomputable def LL (s : Finset OTree) : ℕ → Finset (List OTree)
  | 0 => {[]}
  | k + 1 => (s ×ˢ LL s k).image (fun p => p.1 :: p.2)

lemma mem_LL (s : Finset OTree) : ∀ (k : ℕ) (l : List OTree),
    l ∈ LL s k ↔ l.length = k ∧ ∀ x ∈ l, x ∈ s
  | 0, [] => by simp [LL]
  | 0, x :: l => by simp [LL]
  | k + 1, [] => by simp [LL]
  | k + 1, x :: l => by
    simp only [LL, Finset.mem_image, Finset.mem_product, Prod.exists, List.cons.injEq,
      List.length_cons, List.mem_cons, forall_eq_or_imp, mem_LL s k]
    constructor
    · rintro ⟨y, m, ⟨hy, hm1, hm2⟩, rfl, rfl⟩
      exact ⟨by omega, hy, hm2⟩
    · rintro ⟨hl, hx, hm⟩
      exact ⟨x, l, ⟨hx, by omega, hm⟩, rfl, rfl⟩

/-- Lists of length at most four over `s`. -/
noncomputable def LS (s : Finset OTree) : Finset (List OTree) := (Finset.range 5).biUnion (fun k => LL s k)

lemma mem_LS (s : Finset OTree) (l : List OTree) : l ∈ LS s ↔ l.length ≤ 4 ∧ ∀ x ∈ l, x ∈ s := by
  simp only [LS, Finset.mem_biUnion, Finset.mem_range, mem_LL]
  constructor
  · rintro ⟨k, hk, rfl, h⟩
    exact ⟨by omega, h⟩
  · rintro ⟨hl, h⟩
    exact ⟨l.length, by omega, rfl, h⟩

/-- The trees with all outdegrees at most four and at most `m` non-root nodes. -/
noncomputable def tl : ℕ → Finset OTree
  | 0 => {node []}
  | m + 1 => ((LS (tl m)).image node).filter (fun t => t.edges ≤ m + 1)

lemma mem_tl : ∀ (m : ℕ) (t : OTree), t ∈ tl m ↔ t.Ok ∧ t.edges ≤ m
  | 0, node [] => by simp [tl, ok_node, edges_node, forestEdges]
  | 0, node (c :: cs) => by
    simp only [tl, Finset.mem_singleton, node.injEq, reduceCtorEq, false_iff, not_and, edges_node]
    intro _
    have := forestEdges_pos c cs
    omega
  | m + 1, node cs => by
    simp only [tl, Finset.mem_filter, Finset.mem_image, node.injEq, exists_eq_right, mem_LS,
      mem_tl m, ok_node, edges_node]
    constructor
    · rintro ⟨⟨hl, h⟩, he⟩
      exact ⟨⟨hl, fun c hc => (h c hc).1⟩, he⟩
    · rintro ⟨⟨hl, h⟩, he⟩
      refine ⟨⟨hl, fun c hc => ⟨h c hc, ?_⟩⟩, he⟩
      have := edges_lt cs c hc
      omega

/-- The trees with all outdegrees at most four and `n` non-root nodes. -/
noncomputable def Tn (n : ℕ) : Finset OTree := (tl n).filter (fun t => t.edges = n)

lemma mem_Tn (n : ℕ) (t : OTree) : t ∈ Tn n ↔ t.Ok ∧ t.edges = n := by
  simp only [Tn, Finset.mem_filter, mem_tl]
  constructor
  · rintro ⟨⟨h1, -⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨h1, by omega⟩, h2⟩

/-- The lists of `k` such trees with `n` nodes in all. -/
noncomputable def FL (k n : ℕ) : Finset (List OTree) := (LL (tl n) k).filter (fun l => forestEdges l = n)

lemma mem_FL (k n : ℕ) (l : List OTree) :
    l ∈ FL k n ↔ l.length = k ∧ (∀ c ∈ l, c.Ok) ∧ forestEdges l = n := by
  simp only [FL, Finset.mem_filter, mem_LL, mem_tl]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, fun c hc => (h2 c hc).1, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, fun c hc => ⟨h2 c hc, ?_⟩⟩, h3⟩
    have := edges_lt l c hc
    omega

lemma card_Tn (n : ℕ) : (Tn n).card = ∑ k ∈ Finset.range 5, (FL k n).card := by
  have e : Tn n = (Finset.range 5).biUnion (fun k => (FL k n).image node) := by
    ext ⟨cs⟩
    simp only [mem_Tn, ok_node, edges_node, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, mem_FL, node.injEq]
    constructor
    · rintro ⟨⟨hl, h⟩, he⟩
      exact ⟨cs.length, by omega, cs, ⟨rfl, h, he⟩, rfl⟩
    · rintro ⟨k, hk, l, ⟨hl, h, he⟩, rfl⟩
      exact ⟨⟨by omega, h⟩, he⟩
  rw [e, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.card_image_of_injective]
    intro x y h
    simpa using h
  · intro k _ k' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_image, mem_FL] at h1 h2
    obtain ⟨l, ⟨hl, -⟩, rfl⟩ := h1
    obtain ⟨l', ⟨hl', -⟩, he⟩ := h2
    simp only [node.injEq] at he
    subst he
    exact hne (hl.symm.trans hl')

lemma card_FL_zero (n : ℕ) : (FL 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · rw [if_pos hn, Finset.card_eq_one]
    refine ⟨[], ?_⟩
    ext l
    simp only [mem_FL, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · exact fun h => h.1
    · rintro rfl
      simp [forestEdges, hn]
  · rw [if_neg hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro l hl
    rw [mem_FL, List.length_eq_zero_iff] at hl
    obtain ⟨rfl, -, he⟩ := hl
    exact hn (by simpa [forestEdges] using he.symm)

lemma card_FL_succ_zero (k : ℕ) : (FL (k + 1) 0).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro l hl
  rw [mem_FL] at hl
  obtain ⟨hl, -, he⟩ := hl
  rcases l with _ | ⟨t, ts⟩
  · simp at hl
  · have := forestEdges_pos t ts
    omega

lemma card_FL_succ (k n : ℕ) : (FL (k + 1) (n + 1)).card =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, (Tn ij.1).card * (FL k ij.2).card := by
  have e : FL (k + 1) (n + 1) = (Finset.HasAntidiagonal.antidiagonal n).biUnion
      (fun ij => (Tn ij.1 ×ˢ FL k ij.2).image (fun p => p.1 :: p.2)) := by
    ext l
    simp only [mem_FL, Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.mem_image, Finset.mem_product, mem_Tn, Prod.exists]
    constructor
    · rintro ⟨hl, h, he⟩
      rcases l with _ | ⟨t, ts⟩
      · simp at hl
      · rw [forestEdges] at he
        simp only [List.length_cons, List.mem_cons, forall_eq_or_imp] at hl h
        exact ⟨t.edges, forestEdges ts, by omega, t, ts,
          ⟨⟨h.1, rfl⟩, by omega, h.2, rfl⟩, rfl⟩
    · rintro ⟨i, j, hij, t, ts, ⟨⟨ht, hte⟩, hl, h, he⟩, rfl⟩
      refine ⟨by simp [hl], ?_, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨ht, h⟩
      · rw [forestEdges]
        omega
  rw [e, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun ij _ => ?_)
    rw [Finset.card_image_of_injective, Finset.card_product]
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [List.cons.injEq] at h
    rw [h.1, h.2]
  · intro ij _ ij' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro l h1 h2
    simp only [Finset.mem_image, Finset.mem_product, mem_Tn, mem_FL] at h1 h2
    obtain ⟨⟨t, ts⟩, ⟨⟨-, ht⟩, -, -, hts⟩, rfl⟩ := h1
    obtain ⟨⟨t', ts'⟩, ⟨⟨-, ht'⟩, -, -, hts'⟩, he⟩ := h2
    simp only [List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact hne (Prod.ext (ht.symm.trans ht') (hts.symm.trans hts'))


/-- The g.f. of the trees. -/
noncomputable def SC : PowerSeries ℚ := PowerSeries.mk (fun n => ((Tn n).card : ℚ))

/-- The g.f. of the lists of `k` trees. -/
noncomputable def SL (k : ℕ) : PowerSeries ℚ := PowerSeries.mk (fun n => ((FL k n).card : ℚ))

lemma SL_zero : SL 0 = 1 := by
  ext n
  rw [SL, PowerSeries.coeff_mk, card_FL_zero, PowerSeries.coeff_one]
  split_ifs <;> simp

lemma SL_succ (k : ℕ) : SL (k + 1) = PowerSeries.X * (SC * SL k) := by
  ext n
  rcases n with _ | n
  · rw [SL, PowerSeries.coeff_mk, card_FL_succ_zero]
    simp
  · rw [SL, PowerSeries.coeff_mk, card_FL_succ, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_mul]
    push_cast
    simp only [SC, SL, PowerSeries.coeff_mk]

lemma SC_eq : SC = SL 0 + SL 1 + SL 2 + SL 3 + SL 4 := by
  ext n
  rw [SC, PowerSeries.coeff_mk, card_Tn]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add, SL,
    PowerSeries.coeff_mk]
  push_cast
  ring

lemma one_sub_ne (E : PowerSeries ℚ) : (1 - PowerSeries.X * E : PowerSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg PowerSeries.constantCoeff h
  simp at this

lemma SC_alg : SC = 1 + PowerSeries.X * SC + PowerSeries.X ^ 2 * SC ^ 2 +
    PowerSeries.X ^ 3 * SC ^ 3 + PowerSeries.X ^ 4 * SC ^ 4 := by
  have h1 := SL_succ 0
  have h2 := SL_succ 1
  have h3 := SL_succ 2
  have h4 := SL_succ 3
  rw [SL_zero] at h1
  have h0 := SC_eq
  rw [SL_zero] at h0
  rw [h4, h3, h2, h1] at h0
  linear_combination h0

lemma SC_unique (B : PowerSeries ℚ) (hB : B = 1 + PowerSeries.X * B + PowerSeries.X ^ 2 * B ^ 2 +
    PowerSeries.X ^ 3 * B ^ 3 + PowerSeries.X ^ 4 * B ^ 4) : SC = B := by
  have hz : (SC - B) * (1 - PowerSeries.X * (1 + PowerSeries.X * (SC + B) +
      PowerSeries.X ^ 2 * (SC ^ 2 + SC * B + B ^ 2) +
      PowerSeries.X ^ 3 * (SC ^ 3 + SC ^ 2 * B + SC * B ^ 2 + B ^ 3))) = 0 := by
    linear_combination SC_alg - hB
  rcases mul_eq_zero.1 hz with h | h
  · exact sub_eq_zero.1 h
  · exact absurd h (one_sub_ne _)

lemma a_eq (n : ℕ) : a n = (Tn n).card := by
  have hs : ∀ t : OTree, (t.edges = n ∧ t.Ok) ↔ t ∈ Tn n := by
    intro t
    rw [mem_Tn]
    exact and_comm
  rw [a, Nat.card_congr (Equiv.subtypeEquivRight hs), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem core_result :
    (∀ n : ℕ, (a n : ℚ) = PowerSeries.coeff n A) ∧
    (∀ n : ℕ, 5 ≤ n →
    -3*(3*(n : ℚ)+2)*(133*(n : ℚ)-347)*(3*(n : ℚ)+4)*((n : ℚ)+1)*(a n : ℚ) +
      (111457*(n : ℚ)^4-364730*(n : ℚ)^3+228995*(n : ℚ)^2+19310*(n : ℚ)-33312)*(a (n-1) : ℚ) +
      5*(-68503*(n : ℚ)^4+346618*(n : ℚ)^3-590627*(n : ℚ)^2+397748*(n : ℚ)-90564)*(a (n-2) : ℚ) -
      25*((n : ℚ)-2)*(1933*(n : ℚ)^3-9435*(n : ℚ)^2+14354*(n : ℚ)-7518)*(a (n-3) : ℚ) -
      125*((n : ℚ)-2)*((n : ℚ)-3)*(1333*(n : ℚ)^2-4384*(n : ℚ)+2718)*(a (n-4) : ℚ) -
      625*(733*(n : ℚ)-400)*((n : ℚ)-2)*((n : ℚ)-3)*((n : ℚ)-4)*(a (n-5) : ℚ) = 0) := by
  have hA : SC = A := SC_unique A A_algebraic
  have hc : ∀ n : ℕ, (a n : ℚ) = PowerSeries.coeff n A := fun n => by
    rw [a_eq, ← hA, SC, PowerSeries.coeff_mk]
  refine ⟨hc, fun n hn => ?_⟩
  have h := par_rec n hn
  simp only [pa] at h
  simp only [hc]
  exact h

end OMA.P_oeis_a036766_c2

open OMA.S_oeis_a036766_c2 OMA.P_oeis_a036766_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a036766_c2.main := core_result
