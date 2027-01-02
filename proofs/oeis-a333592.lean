import OMAStatements.S_oeis_a333592

/-! The original proof specializes A003162, based on Wentao Li's
LeanOeisProofs/NewFormalization/A003161.lean at
41f7b2ba762827a74f1651e76a2ad6d77be6a021, with a binomial helper
from Epoch Research's A141057 (Claude Opus 4.8, adapted by Wentao Li).
This version uses the shifted-binomial recurrence and summation by
parts directly. For the scaling step pair reciprocal factors by
reflection before expanding. This avoids a separate central term
and a general binomial congruence.

The elementary rational divisibility lemmas come from the approach
of A333564, based on A119259 and A375180.R1.H4. The unit permutation
follows A333715. Divisibility is expressed with Mathlib's p-adic norm,
and the multiplier permuting the units is a prime given by Dirichlet's theorem. -/

namespace Square333592
open Finset
variable {p : ℕ} [hp : Fact p.Prime] {e f : ℕ} {x y : ℚ}
/-- `D p e x` : the rational `x` lies in `p^e * ℤ_(p)`. -/
private def D (p e : ℕ) (x : ℚ) : Prop := padicNorm p x ≤ (p:ℚ)^(-e:ℤ)

omit hp in
private lemma D.zero (e : ℕ) : D p e 0 := padicNorm.zero.trans_le (by positivity)

private lemma D.add (hx : D p e x) (hy : D p e y) : D p e (x + y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

private lemma D.sub (hx : D p e x) (hy : D p e y) : D p e (x - y) :=
  padicNorm.sub.trans (max_le hx hy)

private lemma D.mul (hx : D p e x) (hy : D p f y) : D p (e + f) (x * y) := by
  rw [D,padicNorm.mul,Nat.cast_add,neg_add,zpow_add₀ (Nat.cast_ne_zero.2 hp.out.ne_zero)]
  exact mul_le_mul hx hy (padicNorm.nonneg _) (by positivity)

private lemma D.le (hx : D p e x) (h : f ≤ e) : D p f x :=
  hx.trans (zpow_le_zpow_right₀ (mod_cast hp.out.one_le) (by omega))

private lemma D.nat (n : ℕ) : D p 0 n := (padicNorm.of_nat n).trans_eq (by simp)

private lemma D.inv {u : ℕ} (hu : ¬p ∣ u) : D p 0 (u:ℚ)⁻¹ := by
  simp [D,IsAbsoluteValue.abv_inv (padicNorm p),(padicNorm.nat_eq_one_iff u).2 hu]

private lemma D.sum {ι : Type*} {s : Finset ι} {g : ι → ℚ} (h : ∀ i ∈ s, D p e (g i)) :
    D p e (∑ i ∈ s, g i) := padicNorm.sum_le' h (by positivity)

private lemma D.sq (h : D p e x) : D p (e+e) (x^2) := pow_two x ▸ h.mul h

private lemma D.of_dvd {n : ℕ} (h : p^e ∣ n) : D p e n :=
  padicNorm.dvd_iff_norm_le.1 (Int.natCast_dvd_natCast.2 h)

omit hp in
private lemma D.eq (h : D p e x) (z : x = y) : D p e y := z ▸ h

/-- Unit indices up to and including L. -/
private def U (p L : ℕ) := (range (L+1)).filter fun i => ¬p ∣ i
private lemma memU {p L i : ℕ} : i ∈ U p L ↔ i ≤ L ∧ ¬p ∣ i := by simp [U]

private def S (p L : ℕ) := ∑ i ∈ U p L, ((i:ℚ)⁻¹)^2
private def R (p L : ℕ) (x : ℚ) := ∏ i ∈ U p L, (1+x/i)

omit hp in
private lemma nz {i : ℕ} (h : ¬p ∣ i) : (i:ℚ) ≠ 0 :=
  Nat.cast_ne_zero.2 (by rintro rfl; simp at h)

/-- Multiplying the units by c permutes them modulo L and multiplies
the sum of inverse squares by c⁻² modulo the p-part of L. -/
private lemma Sdiv (h5 : 5 ≤ p) {t L : ℕ} (hl : p^t ∣ L) : D p t (S p L) := by
  rcases eq_or_ne L 0 with rfl | l
  · simpa [S,U,filter_singleton] using D.zero (p:=p) t
  by_cases b : t=0
  · subst t
    exact D.sum fun i hi => (D.inv (memU.mp hi).2).sq
  have hd := (dvd_pow_self p b).trans hl
  obtain ⟨c,cl,cp,c2⟩ := Nat.forall_exists_prime_gt_and_modEq L (a:=2) hp.out.ne_zero
    ((Nat.coprime_primes Nat.prime_two hp.out).2 (by omega))
  have co := (Nat.coprime_of_lt_prime l cl cp).symm
  have hc := (padicNorm.int_eq_one_iff (p:=p) ((c:ℤ)^2-1)).2 fun w => by
    have h3 := dvd_add w (c2.pow 2).dvd
    push_cast at h3
    ring_nf at h3
    have := Int.le_of_dvd (by norm_num) h3
    omega
  push_cast at hc
  let g i := c*i%L
  have h (i : ℕ) (hi : i ∈ U p L) : i < L ∧ ¬p ∣ g i := by
    obtain ⟨a,u⟩ := memU.mp hi
    refine ⟨lt_of_le_of_ne a (by rintro rfl; exact u hd),fun v => ?_⟩
    exact u ((co.of_dvd_left hd).dvd_of_dvd_mul_left
      (((Nat.mod_modEq (c*i) L).dvd_iff hd).mp v))
  have inj : Set.InjOn g ↑(U p L) := fun i hi j hj z =>
    (Nat.ModEq.cancel_left_of_coprime co (show c*i ≡ c*j [MOD L] from z)).eq_of_lt_of_lt
      (h i hi).1 (h j hj).1
  have perm : (U p L).image g = U p L := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun i hi => memU.mpr ⟨(Nat.mod_lt _ (Nat.pos_of_ne_zero l)).le,(h i hi).2⟩)
    (card_image_of_injOn inj).ge
  have term (i : ℕ) (hi : i ∈ U p L) :
      D p t ((c:ℚ)^2*((g i:ℚ)⁻¹)^2-((i:ℚ)⁻¹)^2) := by
    have u := (memU.mp hi).2
    have v := (h i hi).2
    have ni := nz u
    have nj := nz v
    have z : g i ^ 2 ≡ (c*i)^2 [MOD L] := (Nat.mod_modEq _ _).pow 2
    have w := padicNorm.dvd_iff_norm_le.1 (z.of_dvd hl).dvd
    refine (D.mul w ((D.inv u).mul (D.inv v)).sq).eq ?_
    push_cast
    field_simp
  have r := D.sum term
  rw [sum_sub_distrib,← Finset.mul_sum,← sum_image (f:=fun i : ℕ => ((i:ℚ)⁻¹)^2) inj,perm,← sub_one_mul,
    D,padicNorm.mul,hc,one_mul] at r
  exact r

private lemma linear_prod {s : ℕ} (I : Finset ℕ)
    (a : ℕ → ℚ) (x : ℚ) (hx : D p s x) (h : ∀ i ∈ I, D p 0 (a i)) :
    D p (s+s) ((∏ i ∈ I, (1+x*a i)) - 1 - x*(∑ i ∈ I, a i)) := by
  induction I using Finset.induction_on with
  | empty => simpa using D.zero (p:=p) (s+s)
  | insert i I hi ih =>
    rw [forall_mem_insert] at h
    rw [prod_insert hi,sum_insert hi]
    exact (((ih h.2).mul ((D.nat 1).add ((hx.le s.zero_le).mul h.1))).add
      ((hx.mul hx).mul (h.1.mul (D.sum h.2)))).eq (by push_cast; ring)

/-- Reflecting i to L-i before expanding pairs the factors exactly.
The first-order term is x(L+x) times a sum divisible by p^t. -/
private lemma R2 (h5 : 5 ≤ p) {r t L : ℕ} (ht : 0 < t) (tr : t ≤ r)
    (hL : p^t ∣ L) {x : ℚ} (hx : D p r x) :
    D p (r+2*t) (R p L x ^ 2 - 1) := by
  have d := (dvd_pow_self p ht.ne').trans hL
  have step (i : ℕ) (hi : i ∈ U p L) : L-i ∈ U p L ∧ L-(L-i)=i := by
    obtain ⟨a,b⟩ := memU.mp hi
    exact ⟨memU.mpr ⟨Nat.sub_le _ _, (Nat.dvd_sub_iff_right a d).not.mpr b⟩, by omega⟩
  let a (i : ℕ) := (i:ℚ)⁻¹*((L-i:ℕ):ℚ)⁻¹
  have da : ∀ i ∈ U p L, D p 0 (a i) := fun i hi =>
    (D.inv (memU.mp hi).2).mul (D.inv (memU.mp (step i hi).1).2)
  have key (i) (hi : i ∈ U p L) : a i + ((i:ℚ)⁻¹)^2 = L*(a i*(i:ℚ)⁻¹) ∧
      (1+x/i)*(1+x/(L-i:ℕ)) = 1+x*(L+x)*a i := by
    obtain ⟨u,v⟩ := memU.mp hi
    have l := nz v
    have b := nz (memU.mp (step i hi).1).2
    unfold a
    rw [Nat.cast_sub u] at b ⊢
    constructor <;> field_simp <;> ring
  have ds : D p t (∑ i ∈ U p L, a i) := by
    have q : D p t (∑ i ∈ U p L, (a i + ((i:ℚ)⁻¹)^2)) := D.sum fun i hi =>
      ((D.of_dvd hL).mul ((da i hi).mul (D.inv (memU.mp hi).2))).eq (key i hi).1.symm
    rw [sum_add_distrib] at q
    exact (q.sub (Sdiv h5 hL)).eq (add_sub_cancel_right _ _)
  have hR : R p L x = ∏ i ∈ U p L, (1+x/((L-i:ℕ):ℚ)) :=
    (prod_nbij' (L - ·) (L - ·) (step · · |>.1) (step · · |>.1) (step · · |>.2) (step · · |>.2)
      fun _ _ => rfl).symm
  have dy : D p (r+t) (x*(L+x)) := hx.mul ((D.of_dvd hL).add (hx.le tr))
  have z : R p L x * R p L x = ∏ i ∈ U p L, (1+x*(L+x)*a i) := (congrArg _ hR).trans
    (prod_mul_distrib.symm.trans (prod_congr rfl fun i hi => (key i hi).2))
  rw [sq,z]
  exact (((linear_prod _ a _ dy da).le (by omega : r+2*t ≤ r+t+(r+t))).add
    ((dy.mul ds).le (by omega))).eq (by ring)

private def T (N j : ℕ) : ℕ := (N+j-1).choose j
private def B (N j : ℕ) : ℕ := (N+j).choose j

private lemma shift (N j : ℕ) : T N (j+1) * (j+1) = N*B N j := by
  simpa [T,B,Nat.add_sub_cancel,mul_comm] using Nat.choose_succ_right_eq (N+j) j

private lemma step (N j : ℕ) : B N (j+1) = B N j + T N (j+1) := by
  simp only [B,T]
  exact Nat.choose_succ_succ (N+j) j

private lemma top (N j : ℕ) : T N j * (N+j) = N*B N j := by
  cases j with
  | zero => simp [T,B]
  | succ j => rw [step,mul_add,shift]; ring

private lemma Bprod (N j : ℕ) : (B N j:ℚ) =
    ∏ i ∈ range (j+1), (1+(N:ℚ)/i) := by
  induction j with
  | zero => simp [B]
  | succ j ih =>
    rw [prod_range_succ,← ih,step,Nat.cast_add]
    have h : ((T N (j+1):ℕ):ℚ)*((j+1:ℕ):ℚ) = (N:ℚ)*B N j := by
      exact_mod_cast shift N j
    field_simp
    linear_combination h

private lemma multiples (j : ℕ) :
    (range (j*p+1)).filter (p ∣ ·) = (range (j+1)).image (· * p) := by
  ext i
  simp only [mem_filter,mem_image,mem_range,Nat.lt_succ_iff,dvd_iff_exists_eq_mul_left]
  constructor
  · rintro ⟨v,k,rfl⟩
    exact ⟨k,Nat.le_of_mul_le_mul_right v hp.out.pos,rfl⟩
  · rintro ⟨k,h,rfl⟩
    exact ⟨Nat.mul_le_mul_right _ h,_,rfl⟩

private lemma scale_B (N j : ℕ) :
    (B (N*p) (j*p):ℚ) = (B N j:ℚ)*R p (j*p) (↑(N*p:ℕ)) := by
  rw [Bprod,Bprod,← prod_filter_mul_prod_filter_not _ (fun i => p ∣ i),
    multiples,prod_image (mul_left_injective₀ hp.out.ne_zero).injOn]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  simp [mul_div_mul_right,hp.out.ne_zero]

private lemma scaled {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (T (N*p) (j*p) : ℚ) = (T N j:ℚ)*R p (j*p) (↑(N*p:ℕ)) := by
  have u := congrArg (Nat.cast : ℕ → ℚ) (top (N*p) (j*p))
  have v := congrArg (Nat.cast : ℕ → ℚ) (top N j)
  rw [Nat.cast_mul, Nat.cast_mul (N*p),scale_B] at u
  have pos := hp.out.pos
  apply mul_left_cancel₀ (show (p:ℚ)*(N+j) ≠ 0 by positivity)
  push_cast at u v ⊢
  linear_combination u - (p:ℚ)*R p (j*p) ((N:ℚ)*p)*v

private lemma td {r N j : ℕ} (hN : 0 < N) (d : p^r ∣ N) (hj : 0 < j) :
    D p (r-padicValNat p j) (T N j : ℚ) := by
  apply D.of_dvd
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have a : T N (k+1) ≠ 0 := Nat.choose_ne_zero (by omega)
  have b : B N k ≠ 0 := Nat.choose_ne_zero (by omega)
  have h := congrArg (padicValNat p) (shift N k)
  rw [padicValNat.mul a hj.ne',padicValNat.mul hN.ne' b] at h
  have := (padicValNat_dvd_iff_le hN.ne').mp d
  apply (padicValNat_dvd_iff_le a).mpr
  omega

private lemma scale_sq (h5 : 5 ≤ p) (r N j : ℕ) (hN : 0 < N) (d : p^r ∣ N) :
    D p (3*(r+1)) ((T (N*p) (j*p):ℚ)^2-(T N j:ℚ)^2) := by
  rcases j.eq_zero_or_pos with rfl | hj
  · simpa [T] using D.zero (p:=p) (3*(r+1))
  have dj : p^(min r (padicValNat p j) + 1) ∣ j*p := pow_succ p _ ▸
    mul_dvd_mul ((pow_dvd_pow p (min_le_right _ _)).trans pow_padicValNat_dvd) dvd_rfl
  have dn : p^(r+1) ∣ N*p := pow_succ p r ▸ mul_dvd_mul d dvd_rfl
  have h := (td hN d hj).sq.mul (R2 h5 (Nat.succ_pos _) (by omega) dj (D.of_dvd dn))
  rw [scaled hN]
  exact (h.le (by omega)).eq (by ring)

/-- Summation by parts. Every jump of the squared binomial coefficient has
divisibility complementary to that of the running reciprocal sum. -/
private lemma unit_sq (h5 : 5 ≤ p) {N r : ℕ} (hN : 0 < N) (d : p^r ∣ N) :
    D p (3*r) (∑ i ∈ U p N, (T N i:ℚ)^2) := by
  have nn := (D.of_dvd d).sq
  have aux (m : ℕ) : D p (3*r) ((∑ i ∈ U p m, (T N i:ℚ)^2)
      - (N:ℚ)^2*(B N m:ℚ)^2*S p m) := by
    induction m with
    | zero => simpa [U,S,filter_singleton] using D.zero (p:=p) (3*r)
    | succ m ih =>
      have b := Sdiv h5 (pow_padicValNat_dvd : p^padicValNat p (m+1) ∣ m+1)
      have c := (nn.mul ((td hN d (show 0 < m+1 by omega)).mul b)).mul ((D.nat (B N (m+1))).add (D.nat (B N m)))
      refine (ih.sub (c.le (by omega))).eq ?_
      simp only [S,U,sum_filter,sum_range_succ _ (m+1),
        (mod_cast step N m : (B N (m+1):ℚ) = B N m + T N (m+1))]
      split_ifs
      · ring
      · have q : (T N (m+1):ℚ) = N*B N m/((m+1:ℕ):ℚ) := by
          rw [eq_div_iff (by positivity)]
          exact_mod_cast shift N m
        rw [q]
        ring
  exact ((aux N).add (((nn.mul (D.nat (B N N)).sq).mul (Sdiv h5 d)).le (by omega))).eq (by ring)

private lemma adjacent (h5 : 5 ≤ p) (r N : ℕ) (hN : 0 < N) (d : p^r ∣ N) :
    (p:ℤ)^(3*(r+1)) ∣ OMA.S_oeis_a333592.a (N*p) - OMA.S_oeis_a333592.a N := by
  rw [← Nat.cast_pow,padicNorm.dvd_iff_norm_le]
  simp only [OMA.S_oeis_a333592.a,Int.cast_sub,Int.cast_sum,Nat.cast_pow]
  rw [← sum_filter_add_sum_filter_not (range (N*p+1)) (p ∣ ·),multiples,
    sum_image (mul_left_injective₀ hp.out.ne_zero).injOn,add_sub_right_comm,← sum_sub_distrib]
  exact D.add (D.sum fun j _ => scale_sq h5 r N j hN d)
    (unit_sq h5 (Nat.mul_pos hN hp.out.pos) (pow_succ p r ▸ mul_dvd_mul d dvd_rfl))

end Square333592

open Square333592 in
theorem OMA.solution : type_of% @OMA.S_oeis_a333592.main := by
  rintro p hp h5 n (_|s) hn hr
  · omega
  have := Fact.mk hp
  have h := hp.pos
  rw [Nat.add_sub_cancel,pow_succ,← mul_assoc]
  exact adjacent h5 s _ (by positivity) (dvd_mul_left _ _)
