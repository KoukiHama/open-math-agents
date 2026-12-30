import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1
import Mathlib

-- Reduction Erdos677.erdos_677.R1.H4.R2.H2.R2.H3.R1.H4.R1 of step Erdos677.erdos_677.R1.H4.R2.H2.R2.H3.R1.H4
-- Credit: @KoukiHama

/-
Distant dyadic cells at an arbitrary separation j ≥ 3.
The odd centres are cB and dB, where B = 2^e and d = c + 2j.

For every fixed (k,j), only a finite search remains. Both the odd
index and the exponent are bounded explicitly. In fact the bound on
B is linear in d, and d is at most (2j+2)*lcm(1,...,k).
This yields a quadratic bound in j for the right endpoint.

The critical estimate works for any prime p with p coprime to c.
Use Kummer to compare block products and expand the products at
the distinguished terms modulo p^(2e). Replace factors dividing
a power of lcm(1,...,k) by the corresponding power of p^(log_p k).
If the constant terms coincide the slope terms must differ, as
the first slot is strictly nearer the centre. The cofactor d need
not be coprime to c. No lower bound on B other than the one in the
parent is imposed.

When B ≤ k the exponent is forced and the offsets range from
k+1-B through B. When k < B every offset is possible. The two
remaining assertions exclude intersecting sets of lcms for each
such finite test. They remain open as k and j vary.
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H4_R1

open Finset

-- Source: reductions/Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1.lean (same batch)
-- Credit: @KoukiHama
-- Linear terms of two binomial coefficients, with all denominators
-- cleared by L. Both witnesses are integral, even if x shares primes
-- with L. No modular division is used.
lemma expansion {w : ℕ → ℤ} {x L r : ℕ} {σ : ℤ} (init : w 0 = 1)
    (step : ∀ t < r, ((t:ℤ)+1)*(w (t+1)-w t) = σ*x*w t)
    (den : ∀ t < r, t+1 ∣ L) :
    ∃ u v : ℤ, (L:ℤ)*(w r-1) = x*u ∧
      (L:ℤ)^2*(w r-1) = L*x*σ*((∑ t ∈ range r, L/(t+1) : ℕ) : ℤ) + (x:ℤ)^2*v := by
  induction r with
  | zero => exact ⟨0,0,by simp [init],by simp [init]⟩
  | succ r ih =>
    obtain ⟨u,v,hu,hv⟩ := ih (fun t h => step t (by omega)) (fun t h => den t (by omega))
    let z := L/(r+1)
    have zz : (L:ℤ) = (z:ℤ)*((r:ℤ)+1) := by
      exact_mod_cast (Nat.div_mul_cancel (den r (by omega))).symm
    have add : (L:ℤ)*(w (r+1)-w r) = (z:ℤ)*(σ*x*w r) := by
      rw [zz,mul_assoc,step r (by omega)]
    refine ⟨u+z*σ*w r,v+z*σ*u,?_,?_⟩
    · linear_combination hu + add
    · rw [sum_range_succ,Nat.cast_add]
      change (L:ℤ)^2*(w (r+1)-1) = L*x*σ*(_+(z:ℤ)) + (x:ℤ)^2*(v+z*σ*u)
      linear_combination hv + (L:ℤ)*add + (z:ℤ)*σ*x*hu

lemma left_step {x r : ℕ} (h : r < x) :
    ((r:ℤ)+1)*((-1:ℤ)^(r+1)*(x-1).choose (r+1) - (-1:ℤ)^r*(x-1).choose r)
      = (-1:ℤ)*x*((-1:ℤ)^r*(x-1).choose r) := by
  have hc := congrArg (fun z : ℕ => (z : ℤ)) (Nat.choose_succ_right_eq (x-1) r)
  dsimp at hc
  rw [Nat.cast_sub (by omega : r ≤ x-1),Nat.cast_sub (by omega : 1 ≤ x),Nat.cast_one] at hc
  rw [pow_succ]
  linear_combination -((-1:ℤ)^r)*hc

lemma right_step (x s : ℕ) :
    ((s:ℤ)+1)*(((x+(s+1)).choose (s+1):ℤ) - (x+s).choose s) =
      (1:ℤ)*x*(x+s).choose s := by
  rw [← add_assoc,Nat.choose_succ_succ',Nat.cast_add,add_sub_cancel_left,one_mul,mul_comm]
  have hc := Nat.choose_succ_right_eq (x+s) s
  rw [Nat.add_sub_cancel,mul_comm _ x] at hc
  exact_mod_cast hc

lemma slot_expansion {x L r s : ℕ} (hx : r < x)
    (den : ∀ t < r+s, t+1 ∣ L) :
    let w : ℤ := (-1:ℤ)^r * (x-1).choose r * (x+s).choose s
    let D : ℤ := ((∑ t ∈ range s, L/(t+1) : ℕ) : ℤ) - ((∑ t ∈ range r, L/(t+1) : ℕ) : ℤ)
    ∃ u v : ℤ, (L:ℤ)*(w-1) = x*u ∧
      (L:ℤ)^2*(w-1) = L*x*D+(x:ℤ)^2*v := by
  let A := fun t : ℕ => (-1:ℤ)^t * (x-1).choose t
  let B := fun t : ℕ => ((x+t).choose t:ℤ)
  obtain ⟨u,v,hu,hv⟩ := expansion (w:=A) (x:=x) (L:=L) (r:=r) (σ:=-1)
    (by simp [A]) (fun t ht => left_step (x:=x) (r:=t) (by omega)) (fun t ht => den t (by omega))
  obtain ⟨w,z,hw,hz⟩ := expansion (w:=B) (x:=x) (L:=L) (r:=s) (σ:=1)
    (by simp [B]) (fun t _ => right_step x t) (fun t ht => den t (by omega))
  dsimp only
  refine ⟨u*B s+w,v+z+u*w,?_,?_⟩
  · change (L:ℤ)*(A r * B s-1) = _
    linear_combination B s*hu + hw
  · change (L:ℤ)^2*(A r * B s-1) = _
    have eq : (L:ℤ)^2*(A r*B s-1) =
        (L:ℤ)^2*(A r-1)+(L:ℤ)^2*(B s-1)+(L*(A r-1))*(L*(B s-1)) := by ring
    rw [eq,hv,hz,hu,hw]
    ring

-- Splitting off one entry retains both neighbouring products, including
-- the empty product if the chosen entry is at an endpoint.
lemma split_slot {n k r s x : ℕ} (hx : x = n+1+r) (hk : k = r+1+s) :
    (n+1).ascFactorial k = x*((n+1).ascFactorial r * (x+1).ascFactorial s) := by
  rw [hk,← Nat.ascFactorial_mul_ascFactorial,Nat.ascFactorial_succ,
    ← hx,show n+1+(r+1) = x+1 by omega]
  ring

lemma normalized_slot {n k r s x K : ℕ} (hx : x = n+1+r) (hk : k = r+1+s)
    (hK : K = r+s) :
    K.choose r * (n+1).ascFactorial k =
      K.factorial * x * ((x-1).choose r * (x+s).choose s) := by
  have f := Nat.choose_mul_factorial_mul_factorial (n:=K) (k:=r) (by omega)
  rw [show K-r = s by omega] at f
  rw [split_slot hx hk,Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_factorial_mul_choose,← f,show x-1 = n+r by omega]
  ring

lemma smaller_without {n m x y r s t u K k : ℕ} (hx : x = n+1+r) (hy : y = m+1+t)
    (hn : k = r+1+s) (hm : k = t+1+u) (hK : K = k-1)
    (hk : 1 < k) (nm : n+k ≤ m) :
    (n+1).ascFactorial r * (x+1).ascFactorial s <
      (m+1).ascFactorial t * (y+1).ascFactorial u := by
  calc
    _ ≤ m^r * m^s :=
      Nat.mul_le_mul ((Nat.ascFactorial_le_pow_add n r).trans (Nat.pow_le_pow_left (by omega) _))
        ((Nat.ascFactorial_le_pow_add x s).trans (Nat.pow_le_pow_left (by omega) _))
    _ = m^K := by rw [← pow_add,show r+s = K by omega]
    _ < (m+1)^K := Nat.pow_lt_pow_left (by omega) (by omega)
    _ = (m+1)^t * (m+1)^u := by rw [← pow_add,show t+u = K by omega]
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_succ_le_ascFactorial (m+1) t)
      ((Nat.pow_le_pow_left (show m+1 ≤ y+1 by omega) _).trans (Nat.pow_succ_le_ascFactorial (y+1) u))

lemma coefficient_lt {n m x y c d q r s t u k a b : ℕ} (hx : x = n+1+r)
    (hy : y = m+1+t) (hn : k = r+1+s) (hm : k = t+1+u)
    (hk : 1 < k) (nm : n+k ≤ m) (hq : 0 < q) (hb : 0 < b)
    (cx : c*q = x) (dy : d*q = y)
    (rel : b*(n+1).ascFactorial k = a*(m+1).ascFactorial k) :
    a*d < b*c := by
  let U := (n+1).ascFactorial r * (x+1).ascFactorial s
  let V := (m+1).ascFactorial t * (y+1).ascFactorial u
  have less : U < V := smaller_without hx hy hn hm rfl hk nm
  have pos : 0 < c := Nat.pos_of_ne_zero (by intro h;rw [h,zero_mul] at cx;omega)
  rw [split_slot hx hn,split_slot hy hm] at rel
  change b*(x*U) = a*(y*V) at rel
  rw [← cx,← dy] at rel
  have e : a*d*V = b*c*U := by
    apply Nat.eq_of_mul_eq_mul_right hq
    calc
      _ = a*(d*q*V) := by ring
      _ = b*(c*q*U) := rel.symm
      _ = _ := by ring
  apply (Nat.mul_lt_mul_right (show 0 < V by omega)).mp
  rw [e]
  exact Nat.mul_lt_mul_of_pos_left less (Nat.mul_pos hb pos)

-- If the constant terms match, the first block's slot must be closer
-- to the middle. The absolute harmonic slope is then strictly smaller.
lemma choose_first_half {r t K : ℕ} (rt : r ≤ t) (ht : t ≤ K/2) :
    K.choose r ≤ K.choose t := by
  induction t with
  | zero => rw [show r = 0 by omega]
  | succ t ih =>
    rcases eq_or_lt_of_le rt with eq|lt
    · rw [eq]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma symmetric_slot {r s K : ℕ} (e : K = r+s) :
    K.choose (min r s) = K.choose r := by
  rcases le_total r s with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    exact (Nat.choose_symm_of_eq_add e).symm

lemma abs_slope (H : ℕ → ℕ) (r s : ℕ) (mono : Monotone H) :
    Int.natAbs ((H s:ℤ)-H r) = H (max r s)-H (min r s) := by
  rcases le_total r s with h|h
  · rw [max_eq_right h,min_eq_left h]
    have := mono h
    omega
  · rw [max_eq_left h,min_eq_right h]
    have := mono h
    omega

lemma slope_ne {K r s t u c d : ℕ} {H : ℕ → ℕ} (hs : K = r+s) (hu : K = t+u)
    (lt : K.choose t < K.choose r) (cd : c < d) (mono : Monotone H)
    (strict : ∀ i j, i < j → j ≤ K → H i < H j) :
    (c:ℤ)*((H s:ℤ)-H r) ≠ (d:ℤ)*((H u:ℤ)-H t) := by
  have near : min t u < min r s := by
    by_contra! no
    apply lt.not_ge
    rw [← symmetric_slot hs,← symmetric_slot hu]
    exact choose_first_half no (by omega)
  have low := strict _ _ near (by omega)
  have high := mono (show max r s ≤ max t u by omega)
  have mag : Int.natAbs ((H s:ℤ)-H r) < Int.natAbs ((H u:ℤ)-H t) := by
    rw [abs_slope H r s mono,abs_slope H t u mono]
    have := mono (show min r s ≤ max r s by omega)
    omega
  intro eq
  have bad := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at bad
  exact (lt_of_le_of_lt (Nat.mul_le_mul_right _ cd.le)
    (Nat.mul_lt_mul_of_pos_left mag (by omega : 0 < d))).ne bad

lemma harmonic_control {L K : ℕ} (hp : 0 < L) (dv : ∀ t < K, t+1 ∣ L) :
    let H := fun v => ∑ t ∈ range v, L/(t+1)
    Monotone H ∧ (∀ i j, i < j → j ≤ K → H i < H j) ∧ ∀ i ≤ K, H i ≤ K*L := by
  let H := fun v => ∑ t ∈ range v, L/(t+1)
  have inc : Monotone H := by
    intro i j ij
    exact sum_le_sum_of_subset_of_nonneg (range_mono ij) (fun _ _ _ => Nat.zero_le _)
  refine ⟨inc,?_,?_⟩
  · intro i j ij jk
    apply lt_of_lt_of_le _ (inc (show i+1 ≤ j from ij))
    change H i < H (i+1)
    have pos := Nat.div_pos (Nat.le_of_dvd hp (dv i (by omega))) (by omega)
    unfold H
    rw [sum_range_succ]
    exact Nat.lt_add_of_pos_right pos
  · intro i hi
    calc
      _ ≤ ∑ _ ∈ range i, L := sum_le_sum fun t _ => Nat.div_le_self _ _
      _ = i*L := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hi

-- If the signed leading residues disagree, q divides their difference.
-- If they agree, q instead divides the (nonzero) slope difference.
lemma extract_congruences {q L c d A B W Z D E : ℤ}
    (hq : q ≠ 0) (eq : A*W = B*Z)
    (h : ∃ u v : ℤ, L*(W-1) = c*q*u ∧ L^2*(W-1) = L*(c*q)*D+(c*q)^2*v)
    (h' : ∃ u v : ℤ, L*(Z-1) = d*q*u ∧ L^2*(Z-1) = L*(d*q)*E+(d*q)^2*v) :
    q ∣ L*(A-B) ∧ (A = B → q ∣ L*A*(c*D-d*E)) := by
  obtain ⟨u,v,hu,hv⟩ := h
  obtain ⟨w,z,hw,hz⟩ := h'
  constructor
  · refine ⟨B*d*w-A*c*u,?_⟩
    linear_combination L*eq - A*hu + B*hw
  · intro eqAB
    subst B
    refine ⟨A*(d^2*z-c^2*v),?_⟩
    apply mul_left_cancel₀ hq
    linear_combination L^2*eq - A*hv + A*hz

lemma weighted_slots {n m x y c d q r s t u k K a b : ℕ} (hx : x = n+1+r)
    (hy : y = m+1+t) (hn : k = r+1+s) (hm : k = t+1+u)
    (hK : K = k-1) (hq : 0 < q) (cx : c*q = x) (dy : d*q = y)
    (rel : b*(n+1).ascFactorial k = a*(m+1).ascFactorial k) :
    b*c*K.choose t * ((x-1).choose r * (x+s).choose s) =
      a*d*K.choose r * ((y-1).choose t * (y+u).choose u) := by
  have eq : b*K.choose t*(K.choose r*(n+1).ascFactorial k) =
      a*K.choose r*(K.choose t*(m+1).ascFactorial k) := by
    calc
      _ = K.choose t*K.choose r*(b*(n+1).ascFactorial k) := by ring
      _ = _ := by rw [rel];ring
  rw [normalized_slot hx hn (show K = r+s by omega),
      normalized_slot hy hm (show K = t+u by omega)] at eq
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos K) hq)
  rw [← cx,← dy] at eq ⊢
  linear_combination eq

lemma unsign (r X Y Z : ℕ) :
    (-1:ℤ)^r * X * ((-1:ℤ)^r * Y * Z) = ((X*(Y*Z):ℕ):ℤ) := by
  have h : (-1:ℤ)^r * (-1:ℤ)^r = 1 := by rw [← mul_pow];norm_num
  push_cast
  linear_combination (X:ℤ)*Y*Z*h

lemma signed_mass (r X : ℕ) : Int.natAbs ((-1:ℤ)^r * X) = X := by
  norm_num [Int.natAbs_mul,Int.natAbs_pow]

lemma bound_difference {D E : ℤ} {c d K L : ℕ} (cd : c < d)
    (hd : D.natAbs ≤ K*L) (he : E.natAbs ≤ K*L) :
    Int.natAbs ((c:ℤ)*D-d*E) ≤ 2*(K*L)*d := by
  apply le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact (Nat.add_le_add (Nat.mul_le_mul cd.le hd) (Nat.mul_le_mul_left d he)).trans
    (le_of_eq (by ring))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf25f20b2e55c6423f04b4a4203bd65e2b0a55e2/reductions/Erdos677.erdos_677.R1.H4.R2.H1.R2.H3.R1.H3.R1.lean
-- Credit: @KoukiHama
-- For a modulus larger than the length, the corresponding carry in
-- Kummer's formula records precisely one crossing of a multiple.
lemma large_carry {s k q : ℕ} (h : k < q) :
    q ≤ k%q+s%q ↔ s/q < (s+k)/q := by
  rw [Nat.mod_eq_of_lt h]
  change q ≤ k+s%q ↔ s/q+1 ≤ (s+k)/q
  rw [Nat.le_div_iff_mul_le (by omega),add_mul,one_mul]
  have rem := Nat.div_add_mod' s q
  omega

lemma lcm_meta {k : ℕ} (hk : 0 < k) :
    k ∣ lcmInterval 0 k ∧ lcmInterval 0 k ∣ k.factorial ∧ 0 < lcmInterval 0 k := by
  have a : k ∣ lcmInterval 0 k := by
    unfold lcmInterval
    exact dvd_lcm (f:=id) (mem_Ioc.mpr ⟨hk, by omega⟩)
  have b : lcmInterval 0 k ∣ k.factorial := by
    unfold lcmInterval
    refine lcm_dvd fun i hi => ?_
    obtain ⟨pos,hi⟩ := mem_Ioc.mp hi
    exact Nat.dvd_factorial (m:=i) pos (by omega)
  exact ⟨a,b,Nat.pos_of_ne_zero (by intro z; rw [z,zero_dvd_iff] at b; exact k.factorial_ne_zero b)⟩

-- The carry positions in m+k are disjoint from the initial positions
-- removed by the p-part of k. Above k, each carry transfers to n+k.
lemma carry_bound {p n m k : ℕ} (hk : 0 < k) (hp : p.Prime)
    (transfers : ∀ i, m/p^i < (m+k)/p^i → n/p^i < (n+k)/p^i) :
    k.factorization p + ((m+k).choose k).factorization p ≤
      (lcmInterval 0 k).factorization p + ((n+k).choose k).factorization p := by
  let t := max (Nat.log p (m+k)) (Nat.log p (n+k)) + 1
  have mt : Nat.log p (m+k) < t := by omega
  have nt : Nat.log p (n+k) < t := by omega
  let I := Icc 1 (k.factorization p)
  let J := Icc 1 ((lcmInterval 0 k).factorization p)
  let C (s : ℕ) := (Ico 1 t).filter fun i => p^i ≤ k%p^i+s%p^i
  obtain ⟨dv,_,L⟩ := lcm_meta hk
  have dis : Disjoint I (C m) := by
    refine disjoint_left.mpr ?_
    intro i hi hj
    have d := (hp.pow_dvd_iff_le_factorization hk.ne').mpr (mem_Icc.mp hi).2
    have v := (mem_filter.mp hj).2
    rw [Nat.mod_eq_zero_of_dvd d,zero_add] at v
    exact (Nat.mod_lt m (pow_pos hp.pos _)).not_ge v
  have sub : I ∪ C m ⊆ J ∪ C n := by
    intro i hi
    rcases mem_union.mp hi with h|h
    · have b := (Nat.factorization_le_iff_dvd hk.ne' L.ne').mpr dv p
      exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans b⟩)
    · obtain ⟨v,w⟩ := mem_filter.mp h
      by_cases sm : p^i ≤ k
      · have z : p^i ∣ lcmInterval 0 k := by
          unfold lcmInterval
          exact dvd_lcm (f:=id) (mem_Ioc.mpr ⟨pow_pos hp.pos _,by omega⟩)
        have b := (hp.pow_dvd_iff_le_factorization L.ne').mp z
        exact mem_union_left _ (mem_Icc.mpr ⟨(mem_Ico.mp v).1,b⟩)
      · have big : k < p^i := by omega
        exact mem_union_right _ (mem_filter.mpr
          ⟨v,(large_carry big).mpr (transfers i ((large_carry big).mp w))⟩)
  rw [Nat.factorization_choose' hp mt,Nat.factorization_choose' hp nt]
  have h := (card_le_card sub).trans (card_union_le J (C n))
  rw [card_union_of_disjoint dis] at h
  simpa only [I,J,Nat.card_Icc,Nat.add_sub_cancel,C] using h

lemma quotient_cover {m n k : ℕ} (hk : 0 < k)
    (transfers : ∀ p i : ℕ, p.Prime → m/p^i < (m+k)/p^i → n/p^i < (n+k)/p^i) :
    (m+1).ascFactorial k ∣ (lcmInterval 0 k / k) * (n+1).ascFactorial k := by
  obtain ⟨kl,_,lp⟩ := lcm_meta hk
  have cmp : k * (m+k).choose k ∣ lcmInterval 0 k * (n+k).choose k := by
    have cm : 0 < (m+k).choose k := Nat.choose_pos (by omega)
    have cn : 0 < (n+k).choose k := Nat.choose_pos (by omega)
    rw [← Nat.factorization_le_iff_dvd (Nat.mul_pos hk cm).ne' (Nat.mul_pos lp cn).ne',
        Nat.factorization_mul hk.ne' cm.ne',Nat.factorization_mul lp.ne' cn.ne']
    intro p
    rw [Finsupp.add_apply,Finsupp.add_apply]
    by_cases hp : p.Prime
    · exact carry_bound hk hp (fun i => transfers p i hp)
    · simp only [Nat.factorization_eq_zero_of_not_prime _ hp,le_refl]
  have sm : (m+k).choose k ∣ (lcmInterval 0 k / k) * (n+k).choose k := by
    apply Nat.dvd_of_mul_dvd_mul_left hk
    rwa [← mul_assoc,Nat.mul_div_cancel' kl]
  rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.ascFactorial_eq_factorial_mul_choose,
    mul_left_comm (lcmInterval 0 k / k)]
  exact Nat.mul_dvd_mul (dvd_refl _) sm
lemma cross_iff {n k q : ℕ} (hq : 0 < q) :
    n/q < (n+k)/q ↔ ∃ t : ℕ, n < t ∧ t ≤ n+k ∧ q ∣ t := by
  constructor
  · intro h
    refine ⟨(n/q+1)*q,(Nat.div_lt_iff_lt_mul hq).mp (by omega),?_,dvd_mul_left _ _⟩
    exact (Nat.le_div_iff_mul_le hq).mp h
  · rintro ⟨_,lo,hi,j,rfl⟩
    rw [mul_comm] at lo hi
    exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hq).mpr lo) ((Nat.le_div_iff_mul_le hq).mpr hi)

lemma quotient_pair {n m k b : ℕ} (hk : 0 < k) (nm : n+k ≤ m) (bp : 0 < b)
    (l : (m+1).ascFactorial k ∣ b*(n+1).ascFactorial k)
    (r : (n+1).ascFactorial k ∣ b*(m+1).ascFactorial k) :
    ∃ a : ℕ, 0 < a ∧ a < b ∧ a ∣ b^2 ∧
      b*(n+1).ascFactorial k = a*(m+1).ascFactorial k := by
  obtain ⟨a,h⟩ := l
  rw [mul_comm _ a] at h
  have np := Nat.ascFactorial_pos n k
  have mp := Nat.ascFactorial_pos m k
  have less : (n+1).ascFactorial k < (m+1).ascFactorial k :=
    lt_of_le_of_lt (Nat.ascFactorial_le_pow_add _ _)
      (lt_of_lt_of_le (Nat.pow_lt_pow_left (by omega : n+k < m+1) hk.ne')
        (Nat.pow_succ_le_ascFactorial _ _))
  refine ⟨a,?_,?_,?_,h⟩
  · by_contra! z
    have hp := Nat.mul_pos bp np
    rw [show a = 0 by omega,zero_mul] at h
    omega
  · apply (Nat.mul_lt_mul_right mp).mp
    rw [← h]
    exact Nat.mul_lt_mul_of_pos_left less bp
  · apply Nat.dvd_of_mul_dvd_mul_right mp
    rw [← h,pow_two,mul_assoc]
    exact Nat.mul_dvd_mul (dvd_refl _) r

lemma cross_down {n k d q : ℕ} (hd : 0 < d) (hq : 0 < q) (dv : d ∣ q)
    (hit : n/q < (n+k)/q) : n/d < (n+k)/d := by
  obtain ⟨t,l,r,f⟩ := (cross_iff hq).mp hit
  exact (cross_iff hd).mpr ⟨t,l,r,dv.trans f⟩


lemma matched {n m k e : ℕ}
    (nl : n/2^e < (n+k)/2^e) (ml : m/2^e < (m+k)/2^e)
    (nr : n/2^(e+1) = (n+k)/2^(e+1)) (mr : m/2^(e+1) = (m+k)/2^(e+1))
    (miss : ¬ ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n/p^a < (n+k)/p^a ↔ ¬ m/p^a < (m+k)/p^a)) :
    ∀ p a : ℕ, p.Prime → (n/p^a < (n+k)/p^a ↔ m/p^a < (m+k)/p^a) := by
  intro p a hp
  by_cases h : p = 2
  · subst p
    by_cases ae : a ≤ e
    · exact iff_of_true (cross_down (by positivity) (by positivity) (Nat.pow_dvd_pow _ ae) nl)
        (cross_down (by positivity) (by positivity) (Nat.pow_dvd_pow _ ae) ml)
    · have d := Nat.pow_dvd_pow 2 (by omega : e+1 ≤ a)
      refine iff_of_false (fun h => ?_) (fun h => ?_)
      · have := cross_down (by positivity) (by positivity) d h
        omega
      · have := cross_down (by positivity) (by positivity) d h
        omega
  · by_cases q : n/p^a < (n+k)/p^a
    · refine iff_of_true q ?_
      by_contra r
      exact miss ⟨p,a,hp,h,iff_of_true q r⟩
    · refine iff_of_false q ?_
      intro r
      exact miss ⟨p,a,hp,h,iff_of_false q (not_not.mpr r)⟩

lemma lcm_transfer {n m k : ℕ}
    (h : ∀ p i : ℕ, p.Prime → n/p^i < (n+k)/p^i → m/p^i < (m+k)/p^i) :
    lcmInterval n k ∣ lcmInterval m k := by
  unfold lcmInterval
  refine lcm_dvd fun t ht => ?_
  obtain ⟨a,b⟩ := mem_Ioc.mp ht
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p i hp dv
  have pos := pow_pos hp.pos i
  have cross := (cross_iff pos).mpr (show ∃ z, n < z ∧ z ≤ n+k ∧ p^i ∣ z from ⟨t,a,b,dv⟩)
  obtain ⟨z,l,u,d⟩ := (cross_iff pos).mp (h p i hp cross)
  exact d.trans (dvd_lcm (f:=id) (mem_Ioc.mpr ⟨l,u⟩))

lemma centred {s k B c : ℕ} (bp : 0 < B)
    (left : s/B < (s+k)/B) (low : s/(B*2) = c) (high : (s+k)/(B*2) = c) :
    s < (2*c+1)*B ∧ (2*c+1)*B ≤ s+k := by
  rw [← Nat.div_div_eq_div_mul] at low high
  exact ⟨(Nat.div_lt_iff_lt_mul bp).mp (by omega),(Nat.le_div_iff_mul_le bp).mp (by omega)⟩

lemma product_gap {u v k : ℕ} (le : u ≤ v) :
    v^k ≤ u^k + k*(v-u)*v^(k-1) := by
  cases k with
  | zero => simp
  | succ r =>
    simp only [Nat.add_sub_cancel]
    induction r with
    | zero => simp [Nat.add_sub_of_le le]
    | succ r ih =>
      have d : v = u+(v-u) := (Nat.add_sub_of_le le).symm
      have step : v^(r+1+1) = v^(r+1)*u + (v-u)*v^(r+1) := by
        rw [pow_succ v (r+1), mul_comm (v-u), ← mul_add, ← d]
      rw [step]
      calc
        _ ≤ (u^(r+1)+(r+1)*(v-u)*v^r)*u + (v-u)*v^(r+1) :=
          Nat.add_le_add_right (Nat.mul_le_mul_right _ ih) _
        _ ≤ u^(r+1)*u+(r+1)*(v-u)*v^r*v + (v-u)*v^(r+1) := by
          rw [add_mul]
          exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _) _
        _ = _ := by ring

lemma ratio_cap {u v k a b : ℕ} (hk : 0 < k) (hu : 0 < u)
    (uv : u ≤ v) (ab : a < b) (rel : b*u^k ≤ a*v^k) : (b-a)*v ≤ b*k*(v-u) := by
  have h := Nat.mul_le_mul_left b (product_gap (k:=k) uv)
  rw [mul_add] at h
  have high : (b-a)*v^k ≤ b*(k*(v-u)*v^(k-1)) := by
    rw [Nat.sub_mul]
    have := Nat.mul_le_mul_right (v^k) ab.le
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (hu.trans_le uv) (k-1))
  calc
    (b-a)*v*v^(k-1) = (b-a)*v^k := by rw [mul_assoc,← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ _ := high
    _ = _ := by ring

lemma close_product {n x k M : ℕ} (lo : n < x) (hi : x ≤ n+k)
    (top : n+k ≤ M) :
    x^k ≤ (n+1).ascFactorial k + k*k*M^(k-1) ∧
    (n+1).ascFactorial k ≤ x^k + k*k*M^(k-1) := by
  have e := product_gap (k:=k) (show n+1 ≤ n+k by omega)
  have t : k*(n+k-(n+1))*(n+k)^(k-1) ≤ k*k*M^(k-1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left top _)
  have a := Nat.pow_succ_le_ascFactorial (n+1) k
  have b := Nat.ascFactorial_le_pow_add n k
  have l := Nat.pow_le_pow_left (show n+1 ≤ x from lo) k
  have u := Nat.pow_le_pow_left hi k
  omega

lemma separate {A D U V a b W F : ℕ} (rel : b*U = a*V)
    (near₁ : A*W ≤ U+F) (near₂ : V ≤ D*W+F) :
    (b*A-a*D)*W ≤ (a+b)*F := by
  have h := Nat.mul_le_mul_left b near₁
  have j := Nat.mul_le_mul_left a near₂
  rw [mul_add, ← mul_assoc] at h
  rw [mul_add, ← mul_assoc] at j
  rw [Nat.sub_mul,add_mul]
  omega

lemma lcm_s {k : ℕ} : lcmInterval 0 k = Nat.lcmUpto k := by
  unfold lcmInterval Nat.lcmUpto
  have h : Ioc 0 (0+k) = Icc 1 k := by ext x; simp only [mem_Ioc,mem_Icc];omega
  rw [h]

-- In a congruence modulo p^e, a factor T dividing the r-th power
-- of the lcm up to k costs at most the r-th power of p^(log_p k).
lemma retain_part {p e T Z k r : ℕ} (hp : p.Prime)
    (fac : T ∣ (Nat.lcmUpto k)^r) (hit : p^e ∣ T*Z) :
    p^e ∣ (p^Nat.log p k)^r*Z := by
  have h : p^e ∣ Nat.gcd (p^e) T * Z := dvd_gcd_mul_of_dvd_mul hit
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_left (p^e) T)
  have f : p^i ∣ (Nat.lcmUpto k)^r := hi ▸ (Nat.gcd_dvd_right _ _).trans fac
  have le := (hp.pow_dvd_iff_le_factorization (pow_ne_zero r (Nat.lcmUpto_ne_zero k))).mp f
  rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,Nat.factorization_lcmUpto k hp] at le
  rw [hi] at h
  rw [← pow_mul,mul_comm (Nat.log p k)]
  exact h.trans (Nat.mul_dvd_mul (Nat.pow_dvd_pow _ le) (dvd_refl _))

lemma retain_one {p e T Z k : ℕ} (hp : p.Prime)
    (fac : T ∣ Nat.lcmUpto k) (hit : p^e ∣ T*Z) :
    p^e ∣ p^Nat.log p k * Z := by
  simpa only [pow_one] using retain_part (k:=k) (r:=1) hp (by simpa using fac) hit

lemma lcm_mono {K k : ℕ} (le : K ≤ k) : lcmInterval 0 K ∣ Nat.lcmUpto k := by
  rw [lcm_s]
  unfold Nat.lcmUpto
  refine lcm_dvd fun i hi => dvd_lcm (f:=id) ?_
  exact mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans le⟩

lemma regular_part {p e L k U d : ℕ} {A B : ℤ} (hp : p.Prime)
    (lf : L ∣ Nat.lcmUpto k) (aa : A.natAbs ≤ U*d) (bb : B.natAbs ≤ U*d)
    (ne : A ≠ B) (dv : ((p^e:ℕ):ℤ) ∣ (L:ℤ)*(A-B)) :
    p^e ≤ 2*p^Nat.log p k*U*d := by
  have h := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast] at h
  have pos : 0 < Int.natAbs (A-B) := by omega
  have got := retain_one hp lf h
  apply le_trans (Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos _) pos) got)
  calc
    _ ≤ p^Nat.log p k*(U*d+U*d) :=
      Nat.mul_le_mul_left _ ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add aa bb))
    _ = _ := by ring

lemma singular_part {p e L k K c d b T : ℕ} {A D E : ℤ}
    (hp : p.Prime) (cop : p.Coprime c)
    (lf : L ∣ Nat.lcmUpto k) (bf : b ∣ Nat.lcmUpto k) (tf : T ∣ Nat.lcmUpto k)
    (absA : A.natAbs = b*c*T) (cd : c < d)
    (hd : D.natAbs ≤ K*L) (he : E.natAbs ≤ K*L)
    (ne : (c:ℤ)*D ≠ (d:ℤ)*E)
    (dv : ((p^e:ℕ):ℤ) ∣ (L:ℤ)*A*(c*D-d*E)) :
    p^e ≤ 2*p^Nat.log p k*((p^Nat.log p k)^2*(K*L))*d := by
  let S := Int.natAbs ((c:ℤ)*D-d*E)
  have h := Int.natAbs_dvd_natAbs.mpr dv
  rw [Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,absA] at h
  have v : p^e ∣ (L*b*T)*S := by
    apply (cop.pow_left e).dvd_of_dvd_mul_left
    rw [show c*(L*b*T*S) = L*(b*c*T)*S by ring]
    exact h
  have f : L*b*T ∣ (Nat.lcmUpto k)^3 := by
    rw [pow_succ,pow_two]
    exact Nat.mul_dvd_mul (Nat.mul_dvd_mul lf bf) tf
  have pos : 0 < S := by unfold S;omega
  have got := retain_part hp f v
  apply le_trans (Nat.le_of_dvd (Nat.mul_pos (pow_pos (pow_pos hp.pos _) 3) pos) got)
  calc
    _ ≤ (p^Nat.log p k)^3 * (2*(K*L)*d) :=
      Nat.mul_le_mul_left _ (bound_difference cd hd he)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
lemma primary_bound {n m x y c d p i r s t u k K a b L : ℕ}
    (hx : x = n+1+r) (hy : y = m+1+t) (hn : k = r+1+s) (hm : k = t+1+u)
    (hK : K = k-1) (hk : 1 < k) (nm : n+k ≤ m)
    (hp : p.Prime) (cx : c*p^i = x) (dy : d*p^i = y) (cop : p.Coprime c)
    (lf : L ∣ Nat.lcmUpto k) (bf : b ∣ Nat.lcmUpto k)
    (ab : a < b) (lp : 0 < L) (den : ∀ z < K, z+1 ∣ L)
    (rel : b*(n+1).ascFactorial k = a*(m+1).ascFactorial k) :
    let U := b*K.choose (K/2)
    let R := p^Nat.log p k
    p^i ≤ 2*R*max U (R^2*(K*L))*d := by
  let q := p^i
  have hq : 0 < q := pow_pos hp.pos _
  change c*q = x at cx
  change d*q = y at dy
  let U := b*K.choose (K/2)
  let R := p^Nat.log p k
  let H := fun j => ∑ z ∈ range j, L/(z+1)
  let D : ℤ := (H s:ℤ)-H r
  let E : ℤ := (H u:ℤ)-H t
  let A : ℤ := (-1:ℤ)^r * ((b*c*K.choose t:ℕ):ℤ)
  let B : ℤ := (-1:ℤ)^t * ((a*d*K.choose r:ℕ):ℤ)
  let W : ℤ := (-1:ℤ)^r * (x-1).choose r * (x+s).choose s
  let Z : ℤ := (-1:ℤ)^t * (y-1).choose t * (y+u).choose u
  have eq : A*W = B*Z := by
    unfold A W B Z
    rw [unsign,unsign,weighted_slots hx hy hn hm hK hq cx dy rel]
  have left : ∃ v w : ℤ, (L:ℤ)*(W-1) = c*(q:ℤ)*v ∧
      (L:ℤ)^2*(W-1) = L*((c:ℤ)*q)*D+((c:ℤ)*q)^2*w := by
    rw [← Nat.cast_mul,cx]
    exact slot_expansion (by omega : r < x) (s:=s) (fun z hz => den z (by omega))
  have right : ∃ v w : ℤ, (L:ℤ)*(Z-1) = d*(q:ℤ)*v ∧
      (L:ℤ)^2*(Z-1) = L*((d:ℤ)*q)*E+((d:ℤ)*q)^2*w := by
    rw [← Nat.cast_mul,dy]
    exact slot_expansion (by omega : t < y) (s:=u) (fun z hz => den z (by omega))
  obtain ⟨reg,exc⟩ := extract_congruences (by omega : (q:ℤ) ≠ 0) eq left right
  have cd : c < d := (Nat.mul_lt_mul_right hq).mp (by omega)
  have absA : A.natAbs = b*c*K.choose t := signed_mass _ _
  have absB : B.natAbs = a*d*K.choose r := signed_mass _ _
  have At : b*K.choose t ≤ U := Nat.mul_le_mul_left _ (Nat.choose_le_middle _ _)
  have am : A.natAbs ≤ U*d := by
    rw [absA,mul_right_comm]
    exact Nat.mul_le_mul At cd.le
  have bm : B.natAbs ≤ U*d := by
    rw [absB,mul_right_comm]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ab.le (Nat.choose_le_middle _ _))
  by_cases e : A = B
  · have cc := coefficient_lt hx hy hn hm hk nm hq (by omega : 0 < b) cx dy rel
    have tp : 0 < K.choose t := Nat.choose_pos (by omega)
    have eqm := absA.symm.trans ((congrArg Int.natAbs e).trans absB)
    have lt : K.choose t < K.choose r := by
      by_contra! no
      exact (lt_of_le_of_lt (Nat.mul_le_mul_left _ no)
        (Nat.mul_lt_mul_of_pos_right cc tp)).ne eqm.symm
    obtain ⟨mono,strict,bd⟩ := harmonic_control lp den
    have dif : (c:ℤ)*D ≠ (d:ℤ)*E :=
      slope_ne (H:=H) (by omega : K = r+s) (by omega : K = t+u) lt cd mono strict
    have norm : ∀ i j, i ≤ K → j ≤ K → Int.natAbs ((H i:ℤ)-H j) ≤ K*L := by
      intro i j hi hj
      have v : H i ≤ K*L := bd i hi
      have w : H j ≤ K*L := bd j hj
      omega
    have tf : K.choose t ∣ Nat.lcmUpto k := by
      apply dvd_trans (Chebyshev.choose_dvd_lcmUpto (by omega : t ≤ K))
      rw [← lcm_s]
      exact lcm_mono (by omega)
    have res := singular_part (e:=i) hp cop lf bf tf absA cd
      (norm s r (by omega) (by omega)) (norm u t (by omega) (by omega)) dif (exc e)
    exact res.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _)))
  · have res := regular_part (e:=i) hp lf am bm e reg
    exact res.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _)))

lemma edges {s k t B : ℕ} (pos : 0 < B) (lo : s/(B*2) = t)
    (hi : (s+k)/(B*2) = t) :
    (2*t+1-1)*B ≤ s ∧ s+k < (2*t+1+1)*B := by
  have left := (Nat.le_div_iff_mul_le (by omega : 0 < B*2)).mp lo.ge
  have right := (Nat.div_lt_iff_lt_mul (by omega : 0 < B*2)).mp
    (show (s+k)/(B*2) < t+1 by omega)
  rw [Nat.add_sub_cancel,show 2*t*B = t*(B*2) by ring,
    show (2*t+1+1)*B = (t+1)*(B*2) by ring]
  exact ⟨left,right⟩

lemma endpoints {n m k c d a b B : ℕ} (hk : 0 < k) (pos : 0 < B)
    (ap : 0 < a) (bp : 0 < b)
    (left : (c-1)*B ≤ n) (hi : n+k < (c+1)*B)
    (lo : (d-1)*B ≤ m) (right : m+k < (d+1)*B)
    (rel : b * (n+1).ascFactorial k = a * (m+1).ascFactorial k) :
    a*(d-1)^k < b*(c+1)^k ∧ b*(c-1)^k < a*(d+1)^k := by
  have lo : (d-1)*B < m+1 := by omega
  have left : (c-1)*B < n+1 := by omega
  constructor
  · apply (Nat.mul_lt_mul_right (show 0 < B^k by exact pow_pos (by omega) _)).mp
    rw [mul_assoc,mul_assoc b,← mul_pow,← mul_pow]
    calc
      _ < a*(m+1)^k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lo hk.ne') ap
      _ ≤ a*(m+1).ascFactorial k := Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _)
      _ = _ := rel.symm
      _ ≤ b*(n+k)^k := Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hi hk.ne') bp
  · apply (Nat.mul_lt_mul_right (show 0 < B^k by exact pow_pos (by omega) _)).mp
    rw [mul_assoc,mul_assoc a,← mul_pow,← mul_pow]
    calc
      _ < b*(n+1)^k := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left left hk.ne') bp
      _ ≤ b*(n+1).ascFactorial k := Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _)
      _ = _ := rel
      _ ≤ a*(m+k)^k := Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
      _ < _ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left right hk.ne') ap

lemma cell_index {n m k c d a b B j : ℕ} (hk : 0 < k) (pos : 0 < B)
    (left : (c-1)*B ≤ n) (right : m+k < (d+1)*B)
    (um : d*B ≤ m+k) (dj : d = c+2*j) (nm : n+k ≤ m) (ab : a < b)
    (rel : b * (n+1).ascFactorial k = a * (m+1).ascFactorial k) :
    (b-a)*d ≤ (2*j+2)*b*k := by
  have est : b*(n+1)^k ≤ a*(m+k)^k := by
    calc
      _ ≤ b*(n+1).ascFactorial k := Nat.mul_le_mul_left _ (Nat.pow_succ_le_ascFactorial _ _)
      _ = _ := rel
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.ascFactorial_le_pow_add _ _)
  have cap := ratio_cap hk (by omega) (by omega) ab est
  have gap : m+k-(n+1) ≤ (2*j+2)*B := by
    have l : (d+1)*B ≤ ((c-1)+(2*j+2))*B := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul (c-1) (2*j+2)] at l
    omega
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (b-a)*(d*B) := mul_assoc _ _ _
    _ ≤ (b-a)*(m+k) := Nat.mul_le_mul_left _ um
    _ ≤ _ := cap
    _ ≤ b*k*((2*j+2)*B) := Nat.mul_le_mul_left _ gap
    _ = _ := by ring

lemma cell_precision {n m c d k a b B : ℕ} (hk : 0 < k) (pos : 0 < B)
    (ln : n < c*B) (un : c*B ≤ n+k)
    (lm : m < d*B) (um : d*B ≤ m+k)
    (top : m+k < (d+1)*B) (nm : n+k ≤ m)
    (rel : b * (n+1).ascFactorial k = a * (m+1).ascFactorial k) :
    Nat.dist (b*c^k) (a*d^k)*B ≤ (a+b)*(k*k)*(d+1)^(k-1) := by
  have h := close_product ln un (show n+k ≤ (d+1)*B by omega)
  have j := close_product lm um top.le
  rw [mul_pow] at h j
  have bnd : Nat.dist (b*c^k) (a*d^k)*B^k ≤ (a+b)*(k*k*((d+1)*B)^(k-1)) := by
    rcases le_total (b*c^k) (a*d^k) with le|le
    · rw [Nat.dist_eq_sub_of_le le,add_comm a b]
      exact separate rel.symm j.1 h.2
    · rw [Nat.dist_eq_sub_of_le_right le]
      exact separate rel h.1 j.2
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pos (k-1))
  calc
    _ = Nat.dist (b*c^k) (a*d^k)*B^k := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
    _ ≤ _ := bnd
    _ = _ := by rw [mul_pow]; ring

lemma peak_bound {n m k p c d e a : ℕ} (hk : 1 < k) (nm : n+k ≤ m)
    (hp : p.Prime) (cop : p.Coprime c)
    (ln : n < c*p^e) (un : c*p^e ≤ n+k) (lm : m < d*p^e) (um : d*p^e ≤ m+k)
    (ab : a < lcmInterval 0 k/k)
    (rel : (lcmInterval 0 k/k)*(n+1).ascFactorial k = a*(m+1).ascFactorial k) :
    let K := k-1
    let L := lcmInterval 0 K
    let R := p^Nat.log p k
    let U := (lcmInterval 0 k/k)*K.choose (K/2)
    p^e ≤ 2*R*max U (R^2*(K*L))*d := by
  let x := c*p^e
  let y := d*p^e
  have kl : lcmInterval 0 k / k ∣ Nat.lcmUpto k :=
    (Nat.div_dvd_of_dvd (lcm_meta (by omega : 0 < k)).1).trans (lcm_mono le_rfl)
  refine primary_bound (x:=x) (y:=y) (r:=x-(n+1)) (s:=n+k-x) (t:=y-(m+1)) (u:=m+k-y)
    (by omega) (by omega) (by omega) (by omega) rfl hk nm hp rfl rfl cop
    (lcm_mono (Nat.sub_le _ _)) kl ab (lcm_meta (by omega : 0 < k-1)).2.2 ?_ rel
  intro z hz
  exact dvd_lcm (f:=id) (mem_Ioc.mpr ⟨by omega,by omega⟩)

lemma slot_mem {s c k B : ℕ} (hc : 1 ≤ c)
    (lo : (c-1)*B ≤ s) (start : s < c*B) (stop : c*B ≤ s+k) (hi : s+k < (c+1)*B) :
    lcmInterval s k ∈ ((Icc (max 1 (k+1-B)) (min k B)).image fun i => lcmInterval (c*B-i) k) := by
  rw [Nat.sub_mul,one_mul] at lo
  rw [add_mul,one_mul] at hi
  have : B ≤ c*B := by simpa only [one_mul] using Nat.mul_le_mul_right B hc
  exact mem_image.mpr ⟨c*B-s,mem_Icc.mpr ⟨by omega,by omega⟩,by
    rw [show c*B-(c*B-s) = s by omega]⟩

lemma all_data {n m k e c d j : ℕ} (hk : 5 ≤ k) (nm : n+k ≤ m)
    (odd : Odd c) (dj : d = c+2*j)
    (ln : n < c*2^e) (un : c*2^e ≤ n+k) (lm : m < d*2^e) (um : d*2^e ≤ m+k)
    (l₁ : (c-1)*2^e ≤ n) (r₁ : n+k < (c+1)*2^e)
    (l₂ : (d-1)*2^e ≤ m) (r₂ : m+k < (d+1)*2^e)
    (both : ∀ p a : ℕ, p.Prime → (n/p^a < (n+k)/p^a ↔ m/p^a < (m+k)/p^a)) :
    let K := k-1
    let b := lcmInterval 0 k/k
    let R := 2^Nat.log 2 k
    let U := b*K.choose (K/2)
    let M := 2*R*max U (R^2*(K*lcmInterval 0 K))
    ∃ a ∈ (b^2).divisors, a < b ∧
      c ∈ Icc 1 ((2*j+2)*b*k/(b-a)-2*j) ∧
      a*(d-1)^k < b*(c+1)^k ∧ b*(c-1)^k < a*(d+1)^k ∧
      e ≤ Nat.log 2 (M*d) ∧
      Nat.dist (b*c^k) (a*d^k)*2^e ≤ (a+b)*(k*k)*(d+1)^K ∧
      lcmInterval n k = lcmInterval m k := by
  let b := lcmInterval 0 k/k
  have kp : 0 < k := by omega
  have Bp : 0 < (2:ℕ)^e := by positivity
  have bp : 0 < b := Nat.div_pos (Nat.le_of_dvd (lcm_meta kp).2.2 (lcm_meta kp).1) kp
  obtain ⟨a,ap,ab,dv,rel⟩ := quotient_pair kp nm bp
    (quotient_cover kp (fun p i hp => (both p i hp).mpr))
    (quotient_cover kp (fun p i hp => (both p i hp).mp))
  have bound := cell_index kp Bp l₁ r₂ um dj nm ab rel
  have cap : d ≤ (2*j+2)*b*k/(b-a) := (Nat.le_div_iff_mul_le (by omega)).mpr
    (by rw [mul_comm];exact bound)
  have small := peak_bound (by omega) nm Nat.prime_two (Nat.coprime_two_left.mpr odd)
    ln un lm um ab rel
  obtain ⟨low,high⟩ := endpoints kp Bp ap bp l₁ r₁ l₂ r₂ rel
  have cp : 1 ≤ c := by obtain ⟨t,ct⟩ := odd;omega
  exact ⟨a,Nat.mem_divisors.mpr ⟨dv,by positivity⟩,ab,mem_Icc.mpr ⟨cp,Nat.le_sub_of_add_le (dj ▸ cap)⟩,low,high,
    Nat.le_log_of_pow_le (by decide) small,cell_precision kp Bp ln un lm um r₂ nm rel,
    Nat.dvd_antisymm (lcm_transfer fun p i hp => (both p i hp).mp)
      (lcm_transfer fun p i hp => (both p i hp).mpr)⟩

/-- The block length reaches the peak power of two. -/
def H1 : Prop :=
  ∀ k : ℕ, 8 ≤ k → ∀ j : ℕ, 3 ≤ j →
    let K := k-1
    let b := lcmInterval 0 k/k
    let B := 2^Nat.log 2 k
    ∀ a ∈ (b^2).divisors, a < b →
    ∀ c ∈ Icc 1 ((2*j+2)*b*k/(b-a)-2*j), Odd c →
    let d := c+2*j
    a*(d-1)^k < b*(c+1)^k → b*(c-1)^k < a*(d+1)^k →
    Nat.dist (b*c^k) (a*d^k)*B ≤ (a+b)*(k*k)*(d+1)^K →
    Disjoint ((Icc (k+1-B) B).image fun i => lcmInterval (c*B-i) k)
      ((Icc (k+1-B) B).image fun i => lcmInterval (d*B-i) k)

/-- The peak power exceeds the block length. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∀ j : ℕ, 3 ≤ j →
    let K := k-1
    let b := lcmInterval 0 k/k
    let R := 2^Nat.log 2 k
    let U := b*K.choose (K/2)
    let M := 2*R*max U (R^2*(K*lcmInterval 0 K))
    ∀ a ∈ (b^2).divisors, a < b →
    ∀ c ∈ Icc 1 ((2*j+2)*b*k/(b-a)-2*j), Odd c →
    let d := c+2*j
    a*(d-1)^k < b*(c+1)^k → b*(c-1)^k < a*(d+1)^k →
    ∀ e ∈ Icc (Nat.log 2 k+1) (Nat.log 2 (M*d)),
    let B := 2^e
    Nat.dist (b*c^k) (a*d^k)*B ≤ (a+b)*(k*k)*(d+1)^K →
    Disjoint ((Icc 1 k).image fun i => lcmInterval (c*B-i) k)
      ((Icc 1 k).image fun i => lcmInterval (d*B-i) k)

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1.H4 := by
  intro wide short n m k e hk he gap hk' nl ml nr dist mr _
  by_contra miss
  have both := matched nl ml nr mr.symm miss
  have nm : n+k ≤ m := by omega
  rw [pow_succ] at nr dist mr
  let r := n/(2^e*2)
  let t := m/(2^e*2)
  let j := t-r
  let c := 2*r+1
  let d := 2*t+1
  have dj : d = c+2*j := by omega
  have hj : 3 ≤ j := by omega
  have odd : Odd c := ⟨r,rfl⟩
  have pos : 0 < (2:ℕ)^e := by positivity
  obtain ⟨ln,un⟩ := centred (c:=r) pos nl rfl nr.symm
  obtain ⟨lm,um⟩ := centred (c:=t) pos ml rfl mr
  obtain ⟨l₁,r₁⟩ := edges (t:=r) (s:=n) (k:=k) pos rfl nr.symm
  obtain ⟨l₂,r₂⟩ := edges (t:=t) (s:=m) (k:=k) pos rfl mr
  obtain ⟨a,ad,ab,idx,lo,hi,top,bnd,eq⟩ :=
    all_data hk nm odd dj ln un lm um l₁ r₁ l₂ r₂ both
  have left := slot_mem (c:=c) (by omega) l₁ ln un r₁
  have right := slot_mem (c:=d) (by omega) l₂ lm um r₂
  rw [eq] at left
  rw [dj] at right lo hi top bnd
  by_cases broad : 2^e ≤ k
  · have big : 8 ≤ k := (show 2^3 ≤ 2^e from Nat.pow_le_pow_right (by decide) he).trans broad
    have lg : Nat.log 2 k = e := Nat.log_eq_of_pow_le_of_lt_pow broad hk'
    rw [max_eq_right (by omega : 1 ≤ k+1-2^e),min_eq_right broad] at left right
    have dis := wide k big j hj a ad ab c idx odd lo hi
    rw [lg] at dis
    exact disjoint_left.mp (dis bnd) left right
  · have lt : k < 2^e := by omega
    have low : Nat.log 2 k+1 ≤ e := by
      by_contra! bad
      have l := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : e ≤ Nat.log 2 k)
      exact lt.not_ge (l.trans (Nat.pow_log_le_self _ (by omega)))
    rw [max_eq_left (by omega : k+1-2^e ≤ 1),min_eq_left lt.le] at left right
    exact disjoint_left.mp (short k hk j hj a ad ab c idx odd lo hi e
      (mem_Icc.mpr ⟨low,top⟩) bnd) left right

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H4_R1
