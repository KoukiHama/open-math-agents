import OMAReductions.R_Erdos677_erdos_677_R2_H2_R2_H2_R1

-- Reduction Erdos677.erdos_677.R2.H2.R2.H2.R1.H4.R1 of step Erdos677.erdos_677.R2.H2.R2.H2.R1.H4
-- Credit: @KoukiHama

/-
Square-root bounds for all common divisors, with a sharper bound
for their part supported on primes above the length.

For any two disjoint blocks with equal lcm and k ≥ 2, choose entries
x = c*q and y = d*q, where q = gcd(x,y). Write K = k-1, b = lcm(1..k)/k,
L = lcm(1..K), U = b*2^K and V = 2*K*(U*L)^2. Then
    q^2 ≤ V*y,   and   q^2 ≤ 2*U*L*y unless y ≤ V*U^2.
Moreover w*q ≤ 2*max(U,K*L)*y whenever w divides q and is coprime to k!.
In particular (p^e)^2 ≤ 2*max(U,K*L)*y for each p^e dividing y with p > k.

Kummer gives b*P(n) = a*P(m), 0 < a < b and a dividing b^2, for
P(n) = (n+1)...(n+k). Removing x and y from their products leaves
binomial coefficients. We compute the constant and linear terms modulo
q^2 over the integers, clearing denominators without any inverses.
If the constant residues agree as integers, the first slot is closer
to the middle. The signed harmonic slopes then cannot agree. This
bounds q also in the exceptional case.

The remaining tests use the matrix of pairwise gcds. Equality requires
every row and column lcm to recover the corresponding entry. One test
has a bounded range for every k. The other requires only the tighter
bounds. Both tests are open.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1

open Finset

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

lemma dvd_size {q : ℕ} {a : ℤ} (h : (q:ℤ) ∣ a) (ne : a ≠ 0) :
    q ≤ a.natAbs := by
  have div := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_natCast] at div
  exact Nat.le_of_dvd (by omega) div

lemma regular_bound {q L U d : ℕ} {A B : ℤ} (hL : 0 < L)
    (aa : A.natAbs ≤ U*d) (bb : B.natAbs ≤ U*d)
    (ne : A ≠ B) (dv : (q:ℤ) ∣ L*(A-B)) : q ≤ 2*U*L*d := by
  apply le_trans (dvd_size dv (mul_ne_zero (by omega) (sub_ne_zero.mpr ne)))
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  calc
    _ ≤ L*(U*d+U*d) := Nat.mul_le_mul_left _ ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add aa bb))
    _ = _ := by ring

lemma exceptional_bound {q L U K c d : ℕ} {A D E : ℤ} (hL : 0 < L)
    (aa : A.natAbs ≤ U*d) (nz : A ≠ 0) (cd : c < d) (du : d ≤ U)
    (hD : D.natAbs ≤ K*L) (hE : E.natAbs ≤ K*L) (ne : (c:ℤ)*D ≠ (d:ℤ)*E)
    (dv : (q:ℤ) ∣ (L:ℤ)*A*(c*D-d*E)) : q ≤ 2*K*(U*L)^2*d := by
  have pos : (L:ℤ)*A*(c*D-d*E) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by omega) nz) (sub_ne_zero.mpr ne)
  apply le_trans (dvd_size dv pos)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
  have h : Int.natAbs ((c:ℤ)*D-d*E) ≤ d*(K*L)+d*(K*L) := by
    apply le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul cd.le hD) (Nat.mul_le_mul_left _ hE)
  calc
    _ ≤ L*(U*U)*(d*(K*L)+d*(K*L)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (aa.trans (Nat.mul_le_mul_left _ du))) h
    _ = _ := by ring

-- A divisor coprime to k! saves a full lcm factor. In the exceptional
-- case both reduced cofactors are supported on primes at most k.
lemma small_choose {r K k : ℕ} (hr : r ≤ K) (hk : K ≤ k) :
    K.choose r ∣ k.factorial := by
  apply dvd_trans _ (Nat.factorial_dvd_factorial hk)
  rw [← Nat.choose_mul_factorial_mul_factorial hr]
  exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _

lemma small_weight {a b c d R T k w : ℕ}
    (ba : a ∣ b^2) (bf : b ∣ k.factorial) (rf : R ∣ k.factorial)
    (tf : T ∣ k.factorial) (cop : c.Coprime d) (rough : w.Coprime k.factorial)
    (eq : b*c*T = a*d*R) : w.Coprime (b*c*T) := by
  have wb := rough.of_dvd_right bf
  have wa := (wb.pow_right 2).of_dvd_right ba
  have cdiv : c ∣ a*R*d := by
    rw [mul_right_comm,← eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have wc := (wa.mul_right (rough.of_dvd_right rf)).of_dvd_right (cop.dvd_of_dvd_mul_right cdiv)
  exact (wb.mul_right wc).mul_right (rough.of_dvd_right tf)

lemma cancel_small {w q : ℕ} {T Z : ℤ} (h : (q:ℤ) ∣ T*Z)
    (wq : w ∣ q) (cop : w.Coprime T.natAbs) (ne : Z ≠ 0) : w ≤ Z.natAbs := by
  have dv := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_mul,Int.natAbs_natCast] at dv
  exact Nat.le_of_dvd (by omega) (cop.dvd_of_dvd_mul_left (wq.trans dv))

lemma bound_difference {D E : ℤ} {c d K L : ℕ} (cd : c < d)
    (hd : D.natAbs ≤ K*L) (he : E.natAbs ≤ K*L) :
    Int.natAbs ((c:ℤ)*D-d*E) ≤ 2*(K*L)*d := by
  apply le_trans (Int.natAbs_sub_le _ _)
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  exact (Nat.add_le_add (Nat.mul_le_mul cd.le hd) (Nat.mul_le_mul_left d he)).trans
    (le_of_eq (by ring))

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

lemma degeneracy {a b c d R T : ℕ} (ab : a < b)
    (cop : c.Coprime d) (cc : a*d < b*c) (tp : 0 < T)
    (eq : b*c*T = a*d*R) : T < R ∧ d ≤ b*T := by
  have dv : d ∣ b*T*c := by
    rw [mul_right_comm,eq]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  constructor
  · by_contra! no
    exact (lt_of_le_of_lt (Nat.mul_le_mul_left _ no)
      (Nat.mul_lt_mul_of_pos_right cc tp)).ne eq.symm
  · exact Nat.le_of_dvd (Nat.mul_pos (by omega) tp) (cop.symm.dvd_of_dvd_mul_right dv)

set_option maxHeartbeats 900000 in
lemma cofactor_bound {n m x y c d q r s t u k K a b L : ℕ}
    (hx : x = n+1+r) (hy : y = m+1+t) (hn : k = r+1+s) (hm : k = t+1+u)
    (hK : K = k-1) (hk : 1 < k) (nm : n+k ≤ m)
    (hq : 0 < q) (cx : c*q = x) (dy : d*q = y) (cop : c.Coprime d)
    (ab : a < b) (ba : a ∣ b^2) (bf : b ∣ k.factorial) (lf : L ∣ k.factorial)
    (lp : 0 < L) (den : ∀ z < K, z+1 ∣ L)
    (rel : b*(n+1).ascFactorial k = a*(m+1).ascFactorial k) :
    let U := b*2^K
    (q ≤ 2*U*L*d ∨ (d ≤ U ∧ q ≤ 2*K*(U*L)^2*d)) ∧
      ∀ w : ℕ, w ∣ q → w.Coprime k.factorial → w ≤ 2*max U (K*L)*d := by
  let U := b*2^K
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
  have At : b*K.choose t ≤ U := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  have am : A.natAbs ≤ U*d := by
    rw [absA,mul_right_comm]
    exact Nat.mul_le_mul At cd.le
  have bm : B.natAbs ≤ U*d := by
    rw [absB,mul_right_comm]
    exact Nat.mul_le_mul_right d (Nat.mul_le_mul ab.le (Nat.choose_le_two_pow _ _))
  by_cases e : A = B
  · have cc := coefficient_lt hx hy hn hm hk nm hq (by omega : 0 < b) cx dy rel
    have tp : 0 < K.choose t := Nat.choose_pos (by omega)
    obtain ⟨lt,dle⟩ := degeneracy ab cop cc tp (absA.symm.trans ((congrArg Int.natAbs e).trans absB))
    have cap := dle.trans At
    obtain ⟨mono,strict,bd⟩ := harmonic_control lp den
    have dif : (c:ℤ)*D ≠ (d:ℤ)*E :=
      slope_ne (H:=H) (by omega : K = r+s) (by omega : K = t+u) lt cd mono strict
    have norm : ∀ i j, i ≤ K → j ≤ K → Int.natAbs ((H i:ℤ)-H j) ≤ K*L := by
      intro i j hi hj
      have v : H i ≤ K*L := bd i hi
      have w : H j ≤ K*L := bd j hj
      omega
    have nz : A ≠ 0 := by
      have v : 0 < b*c*K.choose t := Nat.mul_pos (by omega) tp
      omega
    have hd : D.natAbs ≤ K*L := norm s r (by omega) (by omega)
    have he : E.natAbs ≤ K*L := norm u t (by omega) (by omega)
    refine ⟨Or.inr ⟨cap,exceptional_bound lp am nz cd cap hd he dif (exc e)⟩,?_⟩
    intro w wq rough
    have wa : w.Coprime (Int.natAbs ((L:ℤ)*A)) := by
      rw [Int.natAbs_mul,Int.natAbs_natCast,absA]
      exact (rough.of_dvd_right lf).mul_right
        (small_weight ba bf (small_choose (by omega) (by omega)) (small_choose (by omega) (by omega))
          cop rough (absA.symm.trans ((congrArg Int.natAbs e).trans absB)))
    apply le_trans (cancel_small (exc e) wq wa (sub_ne_zero.mpr dif))
    exact (bound_difference cd hd he).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_right _ _)))
  · refine ⟨Or.inl (regular_bound lp am bm e reg),?_⟩
    intro w wq rough
    have wl : w.Coprime (Int.natAbs (L:ℤ)) := by
      rw [Int.natAbs_natCast]
      exact rough.of_dvd_right lf
    apply le_trans (cancel_small reg wq wl (sub_ne_zero.mpr e))
    calc
      _ ≤ U*d+U*d := (Int.natAbs_sub_le _ _).trans (Nat.add_le_add am bm)
      _ = 2*U*d := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (le_max_left _ _))

-- This arithmetic statement uses only the ratio of products. It works
-- equally for composite gcds and for common prime powers.
lemma gcd_bounds {n m k a b L : ℕ} (hk : 1 < k) (nm : n+k ≤ m) (ab : a < b)
    (ba : a ∣ b^2) (bf : b ∣ k.factorial) (lf : L ∣ k.factorial)
    (lp : 0 < L) (den : ∀ z < k-1, z+1 ∣ L)
    (rel : b*(n+1).ascFactorial k = a*(m+1).ascFactorial k)
    {x y : ℕ} (hx : x ∈ Ioc n (n+k)) (hy : y ∈ Ioc m (m+k)) :
    let U := b*2^(k-1)
    let V := 2*(k-1)*(U*L)^2
    (∀ w : ℕ, w ∣ x.gcd y → w.Coprime k.factorial → w*x.gcd y ≤ 2*max U ((k-1)*L)*y) ∧
    (x.gcd y)^2 ≤ V*y ∧
      (2*U*L*y < (x.gcd y)^2 → y ≤ V*U^2 ∧ y ≤ U*x.gcd y) := by
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
  obtain ⟨lo',hi'⟩ := mem_Ioc.mp hy
  let q := x.gcd y
  let c := x/q
  let d := y/q
  let U := b*2^(k-1)
  let V := 2*(k-1)*(U*L)^2
  have qpos : 0 < q := Nat.gcd_pos_of_pos_left y (by omega : 0 < x)
  have cx : c*q = x := Nat.div_mul_cancel (Nat.gcd_dvd_left x y)
  have dy : d*q = y := Nat.div_mul_cancel (Nat.gcd_dvd_right x y)
  have lift : ∀ A, q ≤ A*d → q^2 ≤ A*y := by
    intro A l
    rw [pow_two,← dy,← mul_assoc]
    exact Nat.mul_le_mul_right _ l
  have Upos : 0 < U := Nat.mul_pos (by omega) (by positivity)
  have compare : 2*U*L ≤ V := by
    calc
      _ = 2*(U*L) := by ring
      _ ≤ 2*(k-1)*(U*L)^2 :=
        Nat.mul_le_mul (by omega) (by rw [pow_two];exact Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨cases,rough⟩ := cofactor_bound (r:=x-(n+1)) (s:=n+k-x) (t:=y-(m+1)) (u:=m+k-y)
      (by omega : x = n+1+(x-(n+1))) (by omega : y = m+1+(y-(m+1)))
      (by omega) (by omega) rfl hk nm qpos cx dy (Nat.coprime_div_gcd_div_gcd qpos)
      ab ba bf lf lp den rel
  constructor
  · intro w h hw
    change w*q ≤ 2*max U ((k-1)*L)*y
    rw [← dy,← mul_assoc]
    exact Nat.mul_le_mul_right q (rough w h hw)
  rcases cases with reg|⟨small,exc⟩
  · have v := lift (2*U*L) reg
    exact ⟨v.trans (Nat.mul_le_mul_right _ compare),fun bad => False.elim (bad.not_ge v)⟩
  · refine ⟨lift V exc,fun _ => ⟨?_,?_⟩⟩
    · calc
        y = d*q := dy.symm
        _ ≤ d*(V*d) := Nat.mul_le_mul_left _ exc
        _ = V*d^2 := by ring
        _ ≤ V*U^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small _)
    · exact dy.symm.le.trans (Nat.mul_le_mul_right _ small)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/bf25f20b2e55c6423f04b4a4203bd65e2b0a55e2/reductions/Erdos677.erdos_677.R1.H4.R2.H1.R2.H3.R1.H3.R1.lean
-- Credit: @KoukiHama
-- For a modulus larger than the length, the corresponding carry in
-- Kummer's formula records precisely one crossing of a multiple.
private lemma large_carry {s k q : ℕ} (h : k < q) :
    q ≤ k%q+s%q ↔ s/q < (s+k)/q := by
  rw [Nat.mod_eq_of_lt h]
  change q ≤ k+s%q ↔ s/q+1 ≤ (s+k)/q
  rw [Nat.le_div_iff_mul_le (by omega),add_mul,one_mul]
  have rem := Nat.div_add_mod' s q
  omega

private lemma lcm_meta {k : ℕ} (hk : 0 < k) :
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
private lemma carry_bound {p n m k : ℕ} (hk : 0 < k) (hp : p.Prime)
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

private lemma quotient_cover {m n k : ℕ} (hk : 0 < k)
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
private lemma cross_iff {n k q : ℕ} (hq : 0 < q) :
    n/q < (n+k)/q ↔ ∃ t : ℕ, n < t ∧ t ≤ n+k ∧ q ∣ t := by
  constructor
  · intro h
    refine ⟨(n/q+1)*q,(Nat.div_lt_iff_lt_mul hq).mp (by omega),?_,dvd_mul_left _ _⟩
    exact (Nat.le_div_iff_mul_le hq).mp h
  · rintro ⟨_,lo,hi,j,rfl⟩
    rw [mul_comm] at lo hi
    exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul hq).mpr lo) ((Nat.le_div_iff_mul_le hq).mpr hi)

private lemma quotient_pair {n m k b : ℕ} (hk : 0 < k) (nm : n+k ≤ m) (bp : 0 < b)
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

-- Adapted from the prime-power characterization in the LTS wiki.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0c91e7185931c16e49abacae3dcb5d9a59479efd/reductions/Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.lean#L61-L78 (via LTS Wiki)
-- Credit: Ethan Cheung (@Ethan-prog-netizen)
private lemma crossing_iff_dvd {n k p a : ℕ} (hk : 0 < k) (hp : p.Prime) :
    n/p^a < (n+k)/p^a ↔ p^a ∣ lcmInterval n k := by
  have pos := pow_pos hp.pos a
  have nz : ∀ t ∈ Ioc n (n+k), id t ≠ (0:ℕ) := by
    intro t ht
    exact (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp ht).1).ne'
  have non : (Ioc n (n+k)).Nonempty := ⟨n+1,mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  unfold lcmInterval
  constructor
  · intro h
    have le := (Nat.le_div_iff_mul_le pos).mp (show n/p^a+1 ≤ (n+k)/p^a from h)
    have lo := (Nat.div_lt_iff_lt_mul pos).mp (show n/p^a < n/p^a+1 by omega)
    exact (dvd_mul_left _ _).trans (dvd_lcm (f:=id) (mem_Ioc.mpr ⟨lo,le⟩))
  · intro h
    have f := (hp.pow_dvd_iff_le_factorization (lcm_ne_zero_iff.mpr nz)).mp h
    rw [Finset.factorization_lcm nz] at f
    obtain ⟨t,ht,top⟩ := exists_mem_eq_sup (Ioc n (n+k)) non (fun i => i.factorization p)
    change a ≤ (Ioc n (n+k)).sup (fun i => i.factorization p) at f
    rw [top] at f
    obtain ⟨u,hu⟩ := (hp.pow_dvd_iff_le_factorization (show t ≠ 0 from nz t ht)).mpr f
    obtain ⟨l,r⟩ := mem_Ioc.mp ht
    rw [hu,mul_comm] at l r
    exact lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul pos).mpr l) ((Nat.le_div_iff_mul_le pos).mpr r)

lemma prime_entry {n k p e : ℕ} (hk : 0 < k) (hp : p.Prime)
    (dvd : p^e ∣ lcmInterval n k) : ∃ x ∈ Ioc n (n+k), p^e ∣ x := by
  obtain ⟨x,lo,hi,dx⟩ := (cross_iff (pow_pos hp.pos _)).mp ((crossing_iff_dvd hk hp).mpr dvd)
  exact ⟨x,mem_Ioc.mpr ⟨lo,hi⟩,dx⟩

lemma cross_matrix {x n k : ℕ} (hk : 0 < k) (dv : x ∣ lcmInterval n k) :
    (Ioc n (n+k)).lcm (fun y => Nat.gcd y x) = x := by
  apply Nat.dvd_antisymm
  · exact lcm_dvd fun y _ => Nat.gcd_dvd_right _ _
  · refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr ?_
    intro p i hp di
    obtain ⟨y,hy,dy⟩ := prime_entry hk hp (di.trans dv)
    exact dvd_trans (Nat.dvd_gcd dy di) (dvd_lcm (f:=fun y => Nat.gcd y x) hy)

lemma ratios {n m k : ℕ} (hk : 0 < k) (nm : n+k ≤ m) (eq : lcmInterval m k = lcmInterval n k) :
    let b := lcmInterval 0 k / k
    ∃ a : ℕ, 0 < a ∧ a < b ∧ a ∣ b^2 ∧
      b*(n+1).ascFactorial k = a*(m+1).ascFactorial k := by
  have both : ∀ p i : ℕ, p.Prime → (m/p^i < (m+k)/p^i ↔ n/p^i < (n+k)/p^i) := by
    intro p i hp
    rw [crossing_iff_dvd hk hp,crossing_iff_dvd hk hp,eq]
  have bp := Nat.div_pos (Nat.le_of_dvd (lcm_meta hk).2.2 (lcm_meta hk).1) hk
  exact quotient_pair hk nm bp (quotient_cover hk (fun p i hp => (both p i hp).mp))
    (quotient_cover hk (fun p i hp => (both p i hp).mpr))

-- This holds on the entire range k ≥ 2 of the disjoint-block question.
lemma collision_bounds {n m k : ℕ} (hk : 1 < k) (nm : n+k ≤ m)
    (eq : lcmInterval m k = lcmInterval n k)
    {x y : ℕ} (hx : x ∈ Ioc n (n+k)) (hy : y ∈ Ioc m (m+k)) :
    let L := lcmInterval 0 (k-1)
    let U := (lcmInterval 0 k / k)*2^(k-1)
    let V := 2*(k-1)*(U*L)^2
    (∀ w : ℕ, w ∣ x.gcd y → w.Coprime k.factorial → w*x.gcd y ≤ 2*max U ((k-1)*L)*y) ∧
    (x.gcd y)^2 ≤ V*y ∧
      (2*U*L*y < (x.gcd y)^2 → y ≤ V*U^2 ∧ y ≤ U*x.gcd y) := by
  have pos : 0 < k := by omega
  obtain ⟨a,_,ab,ba,rel⟩ := ratios pos nm eq
  obtain ⟨_,ld,lp⟩ := lcm_meta (by omega : 0 < k-1)
  have bf := (Nat.div_dvd_of_dvd (lcm_meta pos).1).trans (lcm_meta pos).2.1
  have lf := ld.trans (Nat.factorial_dvd_factorial (Nat.sub_le k 1))
  refine gcd_bounds hk nm ab ba bf lf lp ?_ rel hx hy
  intro z hz
  unfold lcmInterval
  exact dvd_lcm (f:=id) (mem_Ioc.mpr ⟨by omega,by omega⟩)

lemma prime_power_bound {n m k p e y : ℕ} (hk : 1 < k) (nm : n+k ≤ m)
    (eq : lcmInterval m k = lcmInterval n k)
    (hy : y ∈ Ioc m (m+k)) (hp : p.Prime) (kp : k < p) (dv : p^e ∣ y) :
    let L := lcmInterval 0 (k-1)
    let U := (lcmInterval 0 k / k)*2^(k-1)
    (p^e)^2 ≤ 2*max U ((k-1)*L)*y := by
  have hit : p^e ∣ lcmInterval n k := by
    rw [← eq]
    exact dvd_trans dv (dvd_lcm (f:=id) hy)
  obtain ⟨x,hx,dx⟩ := prime_entry (by omega : 0 < k) hp hit
  have d := Nat.dvd_gcd dx dv
  have cop : p.Coprime k.factorial :=
    hp.coprime_iff_not_dvd.mpr (fun h => kp.not_ge (hp.dvd_factorial.mp h))
  have pos := Nat.gcd_pos_of_pos_right x ((Nat.zero_le m).trans_lt (mem_Ioc.mp hy).1)
  rw [pow_two]
  exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd pos d)).trans
    ((collision_bounds hk nm eq hx hy).1 _ d (cop.pow_left e))

def H1 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    let b := lcmInterval 0 k / k
    let L := lcmInterval 0 (k-1)
    let U := b*2^(k-1)
    let V := 2*(k-1)*(U*L)^2
    ∀ a ∈ (b^2).divisors, a < b →
    ∀ m ∈ Icc (5*k+1) (V*U^2),
    ∀ n ∈ Icc 0 (m-k), 5*k < 4*n → m+k < 3*(n+k) → ¬ L ∣ m-n →
    b*(n+1).ascFactorial k = a*(m+1).ascFactorial k →
    (∀ y ∈ Ioc m (m+k), ∀ p e : ℕ, p.Prime → k < p → p^e ∣ y →
      (p^e)^2 ≤ 2*max U ((k-1)*L)*y) →
    (∀ x ∈ Ioc n (n+k), ∀ y ∈ Ioc m (m+k),
      (x.gcd y)^2 ≤ V*y ∧
      ∀ w ∈ (x.gcd y).divisors, w.Coprime k.factorial →
        w*x.gcd y ≤ 2*max U ((k-1)*L)*y) →
    (∃ x ∈ Ioc n (n+k), ∃ y ∈ Ioc m (m+k), 2*U*L*y < (x.gcd y)^2 ∧ y ≤ U*x.gcd y) →
    (∃ x ∈ Ioc n (n+k), (Ioc m (m+k)).lcm (fun y => Nat.gcd y x) ≠ x) ∨
    (∃ y ∈ Ioc m (m+k), (Ioc n (n+k)).lcm (fun x => Nat.gcd x y) ≠ y)

def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k →
    let b := lcmInterval 0 k / k
    let L := lcmInterval 0 (k-1)
    let U := b*2^(k-1)
    ∀ a ∈ (b^2).divisors, a < b →
    ∀ m : ℕ, 5*k < m →
    ∀ n ∈ Icc 0 (m-k), 5*k < 4*n → m+k < 3*(n+k) → ¬ L ∣ m-n →
    b*(n+1).ascFactorial k = a*(m+1).ascFactorial k →
    (∀ y ∈ Ioc m (m+k), ∀ p e : ℕ, p.Prime → k < p → p^e ∣ y →
      (p^e)^2 ≤ 2*max U ((k-1)*L)*y) →
    (∀ x ∈ Ioc n (n+k), ∀ y ∈ Ioc m (m+k),
      (x.gcd y)^2 ≤ 2*U*L*y ∧
      ∀ w ∈ (x.gcd y).divisors, w.Coprime k.factorial →
        w*x.gcd y ≤ 2*max U ((k-1)*L)*y) →
    (∃ x ∈ Ioc n (n+k), (Ioc m (m+k)).lcm (fun y => Nat.gcd y x) ≠ x) ∨
    (∃ y ∈ Ioc m (m+k), (Ioc n (n+k)).lcm (fun x => Nat.gcd x y) ≠ y)

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1.H4 := by
  intro exceptional regular m n k hk nm large upper ratio step _ eq
  let b := lcmInterval 0 k / k
  let L := lcmInterval 0 (k-1)
  let U := b*2^(k-1)
  let V := 2*(k-1)*(U*L)^2
  have kp : 0 < k := by omega
  have more : 1 < k := by omega
  obtain ⟨a,_,ab,ad,rel⟩ := ratios kp nm eq
  change a < b at ab
  have bp : 0 < b := by omega
  have fac : a ∈ (b^2).divisors := Nat.mem_divisors.mpr ⟨ad,by positivity⟩
  have nmem : n ∈ Icc 0 (m-k) := mem_Icc.mpr ⟨by omega,by omega⟩
  have smooth : ∀ y ∈ Ioc m (m+k), ∀ p e : ℕ, p.Prime → k < p → p^e ∣ y →
      (p^e)^2 ≤ 2*max U ((k-1)*L)*y :=
    fun _ hy _ _ hp hkp dy => prime_power_bound more nm eq hy hp hkp dy
  have rough : ∀ x ∈ Ioc n (n+k), ∀ y ∈ Ioc m (m+k),
      ∀ w ∈ (x.gcd y).divisors, w.Coprime k.factorial →
        w*x.gcd y ≤ 2*max U ((k-1)*L)*y :=
    fun _ hx _ hy _ hw cop => (collision_bounds more nm eq hx hy).1 _ (Nat.mem_divisors.mp hw).1 cop
  have reject :
      (∃ x ∈ Ioc n (n+k), (Ioc m (m+k)).lcm (fun y => Nat.gcd y x) ≠ x) ∨
      (∃ y ∈ Ioc m (m+k), (Ioc n (n+k)).lcm (fun x => Nat.gcd x y) ≠ y) := by
    by_cases big : ∃ x ∈ Ioc n (n+k), ∃ y ∈ Ioc m (m+k), 2*U*L*y < (x.gcd y)^2
    · obtain ⟨x,hx,y,hy,lt⟩ := big
      obtain ⟨cap,co⟩ := (collision_bounds more nm eq hx hy).2.2 lt
      have bound : m ≤ V*U^2 := (mem_Ioc.mp hy).1.le.trans cap
      refine exceptional k hk a fac ab m (mem_Icc.mpr ⟨large,bound⟩)
        n nmem upper ratio step rel smooth ?_ ⟨x,hx,y,hy,lt,co⟩
      exact fun _ hi _ hj => ⟨(collision_bounds more nm eq hi hj).2.1,rough _ hi _ hj⟩
    · refine regular k hk a fac ab m large n nmem upper ratio step rel smooth ?_
      intro x hx y hy
      exact ⟨le_of_not_gt (fun bad => big ⟨x,hx,y,hy,bad⟩),rough x hx y hy⟩
  rcases reject with ⟨x,hx,bad⟩|⟨y,hy,bad⟩
  · apply bad
    exact cross_matrix kp (by rw [eq];exact dvd_lcm (f:=id) hx)
  · apply bad
    exact cross_matrix kp (by rw [← eq];exact dvd_lcm (f:=id) hy)

end OMA.R_Erdos677_erdos_677_R2_H2_R2_H2_R1_H4_R1
