import OMAStatements.S_oeis_a339950

/-!
# A339950 · Enumerating the Fibonacci word sections with no monochromatic triple

Don Reble conjectured a floor formula for the positive steps k in the
Fibonacci word for which all k-sections have just two run lengths. The
LeftToSolve statement uses the A339950 Mathematica test: single and
double runs, with no run of three. The same no-triple enumeration was
previously proved by Jeffrey Shallit using Walnut, as recorded by Reble
in A189378 on April 6, 2021. This independent proof uses irrational
rotation, density of the multiples of φ on the circle, and an integer
matrix of determinant one to enumerate the steps. It proves the registered
statement with the original floor-defined word and Nat.nth enumeration.

Sources: https://oeis.org/A339950 and https://oeis.org/A189378.
The registry translation credits Sudharsan Rajendiran.
-/

noncomputable section
open OMA.S_oeis_a339950
open scoped goldenRatio

def step (k : ℕ) : ℝ := k*φ-round ((k:ℝ)*φ)
def word (z : ℝ) : ℤ := if Int.fract z<2-φ then 1 else 2
def entry (m : ℕ) : ℕ := (2*m+⌊(m:ℝ)*φ⌋+⌊2*((m:ℝ)*φ)⌋+1).toNat

theorem phi_bds : 1.6<φ ∧ φ<1.65 := by
  constructor <;> nlinarith [Real.goldenRatio_sq,Real.one_lt_goldenRatio]

theorem W_shift (n k j : ℕ) (m r : ℤ) : W (n+j*k)=word (((n:ℝ)+1)*φ+m+j*(k*φ-r)) := by
  have h : ((n:ℝ)+1)*φ+m+j*(k*φ-r)=(((n+j*k:ℕ):ℝ)+1)*φ+(m-j*r:ℤ) := by push_cast; ring
  have := phi_bds
  rw [h,word,Int.fract_add_intCast,Int.fract,W,sub_eq_iff_eq_add',Int.floor_eq_iff]
  have := Int.floor_le ((((n+j*k:ℕ):ℝ)+1)*φ)
  have := Int.lt_floor_add_one ((((n+j*k:ℕ):ℝ)+1)*φ)
  split_ifs <;> push_cast at * <;> constructor <;> linarith

theorem high (z : ℝ) (m : ℤ) (h₁ : m+(2-φ)≤z) (h₂ : z < m+1) : word z=2 := by
  have := phi_bds
  rw [word,Int.fract,Int.floor_eq_iff.2 ⟨by linarith,h₂⟩,if_neg (by linarith)]

theorem hit (l u : ℝ) (h : l<u) : ∃ (n : ℕ) (m : ℤ), l<((n:ℝ)+1)*φ+m ∧ ((n:ℝ)+1)*φ+m<u := by
  have hd : DenseRange fun n : ℕ => n • (φ : AddCircle (1:ℝ)) :=
    denseRange_zsmul_iff_nsmul.1 (AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using Real.goldenRatio_irrational))
  obtain ⟨n,x,hx,he⟩ := hd.exists_mem_open (QuotientAddGroup.isOpenMap_coe _ (isOpen_Ioo (a:=l-φ) (b:=u-φ)))
    ((Set.nonempty_Ioo.2 (by linarith)).image _)
  obtain ⟨m,hm⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 he)
  simp at hm
  exact ⟨n,m,by linarith [hx.1],by linarith [hx.2]⟩

theorem run (J k : ℕ) (h : J*|step k|<φ-1) : ∃ n, ∀ j≤J, W (n+j*k)=2 := by
  obtain ⟨n,m,hl,hu⟩ := hit (2-φ+J*(|step k|-step k)/2) (1-J*(|step k|+step k)/2) (by linarith)
  refine ⟨n,fun j hj => ?_⟩
  have h₁ : j*|step k|≤J*|step k| := by gcongr
  have h₂ : 0≤j*|step k| := by positivity
  rw [W_shift n k j m (round ((k:ℝ)*φ)),← step]
  apply high _ 0 <;> rcases abs_choice (step k) with c|c <;> rw [c] at hl hu h₁ h₂ <;> push_cast <;> linarith

theorem has_triple (k : ℕ) (h : ¬((φ-1)/2≤|step k| ∧ |step k|≤2-φ)) : ∃ n, ∀ j≤2, W (n+j*k)=2 := by
  have := phi_bds
  rcases lt_or_ge |step k| ((φ-1)/2) with c|c
  · exact run 2 k (by push_cast; linarith)
  have c' : 2-φ < |step k| := lt_of_not_ge fun d => h ⟨c,d⟩
  rw [step,abs_sub_round_eq_min,lt_min_iff] at c'
  obtain ⟨n,m,hl,hu⟩ := hit (1+(2-φ)-Int.fract (k*φ)) (min 1 (2-2*Int.fract (k*φ)))
    (lt_min (by linarith) (by linarith))
  have h₁ := hu.trans_le (min_le_left ..)
  have h₂ := hu.trans_le (min_le_right ..)
  refine ⟨n,fun j hj => ?_⟩
  rw [W_shift n k j m ⌊(k:ℝ)*φ⌋,Int.self_sub_floor]
  apply high _ (min j 1 : ℕ) <;> interval_cases j <;> norm_num <;> linarith

theorem core (y d : ℝ) (hy : 0≤y ∧ y<1) (h₁ : (φ-1)/2≤d) (h₂ : d≤2-φ) (a : word (y-d)=word y)
    (b : word (y+d)=word y) : False := by
  have := phi_bds
  unfold word at a b
  rw [Int.fract_eq_self.2 hy] at a b
  by_cases c : y<2-φ <;> simp [c] at a b
  · rw [Int.fract_eq_self.2 ⟨by linarith,by linarith⟩] at b
    rw [← Int.fract_add_one,Int.fract_eq_self.2 ⟨by linarith,by linarith⟩] at a
    linarith
  · rw [Int.fract_eq_self.2 ⟨by linarith,by linarith⟩] at a
    rw [← Int.fract_sub_one,Int.fract_eq_self.2 ⟨by linarith,by linarith⟩] at b
    linarith

theorem no_triple (n k : ℕ) (h₁ : (φ-1)/2≤|step k|) (h₂ : |step k|≤2-φ) (a : W n=W (n+k))
    (b : W (n+k)=W (n+2*k)) : False := by
  set y := Int.fract (((n:ℝ)+1)*φ+step k) with hy
  have H (j : ℕ) : W (n+j*k)=word (y+(j-1)*step k) := by
    rw [W_shift n k j (-⌊((n:ℝ)+1)*φ+step k⌋) (round ((k:ℝ)*φ)),hy,Int.fract,step]
    push_cast; ring_nf
  have A : word (y-step k)=word y := by
    have h0 := H 0
    have h1 := H 1
    norm_num [← sub_eq_add_neg] at h0 h1
    rw [← h0,← h1,a]
  have B : word (y+step k)=word y := by
    have h2 := H 2
    have h1 := H 1
    norm_num at h2 h1
    rw [show y+step k=y+(2-1)*step k by ring,← h1]
    norm_num [← h2,b]
  apply core y |step k| ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩ h₁ h₂ <;>
    rcases abs_choice (step k) with c|c <;> simp [c,A,B,← sub_eq_add_neg]

theorem entry_cast (m : ℕ) : (entry m:ℤ)=2*m+⌊(m:ℝ)*φ⌋+⌊2*((m:ℝ)*φ)⌋+1 :=
  Int.toNat_of_nonneg (by positivity)

theorem form (m a e : ℤ) : ((2*m+3*a+1+e:ℤ):ℝ)*φ-(3*m+5*a+2+e:ℤ)=φ-2+(φ-1)*e+(5-3*φ)*(m*φ-a) := by
  push_cast; linear_combination (3*(m:ℝ))*Real.goldenRatio_sq

theorem half (x : ℝ) : ⌊2*x⌋/2=⌊x⌋ := by
  simpa using (Int.floor_div_natCast (2*x) 2).symm

theorem step_eq (k : ℕ) (r : ℤ) (h : |k*φ-r| < 1/2) : step k=k*φ-r := by
  rw [step,(round_eq_iff (n:=r)).2 ⟨by linarith [(abs_lt.1 h).1],by linarith [(abs_lt.1 h).2]⟩]

theorem good_entry (m : ℕ) : Good (entry m) := by
  have := phi_bds
  have h5 : 0 < 5-3*φ := by linarith
  have band : (φ-1)/2≤|step (entry m)| ∧ |step (entry m)|≤2-φ := by
    obtain ⟨e,he,hc⟩ : ∃ e : ℤ, (e=0 ∨ e=1) ∧ ⌊2*((m:ℝ)*φ)⌋=2*⌊(m:ℝ)*φ⌋+e :=
      ⟨⌊2*((m:ℝ)*φ)⌋-2*⌊(m:ℝ)*φ⌋,by have := half ((m:ℝ)*φ); omega,by ring⟩
    have hv := form m ⌊(m:ℝ)*φ⌋ e
    rw [show 2*(m:ℤ)+3*⌊(m:ℝ)*φ⌋+1+e=entry m by rw [entry_cast,hc]; ring,Int.cast_natCast,Int.cast_natCast] at hv
    obtain ⟨g₁,g₂⟩ := Int.floor_eq_iff.1 hc
    have band : (φ-1)/2≤|φ-2+(φ-1)*e+(5-3*φ)*(m*φ-⌊(m:ℝ)*φ⌋)| ∧ |φ-2+(φ-1)*e+(5-3*φ)*(m*φ-⌊(m:ℝ)*φ⌋)|≤2-φ := by
      rcases he with rfl|rfl <;> push_cast at g₁ g₂ ⊢ <;> [rw [abs_of_nonpos]; rw [abs_of_nonneg]] <;>
        (try constructor) <;> nlinarith
    rw [← hv] at band
    rwa [step_eq _ _ (band.2.trans_lt (by linarith))]
  refine ⟨Nat.pos_of_ne_zero fun h => ?_,fun n h => no_triple n _ band.1 band.2 h.1 h.2,?_⟩
  · norm_num [h,step] at band
    linarith
  · obtain ⟨n,H⟩ := run 1 (entry m) (by rw [Nat.cast_one]; linarith)
    exact ⟨n,by simpa using (H 0 (by simp)).trans (H 1 le_rfl).symm⟩

theorem mem_range (k : ℕ) (hg : Good k) : ∃ m, entry m=k := by
  obtain ⟨hk,h,-⟩ := hg
  have := phi_bds
  have h5 : 0 < 5-3*φ := by linarith
  have band : (φ-1)/2≤|step k| ∧ |step k|≤2-φ := by
    by_contra c
    obtain ⟨n,H⟩ := has_triple k c
    have h0 := H 0 (by simp)
    have h1 := H 1 (by simp)
    rw [zero_mul,add_zero] at h0
    rw [one_mul] at h1
    exact h n ⟨h0.trans h1.symm,h1.trans (H 2 le_rfl).symm⟩
  obtain ⟨e,he,hw⟩ : ∃ e : ℤ, (e=0 ∨ e=1) ∧ |step k|=(2*e-1)*step k := by
    rcases abs_choice (step k) with c|c
    exacts [⟨1,.inr rfl,by norm_num [c]⟩,⟨0,.inl rfl,by norm_num [c]⟩]
  set m : ℤ := 5*k-3*round ((k:ℝ)*φ)+1-2*e with hm
  set a : ℤ := -3*k+2*round ((k:ℝ)*φ)-1+e with ha
  have hv := form m a e
  rw [show 2*m+3*a+1+e=k by omega,show 3*m+5*a+2+e=round ((k:ℝ)*φ) by omega,Int.cast_natCast,← step] at hv
  rw [hw,hv] at band
  have g : 0≤2*((m:ℝ)*φ-a)-e ∧ 2*((m:ℝ)*φ-a)-e≤1 := by
    obtain ⟨b₁,b₂⟩ := band
    rcases he with rfl|rfl <;> push_cast at b₁ b₂ ⊢ <;> constructor <;> nlinarith
  have hne : 2*((m:ℝ)*φ)≠(2*a+e+1:ℤ) := by
    rcases eq_or_ne m 0 with c|c
    · rw [c]; norm_num; norm_cast; omega
    · rw [← mul_assoc]
      exact_mod_cast (Real.goldenRatio_irrational.intCast_mul (m:=2*m) (by omega)).ne_int _
  have hc : ⌊2*((m:ℝ)*φ)⌋=2*a+e :=
    Int.floor_eq_iff.2 ⟨by push_cast; linarith,lt_of_le_of_ne (by push_cast; linarith) (by exact_mod_cast hne)⟩
  have ha' : ⌊(m:ℝ)*φ⌋=a := by
    rw [← half,hc]; omega
  have m0 : 0 ≤ m := by
    by_contra c
    have : ⌊(m:ℝ)*φ⌋ < 0 := Int.floor_lt.2 (by
      simpa using mul_neg_of_neg_of_pos (Int.cast_lt_zero.2 (not_le.1 c)) Real.goldenRatio_pos)
    omega
  refine ⟨m.toNat,?_⟩
  have := entry_cast m.toNat
  rw [show ((m.toNat:ℕ):ℝ)=m by exact_mod_cast Int.toNat_of_nonneg m0,ha',hc] at this
  omega

theorem entry_strict : StrictMono entry := fun x y h => by
  have h₁ : ⌊(x:ℝ)*φ⌋≤⌊(y:ℝ)*φ⌋ := by gcongr
  have h₂ : ⌊2*((x:ℝ)*φ)⌋≤⌊2*((y:ℝ)*φ)⌋ := by gcongr
  have := entry_cast x
  have := entry_cast y
  omega

theorem nth_good (m : ℕ) : Nat.nth Good m=entry m := by
  rw [← Nat.nth_comp_of_strictMono entry_strict mem_range
    fun h => (Set.infinite_of_injective_forall_mem entry_strict.injective good_entry h).elim,
    Nat.nth_of_forall fun i _ => good_entry i]

theorem OMA.solution : type_of% @OMA.S_oeis_a339950.main := fun n _ => by
  rw [a,nth_good,entry_cast,b]
  generalize n-1=m
  rw [show (-1+√5)/2=φ⁻¹ by rw [Real.inv_goldenRatio,Real.goldenConj]; ring,show (1+√5)/2=φ from rfl,
    div_inv_eq_mul,div_inv_eq_mul,show (m:ℝ)*φ*φ=m*φ+m by linear_combination (m:ℝ)*Real.goldenRatio_sq,
    show (m:ℝ)*2*φ=2*(m*φ) by ring,Int.floor_add_natCast]
  ring

end
