import OMAStatements.S_oeis_a367467

/-!
A367467

Neal Gersh Tolunsky defined the sequence. Thomas Scheuerle proposed the three formulas.
Sudharsan Rajendiran formalized the statement. The partition proof uses Mathlib's
formalization of Rayleigh's theorem on complementary Beatty sequences, by Jason Yuen.
The first two mex columns agree with the known A086377 and A080652 formulas.
Bosma, Dekking and Steiner proved the A086377 formula. Here both mex values are
verified directly for the recursion used in the statement.

H(j) are reached positions, E(k) are missing positions, and V(k) is the destination
of E(k). The mex triple is (X(k), X(k)+1, Z(k)).
-/

noncomputable section
open OMA.S_oeis_a367467
namespace Wythoff

/- Arithmetic of the two complementary slopes and their shifted Beatty sequences. -/

abbrev r : ℝ := √2/2
abbrev d : ℝ := 1+r
theorem ss : √2*√2=2 := Real.mul_self_sqrt two_pos.le
theorem s1 : 1 < √2 := Real.one_lt_sqrt_two
theorem s2 : √2 < 2 := by linarith [Real.sqrt_two_lt_three_halves]
theorem sr : √2*r=1 := by unfold r; linarith [ss]
def F (b : ℝ) (j : ℕ) : ℕ := ⌊(j:ℝ)*b⌋₊ + 1
abbrev H := F √2
abbrev Q := F (1+√2)
abbrev E := F (2+√2)
abbrev V (k : ℕ) := F d (2*k+1)
abbrev R (n : ℕ) := ⌊(n:ℝ)*r⌋₊
theorem F_pos {b : ℝ} {j : ℕ} : 0 < F b j := Nat.succ_pos _
theorem F_strict {b : ℝ} (hb : 1 ≤ b) : StrictMono (F b) :=
  strictMono_nat_of_lt_succ fun j => Nat.succ_lt_succ <| Nat.le_floor <| by
    have := Nat.floor_le (mul_nonneg j.cast_nonneg (zero_le_one.trans hb))
    push_cast; linarith
theorem D_strict : StrictMono (F d) := F_strict (by unfold d r; linarith [s1])
theorem Q_eq (j : ℕ) : Q j = H j + j := by
  unfold Q H F
  rw [mul_one_add,add_comm (j:ℝ),Nat.floor_add_natCast (by positivity)]
  omega
theorem E_eq (k : ℕ) : E k = F d (2*k) := by unfold E F d r; push_cast; ring_nf
theorem E_lt_V (k : ℕ) : E k < V k := by rw [E_eq]; exact D_strict (by omega)
theorem c_eq (k : ℕ) : c k = E k := by
  unfold c E F
  congr 2
  rw [div_eq_iff (sub_ne_zero.2 s1.ne')]
  linear_combination -(k:ℝ)*ss
theorem U_eq (k : ℕ) : U (k+1) = V k := by
  unfold U V F
  push_cast
  rw [Int.natCast_floor_eq_floor (by unfold d r; positivity),← Int.floor_add_one]
  congr 1; unfold d r; ring
theorem R_H (j : ℕ) : R (H j) = j := by
  have lo := Nat.floor_le (show 0 ≤ (j:ℝ)*√2 by positivity)
  have hi := Nat.lt_floor_add_one ((j:ℝ)*√2)
  have hr : 0 < r := by unfold r; positivity
  have ht : (j:ℝ)*√2*r = j := by rw [mul_assoc,sr,mul_one]
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) hr.le)).2
  unfold H F
  push_cast
  constructor <;> nlinarith [mul_lt_mul_of_pos_right hi hr,mul_le_mul_of_nonneg_right lo hr.le,show r < 1 by unfold r; linarith [s2]]
theorem floor_sum (n : ℕ) : ⌊(n:ℝ)*(1+1/√2)⌋ = (n:ℤ) + R n := by
  rw [one_div,inv_eq_of_mul_eq_one_right sr,mul_one_add,Int.floor_natCast_add,
    Int.natCast_floor_eq_floor (by unfold r; positivity)]

/- The positive jump destinations split into the ordinary jumps Q and the exceptional jumps V. -/

def Hits (f : ℕ → ℕ) (n : ℕ) := ∃ j, 0 < j ∧ f j = n
theorem beatty_mem (b : ℝ) (hb : 0 < b) (n : ℕ) :
    ((n:ℤ) ∈ {beattySeq b k | k > 0}) ↔ Hits (F b) (n+1) := by
  have key (k : ℕ) : beattySeq b k = n ↔ F b k = n+1 := by
    unfold beattySeq F
    rw [Int.cast_natCast,← Int.natCast_floor_eq_floor (by positivity)]; omega
  constructor
  · rintro ⟨k,hk,he⟩
    lift k to ℕ using hk.le
    exact ⟨k,by omega,(key k).1 he⟩
  · rintro ⟨k,hk,he⟩
    exact ⟨k,by omega,(key k).2 he⟩
theorem beatty_partition {b b' : ℝ} (hc : b.HolderConjugate b') (hi : Irrational b)
    {n : ℕ} (hn : 0 < n) : Hits (F b) n ↔ ¬ ∃ k, F b' k = n := by
  rcases n with _|_|m
  · omega
  · refine iff_of_false (fun ⟨i,h,he⟩ => ?_) (not_not_intro ⟨0,by simp [F]⟩)
    have := F_strict hc.lt.le h
    rw [he] at this
    simp [F] at this
  · have hm : ((m+1 : ℕ):ℤ) ∈ {n : ℤ | 0 < n} := by simp
    rw [← hi.beattySeq_symmDiff_beattySeq_pos hc,Set.mem_symmDiff,
      beatty_mem _ hc.pos,beatty_mem _ hc.symm.pos] at hm
    have : (∃ k, F b' k = m+2) ↔ Hits (F b') (m+2) :=
      ⟨fun ⟨k,hk⟩ => ⟨k,Nat.pos_of_ne_zero (by rintro rfl; simp [F] at hk),hk⟩,fun ⟨k,_,hk⟩ => ⟨k,hk⟩⟩
    rw [this]
    tauto
theorem partH {n : ℕ} (hn : 0 < n) : Hits H n ↔ ¬ ∃ k, E k = n := by
  apply beatty_partition ((Real.holderConjugate_iff_eq_conjExponent s1).2 _) irrational_sqrt_two hn
  rw [eq_div_iff (sub_ne_zero.2 s1.ne')]
  linear_combination ss
theorem partQ {n : ℕ} (hn : 0 < n) : Hits Q n ↔ ¬ ∃ k, F d k = n := by
  have h : (1+√2).HolderConjugate d := by
    rw [Real.holderConjugate_iff_eq_conjExponent (by linarith [s1]),add_sub_cancel_left,eq_div_iff (by positivity)]
    unfold d r; linear_combination ss/2
  exact beatty_partition h (by simpa using irrational_sqrt_two.natCast_add 1) hn
theorem evenOdd (n : ℕ) : (∃ j, F d j = n) ↔ (∃ k, E k = n) ∨ (∃ k, V k = n) := by
  simp only [E_eq]
  constructor
  · rintro ⟨j,rfl⟩
    obtain ⟨k,rfl|rfl⟩ := Nat.even_or_odd' j
    exacts [Or.inl ⟨k,rfl⟩,Or.inr ⟨k,rfl⟩]
  · rintro (⟨k,hk⟩|⟨k,hk⟩) <;> exact ⟨_,hk⟩
theorem imageH {n : ℕ} (hn : 0 < n) : Hits H n ↔ Hits Q n ∨ ∃ k, V k = n := by
  rw [partH hn,partQ hn,evenOdd]
  have : ¬ ((∃ k,E k = n) ∧ ∃ k,V k = n) := by
    rintro ⟨⟨i,hi⟩,j,rfl⟩
    rw [E_eq] at hi
    have := D_strict.injective hi
    omega
  tauto
theorem notQV (i j : ℕ) (hi : 0 < i) : Q i ≠ V j := fun h =>
  (partQ F_pos).mp ⟨i,hi,h⟩ ⟨2*j+1,rfl⟩
theorem betweenQ {k n : ℕ} (h₁ : E k < n) (h₂ : n < V k) : Hits Q n := by
  apply (partQ (by omega)).2
  rintro ⟨j,rfl⟩
  rw [E_eq] at h₁
  have := D_strict.lt_iff_lt.mp h₁
  have := D_strict.lt_iff_lt.mp h₂
  omega

/- An explicit infinite valid continuation and the obstruction to every smaller choice of an initial segment. -/

def f := Function.extend E (fun k => V k - E k) R
theorem f_H {j : ℕ} (hj : 0 < j) : f (H j)=j :=
  (Function.extend_apply' _ _ _ ((partH F_pos).mp ⟨j,hj,rfl⟩)).trans (R_H j)
theorem f_E (k : ℕ) : f (E k)=V k - E k :=
  (F_strict (by linarith [s1])).injective.extend_apply _ _ _
def J (n : ℕ) := n+f n
theorem j_H {j : ℕ} (hj : 0 < j) : J (H j)=Q j := by simp [J,f_H hj,Q_eq]
theorem j_E (k : ℕ) : J (E k)=V k := by unfold J; rw [f_E]; have := E_lt_V k; omega
theorem casesHE {n : ℕ} (hn : 0 < n) : Hits H n ∨ ∃ k,E k = n :=
  or_iff_not_imp_right.2 (partH hn).2
theorem fpos {n : ℕ} (hn : 0 < n) : 0 < f n := by
  rcases casesHE hn with ⟨j,hj,rfl⟩|⟨k,rfl⟩
  · rwa [f_H hj]
  · rw [f_E]; exact Nat.sub_pos_of_lt (E_lt_V k)
theorem J_hit {n : ℕ} (hn : 0 < n) : Hits H (J n) := by
  apply (imageH (Nat.add_pos_left hn _)).2
  rcases casesHE hn with ⟨j,hj,rfl⟩|⟨k,rfl⟩
  · exact Or.inl ⟨j,hj,(j_H hj).symm⟩
  · exact Or.inr ⟨k,(j_E k).symm⟩
theorem J_inj {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (he : J m=J n) : m = n := by
  rcases casesHE hm with ⟨i,hi,rfl⟩|⟨i,rfl⟩ <;> rcases casesHE hn with ⟨j,hj,rfl⟩|⟨j,rfl⟩ <;>
    simp (disch := assumption) only [j_H,j_E] at he
  · rw [(F_strict (by linarith [s1])).injective he]
  · exact (notQV _ _ hi he).elim
  · exact (notQV _ _ hj he.symm).elim
  · rw [(show StrictMono V from fun _ _ _ => D_strict (by omega)).injective he]
theorem valid_f : Valid f := by
  refine ⟨fun _ => fpos,fun m n hm hn he => ?_⟩
  change f (J m)=f (J n) at he
  obtain ⟨i,hi,ei⟩ := J_hit hm
  obtain ⟨j,hj,ej⟩ := J_hit hn
  rw [← ei,← ej,f_H hi,f_H hj] at he
  exact J_inj hm hn (ei.symm.trans (he ▸ ej))
theorem source {j : ℕ} (hj : 0 < j) : ∃ i,0 < i ∧ i < H j ∧ J i=H j := by
  obtain ⟨i,hi,he⟩ : ∃ i,0 < i ∧ J i=H j := by
    rcases (imageH F_pos).mp ⟨j,hj,rfl⟩ with ⟨i,hi,he⟩|⟨k,he⟩
    · exact ⟨H i,F_pos,(j_H hi).trans he⟩
    · exact ⟨E k,F_pos,(j_E k).trans he⟩
  have := fpos hi
  exact ⟨i,hi,by unfold J at he; omega,he⟩
theorem V_bound (k : ℕ) : V k ≤ E k + 2 := by
  rw [E_eq]
  have hh := Nat.floor_mono (show ((2*k+1:ℕ):ℝ)*d ≤ ((2*k:ℕ):ℝ)*d+2 by push_cast; unfold d r; linarith [s2])
  rw [Nat.floor_add_ofNat (by unfold d r; positivity)] at hh
  unfold V F
  omega
theorem min_f {n : ℕ} (hn : 0 < n) {b : ℕ → ℕ} (vb : Valid b)
    (agree : ∀ i, 0 < i → i < n → b i=f i) : f n ≤ b n := by
  have jb (i : ℕ) (hi : 0 < i) (hin : i < n) : i+b i=J i := by rw [agree i hi hin]; rfl
  rcases casesHE hn with ⟨j,hj,he⟩|⟨k,he⟩
  · rw [← he, f_H hj]
    by_contra! h
    have ht := vb.1 (H j) F_pos
    obtain ⟨i,hi,hij,ei⟩ := source hj
    obtain ⟨l,hl,hlt,el⟩ := source ht
    have hltj : H (b (H j)) < H j := F_strict s1.le h
    have eq : l=i := vb.2 l i hl hi (by
      rw [(jb l hl (by omega)).trans el,(jb i hi (by omega)).trans ei,
        (agree _ F_pos (hltj.trans_eq he)).trans (f_H ht)])
    exact hltj.ne (el.symm.trans (eq ▸ ei))
  · rw [← he, f_E]
    by_contra! h
    have hv := vb.1 (E k) F_pos
    have bd := V_bound k
    have step : b (E k)=1 := by omega
    obtain ⟨i,hi,ei⟩ := betweenQ (k:=k) (n:=E k+1) (by omega) (by omega)
    have hiE : H i ≠ E k := fun eq => (partH F_pos).mp ⟨i,hi,rfl⟩ ⟨k,eq.symm⟩
    have aux := (Q_eq i).symm.trans ei
    have e1 := (jb (H i) F_pos (by omega)).trans ((j_H hi).trans ei)
    exact hiE (vb.2 (H i) (E k) F_pos F_pos (by rw [e1,step]))
theorem agree_all {a : ℕ → ℕ} (lex : IsLexEarliest a) (n : ℕ) (hn : 0 < n) : a n=f n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [lex n hn]
    refine IsLeast.csInf_eq ⟨⟨f,valid_f,fun i hi hin => (ih i hin hi).symm,rfl⟩,?_⟩
    rintro _ ⟨b,hb,hpre,rfl⟩
    exact min_f hn hb fun i hi hin => (hpre i hi hin).trans (ih i hin hi)

/- Floors for the two mex values and the isolated gaps between consecutive pairs. -/

def T (k : ℕ) : ℝ := (k:ℝ)*√2+r
def P (k : ℕ) : ℕ := ⌊T k⌋₊
def L (k : ℕ) : ℕ := k+P k
def X (k : ℕ) : ℕ := L k+1
def Z (k : ℕ) : ℕ := k+X k+(X k+1)
theorem Tpos (k : ℕ) : 0 ≤ T k := by unfold T r; positivity
theorem Pb (k : ℕ) : (P k:ℝ) < T k ∧ T k < P k+1 := by
  have h := irrational_sqrt_two.mul_ratCast (q := (k:ℚ)+1/2) (by positivity)
  rw [show √2*(((k:ℚ)+1/2 : ℚ):ℝ) = T k by unfold T r; push_cast; ring] at h
  exact ⟨(Nat.floor_le (Tpos k)).lt_of_ne (h.ne_nat _).symm,Nat.lt_floor_add_one _⟩
theorem T_succ (k : ℕ) : T (k+1) = T k+√2 := by unfold T; push_cast; ring
theorem P_step (k : ℕ) : P k+1 ≤ P (k+1) ∧ P (k+1) ≤ P k+2 := by
  unfold P; rw [T_succ,← Nat.floor_add_one (Tpos k),← Nat.floor_add_ofNat (Tpos k) 2]
  exact ⟨Nat.floor_mono (by linarith [s1]),Nat.floor_mono (by linarith [s2])⟩
theorem X_step (k : ℕ) : X k+2 ≤ X (k+1) ∧ X (k+1) ≤ X k+3 := by
  have := P_step k
  unfold X L; omega
theorem X_mono : StrictMono X := strictMono_nat_of_lt_succ fun i => by have := X_step i; omega
theorem X_zero : X 0=1 := by
  have : P 0=0 := Nat.floor_eq_zero.2 (by unfold T r; push_cast; linarith [s2])
  simp [X,L,this]
theorem gap_special (k : ℕ) :
    X (L k)+2=Z k ∧ X (L k+1)=X (L k)+3 := by
  have ⟨hp,hq⟩ := Pb k
  have h₀ : 0 < (√2-1)*(T k-P k) := mul_pos (by linarith [s1]) (by linarith)
  have h₃ : (√2-1)*(T k-P k) < √2-1 := mul_lt_of_lt_one_right (by linarith [s1]) (by linarith)
  have e : T (L k) = P k+2*k+1-(√2-1)*(T k-P k) := by
    unfold T L r; push_cast; linear_combination ((k:ℝ)+1/2)*ss
  have h₁ : P (L k) = P k+2*k := by
    apply (Nat.floor_eq_iff (Tpos _)).2
    rw [e]; push_cast; constructor <;> linarith [s2]
  have h₂ : P (L k+1) = P k+2*k+2 := by
    apply (Nat.floor_eq_iff (Tpos _)).2
    rw [T_succ,e]; push_cast; constructor <;> linarith [s2]
  unfold Z X
  simp only [L,h₁,h₂] at *
  omega
theorem gap_only {g : ℕ} (hg : X (g+1)=X g+3) : ∃ k, L k=g := by
  have hP : P (g+1)=P g+2 := by unfold X L at hg; omega
  have hPg : g ≤ P g := (strictMono_nat_of_lt_succ fun i => (P_step i).1).le_apply
  have hi := (Pb g).2
  have lo := (Pb (g+1)).1
  rw [hP,T_succ] at lo
  push_cast at lo
  have h : 0 < √2+1 := by positivity
  have m₁ := mul_lt_mul_of_pos_left hi h
  have m₂ := mul_lt_mul_of_pos_left lo h
  refine ⟨P g-g,?_⟩
  show P g-g+⌊T (P g-g)⌋₊=g
  rw [add_comm,← Nat.floor_add_natCast (Tpos _),Nat.floor_eq_iff (add_nonneg (Tpos _) (Nat.cast_nonneg _))]
  unfold T r at *
  push_cast [hPg]
  constructor
  · linear_combination m₁-((g:ℝ)+1/2)*ss
  · linear_combination m₂+((g:ℝ)+3/2)*ss
theorem V_num (k : ℕ) : V k = 2+2*k+P k := by
  unfold V F
  rw [show ((2*k+1:ℕ):ℝ)*d=T k+((2*k+1:ℕ):ℝ) by unfold T d r; push_cast; ring,
    Nat.floor_add_natCast (Tpos k)]
  unfold P; omega
theorem RV (k : ℕ) : R (V k)=X k := by
  have ⟨hp,hq⟩ := Pb k
  have e : (V k:ℝ)*r - X k = r-1/2+(1-r)*(T k-P k) := by
    rw [V_num]; unfold X L T r; push_cast; linear_combination ((k:ℝ)/2+1/4)*ss
  apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg _) (by unfold r; positivity))).2
  have h : 0 < 1-r := by unfold r; linarith [s2]
  have := mul_pos h (sub_pos.2 hp)
  have := mul_lt_of_lt_one_right h (show T k-P k < 1 by linarith)
  constructor <;> unfold r at * <;> linarith [s1]
theorem Z_eq (k : ℕ) : Z k=V k+R (V k) := by
  rw [RV,V_num]; unfold Z X L; omega

/- The gap partition determines both positive mex operations in the original recursion. -/

abbrev used (t : List (ℕ × ℕ × ℕ)) := t.flatMap fun x => [x.1,x.2.1,x.2.2]
abbrev row (k m : ℕ) := m=X k ∨ m=X k+1 ∨ m=Z k
theorem in_row {m : ℕ} (hm : 0 < m) : ∃ i, row i m := by
  obtain ⟨g,hlo,hhi⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (m < X ·))
    (by rw [X_zero]; omega) ⟨m,by unfold X L; omega⟩
  have := X_step g
  by_cases h : m=X g+2
  · obtain ⟨k,rfl⟩ := gap_only (g:=g) (by omega)
    exact ⟨k,by unfold row; have := (gap_special k).1; omega⟩
  exact ⟨g,by unfold row; omega⟩
theorem next_fresh {i k : ℕ} (hik : i < k) :
    ¬row i (X k) ∧ ¬row i (X k+1) := by
  have ⟨h,h'⟩ := gap_special i
  have := X_mono.monotone (show i+1 ≤ k from hik)
  have := X_step i
  unfold row
  rcases le_or_gt k (L i) with hki|(hki : L i+1 ≤ k) <;> have := X_mono.monotone hki <;> omega
theorem earlier {m k : ℕ} (hm : 0 < m) (hmk : m < X k) : ∃ i, i < k ∧ row i m := by
  obtain ⟨i,hi⟩ := in_row hm
  refine ⟨i,?_,hi⟩
  by_contra! hki
  have := X_mono.monotone hki
  unfold row Z at hi
  omega
theorem mex_of (l : List ℕ) (v : ℕ) (hv : 0 < v) (hmiss : v ∉ l)
    (hall : ∀ m,0 < m → m < v → m ∈ l) : mex l=v :=
  IsLeast.csInf_eq ⟨⟨hv,hmiss⟩,fun m h => not_lt.1 fun hm => h.2 (hall m h.1 hm)⟩
theorem trip_spec (k : ℕ) :
    ((trip k).headD (0,0,0)).2.2 = Z k ∧
    ∀ m, m ∈ used (trip k) ↔ ∃ i, i ≤ k ∧ row i m := by
  induction k with
  | zero => simp [trip,used,row,Z,X_zero]
  | succ k ih =>
    have previous : ∀ m, m ∈ used (trip k) ↔ ∃ i,i < k+1 ∧ row i m := by
      simpa only [Nat.lt_succ_iff] using ih.2
    have fresh : X (k+1) ∉ used (trip k) ∧ X (k+1)+1 ∉ used (trip k) := by
      simp only [previous,not_exists,not_and]
      exact ⟨fun i hi => (next_fresh hi).1,fun i hi => (next_fresh hi).2⟩
    have mx : mex (used (trip k))=X (k+1) :=
      mex_of _ _ (Nat.succ_pos _) fresh.1 fun m hm hmt => (previous _).2 (earlier hm hmt)
    have my : mex (X (k+1) :: used (trip k))=X (k+1)+1 :=
      mex_of _ _ (Nat.succ_pos _) (by simp [fresh.2]) fun m hm hmt =>
        List.mem_cons.2 (or_iff_not_imp_left.2 fun _ => (previous _).2 (earlier hm (by omega)))
    have form : trip (k+1) = (X (k+1),X (k+1)+1,Z (k+1))::trip k := by
      simp only [trip]; rw [mx,my]; rfl
    rw [form]
    refine ⟨rfl,fun m => ?_⟩
    change m ∈ [X (k+1),X (k+1)+1,Z (k+1)] ++ used (trip k) ↔ _
    simp only [List.mem_append,ih.2,Nat.le_succ_iff,or_and_right,exists_or,exists_eq_left,List.mem_cons,List.not_mem_nil,or_false]
    exact or_comm

end Wythoff
open Wythoff

theorem OMA.solution : type_of% @OMA.S_oeis_a367467.main := by
  intro a lex
  have hhit {n : ℕ} (h : Hits H n) : a n=R n := by
    obtain ⟨j,hj,rfl⟩ := h
    rw [agree_all lex _ F_pos,f_H hj,R_H]
  have hE (k : ℕ) : a (c k)=V k-E k := by
    rw [c_eq,agree_all lex _ F_pos,f_E]
  refine ⟨fun n hn hnE => ?_,fun k => ?_,fun k => ?_⟩
  · have h := (partH hn).2 fun ⟨k,hk⟩ => hnE k ((c_eq _).trans hk)
    rw [hhit h,floor_sum]
    omega
  · rw [hE,U_eq,c_eq,Nat.cast_sub (E_lt_V k).le]
  · have ht : a (c k)+c k = V k := by rw [hE,c_eq]; have := E_lt_V k; omega
    have hz : C k=V k+R (V k) := (trip_spec k).1.trans (Z_eq k)
    refine ⟨?_,?_,?_⟩
    · rw [Nat.add_assoc,ht,hhit ((imageH F_pos).2 (Or.inr ⟨k,rfl⟩)),hz,Nat.add_comm]
    · rw [ht,hz,floor_sum,Nat.cast_add]
    · rw [U_eq,Int.cast_natCast,hz,floor_sum,Nat.cast_add]

end
