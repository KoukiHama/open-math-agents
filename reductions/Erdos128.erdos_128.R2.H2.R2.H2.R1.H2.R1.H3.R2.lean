import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1
import Mathlib
/-
Every higher Vega index, every core fibre distribution, and all graphs
homomorphic into the template with total core mass between 4/5 and 19/20
have an actual sparse floor-half if each of eight shell fibres is at least
99 percent of their mean. Arbitrary edges may be missing, and odd orders and
empty core fibres are included. A finite circular-window construction together
with approximation by integer multiplicities proves a real weighted window of
any prescribed mass that controls its ordered edge price and simultaneously
contains or misses a whole canonical colour. This handles the high-core
region where a single chronological cap relaxation is not sufficient. In the
two remaining exact cylinder charts, direct allocations and independent-set
witnesses are supplemented by five- or six-class shell selections on six
guarded faces, with rational linear implications verified in the kernel.
No minimum-degree assumption, priority claim, or claim to the complete
Erdos question or arbitrary higher Vega weights. Bedenknecht, Mota, Reiher
and Schacht (arXiv:1609.05712), Razborov's two-fifths independent-set
criterion, @sanchan for the template, @sbeurms (#191470) for the weighted
reduction, @bigdegenenergy and @damred (#260573) for graph rounding.
@damred also developed the previous chronological charts, exact circular
face proof, the new peripheral certifications and the formalization.
Compare Bispo, Mendonca and Mota (arXiv:2612.17292) for minimum degree >n/3.
-/
-- Credit: @damred, @sanchan, @sbeurms, @bigdegenenergy
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H3_R2
open scoped Classical
namespace VegaChronBudgetJan2
open Finset
private abbrev S := Fin 14
private def adj (i j:S) : Bool :=
  if i.val<6 ∧ j.val<6 then
    if i.val/3=j.val/3 then decide (i.val%3≠ j.val%3)
    else if i.val<3 then decide (j.val%3=(i.val+1)%3) else decide (i.val%3=(j.val+1)%3)
  else if i.val<6 then decide (j.val<12 ∧ (j.val-6)%3=i.val%3)
  else if j.val<6 then decide (i.val<12 ∧ (i.val-6)%3=j.val%3)
  else if i.val<12 ∧ j.val<12 then decide (((i.val-6+1)%6=j.val-6) ∨ ((j.val-6+1)%6=i.val-6))
  else if i.val<12 then decide (j.val=12+(i.val-6)%2)
  else if j.val<12 then decide (i.val=12+(j.val-6)%2)
  else decide (i≠ j)
private def key (i:S) : Fin 7 := ⟨min i.val 6,by omega⟩
private def slot (a b c d e f t:ℝ) : Fin 7→ℝ := ![a,b,c,d,e,f,t]
private def good (C:Fin 7→ℝ) : Prop :=
  ∃ x:S→ℝ,(∀i,0≤ x i ∧ x i≤ C (key i)) ∧ (∑i,x i)=1/2 ∧
    25*(∑i,∑j,if adj i j then x i*x j else 0)≤1

private def readN (a:Array ℕ) {n:ℕ} (i:Fin n) : ℕ := a[i.val]?.getD 0
private def check (D:ℕ) (cap x:Array ℕ) : Bool := decide (
    0< D ∧ (∀i:S,readN x i≤ readN cap (key i)) ∧
    2*(∑i:S,readN x i)=D ∧
    25*(∑i:S,∑j:S,if adj i j then readN x i*readN x j else 0)≤ D^2)

theorem certified (D:ℕ) (c a:Array ℕ) (yes:check D c a=true) (C:Fin 7→ℝ)
    (bound:∀j,(readN c j:ℝ)≤(D:ℝ)*C j) : good C := by
  obtain ⟨dp,box,sz,pay⟩ := of_decide_eq_true yes
  let f:S→ℝ := fun i=>(readN a i:ℝ)/(D:ℝ)
  have pd:(0:ℝ)< D:=by exact_mod_cast dp
  refine ⟨f,?_,?_,?_⟩
  · intro i
    have le:(readN a i:ℝ)≤(readN c (key i):ℝ):=by exact_mod_cast box i
    exact ⟨div_nonneg (Nat.cast_nonneg _) pd.le,(div_le_iff₀ pd).mpr (by simpa only[mul_comm (C _) (D:ℝ)] using le.trans (bound _))⟩
  · have eq:(2:ℝ)*(∑i:S,(readN a i:ℝ))=D:=by exact_mod_cast sz
    dsimp only[f];rw[←Finset.sum_div,div_eq_div_iff pd.ne' (by norm_num : (2:ℝ)≠0)];linarith
  · have t (i j:S) : (D:ℝ)^2*(if adj i j then f i*f j else 0)=
        ((if adj i j then readN a i*readN a j else 0:ℕ):ℝ) := by
      by_cases h:adj i j=true
      · simp only[h,ite_true,f,Nat.cast_mul];field_simp
      · simp [h]
    have eq : (D:ℝ)^2*(∑i:S,∑j:S,if adj i j then f i*f j else 0)=
        ((∑i:S,∑j:S,if adj i j then readN a i*readN a j else 0:ℕ):ℝ) := by
      simp only [Finset.mul_sum,t,Nat.cast_sum]
    have pay' : (25:ℝ)*((∑i:S,∑j:S,if adj i j then readN a i*readN a j else 0:ℕ):ℝ)≤(D:ℝ)^2 := by exact_mod_cast pay
    rw [←eq] at pay'
    exact (le_of_mul_le_mul_left (a:=(D:ℝ)^2) (by nlinarith only [pay']) (sq_pos_of_pos pd))

theorem slot_bound (D:ℕ)(c a:Array ℕ)(yes:check D c a=true)
    (x₀ x₁ x₂ y₀ y₁ y₂ t:ℝ)
    (b₀:(readN c (0:Fin 7):ℝ)≤ D*x₀) (b₁:(readN c (1:Fin 7):ℝ)≤ D*x₁)
    (b₂:(readN c (2:Fin 7):ℝ)≤ D*x₂) (b₃:(readN c (3:Fin 7):ℝ)≤ D*y₀)
    (b₄:(readN c (4:Fin 7):ℝ)≤ D*y₁) (b₅:(readN c (5:Fin 7):ℝ)≤ D*y₂)
    (b₆:(readN c (6:Fin 7):ℝ)≤ D*t) : good (slot x₀ x₁ x₂ y₀ y₁ y₂ t) := by
  apply certified D c a yes
  intro j
  rcases j with ⟨j,hj⟩
  interval_cases j <;> assumption
end VegaChronBudgetJan2

namespace VegaChronShellBaseJan2
open VegaChronBudgetJan2
private def triple (a b c : ℝ) : Fin 3→ℝ := ![a,b,c]
private def atlas (a b c t : ℝ) : Prop := ∃ i:Fin 3,∃u:ℝ,0≤ u ∧ u≤1 ∧ ∀ x y z:ℝ,
  0≤ x→x≤ a→0≤ y→y≤ b→0≤ z→z≤ c→triple x y z i=u*triple a b c i→
  good (slot x y z (a-x) (b-y) (c-z) t)
end VegaChronShellBaseJan2

namespace VegaChronGridJan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2
private abbrev N := Fin 3 → ℕ
private abbrev R := Fin 3 → ℝ
private structure P where
  L : ℕ
  M : ℕ
  c : N
  t : ℕ

/-- The conservative integer numerators under each changing prefix box. -/
private def raw (p:P) (l h:N) : Fin 7→ℕ :=
  ![p.c 0*l 0,p.c 1*l 1,p.c 2*l 2,p.c 0*(p.M-h 0),
    p.c 1*(p.M-h 1),p.c 2*(p.M-h 2),p.t*p.M]
private def target (a x:R)(t:ℝ) : Fin 7→ℝ :=
   slot (x 0) (x 1) (x 2) (a 0-x 0) (a 1-x 1) (a 2-x 2) t

private structure Box (p:P)(a x:R)(l h:N) : Prop where
  low : ∀j,(l j:ℝ)*a j≤ p.M*x j
  high : ∀j,(p.M:ℝ)*x j≤(h j:ℝ)*a j
  cap : ∀j,h j≤ p.M

theorem raw_bound (p:P)(a x:R)(t:ℝ)(l h:N)
    (base:∀j,(p.c j:ℝ)≤ p.L*a j)(shell:(p.t:ℝ)≤ p.L*t)(box:Box p a x l h) :
    ∀j,(raw p l h j:ℝ)≤(p.L:ℝ)*p.M*target a x t j := by
  have early (k:Fin 3) : (p.c k:ℝ)*l k≤(p.L:ℝ)*p.M*x k := by
    have e:=mul_le_mul_of_nonneg_right (base k) (Nat.cast_nonneg (l k):0≤(l k:ℝ))
    have f:=mul_le_mul_of_nonneg_left (box.low k) (Nat.cast_nonneg p.L:0≤(p.L:ℝ))
    nlinarith only [e,f]
  have late (k:Fin 3) : (p.c k:ℝ)*(p.M-h k:ℕ)≤(p.L:ℝ)*p.M*(a k-x k) := by
    have hk:((p.M-h k:ℕ):ℝ)=(p.M:ℝ)-h k := Nat.cast_sub (box.cap k)
    have e:=mul_le_mul_of_nonneg_right (base k) (Nat.cast_nonneg (p.M-h k):0≤((p.M-h k:ℕ):ℝ))
    rw [hk] at e ⊢
    have f:=mul_le_mul_of_nonneg_left (box.high k) (Nat.cast_nonneg p.L:0≤(p.L:ℝ))
    nlinarith only [e,f]
  have tail : (p.t:ℝ)*p.M≤(p.L:ℝ)*p.M*t := by
    have hh:=mul_le_mul_of_nonneg_right shell (Nat.cast_nonneg p.M:0≤(p.M:ℝ))
    nlinarith only [hh]
  intro j
  fin_cases j <;> norm_num [raw,target,slot] <;> first | apply early | apply late | exact tail

private inductive Tree where
  | leaf (d:ℕ) (cap out:Array ℕ)
  | fork (j:Fin 3)(mid:ℕ)(left right:Tree)

private def Tree.ok (p:P)(l h:N) : Tree→Bool
  | .leaf d cap out => check d cap out && decide (∀j:Fin 7, readN cap j * (p.L*p.M) ≤ d*raw p l h j)
  | .fork j mid x y => decide (mid≤ h j) && x.ok p l (Function.update h j mid) && y.ok p (Function.update l j mid) h

theorem Tree.sound (p:P)(l h:N)(s:Tree)(ok:s.ok p l h=true)(a x:R)(t:ℝ)
    (lp:0< p.L)(mp:0< p.M)(base:∀j,(p.c j:ℝ)≤ p.L*a j)(shell:(p.t:ℝ)≤ p.L*t)
    (box:Box p a x l h) : good (target a x t) := by
  induction s generalizing l h with
  | leaf d cap out =>
    obtain ⟨test,lo⟩:=Bool.and_eq_true_iff.mp ok
    apply certified d cap out test
    intro j
    have hh: (readN cap j:ℝ)*((p.L:ℝ)*p.M)≤(d:ℝ)*(raw p l h j:ℝ) := by exact_mod_cast (of_decide_eq_true lo) j
    have hh':=(mul_le_mul_of_nonneg_left (raw_bound p a x t l h base shell box j) (Nat.cast_nonneg d:0≤(d:ℝ)))
    have pos':0<(p.L:ℝ)*p.M := mul_pos (by exact_mod_cast lp) (by exact_mod_cast mp)
    exact (le_of_mul_le_mul_right (a:=(p.L:ℝ)*p.M) (by nlinarith only [hh,hh']) pos')
  | fork j mid s₁ s₂ ih₁ ih₂ =>
    obtain ⟨xy,oy⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨om,ox⟩:=Bool.and_eq_true_iff.mp xy
    have hm:mid≤ h j:=of_decide_eq_true om
    by_cases cut : (p.M:ℝ)*x j≤(mid:ℝ)*a j
    · apply ih₁ l _ ox
      refine ⟨box.low,?_,?_⟩
      · intro k; by_cases eq:k=j
        · subst k; simpa using cut
        · simpa [Function.update_of_ne eq] using box.high k
      · intro k;by_cases eq:k=j
        · subst k;simpa using hm.trans (box.cap j)
        · simpa [Function.update_of_ne eq] using box.cap k
    · apply ih₂ _ h oy
      refine ⟨?_,box.high,box.cap⟩
      intro k;by_cases eq:k=j
      · subst k;simpa using (le_of_not_ge cut)
      · simpa [Function.update_of_ne eq] using box.low k
end VegaChronGridJan2

namespace VegaChronGridRootJan2
open VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronGridJan2
private def lower (i:Fin 3)(u:ℕ) : N := fun j=> if j=i then u else 0
private def upper (p:P)(i:Fin 3)(u:ℕ) : N := fun j=> if j=i then u else p.M
theorem block (p:P)(lp:0< p.L)(mp:0< p.M)(i:Fin 3)(u:ℕ)(um:u≤ p.M)(s:Tree)
    (ok:s.ok p (lower i u) (upper p i u)=true)(a b c t:ℝ)
    (lo₀:(p.c 0:ℝ)≤ p.L*a)(lo₁:(p.c 1:ℝ)≤ p.L*b)(lo₂:(p.c 2:ℝ)≤ p.L*c)
    (lst:(p.t:ℝ)≤ p.L*t):atlas a b c t := by
  let A:R:=triple a b c
  have pm:(0:ℝ)< p.M:=by exact_mod_cast mp
  refine ⟨i,(u:ℝ)/p.M,div_nonneg (Nat.cast_nonneg _) pm.le,(div_le_one pm).mpr (by exact_mod_cast um),?_⟩
  intro x y z hx0 hxa hy0 hyb hz0 hzc mid
  let X:R:=triple x y z
  have nonneg: ∀j,0≤ X j:=by intro j;fin_cases j <;> assumption
  have le:∀j,X j≤ A j:=by intro j;fin_cases j <;> assumption
  have base:∀j,(p.c j:ℝ)≤ p.L*A j:=by intro j;fin_cases j <;> assumption
  change X i=(u:ℝ)/(p.M:ℝ)*A i at mid
  have meq:(p.M:ℝ)*X i=(u:ℝ)*A i:=by rw[mid];field_simp
  apply Tree.sound p _ _ s ok A X t lp mp base lst
  refine ⟨?_,?_,?_⟩
  · intro j;by_cases eq:j=i
    · subst j; simpa [lower] using meq.ge
    · simpa [lower,eq] using (mul_nonneg pm.le (nonneg j))
  · intro j;by_cases eq:j=i
    · subst j; simpa [upper] using meq.le
    · simpa [upper,eq] using (mul_le_mul_of_nonneg_left (le j) pm.le)
  · intro j;by_cases eq:j=i <;> simp [upper,eq,um]
end VegaChronGridRootJan2

namespace VegaChronMaskJan2
open Finset VegaChronBudgetJan2 VegaChronGridJan2 VegaChronGridRootJan2
/-- Each direct allocation saturates a mask of classes and uses one final pivot. -/
private inductive Scheme where
  | leaf (den take pivot:ℕ)
  | fork (j:Fin 3)(middle:ℕ)(left right:Scheme)
private def divisorCaps (p:P)(l h:N)(den:ℕ):Array ℕ :=
  Array.ofFn (fun j:Fin 7 => raw p l h j*den/(p.L*p.M))
private def allocation (c:Array ℕ)(den mask piv:ℕ):Array ℕ :=
  let v : S→ℕ:=fun i=> if mask.testBit i.val then readN c (key i) else 0
  let more:=den/2-(∑i:S,v i)
  Array.ofFn (fun i:S=> if i.val=piv then more else v i)
private def Scheme.expand (p:P)(l h:N): Scheme→Tree
  | .leaf den mask piv =>
    let c:=divisorCaps p l h den
    .leaf den c (allocation c den mask piv)
  | .fork j mid x y =>
    .fork j mid (x.expand p l (Function.update h j mid)) (y.expand p (Function.update l j mid) h)
private def cut (p:P)(i:Fin 3)(u:ℕ)(s:Scheme) : Tree := s.expand p (lower i u) (upper p i u)
end VegaChronMaskJan2

namespace VegaChronOuterBoxJan2
open VegaChronGridJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 Finset
private structure Rect where
 lo : N
 hi : N
private def Rect.upLo (b:Rect)(j:Fin 3)(v:ℕ):Rect:=⟨Function.update b.lo j v,b.hi⟩
private def Rect.upHi (b:Rect)(j:Fin 3)(v:ℕ):Rect:=⟨b.lo,Function.update b.hi j v⟩
private def Rect.holds (b:Rect)(K:ℕ)(v:Fin 3→ℝ):Prop:=∀j,(b.lo j:ℝ)≤ K*v j ∧ (K:ℝ)*v j≤ b.hi j
lemma kLo {b:Rect}{K r:ℕ}{j:Fin 3}{v:Fin 3→ℝ}(hh:b.holds K v)(x:(r:ℝ)≤ K*v j):(b.upLo j r).holds K v:=by
 intro k;by_cases eq:k=j
 · subst k;simp [Rect.upLo,x,(hh j).2]
 · simpa [Rect.upLo,Function.update_of_ne eq] using hh k
lemma kHi {b:Rect}{K r:ℕ}{j:Fin 3}{v:Fin 3→ℝ}(hh:b.holds K v)(x:(K:ℝ)*v j≤ r):(b.upHi j r).holds K v:=by
 intro k;by_cases eq:k=j
 · subst k;simp [Rect.upHi,x,(hh j).1]
 · simpa [Rect.upHi,Function.update_of_ne eq] using hh k

private def order (b:Rect)(i j:Fin 3):Rect := (b.upLo i (max (b.lo i) (b.lo j))).upHi j (min (b.hi i) (b.hi j))
lemma order_sound {b:Rect}{K v i j} (hh:b.holds K v)(ord:v j≤ v i):(order b i j).holds K v:=by
 have a:=mul_le_mul_of_nonneg_left ord (Nat.cast_nonneg K:0≤(K:ℝ))
 apply kHi (kLo hh ?_) ?_
 · exact_mod_cast (show (max (b.lo i:ℝ) (b.lo j:ℝ))≤(K:ℝ)*v i from max_le (hh i).1 ((hh j).1.trans a))
 · exact_mod_cast (show (K:ℝ)*v j≤(min (b.hi i:ℝ) (b.hi j:ℝ)) from le_min (a.trans (hh i).2) (hh j).2)

private def sumCut (L H:ℕ)(b:Rect)(i j k:Fin 3):Rect:=
 (b.upLo i (max (b.lo i) (L-(b.hi j+b.hi k)))).upHi i (min (b.hi i) (H-(b.lo j+b.lo k)))
private lemma relaxSub (a b:ℕ)(x:ℝ)(xp:0≤ x)(le:(a:ℝ)-b≤ x):((a-b:ℕ):ℝ)≤ x:=by
 by_cases h:b≤ a
 · rwa[Nat.cast_sub h]
 · have z:a-b=0:=by omega
   simp[z,xp]
private lemma subLimit (a b:ℕ)(x:ℝ)(le:x≤(a:ℝ)-b):x≤((a-b:ℕ):ℝ):=by
 by_cases h:b≤ a
 · rwa[Nat.cast_sub h]
 · have z:a-b=0:=by omega
   have ab:(a:ℝ)≤ b:=by exact_mod_cast le_of_not_ge h
   simp only[z,Nat.cast_zero];linarith
lemma sum_sound {b:Rect}{K L H:ℕ}{v:Fin 3→ℝ}{i j k:Fin 3}(hh:b.holds K v)
 (lo:(L:ℝ)≤(K:ℝ)*(v i+v j+v k))(hi:(K:ℝ)*(v i+v j+v k)≤ H): (sumCut L H b i j k).holds K v:=by
 have vp:0≤(K:ℝ)*v i:=(Nat.cast_nonneg _).trans (hh i).1
 apply kHi (kLo hh ?_) ?_
 · rw[Nat.cast_max];apply max_le (hh i).1;apply relaxSub _ _ _ vp;push_cast;linarith only [lo,(hh j).2,(hh k).2]
 · rw[Nat.cast_min];apply le_min (hh i).2;apply subLimit;push_cast;linarith only [hi,(hh j).1,(hh k).1]

private def once (L H:ℕ)(b:Rect):Rect:=let b':=order (order b 0 1) 1 2;sumCut L H (sumCut L H (sumCut L H b' 0 1 2) 1 0 2) 2 0 1
private def clip (L H:ℕ) (b:Rect):Rect:=once L H (once L H (once L H (once L H b)))
private structure Band (K L H:ℕ)(v:Fin 3→ℝ) : Prop where
 ba : v 1≤ v 0
 cb : v 2≤ v 1
 lo : (L:ℝ)≤ K*(v 0+v 1+v 2)
 hi : (K:ℝ)*(v 0+v 1+v 2)≤ H
lemma once_sound {b:Rect}{K v L H} (hh:b.holds K v)(bg:Band K L H v): (once L H b).holds K v:=by
 have w:=order_sound (order_sound hh bg.ba) bg.cb
 have w0:=sum_sound (i:=0) (j:=1) (k:=2) w bg.lo bg.hi
 have w1:=sum_sound (L:=L) (H:=H) (i:=1) (j:=0) (k:=2) w0 (by linarith only[bg.lo]) (by linarith only[bg.hi])
 exact sum_sound (L:=L) (H:=H) (i:=2) (j:=0) (k:=1) w1 (by linarith only[bg.lo]) (by linarith only[bg.hi])
lemma clip_sound {b:Rect}{K v L H}(hh:b.holds K v)(bg:Band K L H v):(clip L H b).holds K v:=
 once_sound (once_sound (once_sound (once_sound hh bg) bg) bg) bg
end VegaChronOuterBoxJan2

namespace VegaClockMedianJan2
open Finset
private def massBefore {V:Type} [Fintype V] (w:V→ℝ) (clock:V→ℕ) (k:ℕ) : ℝ :=
  ∑ v, if clock v< k then w v else 0
private def rate (t:ℕ) (f:ℝ) (s:ℕ) : ℝ := if s< t then 1 else if s=t then f else 0
lemma rate_box (t s:ℕ) (f:ℝ) (f0:0≤ f) (f1:f≤1) : 0≤ rate t f s ∧ rate t f s≤1 := by
  unfold rate;split_ifs <;> constructor <;> linarith
lemma ordered (t:ℕ) (f:ℝ) (u v:ℕ) (e:u< v) (hu:0<1-rate t f u) (hv:0< rate t f v) : False := by
  have a:t≤ u:=by by_contra! h;simp [rate,h] at hu
  have b:v≤ t:=by by_contra! h;simp [rate,not_lt_of_ge h.le,ne_of_gt h] at hv
  omega

theorem quantile {V:Type} [Fintype V] (w:V→ℝ) (clock:V→ℕ) (wn:∀v,0≤ w v) (mu:ℝ)
    (mz:0≤ mu) (ms:mu≤∑v,w v) :
    ∃t:ℕ,∃f:ℝ,0≤ f ∧ f≤1 ∧ ∑v,w v*rate t f (clock v)=mu := by
  classical
  by_cases z:mu=0
  · exact ⟨0,0,by norm_num,by norm_num,by simp [rate,z]⟩
  let L:=∑v,clock v
  have up (v:V):clock v< L+1:=by
    have le:clock v≤ L:=Finset.single_le_sum (f:=clock) (fun _ _=> Nat.zero_le _) (mem_univ v)
    omega
  have endp:massBefore w clock (L+1)=∑v,w v:=by unfold massBefore;simp only [if_pos (up _)]
  have ex:∃k,mu≤ massBefore w clock k:=⟨L+1,endp.symm ▸ ms⟩
  let k:=Nat.find ex
  have pos:0< k:=by
    by_contra! bad
    have e:k=0:=by omega
    have c:mu≤ massBefore w clock k:=Nat.find_spec ex
    rw [e] at c;simp [massBefore] at c;exact z (le_antisymm c mz)
  let t:=k-1
  have lt:t< k:=by unfold t;omega
  have hi:mu≤ massBefore w clock (t+1):=by
    have e:t+1=k:=by unfold t;omega
    rw [e];exact Nat.find_spec ex
  have lo:massBefore w clock t< mu:=lt_of_not_ge (Nat.find_min ex lt)
  let f:=(mu-massBefore w clock t)/(massBefore w clock (t+1)-massBefore w clock t)
  have dp:0< massBefore w clock (t+1)-massBefore w clock t:=by linarith
  have f0:0≤ f:=div_nonneg (by linarith) dp.le
  have f1:f≤1:=(div_le_one dp).mpr (by linarith)
  have rel (v:V) : w v*rate t f (clock v) =
      (if clock v< t then w v else 0)+f*((if clock v< t+1 then w v else 0)-(if clock v< t then w v else 0)) := by
    rcases lt_trichotomy (clock v) t with h|h|h
    · simp [rate,h,(by omega:clock v< t+1)]
    · simp [rate,h,mul_comm]
    · have k : ¬clock v< t+1 := by omega
      simp only [rate,if_neg (not_lt_of_ge h.le),if_neg (ne_of_gt h),if_neg k,mul_zero,sub_zero,add_zero]
  refine ⟨t,f,f0,f1,?_⟩
  simp_rw [rel];rw [sum_add_distrib,←mul_sum,sum_sub_distrib]
  change massBefore w clock t+f*(massBefore w clock (t+1)-massBefore w clock t)=mu
  dsimp only [f];field_simp;ring
end VegaClockMedianJan2

namespace VegaChronLabelsJan2
open Finset VegaChronBudgetJan2
private def core (i:Fin 3) (late:Bool) : S := ⟨(if late then 3 else 0)+i.val,by have := i.isLt;split_ifs <;> omega⟩
private def out (p:Fin 8) : S := ⟨6+p.val,by have := p.isLt;omega⟩
private def same (i:Fin 3) (p:Fin 8) : Bool := decide (p.val<6 ∧ p.val%3=i.val)
private def tail (p q:Fin 8) : Bool := adj (out p) (out q)
private abbrev Clock := (Fin 3×ℕ) ⊕ Fin 8
private def lab (v:Clock) (late:Bool) : S := match v with | .inl a => core a.1 late | .inr p=> out p
private def earlyRate (v:Clock) (t:ℕ) (f:ℝ) : ℝ := match v with | .inl a=> VegaClockMedianJan2.rate t f a.2 | .inr _=>1
private def gain (v:Clock) (t:ℕ) (f:ℝ) (late:Bool) : ℝ :=
  if late then 1-earlyRate v t f else earlyRate v t f
private def edge : Clock→Clock→Prop
  | .inl a,.inl b => (b.1=a.1+1 ∧ a.2< b.2) ∨ (a.1=b.1+1 ∧ b.2< a.2)
  | .inl a,.inr q | .inr q,.inl a => same a.1 q=true
  | .inr p,.inr q => tail p q=true
private lemma core_ok : ∀ i j:Fin 3,j=i+1→∀d e:Bool,(d=true→e=false→False)→adj (core i d) (core j e)=true := by decide +kernel
private lemma mix_ok : ∀i:Fin 3,∀p:Fin 8,∀b:Bool,same i p=true→adj (core i b) (out p)=true := by decide +kernel
private lemma sym : ∀i j:S,adj i j=adj j i := by decide +kernel
lemma gains (v:Clock)(t:ℕ)(f:ℝ)(f0:0≤ f)(f1:f≤1)(d:Bool) : 0≤ gain v t f d ∧ gain v t f d≤1 := by
  rcases v with v|v
  · have h:=VegaClockMedianJan2.rate_box t v.2 f f0 f1
    cases d <;> simp only [gain,earlyRate,Bool.false_eq_true,if_false,if_true] <;> constructor <;> linarith
  · cases d <;> norm_num [gain,earlyRate]
lemma cover (v u:Clock) (E:edge v u) (t:ℕ) (f:ℝ) (d e:Bool)
  (a:0< gain v t f d) (b:0< gain u t f e) : adj (lab v d) (lab u e)=true := by
  rcases v with v|v <;> rcases u with u|u
  · rcases E with h|h
    · apply core_ok v.1 u.1 h.1 d e
      rintro rfl rfl
      exact VegaClockMedianJan2.ordered t f v.2 u.2 h.2 a b
    · rw [sym]
      apply core_ok u.1 v.1 h.1 e d
      rintro rfl rfl
      exact VegaClockMedianJan2.ordered t f u.2 v.2 h.2 b a
  · exact mix_ok _ _ d E
  · rw [sym];exact mix_ok _ _ e E
  · exact E

lemma parts {V:Type} [Fintype V] (w:V→ℝ) (clk:V→Clock) (t:ℕ) (f:ℝ) (wn:∀v,0≤ w v)
    (f0:0≤ f) (f1:f≤1) :
    let a:= fun v i => (if lab (clk v) false=i then w v*gain (clk v) t f false else 0)+
                        (if lab (clk v) true=i then w v*gain (clk v) t f true else 0)
    (∀v i,0≤ a v i) ∧ (∀v,∑i,a v i≤ w v) ∧
    ∀v u,edge (clk v) (clk u)→∀i j,0< a v i→0< a u j→adj i j=true := by
  classical
  dsimp only
  constructor
  · intro v i;apply add_nonneg <;> split_ifs
    all_goals first | exact le_rfl | exact mul_nonneg (wn _) (gains _ _ _ f0 f1 _).1
  constructor
  · intro v
    rw [sum_add_distrib]
    simp only [sum_ite_eq,mem_univ,if_true,gain,Bool.false_eq_true,if_false]
    linarith
  · intro v u E i j ai aj
    have pos (v:V) (i:S) (h:0<(if lab (clk v) false=i then w v*gain (clk v) t f false else 0)+
                         (if lab (clk v) true=i then w v*gain (clk v) t f true else 0)) :
        ∃d:Bool,lab (clk v) d=i ∧ 0< gain (clk v) t f d := by
      by_cases a:0<(if lab (clk v) false=i then w v*gain (clk v) t f false else 0)
      · split_ifs at a with eq
        · exact ⟨false,eq,pos_of_mul_pos_right a (wn _)⟩
        · exact False.elim (lt_irrefl _ a)
      · have b:0<(if lab (clk v) true=i then w v*gain (clk v) t f true else 0):=by linarith
        split_ifs at b with eq
        · exact ⟨true,eq,pos_of_mul_pos_right b (wn _)⟩
        · exact False.elim (lt_irrefl _ b)
    obtain ⟨d,rfl,hd⟩ := pos _ _ ai
    obtain ⟨e,rfl,he⟩ := pos _ _ aj
    exact cover _ _ E _ _ _ _ hd he
end VegaChronLabelsJan2

namespace VegaClockPropagateJan2
open Finset
variable {V K : Type} [Fintype V] [Fintype K]

lemma exch (F:V→V→K→K→ℝ) :
  (∑v:V,∑u:V,∑i:K,∑j:K,F v u i j) = ∑i:K,∑j:K,∑v:V,∑u:V,F v u i j := by
  calc
    _ = ∑v:V,∑i:K,∑u:V,∑j:K,F v u i j := by
      apply sum_congr rfl;intro v _;rw [sum_comm]
    _ = ∑i:K,∑v:V,∑u:V,∑j:K,F v u i j := by rw [sum_comm]
    _ = ∑i:K,∑v:V,∑j:K,∑u:V,F v u i j := by
      apply sum_congr rfl;intro i _;apply sum_congr rfl;intro v _;rw [sum_comm]
    _ = _ := by apply sum_congr rfl;intro i _;rw [sum_comm]

/-- Pull a sparse payload back through a fractional, not necessarily deterministic, vertex labelling.
Only simultaneous positive sites of an actual edge need be allowed by the envelope. -/
theorem pull (R:V→V→Prop) [DecidableRel R] (A:K→K→Bool)
    (w:V→ℝ) (α:V→K→ℝ) (an:∀v i,0≤α v i) (row:∀v,∑i,α v i≤ w v)
    (hom:∀ v u,R v u→∀i j,0<α v i→0<α u j→A i j=true)
    (z:K→ℝ) (zb:∀i,0≤ z i ∧ z i≤∑v,α v i) (sz:(∑i,z i)=1/2)
    (pay:25*(∑i:K,∑j:K,if A i j then z i*z j else 0)≤1) :
    ∃s:V→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧
       25*(∑v:V,∑u:V,if R v u then s v*s u else 0)≤1 := by
  classical
  let m:=fun i:K=>∑v,α v i
  let t:=fun i:K=> z i/m i
  have mt (i:K) : 0≤ m i := sum_nonneg (fun _ _=> an _ _)
  have tb (i:K) : 0≤ t i ∧ t i≤1 := by
    refine ⟨div_nonneg (zb i).1 (mt i),?_⟩
    by_cases h:m i=0
    · simp [t,h]
    · exact (div_le_one (lt_of_le_of_ne (mt i) (Ne.symm h))).mpr (zb i).2
  let b:=fun v i=>α v i*t i
  let s:=fun v=>∑i,b v i
  have bn (v:V) (i:K):0≤ b v i:=mul_nonneg (an _ _) (tb _).1
  have ba (v:V) (i:K):b v i≤α v i:=by
    calc b v i=α v i*t i:=rfl
         _≤α v i*1:=mul_le_mul_of_nonneg_left (tb i).2 (an _ _)
         _=α v i:=mul_one _
  have cs (i:K): (∑v,b v i)=z i:=by
    dsimp only [b];rw [←sum_mul]
    change m i*(z i/m i)=z i
    by_cases h:m i=0
    · have e:z i=0:=le_antisymm (by simpa only[h] using (show z i≤ m i from (zb i).2)) (zb i).1
      simp [e]
    · exact mul_div_cancel₀ _ h
  have nn (v:V):0≤ s v:=sum_nonneg (fun _ _=> bn _ _)
  refine ⟨s,fun v=>⟨nn v,le_trans (sum_le_sum (fun i _=> ba v i)) (row v)⟩,?_,?_⟩
  · dsimp only[s];rw [sum_comm];simpa only[cs] using sz
  · let F:=fun v u i j=> if A i j then b v i*b u j else 0
    have one (v u:V) : (if R v u then s v*s u else 0)≤∑i,∑j,F v u i j := by
      by_cases h:R v u
      · rw [if_pos h];dsimp only [s];rw [sum_mul]
        apply sum_le_sum;intro i _;rw [mul_sum];apply sum_le_sum;intro j _
        by_cases e:A i j=true
        · simp only[F,e,ite_true,le_refl]
        · have zz:b v i*b u j=0:=by
            by_contra nz
            have p:0< b v i:=lt_of_le_of_ne (bn _ _) (fun zz=> nz (by rw [←zz,zero_mul]))
            have q:0< b u j:=lt_of_le_of_ne (bn _ _) (fun zz=> nz (by rw [←zz,mul_zero]))
            exact e (hom v u h i j (p.trans_le (ba _ _)) (q.trans_le (ba _ _)))
          simp [F,e,zz]
      · rw [if_neg h];apply sum_nonneg;intro i _;apply sum_nonneg;intro j _
        dsimp only [F];split_ifs
        · exact mul_nonneg (bn _ _) (bn _ _)
        · exact le_rfl
    have exactF (i j:K) : (∑v:V,∑u:V,F v u i j)=if A i j then z i*z j else 0 := by
      by_cases e:A i j=true
      · simp only [F,e,ite_true,←mul_sum,cs,←sum_mul]
      · simp [F,e]
    have bound:=sum_le_sum (s:=(univ:Finset V)) (fun v _=> sum_le_sum (s:=(univ:Finset V)) (fun u _=> one v u))
    rw [exch F] at bound
    simp only [exactF] at bound
    linarith
end VegaClockPropagateJan2

namespace VegaChronTemplateJan2
open Finset VegaChronLabelsJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2
open scoped Classical
variable {I : Type} [Fintype I]
private abbrev V (I:Type) := I ⊕ Fin 8
private def liftClk (c:I→Fin 3) (k:I→ℕ) : V I→Clock := Sum.elim (fun p=>.inl (c p,k p)) Sum.inr
private def group (w:V I→ℝ) (c:I→Fin 3) (j:Fin 3) (p:I) : ℝ := if c p=j then w (.inl p) else 0
private def X (w:V I→ℝ)(c:I→Fin 3)(j:Fin 3) : ℝ := ∑p,group w c j p
private def H (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(j:Fin 3) : ℝ :=
  ∑p,group w c j p*VegaClockMedianJan2.rate d f (k p)
private def A (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(v:V I)(i:S) : ℝ :=
  (if lab (liftClk c k v) false=i then w v*gain (liftClk c k v) d f false else 0)+
  (if lab (liftClk c k v) true=i then w v*gain (liftClk c k v) d f true else 0)
private lemma coreinj : ∀i j:Fin 3,∀d e:Bool,(core i d=core j e) ↔ (i=j ∧ d=e) := by decide +kernel
private lemma outinj : ∀p q:Fin 8,(out p=out q) ↔ p=q := by decide +kernel
private lemma dis : ∀i:Fin 3,∀p:Fin 8,∀d:Bool,out p≠ core i d := by decide +kernel
private lemma apart (i:Fin 3)(p:Fin 8)(d:Bool) : core i d≠ out p := Ne.symm (dis i p d)
private lemma cases14 : ∀j:S,(∃i:Fin 3,j=core i false) ∨ (∃i:Fin 3,j=core i true) ∨ (∃p:Fin 8,j=out p) := by decide +kernel
private lemma tailcol (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(q:Fin 8):
   (∑v:V I,A w c k d f v (out q))=w (.inr q) := by
   classical
   rw [Fintype.sum_sum_type]
   simp [A,liftClk,lab,gain,earlyRate,apart,outinj]
private lemma ecore (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(j:Fin 3):
  (∑v:V I,A w c k d f v (core j false))=H w c k d f j := by
  classical
  rw [Fintype.sum_sum_type]
  simp [A,liftClk,lab,gain,earlyRate,dis,coreinj,H,group,ite_mul]
private lemma lcore (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f:ℝ)(j:Fin 3):
  (∑v:V I,A w c k d f v (core j true))=X w c j-H w c k d f j := by
  classical
  rw [Fintype.sum_sum_type]
  simp only [A,liftClk,Sum.elim_inl,Sum.elim_inr,lab,dis,coreinj,Bool.false_ne_true,
    false_and,and_false,if_false,if_true,and_true,true_and,zero_add,add_zero,gain,earlyRate,
    Bool.false_eq_true,sub_self,mul_zero,Finset.sum_const_zero]
  dsimp only [X,H]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  by_cases h:c p=j <;> simp [h,group] <;> ring
private lemma se (a b c d e f t:ℝ)(i:Fin 3) :
  slot a b c d e f t (key (core i false))=triple a b c i := by fin_cases i <;> rfl
private lemma sl (a b c d e f t:ℝ)(i:Fin 3) :
  slot a b c d e f t (key (core i true))=triple d e f i := by fin_cases i <;> rfl
private lemma so (a b c d e f t:ℝ)(p:Fin 8) :
  slot a b c d e f t (key (out p))=t := by fin_cases p <;> rfl
private lemma tr (x:Fin 3→ℝ)(j:Fin 3):triple (x 0) (x 1) (x 2) j=x j := by fin_cases j <;> rfl
theorem caps (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)(d:ℕ)(f t:ℝ)(s:∀p,t≤ w (.inr p)):
    let x:=X w c
    let h:=H w c k d f
    ∀j:S,slot (h 0) (h 1) (h 2) (x 0-h 0) (x 1-h 1) (x 2-h 2) t (key j)≤
      ∑v:V I,A w c k d f v j := by
    dsimp only
    intro j
    rcases cases14 j with ⟨i,rfl⟩|⟨i,rfl⟩|⟨p,rfl⟩
    · rw [ecore,se,tr]
    · rw [lcore,sl,tr (fun j=> X w c j-H w c k d f j)]
    · rw [tailcol,so];exact s p
end VegaChronTemplateJan2

namespace VegaChronRealJan2
open Finset VegaChronTemplateJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronLabelsJan2
open scoped Classical
variable {I : Type} [Fintype I]
theorem real (R:V I→V I→Prop) [DecidableRel R] (w:V I→ℝ) (c:I→Fin 3) (k:I→ℕ)
    (wn:∀v,0≤ w v) (hom:∀ v u,R v u→edge (liftClk c k v) (liftClk c k u))
    (t:ℝ) (outside:∀p,t≤ w (.inr p))
    (policy:atlas (X w c 0) (X w c 1) (X w c 2) t) :
    ∃s:V I→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧
       25*(∑v:V I,∑u:V I,if R v u then s v*s u else 0)≤1 := by
  classical
  obtain ⟨i,u,u0,u1,pick⟩:=policy
  have gn (j:Fin 3)(p:I) : 0≤ group w c j p:=by dsimp only [group];split <;> first | exact wn _ | exact le_rfl
  have xn (j:Fin 3) : 0≤ X w c j:=sum_nonneg (fun p _=> gn _ _)
  have st:u*X w c i≤ X w c i:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right u1 (xn i)
  obtain ⟨d,f,f0,f1,atq⟩:=VegaClockMedianJan2.quantile (group w c i) k (gn i) (u*X w c i) (mul_nonneg u0 (xn i)) st
  let h:=H w c k d f
  have hb (j:Fin 3):0≤ h j ∧ h j≤ X w c j:=by
    constructor
    · exact sum_nonneg (fun p _=> mul_nonneg (gn j p) (VegaClockMedianJan2.rate_box d (k p) f f0 f1).1)
    · apply sum_le_sum;intro p _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (VegaClockMedianJan2.rate_box d (k p) f f0 f1).2 (gn j p)
  have tr (z:Fin 3→ℝ)(j:Fin 3):triple (z 0) (z 1) (z 2) j=z j:=by fin_cases j <;> rfl
  have atmed:triple (h 0) (h 1) (h 2) i=u*triple (X w c 0) (X w c 1) (X w c 2) i:=by rw [tr,tr];exact atq
  obtain ⟨z,zb,mass,pay⟩:=pick (h 0) (h 1) (h 2) (hb _).1 (hb _).2 (hb _).1 (hb _).2 (hb _).1 (hb _).2 atmed
  have cap:=caps w c k d f t outside
  obtain ⟨nn,row,inc⟩:=parts w (liftClk c k) d f wn f0 f1
  apply VegaClockPropagateJan2.pull R adj w (A w c k d f) nn row (fun v j e=> inc v j (hom v j e)) z _ mass pay
  exact fun j=>⟨(zb j).1,(zb j).2.trans (cap j)⟩
end VegaChronRealJan2

namespace TemplateRealLiftJan2
open Finset
open scoped Classical
variable {I:Type} [Fintype I] (A:I→I→Prop) [DecidableRel A]
private def cost (w:I→ℝ) : ℝ := ∑i,∑j,if A i j then w i*w j else 0
private def counts (w:I→ℕ) : ℕ := ∑i,∑j,if A i j then w i*w j else 0
theorem cc : Continuous (cost A) := by
  apply continuous_finsetSum; intro i _
  apply continuous_finsetSum; intro j _
  by_cases h:A i j
  · simp only[h,if_true]; fun_prop
  · simp only[h,if_false];exact continuous_const
theorem scaling (w:I→ℝ)(r:ℝ):cost A (fun i=> r*w i)=r^2*cost A w := by
  unfold cost
  simp only [Finset.mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  split_ifs <;> ring
theorem counts_cast (z:I→ℕ) : (counts A z:ℝ)=cost A (fun i=>(z i:ℝ)) := by
  unfold counts cost
  push_cast
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  split_ifs <;> simp
theorem lift (w:I→ℝ)(wn:∀i,0≤ w i)(one:(∑i,w i)=1)
  (natural:∀n:ℕ,0< n→let c:I→ℕ:=fun i=>⌊(n:ℝ)*w i⌋₊
    ∃z:I→ℕ,(∀i,z i≤ c i) ∧ (∑i,c i)≤2*(∑i,z i)+1 ∧ 25*counts A z≤(∑i,c i)^2) :
  ∃s:I→ℝ,(∀i,0≤ s i ∧ s i≤ w i) ∧ (∑i,s i)=1/2 ∧ 25*cost A s≤1 := by
  classical
  let K : Set (I→ℝ) := Set.Icc 0 w ∩ {v | 25*cost A v≤1}
  have compact : IsCompact K := isCompact_Icc.inter_right (isClosed_le (continuous_const.mul (cc A)) continuous_const)
  have k0 :(0:I→ℝ)∈K := by
    refine ⟨⟨le_rfl,wn⟩,?_⟩
    change 25*cost A _≤1
    simp [cost]
  have linear : Continuous (fun v:I→ℝ=>∑i,v i) := continuous_finsetSum _ (fun i _=> continuous_apply i)
  obtain ⟨v,hv,best⟩:=compact.exists_isMaxOn ⟨0,k0⟩ linear.continuousOn
  have mass : 1/2≤∑i,v i := by
    by_contra! h
    have gap:0<1-2*(∑i,v i):=by linarith
    obtain ⟨n,hN⟩:=exists_nat_gt (((Fintype.card I:ℝ)+1)/(1-2*(∑i,v i)))
    have num: (Fintype.card I:ℝ)+1<(n:ℝ)*(1-2*(∑i,v i)) := (div_lt_iff₀ gap).mp hN
    have hn:(0:ℝ)< n:=lt_trans (by positivity) hN
    have np:0< n:=by exact_mod_cast hn
    let c:I→ℕ:=fun i=>⌊(n:ℝ)*w i⌋₊
    obtain ⟨z,zb,zm,zp⟩:=natural n np
    change (∀i,z i≤ c i) at zb
    change (∑i,c i)≤2*(∑i,z i)+1 at zm
    change 25*counts A z≤(∑i,c i)^2 at zp
    have c0(i:I): (c i:ℝ)≤(n:ℝ)*w i := Nat.floor_le (mul_nonneg hn.le (wn i))
    have c1(i:I): (n:ℝ)*w i≤(c i:ℝ)+1 := (Nat.lt_floor_add_one _).le
    have ct : (∑i,(c i:ℝ))≤ n := by simpa only[←mul_sum,one,mul_one] using sum_le_sum (s:=univ) (fun i _=> c0 i)
    have cb : (n:ℝ)≤(∑i,(c i:ℝ))+Fintype.card I := by
      simpa only[←mul_sum,one,mul_one,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] using sum_le_sum (s:=univ) (fun i _=> c1 i)
    have zm' : (∑i,(c i:ℝ))≤2*(∑i,(z i:ℝ))+1 := by exact_mod_cast zm
    have zp' : 25*(counts A z:ℝ)≤(∑i,(c i:ℝ))^2:=by exact_mod_cast zp
    let y:I→ℝ:=fun i=>(n:ℝ)⁻¹*(z i:ℝ)
    have hy:y∈K := by
      refine ⟨⟨fun i=> mul_nonneg (inv_nonneg.mpr hn.le) (Nat.cast_nonneg _),?_⟩,?_⟩
      · intro i
        have zi:(z i:ℝ)≤ c i:=by exact_mod_cast zb i
        change (n:ℝ)⁻¹*z i≤ w i
        rw[←div_eq_inv_mul]; exact (div_le_iff₀ hn).mpr (by nlinarith only[zi,c0 i])
      · change 25*cost A (fun i=>(n:ℝ)⁻¹*(z i:ℝ))≤1
        rw[scaling,←counts_cast,inv_pow]
        have e:0≤∑i,(c i:ℝ):=sum_nonneg (fun _ _=> Nat.cast_nonneg _)
        have zq:=mul_self_le_mul_self e ct
        have z2:25*(counts A z:ℝ)≤(n:ℝ)^2:=by nlinarith only[zp',zq]
        calc 25*((n^2:ℝ)⁻¹*(counts A z:ℝ))=(25*(counts A z:ℝ))/(n:ℝ)^2 := by ring
             _ ≤ 1 := (div_le_one (sq_pos_of_pos hn)).mpr z2
    have best' : (∑i,y i)≤∑i,v i:=best hy
    change (∑i,(n:ℝ)⁻¹*(z i:ℝ))≤∑i,v i at best'
    rw [←mul_sum,←div_eq_inv_mul] at best'
    have vbig:=(div_le_iff₀ hn).mp best'
    nlinarith only[num,cb,zm',vbig]
  let r:ℝ:=(1/2)/(∑i,v i)
  have vp:0<∑i,v i:=by linarith
  have r0:0≤ r:=div_nonneg (by norm_num) vp.le
  have r1:r≤1:=(div_le_one vp).mpr mass
  have v0(i:I):0≤ v i:=hv.1.1 i
  have vb(i:I):v i≤ w i:=hv.1.2 i
  have ev:0≤ cost A v:=sum_nonneg fun i _=> sum_nonneg fun j _=> by split_ifs <;> positivity [v0 i,v0 j]
  have vle:25*cost A v≤1:=hv.2
  refine ⟨fun i=> r*v i,fun i=>⟨mul_nonneg r0 (v0 _), (mul_le_of_le_one_left (v0 i) r1).trans (vb i)⟩,?_,?_⟩
  · rw[←mul_sum];exact div_mul_cancel₀ _ vp.ne'
  · rw[scaling]
    have rr:r^2≤1:=by nlinarith only[mul_nonneg r0 (sub_nonneg.mpr r1),r1]
    nlinarith only[mul_le_mul_of_nonneg_right rr ev,vle]
end TemplateRealLiftJan2

namespace VegaHybridIndJan2
open Finset VegaChronBudgetJan2 VegaChronTemplateJan2 VegaChronLabelsJan2 VegaChronShellBaseJan2
open scoped Classical
variable {I K:Type} [Fintype I] [Fintype K]
private def Small (R:I→ I→ Prop)(w:I→ℝ):Prop:=∀J:Finset I,(∀v∈J,∀u∈J,¬R v u)→(∑u∈J,w u)<2/5
private def Large (C:Fin 7→ℝ):Prop:=∃J:Finset S,(∀i∈J,∀j∈J,adj i j=false) ∧ 2/5≤∑i∈J,C (key i)
private def known (C:Fin 7→ℝ):Prop:=good C ∨ Large C
private def middling (a b c t:ℝ):Prop:= ∃i:Fin 3,∃u:ℝ,0≤ u ∧ u≤1 ∧ ∀ x y z:ℝ,
  0≤ x→ x≤ a→0≤ y→ y≤ b→0≤ z→ z≤ c→ triple x y z i=u*triple a b c i→
  known (slot x y z (a-x) (b-y) (c-z) t)

theorem pull (R:I→ I→ Prop)(w:I→ℝ)(A:K→ K→ Bool)(v:I→ K→ℝ)
    (vn:∀i j,0≤ v i j)(row:∀i,∑j,v i j≤ w i)
    (hom:∀i j,R i j→∀a b,0< v i a→0< v j b→ A a b=true)
    (J:Finset K)(ind:∀a∈J,∀b∈J,A a b=false)(sm:Small R w):
    (∑j∈J,∑i,v i j)<2/5:=by
  classical
  let L:=univ.filter (fun i:I=>∃a∈J,0< v i a)
  have no(u:I)(hu:u∉L)(a:K)(ha:a∈J):v u a=0:=by
    by_contra ne
    exact hu (mem_filter.mpr ⟨mem_univ _,a,ha,lt_of_le_of_ne (vn _ _) (Ne.symm ne)⟩)
  have law : ∀u∈L,∀i∈L,¬R u i:=by
    intro u hu i hi e
    obtain ⟨a,ma,av⟩:=(mem_filter.mp hu).2
    obtain ⟨b,mb,bv⟩:=(mem_filter.mp hi).2
    have eq:=hom _ _ e a b av bv
    rw [ind a ma b mb] at eq
    exact Bool.noConfusion eq
  have cmp(u:I):(∑j∈J,v u j)≤(if u∈L then w u else 0):=by
    by_cases h:u∈L
    · rw [if_pos h]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ J) (fun j _ _=> vn u j)).trans (row u)
    · rw[if_neg h,sum_eq_zero (fun j hj=> no u h j hj)]
  have uu:=sum_le_sum (s:=(univ:Finset I)) (fun u _=> cmp u)
  rw [←sum_filter] at uu
  calc
    _=(∑u,∑j∈J,v u j):=sum_comm
    _ < 2/5 := uu.trans_lt (by simpa using sm L law)

theorem payload (R:V I→ V I→ Prop) [DecidableRel R] (w:V I→ℝ) (c:I→ Fin 3) (k:I→ℕ)
    (wn:∀v,0≤ w v) (hom:∀ v u,R v u→ edge (liftClk c k v) (liftClk c k u))
    (t:ℝ) (outside:∀p,t≤ w (.inr p))
    (sm:Small R w) (policy:middling (X w c 0) (X w c 1) (X w c 2) t) :
    ∃s:V I→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧
       25*(∑v:V I,∑u:V I,if R v u then s v*s u else 0)≤1 := by
  classical
  obtain ⟨i,u,u0,u1,pick⟩:=policy
  have gn (j:Fin 3)(p:I) : 0≤ group w c j p:=by dsimp only [group];split <;> first | exact wn _ | exact le_rfl
  have xn (j:Fin 3) : 0≤ X w c j:=sum_nonneg (fun p _=> gn _ _)
  have st:u*X w c i≤ X w c i:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right u1 (xn i)
  obtain ⟨d,f,f0,f1,atq⟩:=VegaClockMedianJan2.quantile (group w c i) k (gn i) (u*X w c i) (mul_nonneg u0 (xn i)) st
  let h:=H w c k d f
  have hb (j:Fin 3):0≤ h j ∧ h j≤ X w c j:=by
    constructor
    · exact sum_nonneg (fun p _=> mul_nonneg (gn j p) (VegaClockMedianJan2.rate_box d (k p) f f0 f1).1)
    · apply sum_le_sum;intro p _
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (VegaClockMedianJan2.rate_box d (k p) f f0 f1).2 (gn j p)
  have tr (z:Fin 3→ℝ)(j:Fin 3):triple (z 0) (z 1) (z 2) j=z j:=by fin_cases j <;> rfl
  have atmed:triple (h 0) (h 1) (h 2) i=u*triple (X w c 0) (X w c 1) (X w c 2) i:=by rw [tr,tr];exact atq
  have selected:=pick (h 0) (h 1) (h 2) (hb _).1 (hb _).2 (hb _).1 (hb _).2 (hb _).1 (hb _).2 atmed
  have cap:=caps w c k d f t outside
  obtain ⟨nn,row,inc⟩:=parts w (liftClk c k) d f wn f0 f1
  have actual : good (slot (h 0) (h 1) (h 2) (X w c 0-h 0) (X w c 1-h 1) (X w c 2-h 2) t):=by
    rcases selected with paid|⟨J,fam,num⟩
    · exact paid
    · have low:=VegaHybridIndJan2.pull R w adj (A w c k d f) nn row
        (fun v j e=> inc v j (hom v j e)) J fam sm
      exact False.elim ((not_le_of_gt low) (num.trans (sum_le_sum (fun j _=> cap j))))
  obtain ⟨z,zb,mass,pay⟩:=actual
  apply VegaClockPropagateJan2.pull R adj w (A w c k d f) nn row (fun v j e=> inc v j (hom v j e)) z _ mass pay
  exact fun j=>⟨(zb j).1,(zb j).2.trans (cap j)⟩
end VegaHybridIndJan2

namespace VegaChronFastJan2
open Finset VegaChronGridJan2 VegaChronMaskJan2 VegaChronBudgetJan2
private def nth (a:Array ℕ)(i:ℕ):ℕ:=a[i]?.getD 0
private def tot (x:Array ℕ):ℕ:=nth x 0 + nth x 1 + nth x 2 + nth x 3 + nth x 4 + nth x 5 + nth x 6 + nth x 7 + nth x 8 + nth x 9 + nth x 10 + nth x 11 + nth x 12 + nth x 13
private def pay (x:Array ℕ):ℕ:=nth x 0 * (nth x 1 + nth x 2 + nth x 4 + nth x 6 + nth x 9) + nth x 1 * (nth x 0 + nth x 2 + nth x 5 + nth x 7 + nth x 10) + nth x 2 * (nth x 0 + nth x 1 + nth x 3 + nth x 8 + nth x 11) + nth x 3 * (nth x 2 + nth x 4 + nth x 5 + nth x 6 + nth x 9) + nth x 4 * (nth x 0 + nth x 3 + nth x 5 + nth x 7 + nth x 10) + nth x 5 * (nth x 1 + nth x 3 + nth x 4 + nth x 8 + nth x 11) + nth x 6 * (nth x 0 + nth x 3 + nth x 7 + nth x 11 + nth x 12) + nth x 7 * (nth x 1 + nth x 4 + nth x 6 + nth x 8 + nth x 13) + nth x 8 * (nth x 2 + nth x 5 + nth x 7 + nth x 9 + nth x 12) + nth x 9 * (nth x 0 + nth x 3 + nth x 8 + nth x 10 + nth x 13) + nth x 10 * (nth x 1 + nth x 4 + nth x 9 + nth x 11 + nth x 12) + nth x 11 * (nth x 2 + nth x 5 + nth x 6 + nth x 10 + nth x 13) + nth x 12 * (nth x 6 + nth x 8 + nth x 10 + nth x 13) + nth x 13 * (nth x 7 + nth x 9 + nth x 11 + nth x 12)
private def cap (c x:Array ℕ):Prop:=nth x 0≤ nth c 0 ∧ nth x 1≤ nth c 1 ∧ nth x 2≤ nth c 2 ∧ nth x 3≤ nth c 3 ∧ nth x 4≤ nth c 4 ∧ nth x 5≤ nth c 5 ∧ nth x 6≤ nth c 6 ∧ nth x 7≤ nth c 6 ∧ nth x 8≤ nth c 6 ∧ nth x 9≤ nth c 6 ∧ nth x 10≤ nth c 6 ∧ nth x 11≤ nth c 6 ∧ nth x 12≤ nth c 6 ∧ nth x 13≤ nth c 6
private instance (c x:Array ℕ):Decidable (cap c x):=by unfold cap;infer_instance
private def fast (d:ℕ)(c x:Array ℕ):Bool:= decide (0< d ∧ cap c x ∧ 2*tot x=d ∧ 25*pay x≤ d^2)
theorem sumN (x:Array ℕ):(∑i:S,readN x i)=tot x:=by simp [S,Fin.sum_univ_succ,readN,tot,nth];ring
private theorem caps (c x:Array ℕ)(h:cap c x):∀i:S,readN x i≤ readN c (key i):=by
 unfold cap at h;rcases h with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
 intro i;fin_cases i <;> first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 | exact h7 | exact h8 | exact h9 | exact h10 | exact h11 | exact h12 | exact h13
private theorem row0 (x:Array ℕ):(∑j:S, if adj 0 j then readN x (0:S)*readN x j else 0)=nth x 0 * (nth x 1 + nth x 2 + nth x 4 + nth x 6 + nth x 9) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row1 (x:Array ℕ):(∑j:S, if adj 1 j then readN x (1:S)*readN x j else 0)=nth x 1 * (nth x 0 + nth x 2 + nth x 5 + nth x 7 + nth x 10) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row2 (x:Array ℕ):(∑j:S, if adj 2 j then readN x (2:S)*readN x j else 0)=nth x 2 * (nth x 0 + nth x 1 + nth x 3 + nth x 8 + nth x 11) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row3 (x:Array ℕ):(∑j:S, if adj 3 j then readN x (3:S)*readN x j else 0)=nth x 3 * (nth x 2 + nth x 4 + nth x 5 + nth x 6 + nth x 9) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row4 (x:Array ℕ):(∑j:S, if adj 4 j then readN x (4:S)*readN x j else 0)=nth x 4 * (nth x 0 + nth x 3 + nth x 5 + nth x 7 + nth x 10) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row5 (x:Array ℕ):(∑j:S, if adj 5 j then readN x (5:S)*readN x j else 0)=nth x 5 * (nth x 1 + nth x 3 + nth x 4 + nth x 8 + nth x 11) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row6 (x:Array ℕ):(∑j:S, if adj 6 j then readN x (6:S)*readN x j else 0)=nth x 6 * (nth x 0 + nth x 3 + nth x 7 + nth x 11 + nth x 12) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row7 (x:Array ℕ):(∑j:S, if adj 7 j then readN x (7:S)*readN x j else 0)=nth x 7 * (nth x 1 + nth x 4 + nth x 6 + nth x 8 + nth x 13) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row8 (x:Array ℕ):(∑j:S, if adj 8 j then readN x (8:S)*readN x j else 0)=nth x 8 * (nth x 2 + nth x 5 + nth x 7 + nth x 9 + nth x 12) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row9 (x:Array ℕ):(∑j:S, if adj 9 j then readN x (9:S)*readN x j else 0)=nth x 9 * (nth x 0 + nth x 3 + nth x 8 + nth x 10 + nth x 13) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row10 (x:Array ℕ):(∑j:S, if adj 10 j then readN x (10:S)*readN x j else 0)=nth x 10 * (nth x 1 + nth x 4 + nth x 9 + nth x 11 + nth x 12) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row11 (x:Array ℕ):(∑j:S, if adj 11 j then readN x (11:S)*readN x j else 0)=nth x 11 * (nth x 2 + nth x 5 + nth x 6 + nth x 10 + nth x 13) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row12 (x:Array ℕ):(∑j:S, if adj 12 j then readN x (12:S)*readN x j else 0)=nth x 12 * (nth x 6 + nth x 8 + nth x 10 + nth x 13) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
private theorem row13 (x:Array ℕ):(∑j:S, if adj 13 j then readN x (13:S)*readN x j else 0)=nth x 13 * (nth x 7 + nth x 9 + nth x 11 + nth x 12) := by
 simp +decide [S,Fin.sum_univ_succ,adj,nth,readN] <;> ring
theorem energy (x:Array ℕ):(∑i:S,∑j:S,if adj i j then readN x i*readN x j else 0)=pay x:=by
 let f:=fun i:S=>∑j:S,if adj i j then readN x i*readN x j else 0
 change (∑i:S,f i)=pay x
 have sm:(∑i:S,f i)=f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 :=by simp [S,Fin.sum_univ_succ];ring
 rw[sm];dsimp only [f];rw[row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13];rfl
theorem ready (d:ℕ)(c x:Array ℕ)(v:fast d c x=true):check d c x=true:=by
 obtain ⟨np,b,n,e⟩:=of_decide_eq_true v;apply decide_eq_true;exact ⟨np,caps c x b,by rw[sumN];exact n,by rw[energy];exact e⟩

private def inspect (p:P)(l h:N):Scheme→Bool
 | .leaf d m j => let c:=divisorCaps p l h d;fast d c (allocation c d m j)
 | .fork j v a b => decide (v≤ h j) && inspect p l (Function.update h j v) a && inspect p (Function.update l j v) h b
private lemma floors(p:P)(l h:N)(d:ℕ)(j:Fin 7):
 readN (divisorCaps p l h d) j*(p.L*p.M)≤ d*(raw p l h j):=by
 have eq:readN (divisorCaps p l h d) j=raw p l h j*d/(p.L*p.M):= by simp [readN,divisorCaps,j.isLt]
 rw[eq,mul_comm d];exact Nat.div_mul_le_self _ _
theorem checked (p:P)(s:Scheme)(l h:N)(pass:inspect p l h s=true):
 (s.expand p l h).ok p l h=true:=by
 induction s generalizing l h with
 | leaf d m j =>
   apply Bool.and_eq_true_iff.mpr
   exact ⟨ready _ _ _ pass,decide_eq_true (floors p l h d)⟩
 | fork j v a b ia ib =>
   obtain ⟨and,pb⟩:=Bool.and_eq_true_iff.mp pass
   obtain ⟨vv,pa⟩:=Bool.and_eq_true_iff.mp and
   exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨vv,ia _ _ pa⟩,ib _ _ pb⟩
end VegaChronFastJan2

namespace VegaHybridGridJan2
open Finset VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronGridJan2 VegaChronGridRootJan2
open VegaChronMaskJan2 VegaChronFastJan2 VegaHybridIndJan2
private def masked (m:ℕ)(i:S):Bool:=m.testBit i.val
private def honest (d:ℕ)(cc:Array ℕ)(m:ℕ) : Bool := decide (0< d ∧
  (∀i j:S,masked m i=true→ masked m j=true→ adj i j=false) ∧
  2*d≤5*(∑i:S,if masked m i then readN cc (key i) else 0))
theorem enough (d:ℕ)(cc:Array ℕ)(m:ℕ)(C:Fin 7→ℝ)(yes:honest d cc m=true)
    (bound:∀j,(readN cc j:ℝ)≤(d:ℝ)*C j):Large C:=by
  obtain ⟨dp,ind,ms⟩:=of_decide_eq_true yes
  let J:Finset S:=univ.filter (fun i=> masked m i=true)
  have ind' : ∀i∈J,∀j∈J,adj i j=false:=by intro i h j k;exact ind i j (mem_filter.mp h).2 (mem_filter.mp k).2
  have zm:2*d≤5*∑i∈J,readN cc (key i):=by simpa only[J,sum_filter] using ms
  have zr:(2:ℝ)*d≤5*∑i∈J,(readN cc (key i):ℝ):=by exact_mod_cast zm
  have du:=sum_le_sum (s:=J) (fun i _=> bound (key i))
  rw [←mul_sum] at du
  have dpos:(0:ℝ)< d:=by exact_mod_cast dp
  refine ⟨J,ind',?_⟩
  apply le_of_mul_le_mul_left (a:=(d:ℝ)) _ dpos
  nlinarith only[zr,du]

private def pass (p:P)(l h:N):Scheme→ Bool
 | .leaf d m j => let c:=divisorCaps p l h d
                  if j=14 then honest d c m else fast d c (allocation c d m j)
 | .fork j v a b => decide (v≤ h j) && pass p l (Function.update h j v) a && pass p (Function.update l j v) h b

private lemma floors(p:P)(l h:N)(d:ℕ)(j:Fin 7):
 readN (divisorCaps p l h d) j*(p.L*p.M)≤ d*(raw p l h j):=by
 have eq:readN (divisorCaps p l h d) j=raw p l h j*d/(p.L*p.M):= by simp [readN,divisorCaps,j.isLt]
 rw[eq,mul_comm d];exact Nat.div_mul_le_self _ _

theorem sound (p:P)(l h:N)(s:Scheme)(ok:pass p l h s=true)(a x:R)(t:ℝ)
  (lp:0< p.L)(mp:0< p.M)(base:∀j,(p.c j:ℝ)≤ p.L*a j)(shell:(p.t:ℝ)≤ p.L*t)
  (box:Box p a x l h): known (target a x t) := by
  induction s generalizing l h with
  | leaf d m j =>
    have ub (j:Fin 7) : (readN (divisorCaps p l h d) j:ℝ)≤(d:ℝ)*target a x t j:=by
      have hh: (readN (divisorCaps p l h d) j:ℝ)*((p.L:ℝ)*p.M)≤(d:ℝ)*(raw p l h j:ℝ) := by exact_mod_cast floors p l h d j
      have hh':=(mul_le_mul_of_nonneg_left (raw_bound p a x t l h base shell box j) (Nat.cast_nonneg d:0≤(d:ℝ)))
      have pos':0<(p.L:ℝ)*p.M := mul_pos (by exact_mod_cast lp) (by exact_mod_cast mp)
      exact (le_of_mul_le_mul_right (a:=(p.L:ℝ)*p.M) (by nlinarith only [hh,hh']) pos')
    by_cases ind:j=14
    · exact Or.inr (enough _ _ _ _ (by simpa only[pass,if_pos ind] using ok) ub)
    · exact Or.inl (certified _ _ _ (ready _ _ _ (by simpa only[pass,if_neg ind] using ok)) _ ub)
  | fork j mid s₁ s₂ ih₁ ih₂ =>
    obtain ⟨xy,oy⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨om,ox⟩:=Bool.and_eq_true_iff.mp xy
    have hm:mid≤ h j:=of_decide_eq_true om
    by_cases cut : (p.M:ℝ)*x j≤(mid:ℝ)*a j
    · apply ih₁ l _ ox
      refine ⟨box.low,?_,?_⟩
      · intro k; by_cases eq:k=j
        · subst k; simpa using cut
        · simpa [Function.update_of_ne eq] using box.high k
      · intro k;by_cases eq:k=j
        · subst k;simpa using hm.trans (box.cap j)
        · simpa [Function.update_of_ne eq] using box.cap k
    · apply ih₂ _ h oy
      refine ⟨?_,box.high,box.cap⟩
      intro k;by_cases eq:k=j
      · subst k;simpa using (le_of_not_ge cut)
      · simpa [Function.update_of_ne eq] using box.low k
theorem block (p:P)(lp:0< p.L)(mp:0< p.M)(i:Fin 3)(u:ℕ)(um:u≤ p.M)(s:Scheme)
    (ok:pass p (lower i u) (upper p i u) s=true)(a b c t:ℝ)
    (lo₀:(p.c 0:ℝ)≤ p.L*a)(lo₁:(p.c 1:ℝ)≤ p.L*b)(lo₂:(p.c 2:ℝ)≤ p.L*c)
    (lst:(p.t:ℝ)≤ p.L*t):middling a b c t := by
  let A:R:=triple a b c
  have pm:(0:ℝ)< p.M:=by exact_mod_cast mp
  refine ⟨i,(u:ℝ)/p.M,div_nonneg (Nat.cast_nonneg _) pm.le,(div_le_one pm).mpr (by exact_mod_cast um),?_⟩
  intro x y z hx0 hxa hy0 hyb hz0 hzc mid
  let X:R:=triple x y z
  have nonneg: ∀j,0≤ X j:=by intro j;fin_cases j <;> assumption
  have le:∀j,X j≤ A j:=by intro j;fin_cases j <;> assumption
  have base:∀j,(p.c j:ℝ)≤ p.L*A j:=by intro j;fin_cases j <;> assumption
  change X i=(u:ℝ)/(p.M:ℝ)*A i at mid
  have meq:(p.M:ℝ)*X i=(u:ℝ)*A i:=by rw[mid];field_simp
  apply sound p _ _ s ok A X t lp mp base lst
  refine ⟨?_,?_,?_⟩
  · intro j;by_cases eq:j=i
    · subst j; simpa [lower] using meq.ge
    · simpa [lower,eq] using (mul_nonneg pm.le (nonneg j))
  · intro j;by_cases eq:j=i
    · subst j; simpa [upper] using meq.le
    · simpa [upper,eq] using (mul_le_mul_of_nonneg_left (le j) pm.le)
  · intro j;by_cases eq:j=i <;> simp [upper,eq,um]
end VegaHybridGridJan2

namespace VegaChronSymJan2
open Finset VegaChronTemplateJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronLabelsJan2
open scoped Classical
private def col (a:Fin 3) (r:Bool) (j:Fin 3) : Fin 3 := if r then a-j else a+j
private def ax (a:Fin 3)(r:Bool) : Fin 3 := if r then a else -a
private def ring (a:Fin 3)(r:Bool)(p:Fin 8) : Fin 8 :=
  if h:p.val<6 then ⟨(4*a.val+(if r then 6-p.val else p.val))%6,by omega⟩ else p
private theorem lring : ∀a:Fin 3,∀r:Bool,∀p:Fin 8,ring (ax a r) r (ring a r p)=p := by decide +kernel
private theorem rring : ∀a:Fin 3,∀r:Bool,∀p:Fin 8,ring a r (ring (ax a r) r p)=p := by decide +kernel
private def te (a:Fin 3)(r:Bool):Fin 8≃Fin 8:=⟨ring a r,ring (ax a r) r,lring a r,rring a r⟩
lemma eqcol : ∀a:Fin 3,∀r:Bool,∀i j:Fin 3,(col a r i=j ↔ i=col (ax a r) r j) := by decide +kernel
private lemma step0 : ∀a i j:Fin 3,j=i+1→col a false j=col a false i+1 := by decide +kernel
private lemma step1 : ∀a i j:Fin 3,j=i+1→col a true i=col a true j+1 := by decide +kernel
private lemma star : ∀a:Fin 3,∀r:Bool,∀j:Fin 3,∀p:Fin 8,same j p→same (col a r j) (ring a r p) := by decide +kernel
private lemma circ : ∀a:Fin 3,∀r:Bool,∀p q:Fin 8,tail p q→tail (ring a r p) (ring a r q) := by decide +kernel
private def clk (a:Fin 3)(r:Bool)(M:ℕ) : Clock→Clock :=
  Sum.elim (fun p=>.inl (col a r p.1,if r then M-p.2 else p.2)) (fun p=>.inr (ring a r p))
private def inside (M:ℕ) : Clock→Prop := Sum.elim (fun p=> p.2≤ M) (fun _=> True)
theorem edge_map (a:Fin 3)(r:Bool)(M:ℕ)(v u:Clock)(vM:inside M v)(uM:inside M u)
    (e:edge v u):edge (clk a r M v) (clk a r M u) := by
  rcases v with v|v <;> rcases u with u|u
  · have vM':v.2≤ M:=vM
    have uM':u.2≤ M:=uM
    cases r
    · rcases e with h|h
      · exact Or.inl ⟨step0 _ _ _ h.1,h.2⟩
      · exact Or.inr ⟨step0 _ _ _ h.1,h.2⟩
    · rcases e with h|h
      · exact Or.inr ⟨step1 _ _ _ h.1,by change M-u.2< M-v.2;have := h.2;omega⟩
      · exact Or.inl ⟨step1 _ _ _ h.1,by change M-v.2< M-u.2;have := h.2;omega⟩
  · exact star _ _ _ _ e
  · exact star _ _ _ _ e
  · exact circ _ _ _ _ e
theorem sorted (w:Fin 3→ℝ) : ∃a:Fin 3,∃r:Bool,
    w (col (ax a r) r 1)≤ w (col (ax a r) r 0) ∧ w (col (ax a r) r 2)≤ w (col (ax a r) r 1) := by
  by_cases a:w 0≤ w 1 <;> by_cases b:w 1≤ w 2 <;> by_cases c:w 0≤ w 2
  all_goals first
    | refine ⟨0,false,?_⟩;change w 1≤ w 0 ∧ w 2≤ w 1;constructor <;> linarith
    | refine ⟨1,false,?_⟩;change w 0≤ w 2 ∧ w 1≤ w 0;constructor <;> linarith
    | refine ⟨2,false,?_⟩;change w 2≤ w 1 ∧ w 0≤ w 2;constructor <;> linarith
    | refine ⟨0,true,?_⟩;change w 2≤ w 0 ∧ w 1≤ w 2;constructor <;> linarith
    | refine ⟨1,true,?_⟩;change w 0≤ w 1 ∧ w 2≤ w 0;constructor <;> linarith
    | refine ⟨2,true,?_⟩;change w 1≤ w 2 ∧ w 0≤ w 1;constructor <;> linarith
variable {I:Type} [Fintype I]
private def e (a:Fin 3)(r:Bool) : V I≃V I := Equiv.sumCongr (Equiv.refl I) (te a r)
lemma colsum (w:V I→ℝ)(c:I→Fin 3)(a:Fin 3)(r:Bool)(j:Fin 3):
  X (fun v=> w ((e a r).symm v)) (fun p=> col a r (c p)) j = X w c (col (ax a r) r j) := by
  classical
  unfold X group;apply sum_congr rfl;intro p _;simp only [eqcol];rfl
end VegaChronSymJan2

namespace VegaChronSortRealJan2
open Finset VegaChronTemplateJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronLabelsJan2 VegaChronSymJan2
open scoped Classical
variable {I:Type} [Fintype I]
lemma total (w:V I→ℝ)(c:I→Fin 3):X w c 0+X w c 1+X w c 2=∑p:I,w (.inl p) := by
  classical
  unfold X;rw [←sum_add_distrib,←sum_add_distrib];apply sum_congr rfl;intro p _
  rcases h:c p with ⟨j,hj⟩
  interval_cases j <;> norm_num [group,h,Fin.ext_iff]
lemma lift_eq (c:I→Fin 3)(k:I→ℕ)(a:Fin 3)(r:Bool)(M:ℕ)(v:V I):
    liftClk (fun p=> col a r (c p)) (fun p=> if r then M-k p else k p) (e a r v)
     =clk a r M (liftClk c k v) := by cases v <;> rfl
theorem sorted_real (R:V I→V I→Prop) [DecidableRel R] (w:V I→ℝ)(c:I→Fin 3)(k:I→ℕ)
    (wn:∀v,0≤ w v) (hom:∀ v u,R v u→edge (liftClk c k v) (liftClk c k u))
    (t:ℝ)(outside:∀p,t≤ w (.inr p))
    (pick:∀x y z:ℝ,y≤ x→z≤ y→0≤ z→x+y+z=(∑p:I,w (.inl p))→atlas x y z t) :
    ∃s:V I→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧
       25*(∑v:V I,∑u:V I,if R v u then s v*s u else 0)≤1 := by
  classical
  obtain ⟨a,r,sb,sc⟩:=sorted (X w c)
  let E: V I≃V I:=e a r
  let w':V I→ℝ:=fun v=> w (E.symm v)
  let M:=∑p,k p
  let k':I→ℕ:=fun p=> if r then M-k p else k p
  let c':I→Fin 3:=fun p=> col a r (c p)
  let R':V I→V I→Prop:=fun v u=> R (E.symm v) (E.symm u)
  have bd (p:I):k p≤ M:=single_le_sum (f:=k) (fun _ _=> Nat.zero_le _) (mem_univ p)
  have ins (v:V I):inside M (liftClk c k v):=by cases v with
    | inl p=> exact bd p
    | inr p=> trivial
  have he (v:V I):liftClk c' k' v=clk a r M (liftClk c k (E.symm v)):=by
    obtain ⟨j,rfl⟩:=E.surjective v
    simpa only [Equiv.symm_apply_apply] using lift_eq c k a r M j
  have comp (v u:V I) (h:R' v u):edge (liftClk c' k' v) (liftClk c' k' u):=by
    rw [he,he];exact edge_map _ _ _ _ _ (ins _) (ins _) (hom _ _ h)
  have eq (j:Fin 3):X w' c' j=X w c (col (ax a r) r j):=colsum w c a r j
  have pos : 0≤ X w' c' 2:=by
    apply sum_nonneg;intro p _;dsimp only [group];split <;> first | exact wn _ | exact le_rfl
  have pl:=pick (X w' c' 0) (X w' c' 1) (X w' c' 2) (by rwa [eq,eq]) (by rwa [eq,eq]) pos (total w' c')
  obtain ⟨s,box,sz,pay⟩:=VegaChronRealJan2.real R' w' c' k' (fun v=> wn _) comp t (fun p=> outside _) pl
  refine ⟨fun v=> s (E v),?_,(E.sum_comp s).trans sz,?_⟩
  · intro v;simpa only [w',Equiv.symm_apply_apply] using box (E v)
  · let Q:=fun v u=> if R' v u then s v*s u else 0
    have q (v u:V I): (if R v u then s (E v)*s (E u) else 0)=Q (E v) (E u):=by simp [Q,R']
    simp_rw [q]
    simp only [E.sum_comp] 
    rw [E.sum_comp (fun j=>∑i,Q j i)]
    exact pay
end VegaChronSortRealJan2

namespace VegaRankJan2
open Finset
private abbrev Core (i:ℕ):=Fin (3*i-1)
private def shade (i:ℕ) (v:Core i):Fin 3:=if v.val< i then 0 else if v.val<2*i then 1 else 2
private def whenAt (i:ℕ) (v:Core i):ℕ:=if v.val< i then 3*v.val else if v.val<2*i then 3*(v.val-i)+1 else 3*(v.val-2*i)+2
private def circ (i:ℕ) (p q:Core i):Prop:=
 i≤(q.val+(3*i-1)-p.val)%(3*i-1) ∧ (q.val+(3*i-1)-p.val)%(3*i-1)≤2*i-1
private def step (p q:Fin 3×ℕ):Prop:=q.1=p.1+1 ∧ p.2< q.2
private def time (i:ℕ) (p:Core i):Fin 3×ℕ:=(shade i p,whenAt i p)
lemma remF {p q N:ℕ}(h:p≤ q) (hq:q< N):
 (q+N-p)%N=q-p:=by
 have e:q+N-p=q-p+N:=by omega
 rw[e,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
lemma remB {p q N:ℕ}(h:q< p) (hp:p< N):
 (q+N-p)%N=q+N-p:=Nat.mod_eq_of_lt (by omega)
private lemma succ_table : ∀a b:Fin 3,b=a+1→ a.val< b.val∨(a=2 ∧ b=0):=by decide
set_option maxHeartbeats 1000000 in
lemma circ_iff (i:ℕ) (hi:0< i) (p q:Core i):
 circ i p q↔step (time i p) (time i q)∨step (time i q) (time i p):=by
 have hp:=p.isLt;have hq:=q.isLt
 unfold circ step time
 dsimp only[Prod.fst,Prod.snd]
 by_cases ord:p.val≤ q.val
 · rw[remF ord hq]
   by_cases p0:p.val< i <;> by_cases p1:p.val<2*i <;> by_cases q0:q.val< i <;> by_cases q1:q.val<2*i <;>
      simp only[shade,whenAt,p0,p1,q0,q1,if_true,if_false] <;> norm_num <;> omega
 · rw[remB (by omega) hp]
   by_cases p0:p.val< i <;> by_cases p1:p.val<2*i <;> by_cases q0:q.val< i <;> by_cases q1:q.val<2*i <;>
      simp only[shade,whenAt,p0,p1,q0,q1,if_true,if_false] <;> norm_num <;> omega

end VegaRankJan2

namespace VegaChronGeomJan2
open Finset VegaChronTemplateJan2 VegaChronBudgetJan2 VegaChronShellBaseJan2 VegaChronLabelsJan2 VegaRankJan2
open scoped Classical
private def adjV (i:ℕ) : V (Core i)→V (Core i)→Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
      i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
      (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
private lemma same_tab : ∀j:Fin 3,∀p:Fin 8,
  same j p=true ↔ (((p.val=0∨p.val=3)∧j=0) ∨ ((p.val=4∨p.val=1)∧j=1) ∨ ((p.val=2∨p.val=5)∧j=2)) := by decide +kernel
private lemma mixed (i:ℕ)(v:Core i)(p:Fin 8)(e:adjV i (.inl v) (.inr p)):same (shade i v) p=true := by
  apply (same_tab _ _).mpr
  rcases e with ⟨h,k⟩|⟨h,a,b⟩|⟨h,k⟩
  · exact Or.inl ⟨h,by simp only[shade,if_pos k]⟩
  · exact Or.inr (Or.inl ⟨h,by simp only[shade,if_neg (not_lt_of_ge a),if_pos b]⟩)
  · exact Or.inr (Or.inr ⟨h,by simp only[shade,if_neg (show ¬ v.val < i by omega),if_neg (not_lt_of_ge k)]⟩)
private lemma shell : ∀p q:Fin 8,adjV 1 (.inr p) (.inr q)→tail p q = true := by
  intro p q;fin_cases p <;> fin_cases q <;> simp +decide [adjV,tail,adj,out]
theorem hom (i:ℕ)(hi:0 < i) (v u:V (Core i))(e:adjV i v u):
    edge (liftClk (shade i) (whenAt i) v) (liftClk (shade i) (whenAt i) u) := by
  rcases v with v|v <;> rcases u with u|u
  · exact (circ_iff i hi v u).mp e
  · exact mixed i v u e
  · exact mixed i u v e
  · exact shell v u e
end VegaChronGeomJan2

namespace VegaFaceLimitJan2
open Finset Filter Topology TemplateRealLiftJan2
open scoped Classical
variable {I:Type} [Fintype I]
private def Face (c:I→ Fin 3)(w s:I→ℝ):Prop:=∃k:Fin 3,(∀i,c i=k→ s i=0) ∨ (∀i,c i=k→ s i=w i)
theorem closed (c:I→ Fin 3):IsClosed {p:(I→ℝ)×(I→ℝ)|Face c p.1 p.2} := by
  classical
  simp only [Face,Set.setOf_exists,Set.setOf_or,Set.setOf_forall]
  apply isClosed_iUnion_of_finite; intro k
  apply IsClosed.union
  · apply isClosed_iInter;intro j
    apply isClosed_iInter; intro _
    exact isClosed_eq ((continuous_apply j).comp continuous_snd) continuous_const
  · apply isClosed_iInter;intro j
    apply isClosed_iInter; intro _
    exact isClosed_eq ((continuous_apply j).comp continuous_snd) ((continuous_apply j).comp continuous_fst)

theorem lift_sequence (c:I→ Fin 3) (A:I→ I→ Prop) [DecidableRel A] (w:I→ℝ) (m d:ℝ)
    (S W:ℕ→ I→ℝ)(B:ℕ→ℝ)(box:∀n i,0≤ S n i ∧ S n i≤ w i)
    (fa:∀n,Face c (W n) (S n))(tW:Tendsto W atTop (𝓝 w))
    (ms:Tendsto (fun n=>∑i,S n i) atTop (𝓝 m))(db:Tendsto B atTop (𝓝 d))
    (pay:∀n,25*cost A (S n)≤(B n)^2) :
    ∃s:I→ℝ,(∀i,0≤ s i ∧ s i≤ w i) ∧ (∑i,s i)=m ∧ 25*cost A s≤ d^2 ∧ Face c w s:=by
  classical
  obtain ⟨s,hs,p,pm,tp⟩:=(isCompact_Icc: IsCompact (Set.Icc (0:I→ℝ) w)).tendsto_subseq
    (fun n=> show S n ∈ Set.Icc (0:I→ℝ) w from ⟨fun i=>(box n i).1,fun i=>(box n i).2⟩)
  have ts : Tendsto (fun n=>∑i,S (p n) i) atTop (𝓝 (∑i,s i)) :=
    (continuous_finsetSum _ (fun i _=> continuous_apply i)).continuousAt.tendsto.comp tp
  have te : Tendsto (fun n=>(25:ℝ)*cost A (S (p n))) atTop (𝓝 (25*cost A s)) :=
    tendsto_const_nhds.mul ((cc A).continuousAt.tendsto.comp tp)
  refine ⟨s,fun i=>⟨hs.1 i,hs.2 i⟩,tendsto_nhds_unique ts (ms.comp pm.tendsto_atTop),?_,?_⟩
  · exact le_of_tendsto_of_tendsto' te ((db.comp pm.tendsto_atTop).pow 2) (fun n=> pay (p n))
  · apply (closed c).mem_of_tendsto ((tW.comp pm.tendsto_atTop).prodMk_nhds tp)
    exact Eventually.of_forall (fun n=> fa (p n))
end VegaFaceLimitJan2

namespace VegaHybridShellJan2
open Finset VegaChronLabelsJan2 VegaChronTemplateJan2 TemplateRealLiftJan2
open scoped Classical
variable {I:Type} [Fintype I]
private def picked (m:ℕ)(p:Fin 8):Bool:=m.testBit p.val
private def size (m:ℕ):ℕ:=∑p:Fin 8,if picked m p then 1 else 0
private def cnt (m:ℕ)(j:Fin 3):ℕ:=∑p:Fin 8,if picked m p && same j p then 1 else 0
private def twice (m:ℕ):ℕ:=∑p:Fin 8,∑u:Fin 8,if picked m p && picked m u && tail p u then 1 else 0
private def dots (m:ℕ)(a b c:ℝ):ℝ:=(cnt m 0:ℝ)*a+(cnt m 1:ℝ)*b+(cnt m 2:ℝ)*c
private noncomputable def fee (m:ℕ)(q B h₀ h₁ h₂:ℝ):ℝ:=q*dots m h₀ h₁ h₂+q^2*(twice m:ℝ)*B/2
private noncomputable def allowance (q Z x B:ℝ):ℝ:=(q-Z)*x/5+(32/25-(16/5-2*q+2*Z)^2/8)*B
private def parts (c:I→ Fin 3)(z:I→ℝ)(j:Fin 3):ℝ:=∑u,if c u=j then z u else 0
private def Result (R:V I→ V I→ Prop) [DecidableRel R] (w:V I→ℝ):Prop:=
   ∃s:V I→ℝ,(∀v,0≤ s v ∧ s v≤ w v) ∧ (∑v,s v)=1/2 ∧ 25*cost R s≤1
private def offer (a b c B q:ℝ)(r:ℕ):Prop :=
  let Z:=4-(r:ℝ)*q
  ∀h₀ h₁ h₂:ℝ,0≤ h₀→ h₀≤ a→0≤ h₁→ h₁≤ b→0≤ h₂→ h₂≤ c→ h₀+h₁+h₂=(a+b+c)/2+Z*B→
  (h₀=0 ∨ h₀=a ∨ h₁=0 ∨ h₁=b ∨ h₂=0 ∨ h₂=c)→
  ∃n:ℕ,size n=r ∧ fee n q B h₀ h₁ h₂≤ allowance q Z (a+b+c) B

lemma part_sum (c:I→ Fin 3)(v:I→ℝ):parts c v 0+parts c v 1+parts c v 2=∑u,v u:=by
  unfold parts;rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro j _
  rcases hv:c j with ⟨k,hk⟩;interval_cases k <;> norm_num [hv,Fin.ext_iff]
lemma part_box (c:I→ Fin 3)(w v:I→ℝ)(wb:∀u,0≤ v u ∧ v u≤ w u)(j:Fin 3):
  0≤ parts c v j ∧ parts c v j≤ parts c w j:=by
  refine ⟨sum_nonneg (fun k _=> by split_ifs;exact (wb _).1;exact le_rfl),
    sum_le_sum (fun k _=> by split_ifs;exact (wb _).2;exact le_rfl)⟩
lemma part_face (c:I→ Fin 3)(w v:I→ℝ)(h:VegaFaceLimitJan2.Face c w v):
  (parts c v 0=0 ∨ parts c v 0=parts c w 0 ∨
   parts c v 1=0 ∨ parts c v 1=parts c w 1 ∨
   parts c v 2=0 ∨ parts c v 2=parts c w 2):=by
  have some : ∃k:Fin 3,parts c v k=0 ∨ parts c v k=parts c w k:=by
    rcases h with ⟨k,none|all⟩
    · exact ⟨k,Or.inl (sum_eq_zero (fun j _=> by split_ifs with eq;exact none j eq;rfl))⟩
    · exact ⟨k,Or.inr (sum_congr rfl (fun j _=> by split_ifs with eq;exact all j eq;rfl))⟩
  rcases some with ⟨k,h⟩;fin_cases k <;> tauto
lemma charge (c:I→ Fin 3)(v:I→ℝ)(n:ℕ):
    (∑u,v u*(cnt n (c u):ℝ))=dots n (parts c v 0) (parts c v 1) (parts c v 2):=by
  unfold dots parts;rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro u _
  rcases ce:c u with ⟨j,hj⟩;interval_cases j <;> simp [ce] <;> ring

private def y (n:ℕ)(t:ℝ)(p:Fin 8):ℝ:=if picked n p then t else 0
lemma ysum (n:ℕ)(t:ℝ):(∑p:Fin 8,y n t p)=size n*t:=by
  unfold size;push_cast;rw[sum_mul];apply sum_congr rfl;intro p _;by_cases e:picked n p=true <;> simp[y,e]
lemma ytail (n:ℕ)(t:ℝ):
  (∑p:Fin 8,∑j:Fin 8,if tail p j then y n t p*y n t j else 0)=(twice n:ℝ)*t^2:=by
  unfold twice;push_cast;rw[sum_mul];apply sum_congr rfl;intro p _;rw[sum_mul];apply sum_congr rfl;intro j _
  by_cases a:picked n p=true <;> by_cases b:picked n j=true <;> by_cases e:tail p j=true <;> simp [a,b,e,y,pow_two]
lemma ymix (n:ℕ)(t:ℝ)(c:I→ Fin 3)(v:I→ℝ) :
   (∑u,∑p:Fin 8,if same (c u) p then v u*y n t p else 0)=
    t*dots n (parts c v 0) (parts c v 1) (parts c v 2):=by
  rw [←charge,mul_sum];apply sum_congr rfl;intro u _
  unfold cnt;push_cast;rw[mul_sum,mul_sum];apply sum_congr rfl;intro p _
  by_cases a:picked n p=true <;> by_cases b:same (c u) p=true <;> simp [a,b,y] <;> ring

theorem join (R:V I→ V I→ Prop) [DecidableRel R] (w:V I→ℝ)(c:I→ Fin 3)
    (wn:∀u,0≤ w u) (cross:∀u p,R (.inl u) (.inr p)→ same (c u) p=true)
    (rev:∀u p,R (.inr p) (.inl u)→ same (c u) p=true)
    (outer:∀p q,R (.inr p) (.inr q)→ tail p q=true)
    (x B q Z:ℝ)(xb:x+8*B=1)(bn:0≤ B)(qn:0≤ q)(cap:∀p,q*B≤ w (.inr p))
    (v:I→ℝ)(vb:∀u,0≤ v u ∧ v u≤ w (.inl u))(vs:(∑u,v u)=x/2+Z*B)
    (vc:4*cost (fun u j:I=> R (.inl u) (.inl j)) v≤(2/5-2*q*B+2*Z*B)^2)
    (n:ℕ)(zm:Z=4-(size n:ℝ)*q)
    (pay:fee n q B (parts c v 0) (parts c v 1) (parts c v 2)≤ allowance q Z x B): Result R w:=by
  classical
  let t:=q*B
  have tn:0≤ t:=mul_nonneg qn bn
  have yb(p:Fin 8):0≤ y n t p ∧ y n t p≤ w (.inr p):=by
    unfold y;split;exact ⟨tn,cap p⟩;exact ⟨le_rfl,wn _⟩
  let f:V I→ℝ:=Sum.elim v (y n t)
  have mono {P:Prop} [Decidable P] (b:Bool) (hp:P→ b=true) (l:ℝ)(nn:0≤ l):
      (if P then l else 0)≤(if b then l else 0):=by by_cases h:P <;> by_cases e:b=true <;> simp_all
  let val:=dots n (parts c v 0) (parts c v 1) (parts c v 2)
  have mix:(∑u:I,∑p:Fin 8,if R (.inl u) (.inr p) then v u*y n t p else 0)≤ t*val:=by
    rw [←ymix];apply sum_le_sum;intro u _;apply sum_le_sum;intro p _
    exact mono _ (cross u p) _ (mul_nonneg (vb u).1 (yb p).1)
  have rmx:(∑p:Fin 8,∑u:I,if R (.inr p) (.inl u) then y n t p*v u else 0)≤ t*val:=by
    rw[sum_comm,←ymix];apply sum_le_sum;intro u _;apply sum_le_sum;intro p _;rw[mul_comm (y n t p)]
    exact mono _ (rev u p) _ (mul_nonneg (vb u).1 (yb p).1)
  have shel:(∑p:Fin 8,∑j:Fin 8,if R (.inr p) (.inr j) then y n t p*y n t j else 0)≤(twice n:ℝ)*t^2:=by
    rw[←ytail];apply sum_le_sum;intro p _;apply sum_le_sum;intro j _
    exact mono _ (outer p j) _ (mul_nonneg (yb p).1 (yb j).1)
  refine ⟨f,?_,?_,?_⟩
  · intro j;cases j with | inl a=> exact vb a | inr p=> exact yb p
  · rw[Fintype.sum_sum_type];change (∑u,v u)+(∑p,y n t p)=1/2
    rw [ysum,vs,zm];unfold t;nlinarith only[xb]
  · have full:cost R f≤ cost (fun u j:I=> R (.inl u) (.inl j)) v+2*t*val+(twice n:ℝ)*t^2:=by
      unfold cost;rw[Fintype.sum_sum_type];simp_rw [Fintype.sum_sum_type,sum_add_distrib]
      dsimp only[f,Sum.elim_inl,Sum.elim_inr]
      linarith only[mix,rmx,shel]
    have eq:25*((2/5*x+(16/5-2*q+2*Z)*B)^2/4+2*B*allowance q Z x B)=(x+8*B)^2:=by unfold allowance;ring
    have d:2/5-2*q*B+2*Z*B=2/5*x+(16/5-2*q+2*Z)*B:=by linarith only[xb]
    rw[d] at vc;rw[xb,one_pow] at eq
    have price:=mul_le_mul_of_nonneg_left pay bn
    change B*(q*val+q^2*(twice n:ℝ)*B/2)≤ B*allowance q Z x B at price
    dsimp only[t] at full
    nlinarith only[vc,eq,price,full]
end VegaHybridShellJan2

namespace VegaHybridPlanJan2
open VegaHybridIndJan2 VegaHybridShellJan2
open VegaChronGridJan2 VegaChronGridRootJan2 VegaChronMaskJan2 VegaChronOuterBoxJan2 VegaChronShellBaseJan2 Finset
private def route (a b c t:ℝ):Prop:=middling a b c t ∨ 2/5≤ a+3*t ∨
  ∃r:ℕ,(r=5∨r=6) ∧ offer a b c (100*t/99) (99/100) r
private structure Tile where
 pg : P
 witness : ∀a b c t:ℝ,(pg.c 0:ℝ)≤ pg.L*a→(pg.c 1:ℝ)≤ pg.L*b→(pg.c 2:ℝ)≤ pg.L*c→(pg.t:ℝ)≤ pg.L*t→ middling a b c t
private structure Exception (K:ℕ) where
  rect : Rect
  witness : ∀a b c t:ℝ,rect.holds K (triple a b c)→8*100*t+99*(a+b+c)=99→ route a b c t
private inductive Plan (K:ℕ) where
 | extra (e:Exception K)
 | dead
 | atom (tile:Tile)
 | fork (j:Fin 3)(m:ℕ)(cert:Rect)(left right:Plan K)
private def s3 (n:N):ℕ:=n 0+n 1+n 2
private def Plan.ok (K L H Q D:ℕ)(b:Rect):Plan K→ Bool
 | .extra e => let c:=clip L H b;decide (Q=99 ∧ D=100 ∧ ∀j,e.rect.lo j≤ c.lo j ∧ c.hi j≤ e.rect.hi j)
 | .dead => let c:=clip L H b;decide ((∃j,c.hi j< c.lo j) ∨ s3 c.hi< L ∨ H< s3 c.lo)
 | .atom t => let c:=clip L H b;decide ((∀j,t.pg.c j*K≤ t.pg.L*c.lo j) ∧
          8*D*K*t.pg.t≤ Q*t.pg.L*(K-min H (s3 c.hi)))
 | .fork j m z x y => let c:=clip L H b;decide (∀j,z.lo j≤ c.lo j ∧ c.hi j≤ z.hi j) &&
       x.ok K L H Q D (z.upHi j m) && y.ok K L H Q D (z.upLo j m)
lemma nest {b z:Rect}{K v}(hh:b.holds K v)(sub:∀j,z.lo j≤ b.lo j ∧ b.hi j≤ z.hi j):z.holds K v:=by
 intro j;exact ⟨le_trans (by exact_mod_cast (sub j).1) (hh j).1,le_trans (hh j).2 (by exact_mod_cast (sub j).2)⟩
lemma area {b:Rect}{K a c d}(hh:b.holds K (triple a c d)):
 (s3 b.lo:ℝ)≤(K:ℝ)*(a+c+d) ∧ (K:ℝ)*(a+c+d)≤(s3 b.hi:ℝ):=by
 have u:=hh 0;have v:=hh 1;have w:=hh 2
 change (b.lo 0:ℝ)≤ K*a ∧ (K:ℝ)*a≤ b.hi 0 at u
 change (b.lo 1:ℝ)≤ K*c ∧ (K:ℝ)*c≤ b.hi 1 at v
 change (b.lo 2:ℝ)≤ K*d ∧ (K:ℝ)*d≤ b.hi 2 at w
 unfold s3;push_cast;constructor <;> linarith only[u.1,u.2,v.1,v.2,w.1,w.2]
lemma useAtom {b:Rect}{K L H Q D:ℕ}(kp:0< K)(dp:0< D)(hu:H≤ K)(a b' c t:ℝ)
 (bg:Band K L H (triple a b' c))(bal:8*(D:ℝ)*t+Q*(a+b'+c)=Q)(hh:b.holds K (triple a b' c))
 (p:Tile)(lo:∀j,p.pg.c j*K≤ p.pg.L*b.lo j)(fee:8*D*K*p.pg.t≤ Q*p.pg.L*(K-min H (s3 b.hi))):middling a b' c t:=by
 have kn:(0:ℝ)< K:=by exact_mod_cast kp
 have dn:(0:ℝ)< D:=by exact_mod_cast dp
 have each (j:Fin 3): (p.pg.c j:ℝ)≤(p.pg.L:ℝ)*(triple a b' c j):=by
   have h:(p.pg.c j:ℝ)*K≤(p.pg.L:ℝ)*b.lo j:=by exact_mod_cast lo j
   have f:=mul_le_mul_of_nonneg_left (hh j).1 (Nat.cast_nonneg p.pg.L:0≤(p.pg.L:ℝ))
   apply le_of_mul_le_mul_left (a:=(K:ℝ)) _ kn
   nlinarith only[h,f]
 apply p.witness a b' c t (each 0) (each 1) (each 2)
 let n:=min H (s3 b.hi)
 have wn:n≤ K:=(min_le_left _ _).trans hu
 have cast:((K-n:ℕ):ℝ)=(K:ℝ)-n:=Nat.cast_sub wn
 have h:8*(D:ℝ)*K*p.pg.t≤(Q:ℝ)*p.pg.L*(K-n:ℕ):=by exact_mod_cast fee
 rw[cast] at h
 have cap:(K:ℝ)*(a+b'+c)≤ n:=by
   change (K:ℝ)*(a+b'+c)≤(min H (s3 b.hi):ℕ)
   rw[Nat.cast_min];exact le_min bg.hi (area hh).2
 have v:=mul_le_mul_of_nonneg_left cap (show 0≤(Q:ℝ)*(p.pg.L:ℝ) by positivity)
 have gl:=congrArg (fun z:ℝ=> z*((p.pg.L:ℝ)*K)) bal
 have pos:0<8*(D:ℝ)*K:=by positivity
 apply le_of_mul_le_mul_left (a:=8*(D:ℝ)*K) _ pos
 change (8*(D:ℝ)*t+(Q:ℝ)*(a+b'+c))*((p.pg.L:ℝ)*K)=(Q:ℝ)*((p.pg.L:ℝ)*K) at gl
 nlinarith only[h,v,gl]

theorem Plan.sound (K L H Q D:ℕ)(kp:0< K)(dp:0< D)(hu:H≤ K)(z:Plan K)(a b c t:ℝ)
 (bg:Band K L H (triple a b c))(bal:8*(D:ℝ)*t+Q*(a+b+c)=Q)(B:Rect)(hh:B.holds K (triple a b c))
 (ok:z.ok K L H Q D B=true):route a b c t:=by
 induction z generalizing B with
 | extra e =>
   obtain ⟨eq₁,eq₂,inside⟩:=of_decide_eq_true ok
   subst Q;subst D
   exact e.witness a b c t (nest (clip_sound hh bg) inside) (by exact_mod_cast bal)
 | dead =>
   let C:=clip L H B
   have h : (∃j,C.hi j< C.lo j) ∨ s3 C.hi< L ∨ H< s3 C.lo :=of_decide_eq_true ok
   have hv:=clip_sound hh bg;have x:=area hv
   rcases h with ⟨j,e⟩|e|e
   · have k:(C.hi j:ℝ)< C.lo j:=by exact_mod_cast e
     exact False.elim (not_lt_of_ge ((hv j).1.trans (hv j).2) k)
   · have k:(s3 C.hi:ℝ)< L:=by exact_mod_cast e
     exact False.elim (not_lt_of_ge (bg.lo.trans x.2) k)
   · have k:(H:ℝ)< s3 C.lo:=by exact_mod_cast e
     exact False.elim (not_lt_of_ge (x.1.trans bg.hi) k)
 | atom p =>
   have s:=of_decide_eq_true ok
   exact Or.inl (useAtom kp dp hu a b c t bg bal (clip_sound hh bg) p s.1 s.2)
 | fork j m box x y ix iy =>
   obtain ⟨ow,oy⟩:=Bool.and_eq_true_iff.mp ok
   obtain ⟨oe,ox⟩:=Bool.and_eq_true_iff.mp ow
   have v:=nest (clip_sound hh bg) (of_decide_eq_true oe)
   by_cases cut : (K:ℝ)*triple a b c j≤ m
   · exact ix _ (kHi v cut) ox
   · exact iy _ (kLo v (le_of_not_ge cut)) oy

private def root (H:ℕ):Rect:=⟨fun _=>0,fun _=> H⟩
theorem finish (K L H Q D:ℕ)(kp:0< K)(dp:0< D)(hu:H≤ K)(z:Plan K)(ok:z.ok K L H Q D (root H)=true)
 (a b c t:ℝ)(hba:b≤ a)(hcb:c≤ b)(hc:0≤ c)(lo:(L:ℝ)≤ K*(a+b+c))(hi:(K:ℝ)*(a+b+c)≤ H)(bal:8*(D:ℝ)*t+Q*(a+b+c)=Q):route a b c t:=by
 have kn:(0:ℝ)≤ K:=Nat.cast_nonneg _
 apply Plan.sound K L H Q D kp dp hu z a b c t ⟨hba,hcb,lo,hi⟩ bal (root H) _ ok
 have xp : ∀j:Fin 3, 0≤ triple a b c j := by
   intro j;fin_cases j
   · exact (hc.trans hcb).trans hba
   · exact hc.trans hcb
   · exact hc
 have top : ∀j:Fin 3, triple a b c j≤ a+b+c := by
   intro j;fin_cases j
   · change a≤ a+b+c;linarith only[hc,hcb]
   · change b≤ a+b+c;linarith only[hc,hcb,hba]
   · change c≤ a+b+c;linarith only[hc,hcb,hba]
 intro j;change ((0:ℕ):ℝ)≤ (K:ℝ)*triple a b c j ∧ (K:ℝ)*triple a b c j≤ (H:ℝ)
 rw[Nat.cast_zero];exact ⟨mul_nonneg kn (xp j),(mul_le_mul_of_nonneg_left (top j) kn).trans hi⟩
end VegaHybridPlanJan2

namespace R27HighAlphaJan2
open Finset
open scoped Classical
noncomputable section
private theorem indep_ge_half_sparse {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (I : Finset V) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y) (hIw : 1 / 2 ≤ ∑ z ∈ I, w z) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  set α := ∑ z ∈ I, w z
  have hα_pos : 0 < α := by linarith
  have hc0 : 0 ≤ 1 / (2 * α) := by positivity
  have hc1 : 1 / (2 * α) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  refine ⟨fun z => if z ∈ I then (1 / (2 * α)) * w z else 0, ?_, ?_, ?_⟩
  · intro z; dsimp only; split_ifs
    · exact ⟨mul_nonneg hc0 (hw0 z), by nlinarith [hw0 z]⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun z => z ∈ I) = I := by ext z; simp
    rw [hfilt, ← Finset.mul_sum]
    change (1 / (2 * α)) * α = 1 / 2
    have hα_ne : α ≠ 0 := ne_of_gt hα_pos
    field_simp
  · have hzero : (∑ x : V, ∑ y : V,
        if R x y then (if x ∈ I then (1 / (2 * α)) * w x else 0) *
          (if y ∈ I then (1 / (2 * α)) * w y else 0) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      split_ifs with hR hx hy
      · exact False.elim (hI x hx y hy hR)
      · ring
      · ring
      · ring
      · rfl
    rw [hzero]; norm_num

theorem continuous_razborov_two_fifths {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (I₀ : Finset V) (hI₀ : ∀ x ∈ I₀, ∀ y ∈ I₀, ¬ R x y) (hI₀w : 2 / 5 ≤ ∑ z ∈ I₀, w z) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
  let indepSet : Finset (Finset V) :=
    Finset.univ.filter (fun S : Finset V => ∀ x ∈ S, ∀ y ∈ S, ¬ R x y)
  have hI₀_mem : I₀ ∈ indepSet := by
    simp only [indepSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hI₀
  obtain ⟨I, hI_mem, hI_max⟩ :=
    Finset.exists_max_image indepSet (fun S => ∑ z ∈ S, w z) ⟨I₀, hI₀_mem⟩
  have hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := (Finset.mem_filter.mp hI_mem).2
  have hα_max : ∀ S : Finset V, (∀ x ∈ S, ∀ y ∈ S, ¬ R x y) → (∑ z ∈ S, w z) ≤ ∑ z ∈ I, w z := by
    intro S hS
    exact hI_max S (by simp only [indepSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact hS)
  set α := ∑ z ∈ I, w z
  have hα_ge : 2 / 5 ≤ α := le_trans hI₀w (hα_max I₀ hI₀)
  by_cases hα_half : 1 / 2 ≤ α
  · exact indep_ge_half_sparse R w hw0 I hI hα_half
  push Not at hα_half
  set r := 1 / 2 - α with hr_def
  have hr_pos : 0 < r := by linarith
  have h25αr : 25 * (α * r) ≤ 1 := by
    have hsq : 0 ≤ (α - 2 / 5) * (α - 1 / 10) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  let degA : Finset V → V → ℝ := fun A v => ∑ x ∈ A, if R v x then w x else 0
  let R1 : Finset V := (Finset.univ \ I).filter (fun v => α < 2 * degA I v)
  let R0 : Finset V := (Finset.univ \ I).filter (fun v => ¬ (α < 2 * degA I v))
  have hR1_sub : R1 ⊆ Finset.univ \ I := Finset.filter_subset _ _
  have hR0_sub : R0 ⊆ Finset.univ \ I := Finset.filter_subset _ _
  have hdisj_IR1 : Disjoint I R1 :=
    Finset.disjoint_left.mpr fun x hxI hxR1 => (Finset.mem_sdiff.mp (hR1_sub hxR1)).2 hxI
  have hdisj_IR0 : Disjoint I R0 :=
    Finset.disjoint_left.mpr fun x hxI hxR0 => (Finset.mem_sdiff.mp (hR0_sub hxR0)).2 hxI
  have hdisj_R1R0 : Disjoint R1 R0 :=
    Finset.disjoint_left.mpr fun x hx1 hx0 => (Finset.mem_filter.mp hx0).2 (Finset.mem_filter.mp hx1).2
  have hunion_R : R1 ∪ R0 = Finset.univ \ I := by
    ext x; simp only [R1, R0, Finset.mem_union, Finset.mem_filter]; tauto
  have hR1_indep : ∀ u ∈ R1, ∀ v ∈ R1, ¬ R u v := by
    intro u hu v hv huv
    have hu' : α < 2 * degA I u := (Finset.mem_filter.mp hu).2
    have hv' : α < 2 * degA I v := (Finset.mem_filter.mp hv).2
    have hsum_le : degA I u + degA I v ≤ α := by
      dsimp only [degA, α]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split_ifs with hux hvx
      · exact False.elim (hTF u x v hux (hSymm v x hvx) huv)
      · linarith [hw0 x]
      · linarith [hw0 x]
      · linarith [hw0 x]
    linarith
  set m1 := ∑ z ∈ R1, w z
  set m0 := ∑ z ∈ R0, w z
  have hm1_le : m1 ≤ α := hα_max R1 hR1_indep
  set r1 := 1 / 2 - m1 with hr1_def
  have hr1_ge : r ≤ r1 := by linarith
  have hr1_pos : 0 < r1 := by linarith
  have hpart : α + m1 + m0 = 1 := by
    have h1 : m1 + m0 = ∑ z ∈ Finset.univ \ I, w z := by
      rw [← Finset.sum_union hdisj_R1R0, hunion_R]
    have h2 : α + ∑ z ∈ Finset.univ \ I, w z = ∑ z : V, w z := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
    linarith
  have hm0_eq : m0 = r + r1 := by linarith
  have hm0_pos : 0 < m0 := by linarith
  have hr_le_m0 : r ≤ m0 := by linarith
  have hr1_le_m0 : r1 ≤ m0 := by linarith
  have hmix : ∀ (A B : Finset V), Disjoint A B → (∀ x ∈ A, ∀ y ∈ A, ¬ R x y) →
      ∀ (c : ℝ), 0 ≤ c → c ≤ 1 →
      (∑ z ∈ A, w z) + c * (∑ z ∈ B, w z) = 1 / 2 →
      2 * c * (∑ v ∈ B, w v * degA A v) +
        c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) ≤ α * r →
      ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
        25 * (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) ≤ 1 := by
    intro A B hAB hA c hc0 hc1 hsum hcost
    let s : V → ℝ := fun z => if z ∈ A then w z else if z ∈ B then c * w z else 0
    refine ⟨s, ?_, ?_, ?_⟩
    · intro z; dsimp only [s]; split_ifs
      · exact ⟨hw0 z, le_refl _⟩
      · exact ⟨mul_nonneg hc0 (hw0 z), by nlinarith [hw0 z]⟩
      · exact ⟨le_refl 0, hw0 z⟩
    · have hs_supp : ∑ z : V, s z = ∑ z ∈ A ∪ B, s z := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
        simp only [Finset.mem_union, not_or] at hz; simp only [s, if_neg hz.1, if_neg hz.2]
      rw [hs_supp, Finset.sum_union hAB]
      have hSA : ∑ z ∈ A, s z = ∑ z ∈ A, w z := Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
      have hSB : ∑ z ∈ B, s z = c * ∑ z ∈ B, w z := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz => ?_
        have hzA : z ∉ A := Finset.disjoint_right.mp hAB hz
        simp only [s, if_neg hzA, if_pos hz]
      rw [hSA, hSB, hsum]
    · have hQ_eq : (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) =
          2 * c * (∑ v ∈ B, w v * degA A v) +
            c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) := by
        have hsupp_xy : (∑ x : V, ∑ y : V, if R x y then s x * s y else 0) =
            ∑ x ∈ A ∪ B, ∑ y ∈ A ∪ B, if R x y then s x * s y else 0 := by
          symm; refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
          · intro x hx
            have hx' : x ∉ A ∧ x ∉ B := by simpa [Finset.mem_sdiff, Finset.mem_union, not_or] using hx
            refine Finset.sum_eq_zero fun y _ => by simp only [s, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
          · intro x _
            refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
            simp only [Finset.mem_union, not_or] at hy
            simp only [s, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
        rw [hsupp_xy, Finset.sum_union hAB]; simp_rw [Finset.sum_union hAB]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hAA : (∑ x ∈ A, ∑ y ∈ A, if R x y then s x * s y else 0) = 0 :=
          Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg (hA x hx y hy)
        have hBA : (∑ v ∈ B, ∑ x ∈ A, if R v x then s v * s x else 0) =
            c * (∑ v ∈ B, w v * degA A v) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
          dsimp only [degA]; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x hx => ?_
          simp only [s, if_neg hvA, if_pos hv, if_pos hx]; split_ifs <;> ring
        have hAB_term : (∑ x ∈ A, ∑ v ∈ B, if R x v then s x * s v else 0) =
            c * (∑ v ∈ B, w v * degA A v) := by
          rw [Finset.sum_comm, ← hBA]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => ?_
          by_cases h : R x v
          · rw [if_pos h, if_pos (hSymm x v h), mul_comm]
          · rw [if_neg h, if_neg (fun h' => h (hSymm v x h'))]
        have hBB : (∑ u ∈ B, ∑ v ∈ B, if R u v then s u * s v else 0) =
            c ^ 2 * (∑ u ∈ B, ∑ v ∈ B, if R u v then w u * w v else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u hu => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v hv => ?_
          have huA : u ∉ A := Finset.disjoint_right.mp hAB hu
          have hvA : v ∉ A := Finset.disjoint_right.mp hAB hv
          simp only [s, if_neg huA, if_pos hu, if_neg hvA, if_pos hv]; split_ifs <;> ring
        rw [hAA, hAB_term, hBA, hBB]; ring
      rw [hQ_eq]; linarith
  let indepR0 : Finset (Finset V) :=
    R0.powerset.filter (fun S : Finset V => ∀ x ∈ S, ∀ y ∈ S, ¬ R x y)
  have hempty_mem : (∅ : Finset V) ∈ indepR0 := by
    simp only [indepR0, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.empty_subset _, by simp⟩
  obtain ⟨J, hJ_mem, hJ_max⟩ :=
    Finset.exists_max_image indepR0 (fun S => ∑ z ∈ S, w z) ⟨∅, hempty_mem⟩
  have hJ_sub : J ⊆ R0 := Finset.mem_powerset.mp (Finset.mem_filter.mp hJ_mem).1
  have hJ_indep : ∀ x ∈ J, ∀ y ∈ J, ¬ R x y := (Finset.mem_filter.mp hJ_mem).2
  set β := ∑ z ∈ J, w z
  by_cases hrβ : r ≤ β
  · have hβ_pos : 0 < β := by linarith
    have hc0 : 0 ≤ r / β := div_nonneg (le_of_lt hr_pos) (le_of_lt hβ_pos)
    have hc1 : r / β ≤ 1 := (div_le_one hβ_pos).mpr hrβ
    have hdisj_IJ : Disjoint I J := Finset.disjoint_of_subset_right hJ_sub hdisj_IR0
    have hsum_IJ : α + (r / β) * β = 1 / 2 := by
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos; field_simp; linarith
    have hJJ_zero : (∑ u ∈ J, ∑ v ∈ J, if R u v then w u * w v else 0) = 0 :=
      Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => if_neg (hJ_indep u hu v hv)
    have hIJ_cost : 2 * (r / β) * (∑ v ∈ J, w v * degA I v) +
        (r / β) ^ 2 * (∑ u ∈ J, ∑ v ∈ J, if R u v then w u * w v else 0) ≤ α * r := by
      rw [hJJ_zero, mul_zero, add_zero]
      have hdeg_le : 2 * (∑ v ∈ J, w v * degA I v) ≤ β * α := by
        rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun v hv => ?_
        have h2d : 2 * degA I v ≤ α := by have := (Finset.mem_filter.mp (hJ_sub hv)).2; linarith
        nlinarith [hw0 v]
      have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
      have h1 : 2 * (r / β) * (∑ v ∈ J, w v * degA I v) = (r / β) * (2 * (∑ v ∈ J, w v * degA I v)) := by ring
      rw [h1]
      calc (r / β) * (2 * (∑ v ∈ J, w v * degA I v))
          ≤ (r / β) * (β * α) := mul_le_mul_of_nonneg_left hdeg_le hc0
        _ = α * r := by field_simp
    exact hmix I J hdisj_IJ hI (r / β) hc0 hc1 hsum_IJ hIJ_cost
  · push Not at hrβ
    set e1 := ∑ v ∈ R0, w v * degA I v
    set e2 := ∑ v ∈ R0, w v * degA R1 v
    set d0 := ∑ u ∈ R0, ∑ v ∈ R0, if R u v then w u * w v else 0
    have hF1 : e1 + e2 + d0 ≤ m0 * α := by
      have hd0_eq : d0 = ∑ v ∈ R0, w v * degA R0 v := by
        refine Finset.sum_congr rfl fun v _ => ?_
        dsimp only [degA]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_; split_ifs <;> ring
      rw [hd0_eq]; dsimp only [e1, e2, m0]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => ?_
      have htot : degA I v + degA R1 v + degA R0 v ≤ α := by
        dsimp only [degA]
        rw [add_assoc, ← Finset.sum_union hdisj_R1R0, hunion_R,
            ← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.subset_univ I), ← Finset.sum_filter]
        refine hα_max (Finset.univ.filter (R v)) fun x hx y hy hxy => ?_
        exact hTF x v y (hSymm v x (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2 hxy
      nlinarith [hw0 v]
    have hF2 : e1 ≤ α * r := by
      have he1_swap : e1 = ∑ x ∈ I, w x * (∑ v ∈ R0.filter (R x), w v) := by
        dsimp only [e1, degA]
        have h1 : (∑ v ∈ R0, w v * ∑ x ∈ I, if R v x then w x else 0) =
            ∑ v ∈ R0, ∑ x ∈ I, if R v x then w v * w x else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> ring
        rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter (s := R0)]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases h : R v x
        · rw [if_pos h, if_pos (hSymm v x h), mul_comm]
        · rw [if_neg h, if_neg (fun h' => h (hSymm x v h'))]
      rw [he1_swap]; dsimp only [α]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      have hNx_mem : R0.filter (R x) ∈ indepR0 := by
        simp only [indepR0, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.filter_subset _ _, fun u hu v hv huv => ?_⟩
        exact hTF u x v (hSymm x u hu.2) hv.2 huv
      have hNx_le : (∑ v ∈ R0.filter (R x), w v) ≤ r := le_trans (hJ_max _ hNx_mem) (le_of_lt hrβ)
      exact mul_le_mul_of_nonneg_left hNx_le (hw0 x)
    by_cases hcost1 : 2 * (r / m0) * e1 + (r / m0) ^ 2 * d0 ≤ α * r
    · have hsum1 : α + (r / m0) * m0 = 1 / 2 := by have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos; field_simp; linarith
      exact hmix I R0 hdisj_IR0 hI (r / m0) (div_nonneg (le_of_lt hr_pos) (le_of_lt hm0_pos))
        ((div_le_one hm0_pos).mpr hr_le_m0) hsum1 hcost1
    by_cases hcost2 : 2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0 ≤ α * r
    · have hsum2 : m1 + (r1 / m0) * m0 = 1 / 2 := by have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos; field_simp; linarith
      exact hmix R1 R0 hdisj_R1R0 hR1_indep (r1 / m0) (div_nonneg (le_of_lt hr1_pos) (le_of_lt hm0_pos))
        ((div_le_one hm0_pos).mpr hr1_le_m0) hsum2 hcost2
    push Not at hcost1 hcost2
    have hm0_ne : m0 ≠ 0 := ne_of_gt hm0_pos
    have hF3 : α * m0 ^ 2 < 2 * m0 * e1 + r * d0 := by
      have hm : α * r * m0 ^ 2 < (2 * (r / m0) * e1 + (r / m0) ^ 2 * d0) * m0 ^ 2 :=
        mul_lt_mul_of_pos_right hcost1 (pow_pos hm0_pos 2)
      have hsimp : (2 * (r / m0) * e1 + (r / m0) ^ 2 * d0) * m0 ^ 2 = r * (2 * m0 * e1 + r * d0) := by field_simp
      rw [hsimp] at hm; nlinarith
    have hF4 : α * r * m0 ^ 2 < 2 * r1 * m0 * e2 + r1 ^ 2 * d0 := by
      have hm : α * r * m0 ^ 2 < (2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0) * m0 ^ 2 :=
        mul_lt_mul_of_pos_right hcost2 (pow_pos hm0_pos 2)
      have hsimp : (2 * (r1 / m0) * e2 + (r1 / m0) ^ 2 * d0) * m0 ^ 2 = 2 * r1 * m0 * e2 + r1 ^ 2 * d0 := by field_simp
      linarith
    have hcomb :
        (r1 * (2 * r + r1)) * (2 * m0 * e1 + r * d0 - α * m0 ^ 2) +
        r * (2 * r1 * m0 * e2 + r1 ^ 2 * d0 - α * r * m0 ^ 2) +
        (2 * r * r1 * m0) * (m0 * α - e1 - e2 - d0) +
        (2 * r1 * m0 ^ 2) * (α * r - e1) =
        -(α * m0 ^ 2 * (r1 - r) ^ 2) := by rw [hm0_eq]; ring
    have ht1 : 0 < (r1 * (2 * r + r1)) * (2 * m0 * e1 + r * d0 - α * m0 ^ 2) :=
      mul_pos (mul_pos hr1_pos (add_pos (mul_pos zero_lt_two hr_pos) hr1_pos)) (sub_pos.mpr hF3)
    have ht2 : 0 < r * (2 * r1 * m0 * e2 + r1 ^ 2 * d0 - α * r * m0 ^ 2) :=
      mul_pos hr_pos (sub_pos.mpr hF4)
    have ht3 : 0 ≤ (2 * r * r1 * m0) * (m0 * α - e1 - e2 - d0) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hr_pos)) (le_of_lt hr1_pos)) (le_of_lt hm0_pos)) (by linarith [hF1])
    have ht4 : 0 ≤ (2 * r1 * m0 ^ 2) * (α * r - e1) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_of_lt hr1_pos)) (sq_nonneg m0)) (sub_nonneg.mpr hF2)
    have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) hα_ge
    have hrhs : -(α * m0 ^ 2 * (r1 - r) ^ 2) ≤ 0 :=
      neg_nonpos.mpr (mul_nonneg (mul_nonneg (le_of_lt hα_pos) (sq_nonneg m0)) (sq_nonneg (r1 - r)))
    linarith [hcomb, ht1, ht2, ht3, ht4, hrhs]


end
end R27HighAlphaJan2

namespace VegaHybridStructureJan2
open Finset VegaRankJan2 VegaChronGeomJan2 VegaChronLabelsJan2 VegaChronTemplateJan2 VegaHybridIndJan2
open scoped Classical
private theorem clock_core (a b c:Fin 3×ℕ) (ab:edge (.inl a) (.inl b)) (bc:edge (.inl b) (.inl c))
    (ac:edge (.inl a) (.inl c)) : False:=by
  rcases a with ⟨i,x⟩;rcases b with ⟨j,y⟩;rcases c with ⟨k,z⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp +decide [edge] at * <;> omega
private theorem cc (a b:Fin 3×ℕ)(p:Fin 8)(ab:edge (.inl a) (.inl b))
    (ap:same a.1 p=true)(bp:same b.1 p=true):False:=by
  have eq:∀i j:Fin 3,∀p:Fin 8,same i p=true→ same j p=true→ i=j:=by decide +kernel
  have hh:=eq _ _ p ap bp
  have bad:∀i:Fin 3,i≠ i+1:=by decide
  rcases ab with e|e
  · have := e.1; rw [←hh] at this;exact bad _ this
  · have := e.1; rw [hh] at this;exact bad _ this
private theorem ss : ∀j:Fin 3,∀p q:Fin 8,same j p=true→ same j q=true→ tail p q=true→ False:=by decide +kernel
private theorem tt : ∀p q r:Fin 8,tail p q=true→ tail q r=true→ tail p r=true→ False:=by decide +kernel
theorem clock_tf (a b c:Clock)(ab:edge a b)(bc:edge b c)(ac:edge a c):False:=by
  cases a with
  | inl a=> cases b with
    | inl b=> cases c with
      | inl c=> exact clock_core a b c ab bc ac
      | inr c=> exact cc a b c ab ac bc
    | inr b=> cases c with
      | inl c=> exact cc a c b ac ab bc
      | inr c=> exact ss a.1 b c ab ac bc
  | inr a=> cases b with
    | inl b=> cases c with
      | inl c=> exact cc b c a bc ab ac
      | inr c=> exact ss b.1 a c ab bc ac
    | inr b=> cases c with
      | inl c=> exact ss c.1 a b ac bc ab
      | inr c=> exact tt a b c ab bc ac
theorem tf (i:ℕ)(hi:0< i) (a b c:V (Core i))(ab:adjV i a b)(bc:adjV i b c)(ac:adjV i a c):False:=
  clock_tf _ _ _ (hom i hi _ _ ab) (hom i hi _ _ bc) (hom i hi _ _ ac)
private lemma shells : ∀p q:Fin 8,adjV 1 (.inr p) (.inr q) ↔ tail p q=true:=by
  intro p q;fin_cases p <;> fin_cases q <;> simp +decide [adjV,tail,VegaChronBudgetJan2.adj,out]
theorem same_iff (i:ℕ)(p:Core i)(q:Fin 8): adjV i (.inl p) (.inr q) ↔ same (shade i p) q=true := by
  by_cases a:p.val< i <;> by_cases b:p.val<2*i <;>
    fin_cases q <;> simp +decide [adjV,shade,same,a,b] <;> omega
theorem symm (i:ℕ)(hi:0< i) (a b:V (Core i))(e:adjV i a b):adjV i b a:=by
  cases a with
  | inl a=> cases b with
    | inl b=> exact (circ_iff i hi b a).mpr (Or.symm ((circ_iff i hi a b).mp e))
    | inr b=> exact e
  | inr a=> cases b with
    | inl b=> exact e
    | inr b=>
      have tab : ∀p q:Fin 8,tail p q=tail q p:=by decide +kernel
      apply (shells b a).mpr; rw [tab b a]; exact (shells a b).mp e
theorem no_large (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀v,0≤ w v)(one:(∑v,w v)=1)
    (bad:¬∃s:V (Core i)→ℝ,(∀j,0≤ s j ∧ s j≤ w j) ∧ (∑j,s j)=1/2 ∧
       25*TemplateRealLiftJan2.cost (adjV i) s≤1):Small (adjV i) w:=by
  intro J jind
  by_contra! h
  exact bad (R27HighAlphaJan2.continuous_razborov_two_fifths (adjV i) (symm i hi) (tf i hi) w wn one J jind h)
end VegaHybridStructureJan2

namespace VegaHybridSidesJan2
open Finset VegaRankJan2 VegaChronGeomJan2 VegaChronTemplateJan2 VegaChronLabelsJan2 VegaHybridIndJan2 VegaHybridShellJan2
open scoped Classical
private def avoid (j:Fin 3):Finset (Fin 8):=univ.filter (fun p=> p=7∨p.val<6 ∧ p.val%2=0 ∧ p.val%3≠ j.val)
private lemma avoid_checks:∀j:Fin 3,(avoid j).card=3 ∧ (∀p∈avoid j,same j p=false) ∧
  (∀p∈avoid j,∀k∈avoid j,tail p k=false):=by decide +kernel
private lemma star_checks:∀j:Fin 3,∃p q:Fin 8,p≠ q ∧ same j p=true ∧ same j q=true:=by decide +kernel
private lemma no_mono {i:ℕ}(hi:0< i) (a b:Core i)(e:circ i a b)(eq:shade i a=shade i b):False:=by
  rcases (circ_iff i hi a b).mp e with h|h
  · have s:shade i b=shade i a+1:=h.1
    rw [eq] at s
    exact (by decide : ∀j:Fin 3,j≠ j+1) _ s
  · have s:shade i a=shade i b+1:=h.1
    rw [eq] at s
    exact (by decide : ∀j:Fin 3,j≠ j+1) _ s

theorem colours (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀u,0≤ w u)
    (sm:Small (adjV i) w)(t:ℝ)(cap:∀p,t≤ w (.inr p))(j:Fin 3):
    VegaHybridShellJan2.parts (shade i) (fun u=> w (.inl u)) j+3*t<2/5:=by
  classical
  let L:=univ.filter (Sum.elim (fun a:Core i=> shade i a=j) (fun p:Fin 8=> p∈avoid j))
  obtain ⟨sz,st,no⟩:=avoid_checks j
  have ind:∀u∈L,∀v∈L,¬adjV i u v:=by
    intro u hu v hv e
    have a:=(mem_filter.mp hu).2;have b:=(mem_filter.mp hv).2
    cases u with
    | inl a'=> cases v with
      | inl b'=> exact no_mono hi a' b' e (a.trans b.symm)
      | inr p=>
        have ee:=VegaChronGeomJan2.hom i hi _ _ e
        change same (shade i a') p=true at ee
        change shade i a'=j at a
        rw [a,st p b] at ee;exact Bool.noConfusion ee
    | inr p=> cases v with
      | inl a'=>
        have ee:=VegaChronGeomJan2.hom i hi _ _ e
        change same (shade i a') p=true at ee
        change shade i a'=j at b
        rw[b,st p a] at ee;exact Bool.noConfusion ee
      | inr q=>
        have ee:=VegaChronGeomJan2.hom i hi _ _ e
        change tail p q=true at ee;rw[no p a q b] at ee;exact Bool.noConfusion ee
  have pr:=sm L ind
  have eq:(∑u∈L,w u)=VegaHybridShellJan2.parts (shade i) (fun u=> w (.inl u)) j + ∑p∈avoid j,w (.inr p):=by
    rw [Finset.sum_filter,Fintype.sum_sum_type]
    unfold VegaHybridShellJan2.parts
    apply congrArg₂ (·+·)
    · apply sum_congr rfl;intro p _
      split_ifs with h k k <;> first | rfl | exact False.elim (h k) | exact False.elim (k h)
    · calc
        _ = ∑p:Fin 8,if p∈avoid j then w (.inr p) else 0 := by
          apply sum_congr rfl;intro p _
          split_ifs with h k k <;> first | rfl | exact False.elim (h k) | exact False.elim (k h)
        _ = _ := by rw [←Finset.sum_filter];simp
  have pay:=sum_le_sum (s:=avoid j) (fun p _=> cap p)
  rw[sum_const,sz] at pay;rw[eq] at pr
  simp only [nsmul_eq_mul,Nat.cast_ofNat] at pay
  linarith only[pr,pay]
theorem rows (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀u,0≤ w u)
    (sm:Small (adjV i) w)(t:ℝ)(cap:∀p,t≤ w (.inr p))(a:Core i):
    (∑j,if circ i a j then w (.inl j) else 0)+2*t<2/5:=by
  classical
  let L:=univ.filter (adjV i (.inl a))
  have no:∀u∈L,∀v∈L,¬adjV i u v:=by
    intro u hu v hv h
    exact VegaHybridStructureJan2.tf i hi _ _ _ (mem_filter.mp hu).2 h (mem_filter.mp hv).2
  have pr:=sm L no
  have eq:(∑u∈L,w u)=(∑j,if circ i a j then w (.inl j) else 0)
     +∑p:Fin 8,if adjV i (.inl a) (.inr p) then w (.inr p) else 0:=by
    rw[Finset.sum_filter,Fintype.sum_sum_type];rfl
  obtain ⟨p,q,pq,ap,aq⟩:=star_checks (shade i a)
  let g:=fun p:Fin 8=> if adjV i (.inl a) (.inr p) then w (.inr p) else 0
  have gp:g p=w (.inr p):=if_pos ((VegaHybridStructureJan2.same_iff i a p).mpr ap)
  have gq:g q=w (.inr q):=if_pos ((VegaHybridStructureJan2.same_iff i a q).mpr aq)
  have sum2:(∑r∈({p,q}:Finset (Fin 8)),g r)≤∑r,g r:=by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
    intro k _ _;dsimp only[g];split <;> first | exact wn _ | exact le_rfl
  rw[sum_pair pq,gp,gq] at sum2
  rw[eq] at pr
  change _+(∑r,g r)<2/5 at pr
  linarith only[cap p,cap q,sum2,pr]
end VegaHybridSidesJan2

namespace GammaWindowJan2
open Finset SimpleGraph
open scoped Classical
lemma two_mul_induce_edgeSet_ncard {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ u ∈ S, #(S.filter (G.Adj u)) := by
  classical
  have h1 : (G.induce (S : Set V)).edgeSet.ncard = #(G.induce (S : Set V)).edgeFinset := by
    rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
  rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S (fun u => #(S.filter (G.Adj u)))]
  apply Finset.sum_congr rfl
  intro u _
  rw [SimpleGraph.degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S))]
  congr 1
  ext v
  simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, SimpleGraph.induce_adj,
    Function.Embedding.coe_subtype, Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, hadj, rfl⟩
    exact ⟨hw, hadj⟩
  · rintro ⟨hv, hadj⟩
    exact ⟨v, hv, hadj, rfl⟩

lemma sum_adj_union {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {J S : Finset V}
    (hdisj : Disjoint J S) :
    ∑ u ∈ J ∪ S, #((J ∪ S).filter (G.Adj u)) =
      (∑ u ∈ J, #(J.filter (G.Adj u))) +
      2 * (∑ w ∈ S, #(J.filter (G.Adj w))) +
      (∑ u ∈ S, #(S.filter (G.Adj u))) := by
  rw [Finset.sum_union hdisj]
  have hfilter : ∀ u, #((J ∪ S).filter (G.Adj u)) = #(J.filter (G.Adj u)) + #(S.filter (G.Adj u)) := by
    intro u
    rw [Finset.filter_union, Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  simp_rw [hfilter, Finset.sum_add_distrib]
  have hJS : ∑ u ∈ J, #(S.filter (G.Adj u)) = ∑ w ∈ S, #(J.filter (G.Adj w)) := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intro u _
    simp [G.adj_comm]
  omega

lemma exists_sorted_equiv {V : Type} [Fintype V] (key : V → ℕ) :
    ∃ e : Fin (Fintype.card V) ≃ V, ∀ i j : Fin (Fintype.card V), i ≤ j → key (e i) ≤ key (e j) := by
  classical
  let L := (Finset.univ : Finset V).toList.mergeSort (fun a b => decide (key a ≤ key b))
  have hperm : L.Perm (Finset.univ : Finset V).toList := List.mergeSort_perm _ _
  have hlen : L.length = Fintype.card V := by
    rw [hperm.length_eq, Finset.length_toList, Finset.card_univ]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hpair : L.Pairwise (fun a b => key a ≤ key b) := by
    have h := List.pairwise_mergeSort (le := fun a b => decide (key a ≤ key b))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega)
      (Finset.univ : Finset V).toList
    exact h.imp (fun {a b} hab => by simpa only [decide_eq_true_eq] using hab)
  let fn : Fin (Fintype.card V) → V := fun i => L[i.val]'(by omega)
  have hbij : Function.Bijective fn := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hget : L[i.val]'(by omega) = L[j.val]'(by omega) := hij
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp hget
      exact Fin.ext hidx
    · intro x
      have hxmem : x ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ x))
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxmem
      exact ⟨⟨idx, by omega⟩, rfl⟩
  refine ⟨Equiv.ofBijective fn hbij, ?_⟩
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_refl _
  · exact (List.pairwise_iff_getElem.mp hpair) i.val j.val (by omega) (by omega) hlt

lemma rotate_prefix {m : ℕ} (hm : 0 < m) (g : ℕ → ℤ)
    (hp : ∀ i, g (i + m) = g i)
    (hs : 0 ≤ ∑ i ∈ range m, g i) :
    ∃ t : ℕ, t < m ∧ ∀ j : ℕ, 0 ≤ ∑ i ∈ range j, g (t + i) := by
  let S : ℕ → ℤ := fun n => ∑ i ∈ range n, g i
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (range m) S (nonempty_range_iff.mpr hm.ne')
  have hglobal : ∀ n : ℕ, S t ≤ S n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < m
      · exact hmin n (mem_range.mpr hn)
      have hrec : S n = S m + S (n - m) := by
        conv => lhs; rw [show n = m + (n - m) by omega]
        simp only [S, sum_range_add, show ∀ i, g (m + i) = g i from
          fun i => by rw [add_comm m, hp]]
      have h0 : 0 ≤ S m := hs
      have h1 := ih (n - m) (by omega)
      omega
  refine ⟨t, mem_range.mp ht, fun j => ?_⟩
  have h := hglobal (t + j)
  simp only [S, sum_range_add] at h
  omega

/-- Numerical engine. E(t,j) is the cost remaining after deleting the first j
positions of the window at t. Once that cost is at most P we stop charging.
Before that, a(t+j) positions in the suffix do not contribute to the outgoing
degree. The period can differ from the size parameter N. -/
lemma window_bound {m k N P R : ℕ} (hm : 0 < m)
    (a : ℕ → ℤ) (hp : ∀ i, a (i + m) = a i)
    (D T : ℤ) (hT : 0 < T)
    (hmean : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m)
    (hbudget : 25 * D ^ 2 + 50 * ((P : ℤ) + R) * T ^ 2 ≤ (N * T) ^ 2)
    (E : ℕ → ℕ → ℕ)
    (hend : ∀ t, E t k ≤ P)
    (hstep : ∀ t j, j < k → P < E t j →
        (E t j : ℤ) + a (t + j) + j ≤ (E t (j + 1) : ℤ) + k) :
    ∃ t, t < m ∧ 50 * (E t 0 + R) ≤ N ^ 2 := by
  let g : ℕ → ℤ := fun i => 2 * D - T * (2 * k + 1 - 2 * a i)
  have hsum : ∀ t r : ℕ, ∑ i ∈ range r, g (t + i) =
      2 * D * r - T * ((2 * (k : ℤ) + 1) * r - 2 * ∑ i ∈ range r, a (t + i)) := by
    intro t r
    simp only [g, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    ring
  have hg : 0 ≤ ∑ i ∈ range m, g i := by
    have h := hsum 0 m
    simp only [zero_add] at h
    rw [h]
    linarith only [hmean]
  obtain ⟨t, ht, hrot⟩ := rotate_prefix hm g (fun i => by simp only [g, hp]) hg
  have hstop : ∃ r : ℕ, r ≤ k ∧ E t r ≤ P := ⟨k, le_rfl, hend t⟩
  let r := Nat.find hstop
  have hr : r ≤ k ∧ E t r ≤ P := Nat.find_spec hstop
  have hcost : ∀ j, j ≤ r →
      2 * (E t 0 : ℤ) + 2 * (∑ i ∈ range j, a (t + i)) + j * ((j : ℤ) - 1)
      ≤ 2 * (E t j : ℤ) + 2 * j * k := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hmin : ¬ (j ≤ k ∧ E t j ≤ P) := Nat.find_min hstop (show j < r by omega)
      have hnext := hstep t j (by omega) (by omega)
      rw [sum_range_succ]
      push_cast
      linarith only [ih (by omega), hnext]
  have h1 := hrot r
  rw [hsum] at h1
  have h2 := mul_le_mul_of_nonneg_left (hcost r le_rfl) hT.le
  have h3 := mul_le_mul_of_nonneg_left (show (E t r : ℤ) ≤ P by exact_mod_cast hr.2) hT.le
  have h4 : 2 * T * ((E t 0 : ℤ) - P) ≤ 2 * D * r - T * r ^ 2 := by
    linarith only [h1, h2, h3]
  have h5 := mul_le_mul_of_nonneg_left h4 hT.le
  have h6 : 50 * ((E t 0 : ℤ) + R) * T ^ 2 ≤ (N : ℤ) ^ 2 * T ^ 2 := by
    linarith only [h5, sq_nonneg (D - T * r), hbudget]
  have hf := le_of_mul_le_mul_right h6 (sq_pos_of_pos hT)
  exact ⟨t, ht, by exact_mod_cast hf⟩

lemma edge_sub {V : Type} [Fintype V] (G : SimpleGraph V)
    {X Y : Finset V} (h : X ⊆ Y) :
    (G.induce (X : Set V)).edgeSet.ncard ≤ (G.induce (Y : Set V)).edgeSet.ncard := by
  classical
  have hx := two_mul_induce_edgeSet_ncard G X
  have hy := two_mul_induce_edgeSet_ncard G Y
  have hle : ∑ u ∈ X, #(X.filter (G.Adj u)) ≤ ∑ u ∈ Y, #(Y.filter (G.Adj u)) := by
    calc
      _ ≤ ∑ u ∈ X, #(Y.filter (G.Adj u)) := sum_le_sum fun u _ =>
        card_le_card (filter_subset_filter _ h)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h (by intros; omega)
  omega

lemma edge_append {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) (x : V) (hx : x ∉ X) :
    (G.induce (↑(insert x X) : Set V)).edgeSet.ncard =
      (G.induce (X : Set V)).edgeSet.ncard + #((insert x X).filter (G.Adj x)) := by
  have h := sum_adj_union (J := X) (S := {x}) G (by simp [hx])
  have hX := two_mul_induce_edgeSet_ncard G X
  have hY := two_mul_induce_edgeSet_ncard G (insert x X)
  rw [union_comm X, singleton_union, sum_singleton, sum_singleton] at h
  have hzero : #(({x} : Finset V).filter (G.Adj x)) = 0 := by simp
  have hf : (insert x X).filter (G.Adj x) = X.filter (G.Adj x) := by
    rw [filter_insert, if_neg (G.loopless.irrefl x)]
  rw [hf]
  omega

set_option maxHeartbeats 1200000 in
/-- Sparse prefixes suffice. Each origin s has a prefix with cost at most P,
and a score a(s) bounded by its length less the degree of the first vertex
in that prefix and the fixed reserve B. The score may be negative.
The ordering can use just a subset of the graph. -/
theorem sparse_window {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    {m k P R : ℕ} (hm : 0 < m)
    (v : ℕ → V) (hv : ∀ s, v s ∉ B)
    (hi : ∀ s : ℕ, Set.InjOn (fun j => v (s + j)) (range k : Finset ℕ))
    (a : ℕ → ℤ) (hp : ∀ i, a (i + m) = a i)
    (hbase : (G.induce (B : Set V)).edgeSet.ncard ≤ P)
    (hprefix : ∀ s, ∃ l : ℕ,
      let U := B ∪ (range l).image (fun j => v (s + j))
      (G.induce (U : Set V)).edgeSet.ncard ≤ P ∧
      a s + #(U.filter (G.Adj (v s))) ≤ (l : ℤ))
    (D T : ℤ) (hT : 0 < T)
    (hmean : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m)
    (hbudget : 25 * D ^ 2 + 50 * ((P : ℤ) + R) * T ^ 2 ≤ ((Fintype.card V : ℤ) * T) ^ 2) :
    ∃ S : Finset V, (∀ x ∈ S, x ∈ Set.range v) ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  let A : ℕ → ℕ → Finset V := fun s l => B ∪ (range l).image (fun j => v (s + j))
  let E : ℕ → ℕ → ℕ := fun t j => (G.induce (A (t+j) (k-j) : Set V)).edgeSet.ncard
  have hend : ∀ t, E t k ≤ P := by
    intro t
    unfold E
    have hA : A (t+k) (k-k) = B := by simp [A]
    rw [hA]
    exact hbase
  have hmono : ∀ s l r : ℕ, l ≤ r → A s l ⊆ A s r := fun s _ _ hl =>
    union_subset_union (Finset.Subset.refl B) (image_subset_image (range_mono hl))
  have hdeg : ∀ s l r : ℕ, l ≤ r →
      #((A s r).filter (G.Adj (v s))) + l ≤ #((A s l).filter (G.Adj (v s))) + r := by
    intro s l r hl
    induction r, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ r hr ih =>
      have hu : A s (r + 1) = insert (v (s+r)) (A s r) := by
        simp only [A, range_add_one, image_insert, union_insert]
      rw [hu, filter_insert]
      have hh := Finset.card_insert_le (v (s+r)) ((A s r).filter (G.Adj (v s)))
      split <;> omega
  have hstep : ∀ t j, j < k → P < E t j →
        (E t j : ℤ) + a (t + j) + j ≤ (E t (j + 1) : ℤ) + k := by
    intro t j hj he
    let s := t+j
    let r := k-j
    have hr : 0 < r := by dsimp [r]; omega
    obtain ⟨l, hl, ha⟩ := hprefix s
    have hlr : l < r := by
      by_contra! h
      have hle : E t j ≤ P := (edge_sub G (hmono s r l h)).trans hl
      omega
    have hdel : A s r = insert (v s) (A (s+1) (r-1)) := by
      ext x
      simp only [A, mem_union, mem_image, mem_range, mem_insert]
      constructor
      · rintro (hx | ⟨u, hu, rfl⟩)
        · exact Or.inr (Or.inl hx)
        cases u with
        | zero => exact Or.inl (by simp)
        | succ u =>
          exact Or.inr (Or.inr ⟨u, by omega, by congr 1; omega⟩)
      · rintro (rfl | hx | ⟨u, hu, rfl⟩)
        · exact Or.inr ⟨0, hr, by simp⟩
        · exact Or.inl hx
        · exact Or.inr ⟨u+1, by omega, by congr 1; omega⟩
    have hout : v s ∉ A (s+1) (r-1) := by
      intro h
      rcases mem_union.mp h with hB | hh
      · exact hv s hB
      obtain ⟨u, hu, heq⟩ := mem_image.mp hh
      have hu' := mem_range.mp hu
      have heq' : v (s+(u+1)) = v (s+0) := by
        rw [show s+(u+1) = s+1+u by omega, heq, add_zero]
      have heq0 := hi s (x₁ := u+1) (x₂ := 0) (mem_range.mpr (by dsimp [r] at hu'; omega))
        (mem_range.mpr (by omega)) heq'
      omega
    have heq : E t j = E t (j+1) + #((A s r).filter (G.Adj (v s))) := by
      change (G.induce (A s r : Set V)).edgeSet.ncard = _ + _
      rw [hdel, edge_append G _ _ hout]
      have hs : s + 1 = t + (j+1) := by dsimp [s]; omega
      have hkr : r - 1 = k - (j+1) := by dsimp [r]; omega
      rw [hs, hkr]
    have hde := hdeg s l r hlr.le
    change a s + #((A s l).filter (G.Adj (v s))) ≤ (l : ℤ) at ha
    change (E t j : ℤ) + a s + j ≤ _
    have hjr : j + r = k := by dsimp [r]; omega
    omega
  obtain ⟨t, _, ht⟩ := window_bound (N := Fintype.card V) hm a hp D T hT hmean hbudget E hend hstep
  refine ⟨(range k).image (fun j => v (t+j)), ?_, ?_, ht⟩
  · intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    exact ⟨t+j, rfl⟩
  · rw [card_image_of_injOn (hi t), card_range]

/-- Split a displacement of less than a turn at the wrap point. -/
lemma wrap_cases {m s u : ℕ} (hs : s < m) (hu : u < m) :
    (s ≤ (s+u) % m ∧ (s+u) % m = s+u) ∨
    ((s+u) % m < s ∧ (s+u) % m + m = s+u) := by
  by_cases h : s+u < m
  · rw [Nat.mod_eq_of_lt h]
    exact Or.inl ⟨by omega, rfl⟩
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ s+u), Nat.mod_eq_of_lt (by omega : s+u-m < m)]
    right
    omega

lemma wrap_inj {m : ℕ} (s : ℕ) {u v : ℕ} (hu : u < m) (hv : v < m)
    (h : (s+u) % m = (s+v) % m) : u = v := by
  have h' : (s%m+u) % m = (s%m+v) % m := by simpa only [Nat.mod_add_mod] using h
  have hs := Nat.mod_lt s (show m > 0 by omega)
  rcases wrap_cases hs hu with h1 | h1 <;> rcases wrap_cases hs hv with h2 | h2 <;> omega

lemma lift_mono {m N : ℕ} [NeZero m] (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < N) (i : Fin m) {u v : ℕ} (huv : u ≤ v) (hv : v < m) :
    let j : Fin m := ⟨(i.val+u)%m, Nat.mod_lt _ (NeZero.pos m)⟩
    let z : Fin m := ⟨(i.val+v)%m, Nat.mod_lt _ (NeZero.pos m)⟩
    p j + (if j < i then N else 0) ≤ p z + (if z < i then N else 0) := by
  intro j z
  have hj : (i ≤ j ∧ j.val = i.val + u) ∨ (j < i ∧ j.val + m = i.val + u) :=
    wrap_cases i.isLt (by omega : u < m)
  have hz : (i ≤ z ∧ z.val = i.val + v) ∨ (z < i ∧ z.val + m = i.val + v) :=
    wrap_cases i.isLt hv
  by_cases h : j ≤ z
  · have := ho h
    split_ifs <;> omega
  · have := hb j
    split_ifs <;> omega

lemma across_gap {m N d : ℕ} (p : Fin m → ℕ)
    (hb : ∀ i, p i < N) (i j z : Fin m)
    (hle : p j + (if j < i then N else 0) ≤ p z + (if z < i then N else 0))
    (h : d ≤ (p z + N - p j) % N) :
    p j + (if j < i then N else 0) + d ≤ p z + (if z < i then N else 0) := by
  have hj := hb j
  have hz := hb z
  by_cases hp : p j ≤ p z
  · rw [show p z + N - p j = p z - p j + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at h
    split_ifs at * <;> omega
  · rw [Nat.mod_eq_of_lt (by omega)] at h
    split_ifs at * <;> omega

/-- Every missing pair is counted by a forward independent interval.
Each loop is counted twice, giving the correction term m. -/
lemma arc_partition {m d : ℕ} (hd : 1 ≤ d) (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < 3*d-1) :
    let N := 3*d-1
    let W := fun i j : Fin m => p j + (if j < i then N else 0)
    let A := fun i : Fin m => univ.filter (fun j => W i j < p i+d)
    let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
    2 * (∑ i, #(A i)) + (∑ i, #(E i)) = m*m + m := by
  intro N W A E
  have hpair : ∀ i j : Fin m,
      (if W i j < p i+d then 1 else 0 : ℕ) + (if W j i < p j+d then 1 else 0) +
      (if d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d then 1 else 0) =
        1 + (if i = j then 1 else 0) := by
    intro i j
    have hpi : p i < N := hb i
    have hpj : p j < N := hb j
    have hN : N = 3*d-1 := rfl
    have h1 : (p j+N-p i)%N = if p i ≤ p j then p j-p i else p j+N-p i := by
      split
      · rw [show p j+N-p i = p j-p i + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · rw [Nat.mod_eq_of_lt (by omega)]
    rw [h1]
    rcases lt_trichotomy i j with hij|rfl|hji
    · have h := ho hij.le
      simp only [W, if_pos hij, if_neg (not_lt_of_ge hij.le), if_pos h, if_neg hij.ne]
      split_ifs <;> omega
    · simp [W, show 0 < d by omega, show d ≠ 0 by omega]
    · have h := ho hji.le
      simp only [W, if_pos hji, if_neg (not_lt_of_ge hji.le), if_neg hji.ne']
      by_cases he : p i = p j
      · rw [if_pos he.le]
        split_ifs <;> omega
      · rw [if_neg (by omega : ¬ p i ≤ p j)]
        split_ifs <;> omega
  have h := sum_congr (s₁ := (univ : Finset (Fin m))) rfl
    (fun i _ => sum_congr (s₁ := (univ : Finset (Fin m))) rfl (fun j _ => hpair i j))
  have hsym : (∑ i : Fin m, ∑ j : Fin m, if W j i < p j+d then 1 else 0 : ℕ) =
      ∑ i : Fin m, ∑ j : Fin m, if W i j < p i+d then 1 else 0 := sum_comm
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one, sum_ite_eq, mem_univ, if_true] at h
  simp only [A, E, card_filter]
  omega

lemma cheap_arc {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ι : Type} (B : Finset V) (v : ι → V)
    (hv : Function.Injective v) (hout : ∀ i, v i ∉ B) (A : Finset ι)
    (hfree : ∀ i ∈ A, ∀ j ∈ A, ¬ G.Adj (v i) (v j)) :
    (G.induce (↑(B ∪ A.image v) : Set V)).edgeSet.ncard =
      (G.induce (B : Set V)).edgeSet.ncard + ∑ j ∈ A, #(B.filter (G.Adj (v j))) := by
  have hd : Disjoint B (A.image v) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, _, rfl⟩ := mem_image.mp hy
    exact hout _ hx
  have hz : (∑ u ∈ A.image v, #((A.image v).filter (G.Adj u))) = 0 := by
    apply sum_eq_zero
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hu
    rw [card_eq_zero, filter_eq_empty_iff]
    intro w hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact hfree i hi j hj
  have h := sum_adj_union G hd
  rw [hz, sum_image hv.injOn] at h
  have hu := two_mul_induce_edgeSet_ncard G (B ∪ A.image v)
  have hb := two_mul_induce_edgeSet_ncard G B
  omega

set_option maxHeartbeats 700000 in
lemma arc_run {m d : ℕ} [NeZero m] (p : Fin m → ℕ) (ho : Monotone p)
    (hb : ∀ i, p i < 3*d-1) (s : ℕ) :
    let next : ℕ → Fin m := fun t => ⟨t % m, Nat.mod_lt _ (NeZero.pos m)⟩
    let i := next s
    let W := fun j : Fin m => p j + (if j < i then 3*d-1 else 0)
    let A := univ.filter (fun j => W j < p i+d)
    ∀ u : ℕ, u < #A → next (s+u) ∈ A := by
  intro next i W A u hu
  have him : (range m).image (fun j => next (s+j)) = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn, card_range, Fintype.card_fin]
    intro a ha b hb' h
    exact wrap_inj s (mem_range.mp ha) (mem_range.mp hb') (congrArg Fin.val h)
  by_contra hn
  have hsub : A ⊆ (range u).image (fun j => next (s+j)) := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := mem_image.mp (show x ∈ (range m).image (fun j => next (s+j)) by
      rw [him]; exact mem_univ x)
    refine mem_image.mpr ⟨r, mem_range.mpr ?_, rfl⟩
    by_contra! hru
    have hrot : ∀ y : ℕ, next (s+y) = ⟨(i.val+y)%m, Nat.mod_lt _ (NeZero.pos m)⟩ := by
      intro y
      apply Fin.ext
      simp only [i, next, Nat.mod_add_mod]
    have hle : W (next (s+u)) ≤ W (next (s+r)) := by
      rw [hrot u, hrot r]
      exact lift_mono p ho hb i hru (mem_range.mp hr)
    exact hn (mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt hle (mem_filter.mp hx).2⟩)
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_range] at hcard
  omega

lemma arc_independent {V : Type} {m d : ℕ} (G : SimpleGraph V) (v : Fin m → V)
    (p : Fin m → ℕ) (ho : Monotone p) (hb : ∀ i, p i < 3*d-1)
    (hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (p j+(3*d-1)-p i)%(3*d-1))
    (i : Fin m) :
    let W := fun j : Fin m => p j + (if j < i then 3*d-1 else 0)
    let A := univ.filter (fun j => W j < p i+d)
    ∀ j ∈ A, ∀ z ∈ A, ¬ G.Adj (v j) (v z) := by
  intro W A j hj z hz h
  have hlow : ∀ r, p i ≤ W r := by
    intro r
    dsimp [W]
    split
    · have := hb i; omega
    · exact (ho (show i ≤ r by omega)).trans (by omega)
  have hj' : W j < p i + d := (mem_filter.mp hj).2
  have hz' : W z < p i + d := (mem_filter.mp hz).2
  rcases le_total (W j) (W z) with hle | hle
  · have h1 : W j + d ≤ W z := across_gap p hb i j z hle (hgap j z h)
    have := hlow j
    omega
  · have h1 : W z + d ≤ W j := across_gap p hb i z j hle (hgap z j h.symm)
    have := hlow z
    omega

set_option maxHeartbeats 1600000 in
/-- Given a sorted Andrásfai-labelled subset and a disjoint reserve, it is
enough to pay P for the reserve and each independent arc. The remaining
budget depends only on the number of allowed core pairs, cross edges and
the size of the core. Missing graph edges are allowed. -/
theorem circle_sparse {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (B : Finset V) {m d k P R : ℕ}
    (hm : 0 < m) (hd : 1 ≤ d) (hk : k ≤ m)
    (v : Fin m → V) (hv : Function.Injective v) (hout : ∀ i, v i ∉ B)
    (p : Fin m → ℕ) (ho : Monotone p) (hb : ∀ i, p i < 3*d-1)
    (hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (p j+(3*d-1)-p i)%(3*d-1))
    (hP : ∀ i : Fin m, (G.induce (B : Set V)).edgeSet.ncard +
      (∑ j ∈ univ.filter (fun j => p j + (if j < i then 3*d-1 else 0) < p i+d),
        #(B.filter (G.Adj (v j)))) ≤ P)
    (D T : ℤ) (hT : 0 < T)
    (hmean :
      let N := 3*d-1
      let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
      T * ((2 * (k : ℤ) - m)*m + ∑ i, (#(E i) : ℤ) +
        2 * (∑ i, (#(B.filter (G.Adj (v i))) : ℤ))) ≤ 2*D*m)
    (hbudget : 25 * D^2 + 50 * ((P : ℤ) + R) * T^2 ≤ ((Fintype.card V : ℤ) * T)^2) :
    ∃ S : Finset V, (∀ x ∈ S, x ∈ Set.range v) ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  let _ : NeZero m := ⟨hm.ne'⟩
  let next : ℕ → Fin m := fun t => ⟨t%m, Nat.mod_lt _ hm⟩
  let N := 3*d-1
  let W := fun i j : Fin m => p j + (if j < i then N else 0)
  let A := fun i : Fin m => univ.filter (fun j => W i j < p i+d)
  let E := fun i : Fin m => univ.filter (fun j => d ≤ (p j+N-p i)%N ∧ (p j+N-p i)%N < 2*d)
  let c := fun i => #(B.filter (G.Adj (v i)))
  let a := fun s : ℕ => (#(A (next s)) : ℤ) - c (next s)
  let u := fun s => v (next s)
  have hu : ∀ s, u s ∉ B := fun _ => hout _
  have hi : ∀ s : ℕ, Set.InjOn (fun j => u (s+j)) (range k : Finset ℕ) := by
    intro s x hx y hy heq
    exact wrap_inj s (lt_of_lt_of_le (mem_range.mp hx) hk) (lt_of_lt_of_le (mem_range.mp hy) hk)
      (congrArg Fin.val (hv heq))
  have hp : ∀ s, a (s+m) = a s := by
    intro s
    have hnext : next (s+m) = next s := Fin.ext (Nat.add_mod_right s m)
    simp only [a, hnext]
  have hbase : (G.induce (B : Set V)).edgeSet.ncard ≤ P := by
    have := hP (next 0)
    omega
  have hprefix : ∀ s, ∃ l : ℕ,
      let U := B ∪ (range l).image (fun j => u (s+j))
      (G.induce (U : Set V)).edgeSet.ncard ≤ P ∧
      a s + #(U.filter (G.Adj (u s))) ≤ (l : ℤ) := by
    intro s
    let i := next s
    let U := B ∪ (range #(A i)).image (fun j => u (s+j))
    have hsub : U ⊆ B ∪ (A i).image v := by
      apply union_subset_union (Finset.Subset.refl B)
      intro y hy
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hy
      exact mem_image_of_mem v (arc_run p ho hb s t (mem_range.mp ht))
    have hfree : ∀ j ∈ A i, ∀ z ∈ A i, ¬ G.Adj (v j) (v z) :=
      arc_independent G v p ho hb hgap i
    have hhead : i ∈ A i := mem_filter.mpr ⟨mem_univ i, by simp [W, show 0 < d by omega]⟩
    refine ⟨#(A i), ?_, ?_⟩
    · refine (edge_sub G hsub).trans ?_
      rw [cheap_arc G B v hv hout (A i) hfree]
      exact hP i
    · have hdeg : U.filter (G.Adj (u s)) ⊆ B.filter (G.Adj (v i)) := by
        intro x hx
        obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
        rcases mem_union.mp (hsub hx1) with hB | hC
        · exact mem_filter.mpr ⟨hB, hx2⟩
        obtain ⟨t, ht, rfl⟩ := mem_image.mp hC
        exact (hfree i hhead t ht hx2).elim
      have hdc : #(U.filter (G.Adj (u s))) ≤ c i := card_le_card hdeg
      change (#(A i) : ℤ) - c i + #(U.filter (G.Adj (u s))) ≤ (#(A i) : ℤ)
      omega
  have hcount : 2 * (∑ i, (#(A i) : ℤ)) + (∑ i, (#(E i) : ℤ)) = (m : ℤ)*m + m := by
    have hc : 2 * (∑ i, #(A i)) + (∑ i, #(E i)) = m*m + m := arc_partition hd p ho hb
    exact_mod_cast hc
  have heq : ∑ i ∈ range m, a i =
      (∑ i, (#(A i) : ℤ)) - ∑ i, (c i : ℤ) := by
    rw [← Fin.sum_univ_eq_sum_range a, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have hi' : next i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [a, hi']
  have hmean' : T * ((2 * (k : ℤ) + 1) * m - 2 * ∑ i ∈ range m, a i) ≤ 2 * D * m := by
    rw [heq]
    change T * ((2 * (k : ℤ) - m)*m + ∑ i, (#(E i) : ℤ) +
        2 * (∑ i, (c i : ℤ))) ≤ 2*D*m at hmean
    linarith only [hmean, congrArg (fun x : ℤ => T*x) hcount]
  obtain ⟨S, hS, hcard, hcost⟩ :=
    sparse_window G B (k := k) hm u hu hi a hp hbase hprefix D T hT hmean' hbudget
  refine ⟨S, ?_, hcard, hcost⟩
  intro x hx
  obtain ⟨t, rfl⟩ := hS x hx
  exact ⟨next t, rfl⟩

lemma inside_union {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V} (hd : Disjoint B S) :
    (G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard =
    (G.induce (B : Set V)).edgeSet.ncard + ∑ w ∈ S, #(B.filter (G.Adj w)) +
      (G.induce (S : Set V)).edgeSet.ncard := by
  have h := sum_adj_union G hd
  have h1 := two_mul_induce_edgeSet_ncard G (B ∪ S)
  have h2 := two_mul_induce_edgeSet_ncard G B
  have h3 := two_mul_induce_edgeSet_ncard G S
  omega

lemma enumerate_sorted {V : Type} [DecidableEq V] (C : Finset V) (p : V → ℕ) :
    ∃ v : Fin #C → V, Function.Injective v ∧ univ.image v = C ∧ Monotone (p ∘ v) := by
  obtain ⟨e, he⟩ := exists_sorted_equiv (fun x : C => p x.val)
  let f : Fin #C ≃ Fin (Fintype.card C) := finCongr (Fintype.card_coe C).symm
  let v := fun i => (e (f i)).val
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i j h
    exact f.injective (e.injective (Subtype.ext h))
  · ext x
    constructor
    · intro hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (e (f i)).property
    · intro hx
      refine mem_image.mpr ⟨f.symm (e.symm ⟨x,hx⟩), mem_univ _, ?_⟩
      simp only [v, Equiv.apply_symm_apply]
  · intro i j hij
    exact he (f i) (f j) hij

set_option maxHeartbeats 1200000 in
/-- The subset C may have any finite size m. Its labels must give exactly the
core edges. The external graph and its cross edges can be arbitrary. -/
theorem core_select {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C B : Finset V) {d k P R : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C) (hdis : Disjoint C B)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hP : ∀ A : Finset V, A ⊆ C → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (G.induce (B : Set V)).edgeSet.ncard + (∑ j ∈ A, #(B.filter (G.Adj j))) ≤ P)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
        2 * (∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ)))
      25 * D^2 + 50 * ((P : ℤ) + R) * (2*m)^2 ≤ ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ S : Finset V, S ⊆ C ∧ #S = k ∧
      50 * ((G.induce (↑(B ∪ S) : Set V)).edgeSet.ncard + R) ≤ Fintype.card V ^ 2 := by
  obtain ⟨v, hv, him, ho⟩ := enumerate_sorted C p
  have hmem : ∀ i, v i ∈ C := by
    intro i
    exact him ▸ mem_image_of_mem v (mem_univ i)
  have hout : ∀ i, v i ∉ B := fun i => disjoint_left.mp hdis (hmem i)
  let q := p ∘ v
  let N := 3*d-1
  have hb' : ∀ i, q i < 3*d-1 := fun i => hb _ (hmem i)
  have hgap : ∀ i j, G.Adj (v i) (v j) → d ≤ (q j+N-q i)%N :=
    fun i j h => ((hG _ (hmem i) _ (hmem j)).mp h).1
  let E := fun i : Fin #C => univ.filter (fun j => d ≤ (q j+N-q i)%N ∧ (q j+N-q i)%N < 2*d)
  have heach : ∀ i, #(E i) = #(C.filter (G.Adj (v i))) := by
    intro i
    have hEq : (E i).image v = C.filter (G.Adj (v i)) := by
      ext y
      constructor
      · intro hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact mem_filter.mpr ⟨hmem j, (hG _ (hmem i) _ (hmem j)).mpr (mem_filter.mp hj).2⟩
      · intro hy
        obtain ⟨hyC,hiy⟩ := mem_filter.mp hy
        obtain ⟨j,_,rfl⟩ := mem_image.mp (show y ∈ univ.image v by rw [him]; exact hyC)
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, (hG _ (hmem i) _ (hmem j)).mp hiy⟩, rfl⟩
    rw [← hEq, card_image_of_injOn hv.injOn]
  have hsum : ∑ i, (#(E i) : ℤ) = 2*(G.induce (C : Set V)).edgeSet.ncard := by
    have h1 : ∑ i, #(E i) = 2*(G.induce (C : Set V)).edgeSet.ncard := by
      rw [two_mul_induce_edgeSet_ncard]
      calc
        _ = ∑ i, #(C.filter (G.Adj (v i))) := sum_congr rfl (fun i _ => heach i)
        _ = ∑ x ∈ univ.image v, #(C.filter (G.Adj x)) := by rw [sum_image hv.injOn]
        _ = _ := by rw [him]
    exact_mod_cast h1
  have hcross : (∑ i, (#(B.filter (G.Adj (v i))) : ℤ)) =
      ∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ) := by
    calc
      _ = ∑ j ∈ univ.image v, (#(B.filter (G.Adj j)) : ℤ) := by rw [sum_image hv.injOn]
      _ = _ := by rw [him]
  let m := (#C : ℤ)
  let Q := (2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
      2*(∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ))
  let D := max 0 Q
  have hm' : 0 < m := by unfold m; exact_mod_cast hm
  have hm2 : 0 < 2*m := by omega
  have hmean : 2*m * ((2*(k : ℤ)-m)*m + ∑ i, (#(E i) : ℤ) +
      2*(∑ i, (#(B.filter (G.Adj (v i))) : ℤ))) ≤ 2*D*m := by
    rw [hsum, hcross]
    calc
      _ = 2*m*Q := rfl
      _ ≤ 2*m*D := mul_le_mul_of_nonneg_left (le_max_right _ _) hm2.le
      _ = _ := by ring
  have hP' : ∀ i : Fin #C, (G.induce (B : Set V)).edgeSet.ncard +
      (∑ j ∈ univ.filter (fun j => q j + (if j < i then 3*d-1 else 0) < q i+d),
        #(B.filter (G.Adj (v j)))) ≤ P := by
    intro i
    let A := univ.filter (fun j => q j + (if j < i then 3*d-1 else 0) < q i+d)
    have hs : A.image v ⊆ C := by
      intro x hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact hmem j
    have hf : ∀ x ∈ A.image v, ∀ y ∈ A.image v, ¬ G.Adj x y := by
      intro x hx y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb'',rfl⟩ := mem_image.mp hy
      exact arc_independent G v q ho hb' hgap i a ha b hb''
    have h := hP (A.image v) hs hf
    rw [sum_image hv.injOn] at h
    exact h
  obtain ⟨S,hS,hk',he⟩ := circle_sparse (P := P) (R := R) G B hm hd hk v hv hout
    q ho hb' hgap hP' D (2*m) hm2 hmean hbudget
  refine ⟨S, ?_, hk', he⟩
  intro x hx
  obtain ⟨i,rfl⟩ := hS x hx
  exact hmem i

set_option maxHeartbeats 1400000 in
/-- A reserve is split into B, paid during the sweep, and J, paid after
choosing the core window. P may charge only independent subsets of C.
R needs a bound on k-subsets of C, but it ignores all edges inside C. -/
theorem half_from_reserves {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C B J : Finset V) {d k P R : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C)
    (hhalf : Fintype.card V ≤ 2*(#B+#J+k)+1)
    (hc : Disjoint C (B ∪ J)) (hj : Disjoint B J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hP : ∀ A : Finset V, A ⊆ C → (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) →
      (G.induce (B : Set V)).edgeSet.ncard + (∑ j ∈ A, #(B.filter (G.Adj j))) ≤ P)
    (hR : ∀ S : Finset V, S ⊆ C → #S = k →
      (G.induce (J : Set V)).edgeSet.ncard + (∑ j ∈ B, #(J.filter (G.Adj j))) +
        (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ R)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard +
        2 * (∑ j ∈ C, (#(B.filter (G.Adj j)) : ℤ)))
      25 * D^2 + 50 * ((P : ℤ) + R) * (2*m)^2 ≤ ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  have hcb : Disjoint C B := hc.mono_right subset_union_left
  have hcj : Disjoint C J := hc.mono_right subset_union_right
  obtain ⟨S, hs, hsk, hcost⟩ := core_select (R := R) G C B hm hd hk hcb p hb hG hP hbudget
  have hbs : Disjoint B S := hcb.symm.mono_right hs
  have hdj : Disjoint J (B ∪ S) := disjoint_union_right.mpr ⟨hj.symm,hcj.symm.mono_right hs⟩
  refine ⟨(↑(J ∪ (B ∪ S)) : Set V), ?_, ?_⟩
  · rw [Set.ncard_coe_finset, card_union_of_disjoint hdj, card_union_of_disjoint hbs, hsk]
    omega
  · rw [inside_union G hdj, sum_union hbs]
    have hr := hR S hs hsk
    omega

lemma edge_empty {V : Type} [Fintype V] (G : SimpleGraph V) :
    (G.induce (↑(∅ : Finset V) : Set V)).edgeSet.ncard = 0 := by
  classical
  have h := two_mul_induce_edgeSet_ncard G (∅ : Finset V)
  rw [sum_empty] at h
  omega

/-- Closed form when the k most expensive contacts with J have a known
total upper bound. No condition on the edges within J is imposed. -/
theorem half_from_contacts {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C J : Finset V) {d k L : ℕ}
    (hm : 0 < #C) (hd : 1 ≤ d) (hk : k ≤ #C)
    (hhalf : Fintype.card V ≤ 2*(#J+k)+1) (hc : Disjoint C J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hL : ∀ S : Finset V, S ⊆ C → #S = k → (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ L)
    (hbudget :
      let m := (#C : ℤ)
      let D := max 0 ((2*(k : ℤ)-m)*m + 2*(G.induce (C : Set V)).edgeSet.ncard)
      25 * D^2 + 50 * (((G.induce (J : Set V)).edgeSet.ncard : ℤ) + L) * (2*m)^2 ≤
        ((Fintype.card V : ℤ) * (2*m))^2) :
    ∃ W : Set V, 2 * W.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce W).edgeSet.ncard ≤ Fintype.card V ^ 2 := by
  refine half_from_reserves (P := 0) (R := (G.induce (J : Set V)).edgeSet.ncard + L)
    G C ∅ J hm hd hk (by simpa using hhalf) (by simpa using hc) (by simp) p hb hG ?_ ?_ ?_
  · intro A _ _
    rw [edge_empty]
    simp
  · intro S hS hk'
    rw [sum_empty, add_zero]
    exact Nat.add_le_add_left (hL S hS hk') _
  · simpa only [filter_empty, card_empty, Nat.cast_zero, sum_const_zero, mul_zero,
      add_zero, zero_add, Nat.cast_add] using hbudget

lemma independent_zero {V : Type} [Fintype V] (G : SimpleGraph V)
    (J : Finset V) (hf : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
    (G.induce (J : Set V)).edgeSet.ncard = 0 := by
  classical
  have h := two_mul_induce_edgeSet_ncard G J
  have h0 : (∑ x ∈ J, #(J.filter (G.Adj x))) = 0 := by
    apply sum_eq_zero
    intro x hx
    rw [card_eq_zero, filter_eq_empty_iff]
    exact hf x hx
  omega

set_option maxHeartbeats 1000000 in
/-- An independent reserve anticomplete to C forces a lower bound on the
number of edges of C. The estimate uses the order of C only. -/
lemma core_density {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hH : ∀ W : Set V, 2*W.ncard+1 ≥ Fintype.card V →
      50*(G.induce W).edgeSet.ncard > Fintype.card V ^ 2)
    (C J : Finset V) {d : ℕ} (hm : 0 < #C) (hd : 1 ≤ d)
    (hsize : Fintype.card V ≤ 2*(#C+#J)+1)
    (hc : Disjoint C J)
    (p : V → ℕ) (hb : ∀ x ∈ C, p x < 3*d-1)
    (hG : ∀ x ∈ C, ∀ y ∈ C, G.Adj x y ↔
      d ≤ (p y+(3*d-1)-p x)%(3*d-1) ∧ (p y+(3*d-1)-p x)%(3*d-1) < 2*d)
    (hf : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hsep : ∀ x ∈ C, ∀ y ∈ J, ¬ G.Adj x y) :
    5*(#C+2*#J)*#C < 10*(G.induce (C : Set V)).edgeSet.ncard + 3*Fintype.card V*#C := by
  have h0 := independent_zero G J hf
  have hsmall : 2*#J+1 < Fintype.card V := by
    by_contra! h
    have ht := hH (J : Set V) (by rw [Set.ncard_coe_finset]; omega)
    omega
  let k := Fintype.card V / 2 - #J
  have hk : k ≤ #C := by dsimp [k]; omega
  have hhalf : Fintype.card V ≤ 2*(#J+k)+1 := by dsimp [k]; omega
  have hL : ∀ S : Finset V, S ⊆ C → #S = k → (∑ j ∈ S, #(J.filter (G.Adj j))) ≤ 0 := by
    intro S hs _
    exact le_of_eq (sum_eq_zero fun x hx => card_eq_zero.mpr (filter_eq_empty_iff.mpr
      (hsep x (hs hx))))
  by_contra! h
  have hnat : 5*(2*k*#C + 2*(G.induce (C : Set V)).edgeSet.ncard) ≤
      2*Fintype.card V*#C + 5*#C*#C := by
    have hkc := Nat.mul_le_mul_right (#C) (show 2*k+2*#J ≤ Fintype.card V by dsimp [k]; omega)
    linarith only [h,hkc]
  have hz : 5*(2*(k : ℤ)*#C + 2*(G.induce (C : Set V)).edgeSet.ncard) ≤
      2*(Fintype.card V : ℤ)*#C + 5*(#C : ℤ)*#C := by exact_mod_cast hnat
  let D := max 0 ((2*(k : ℤ)-#C)*#C + 2*(G.induce (C : Set V)).edgeSet.ncard)
  have hD : 5 * D ≤ (Fintype.card V : ℤ) * (2 * #C) := by
    dsimp only [D]
    rw [mul_max_of_nonneg _ _ (by decide : (0:ℤ) ≤ 5)]
    apply max_le
    · rw [mul_zero]; positivity
    · linarith only [hz]
  have hD0 : 0 ≤ D := le_max_left _ _
  have hsq := pow_le_pow_left₀ (show 0 ≤ 5*D by positivity) hD 2
  obtain ⟨W, hw, he⟩ := half_from_contacts G C J hm hd hk hhalf hc p hb hG hL (by
    change 25 * D^2 + 50 * (((G.induce (J : Set V)).edgeSet.ncard : ℤ) + (0:ℕ)) *
      (2*(#C : ℤ))^2 ≤ _
    rw [h0]
    push_cast
    linarith only [hsq])
  exact (not_le_of_gt (hH W hw)) he

lemma edge_sub_total {V : Type} [Fintype V] (G : SimpleGraph V) (C : Finset V) :
    (G.induce (C : Set V)).edgeSet.ncard ≤ G.edgeSet.ncard := by
  classical
  have hsum : 2*G.edgeSet.ncard = ∑ v : V, #(univ.filter (G.Adj v)) := by
    have h1 : G.edgeSet.ncard = #G.edgeFinset := by
      rw [SimpleGraph.edgeFinset, Set.ncard_eq_toFinset_card']
    rw [h1, ← SimpleGraph.sum_degrees_eq_twice_card_edges]
    apply sum_congr rfl
    intro v _
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    congr 1
    ext w
    simp
  have hU := two_mul_induce_edgeSet_ncard G univ
  have hc := edge_sub G (subset_univ C)
  omega

lemma edge_mono {V : Type} [Fintype V] (G H : SimpleGraph V)
    (h : ∀ x y, G.Adj x y → H.Adj x y) (U : Set V) :
    (G.induce U).edgeSet.ncard ≤ (H.induce U).edgeSet.ncard := by
  classical
  have hG := two_mul_induce_edgeSet_ncard G U.toFinset
  have hH := two_mul_induce_edgeSet_ncard H U.toFinset
  rw [Set.coe_toFinset] at hG hH
  have hle : ∑ u ∈ U.toFinset, #(U.toFinset.filter (G.Adj u)) ≤
      ∑ u ∈ U.toFinset, #(U.toFinset.filter (H.Adj u)) := by
    apply sum_le_sum
    intro u _
    apply card_le_card
    intro v hv
    have hv' := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv'.1, h _ _ hv'.2⟩
  omega

end GammaWindowJan2

namespace TemplateRealGraphLiftJan2
open Finset SimpleGraph TemplateRealLiftJan2
open scoped Classical
variable {I:Type} [Fintype I] [DecidableEq I]
private abbrev Clone (c:I→ℕ):=Sigma (fun i=> Fin (c i))
theorem gather (G:SimpleGraph I)(c:I→ℕ)(T:Finset (Clone c))
    (ok:50*((G.comap Sigma.fst).induce (T:Set (Clone c))).edgeSet.ncard≤(∑i,c i)^2) :
    ∃z:I→ℕ,(∀i,z i≤ c i) ∧ (∑i,z i)=T.card ∧ 25*counts G.Adj z≤(∑i,c i)^2 := by
  classical
  let f : Clone c→ℕ := fun v=> if v∈T then 1 else 0
  let z : I→ℕ := fun i=>∑j:Fin (c i), f ⟨i,j⟩
  have sm:(∑i,z i)=T.card := by
    change (∑i,∑j:Fin (c i),f ⟨i,j⟩)=T.card
    rw [←Fintype.sum_sigma];simp[f]
  refine ⟨z,?_,sm,?_⟩
  · intro i
    have le (k:Fin (c i)): f ⟨i,k⟩≤1:=by unfold f; split_ifs <;> omega
    simpa [z] using (sum_le_sum (s:=univ) (fun k _=> le k))
  let H : SimpleGraph (Clone c) := G.comap Sigma.fst
  have cube : (∑v:Clone c,∑u:Clone c,if H.Adj v u then f v*f u else 0)=counts G.Adj z := by
    rw [Fintype.sum_sigma];simp_rw [Fintype.sum_sigma (fun u:Clone c=>_)]
    unfold counts
    apply sum_congr rfl;intro i _
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    by_cases edge:G.Adj i j
    · simp [H, SimpleGraph.comap_adj,edge,z,sum_mul,mul_sum]; exact sum_comm
    · simp [H, SimpleGraph.comap_adj,edge]
  have graph : (∑v:Clone c,∑u:Clone c,if H.Adj v u then f v*f u else 0)=
      2*(H.induce (T:Set (Clone c))).edgeSet.ncard := by
    rw [GammaWindowJan2.two_mul_induce_edgeSet_ncard]
    have line(v:Clone c):(∑u:Clone c,if H.Adj v u then f v*f u else 0)=
        (if v∈T then (T.filter (H.Adj v)).card else 0) := by
      by_cases hv:v∈T
      · rw [if_pos hv]
        have hh(u:Clone c) : (if H.Adj v u then f v*f u else 0)=(if u∈T.filter (H.Adj v) then 1 else 0):=by
          by_cases e:H.Adj v u <;> by_cases q:u∈T <;> simp [e,q,hv,f]
        simp_rw[hh]; generalize T.filter (H.Adj v)=B; simp
      · simp [hv,f]
    simp_rw [line]; rw[←sum_filter];simp
  rw[←cube,graph];change 25*(2*((G.comap Sigma.fst).induce (T:Set (Clone c))).edgeSet.ncard)≤_
  omega
theorem lift_graph (G:SimpleGraph I) (w:I→ℝ)(wn:∀i,0≤ w i)(one:(∑i,w i)=1)
    (con:∀n:ℕ,0< n→let c:I→ℕ:=fun i=>⌊(n:ℝ)*w i⌋₊
       ∃T:Finset (Clone c),T.card=(Fintype.card (Clone c))/2 ∧
       50*((G.comap Sigma.fst).induce (T:Set (Clone c))).edgeSet.ncard≤(Fintype.card (Clone c))^2) :
   ∃s:I→ℝ,(∀i,0≤ s i ∧ s i≤ w i) ∧ (∑i,s i)=1/2 ∧ 25*cost G.Adj s≤1 := by
  classical
  apply TemplateRealLiftJan2.lift G.Adj w wn one
  intro n hn
  let c:I→ℕ:=fun i=>⌊(n:ℝ)*w i⌋₊
  obtain ⟨T,sz,pay⟩:=con n hn
  have card : Fintype.card (Clone c)=∑i,c i:=by simp [Clone]
  change T.card=Fintype.card (Clone c)/2 at sz
  change 50*((G.comap Sigma.fst).induce (T:Set (Clone c))).edgeSet.ncard≤(Fintype.card (Clone c))^2 at pay
  rw [card] at sz pay
  obtain ⟨z,b,m,h⟩:=gather G c T pay
  exact ⟨z,b,by change (∑i,c i)≤2*(∑i,z i)+1;rw[m,sz];omega,h⟩
end TemplateRealGraphLiftJan2

namespace CircularHalfBlowJan2
private def pos (W a x : ℕ) := (3*W)*a+x
private def delta (t x y : ℕ) := if x≤ y then y-x else 3*t+y-x

lemma lexlt (W a b x y : ℕ) (ab : a < b) (hx : x < W) : pos W a x < pos W b y := by
  have h := Nat.mul_le_mul_left (3*W) (Nat.succ_le_of_lt ab)
  rw [Nat.mul_succ] at h
  unfold pos
  omega

lemma inj {W a b x y : ℕ} (hx : x< W) (hy : y< W) (e : pos W a x = pos W b y) : a=b ∧ x=y := by
  rcases lt_trichotomy a b with h|h|h
  · have := lexlt W a b x y h hx;omega
  · subst b;exact ⟨rfl,Nat.add_left_cancel e⟩
  · have := lexlt W b a y x h hy;omega

lemma bound {i W a x : ℕ} (hp : a < 3*i-1) (hx : x< W) : pos W a x < 3*((3*i-1)*W) := by
  have h := lexlt W a (3*i-1) x 0 hp hx
  unfold pos at h ⊢
  nlinarith only [h]

private lemma shifted (i W a b x y : ℕ) (hi : 0< i) (h : a+i ≤ b) (hx : x< W) :
    (3*i-1)*W+pos W a x < pos W b y := by
  have m := Nat.mul_le_mul_left (3*W) h
  have f : (3*i-1)*W+W=(3*i)*W := by
    rw [←Nat.succ_mul];congr 1;omega
  unfold pos
  nlinarith only [m,f,hx]

theorem separated {i W a b x y : ℕ} (hi : 0< i) (ha : a<3*i-1) (hb : b<3*i-1)
    (hx : x< W) (hy : y< W) (e : i≤(b+(3*i-1)-a)%(3*i-1)) :
    (3*i-1)*W < delta ((3*i-1)*W) (pos W a x) (pos W b y) := by
  rcases le_or_gt a b with h|h
  · have eq : b+(3*i-1)-a=(b-a)+(3*i-1) := by omega
    rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at e
    have hh := shifted i W a b x y hi (by omega) hx
    have p := lexlt W a b x y (by omega) hx
    rw [delta,if_pos p.le]
    omega
  · have ub : b+(3*i-1)-a < 3*i-1 := by omega
    rw [Nat.mod_eq_of_lt ub] at e
    have hh := shifted i W a (b+(3*i-1)) x y hi (by omega) hx
    have p := lexlt W b a y x h hy
    rw [delta,if_neg (not_le_of_gt p)]
    have eq : 3*((3*i-1)*W)+pos W b y=pos W (b+(3*i-1)) y := by unfold pos;ring
    omega
end CircularHalfBlowJan2

namespace VegaCircularExactJan2
open CircularHalfBlowJan2 VegaRankJan2
private lemma narrow (i W a b x y:ℕ) (hi:0< i) (h:b< a+i) (hy:y< W) :
    pos W b y ≤ (3*i-1)*W+pos W a x := by
  have q := Nat.mul_le_mul_left (3*W) (show b+1≤ a+i by omega)
  have f:(3*i-1)*W+W=(3*i)*W:=by rw[←Nat.succ_mul];congr 1;omega
  unfold pos
  nlinarith only[q,f,hy]

/-- Perturbing equal circular labels separates clones without adding spurious edges.
Only the conjunction of the two opposite-distance tests is significant. -/
theorem original {i W x y:ℕ}(hi:0< i)(a b:Core i)(hx:x< W)(hy:y< W)
    (f:(3*i-1)*W < delta ((3*i-1)*W) (pos W a.val x) (pos W b.val y))
    (g:(3*i-1)*W < delta ((3*i-1)*W) (pos W b.val y) (pos W a.val x)) : circ i a b := by
  have nz : a.val ≠ b.val := by
    intro eq
    by_cases le:pos W a.val x ≤ pos W b.val y
    · rw [delta,if_pos le] at f
      have u:=narrow i W a.val b.val x y hi (by omega) hy
      omega
    · rw [delta,if_pos (le_of_not_ge le)] at g
      have u:=narrow i W b.val a.val y x hi (by omega) hx
      omega
  have gap (u v:Core i)(z t:ℕ)(notEq:u.val≠ v.val)(zs:z< W)(ts:t< W)
      (far:(3*i-1)*W < delta ((3*i-1)*W) (pos W u.val z) (pos W v.val t)) :
      i≤(v.val+(3*i-1)-u.val)%(3*i-1) := by
    by_cases h:u.val< v.val
    · rw [remF h.le v.isLt]
      have inc:=lexlt W u.val v.val z t h zs
      rw [delta,if_pos inc.le] at far
      by_contra! hsmall
      have sm:=narrow i W u.val v.val z t hi (by omega) ts
      omega
    · have h':v.val< u.val:=by omega
      rw [remB h' u.isLt]
      have inc:=lexlt W v.val u.val t z h' ts
      rw [delta,if_neg (not_le_of_gt inc)] at far
      have id : 3*((3*i-1)*W)+pos W v.val t=pos W (v.val+(3*i-1)) t := by unfold pos;ring
      rw [id] at far
      by_contra! hsmall
      have hu:=u.isLt
      have sm:=narrow i W u.val (v.val+(3*i-1)) z t hi (by omega) ts
      omega
  have fg:=gap a b x y nz hx hy f
  have bg:=gap b a y x (Ne.symm nz) hy hx g
  refine ⟨fg,?_⟩
  rcases lt_or_gt_of_ne nz with h|h
  · rw [remF h.le b.isLt];rw [remB h b.isLt] at bg
    have := a.isLt; omega
  · rw [remB h a.isLt];rw [remF h.le a.isLt] at bg
    have := b.isLt; omega
end VegaCircularExactJan2

namespace CircularHalfCycleJan2
open Finset
private def pref (f:ℕ→ℤ) (k:ℕ):ℤ:=∑i∈range k,f i
lemma pref_add (f:ℕ→ℤ) (a b:ℕ):pref f (a+b)=pref f a + ∑j∈range b,f (a+j):=by
 unfold pref;rw[sum_range_add]
lemma good_rotation (n:ℕ) (hn:0< n) (f:ℕ→ℤ) (per:∀j,f (n+j)=f j) (total:0≤ pref f n):
 ∃r< n,∀k≤ n,0≤∑j∈range k,f (r+j):=by
 obtain ⟨r,rr,lo⟩:=exists_min_image (range n) (pref f) ⟨0,mem_range.mpr hn⟩
 have hr:=mem_range.mp rr
 refine ⟨r,hr,fun k hk=>?_⟩
 have h:=pref_add f r k
 by_cases wrap:r+k< n
 · have m:=lo (r+k) (mem_range.mpr wrap);omega
 · let s:=r+k-n
   have e:n+s=r+k:=by dsimp[s];omega
   have hs:s< n:=by dsimp[s];omega
   have m:=lo s (mem_range.mpr hs)
   have h':pref f (r+k)=pref f n+pref f s:=by
    rw[←e,pref_add];simp only[per,pref]
   omega

private def charge (n:ℕ) (d:ℕ→ℕ) (r:ℕ):ℕ:=∑j∈range (n/2), (n/2-(j+1+d (r+j)))
lemma linear_sum (u:ℕ):2*(∑j∈range u,(j:ℤ))=(u:ℤ)*((u:ℤ)-1):=by
 induction u with
 | zero=> simp
 | succ u ih=> rw[sum_range_succ];push_cast;linear_combination ih
theorem window (n:ℕ) (hn:0< n) (d:ℕ→ℕ) (period:∀i,d (n+i)=d i)
 (mono:∀i,d i≤1+d (i+1))
 (dense:0≤ pref (fun i=>(10:ℤ)*(d i)+5-3*n) n):
 ∃r< n,50*charge n d r≤ n^2:=by
 let m:=n/2
 obtain ⟨r,hr,good⟩:=good_rotation n hn (fun i=>(10:ℤ)*d i+5-3*n) (by intro j;rw[period]) dense
 have mo:Monotone (fun j:ℕ=> j+1+d (r+j)):=by
  apply monotone_nat_of_le_succ;intro j;have h:=mono (r+j);rw [Nat.add_assoc] at h;omega
 have ex:∃j:ℕ,m≤ j+1+d (r+j):=⟨m,by omega⟩
 let t:=Nat.find ex
 have ht:m≤ t+1+d (r+t):=Nat.find_spec ex
 have tm:t≤ m:=Nat.find_min' ex (by omega)
 have bef:∀j< t,j+1+d (r+j)< m:=by intro j h;exact lt_of_not_ge (Nat.find_min ex h)
 have aft:∀j,t≤ j→ m≤ j+1+d (r+j):=fun j h=> le_trans ht (mo h)
 have ce:charge n d r=∑j∈range t, (m-(j+1+d (r+j))):=by
  unfold charge;change (∑j∈range m, (m-(j+1+d (r+j))))=_
  apply (sum_subset (range_mono tm) ?_).symm
  intro j hj nj;exact Nat.sub_eq_zero_of_le (aft j (by simpa only[mem_range,not_lt] using nj))
 have ce':(charge n d r:ℤ)=∑j∈range t,((m:ℤ)-(j:ℤ)-1-(d (r+j):ℤ)):=by
  rw[ce,Nat.cast_sum];apply sum_congr rfl;intro j hj
  rw[Nat.cast_sub (bef j (mem_range.mp hj)).le];push_cast;ring
 have tn:t≤ n:=le_trans tm (Nat.div_le_self _ _)
 have pos:=good t tn
 simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at ce' pos
 have li:=linear_sum t
 have tw:2*m≤ n:=Nat.mul_div_le n 2
 have tw':(2:ℤ)*m≤ n:=by exact_mod_cast tw
 have mt:=mul_le_mul_of_nonneg_right tw' (Nat.cast_nonneg (α:=ℤ) t)
 refine ⟨r,hr,?_⟩;zify;push_cast
 nlinarith only[ce',pos,li,mt,sq_nonneg ((n:ℤ)-5*t)]
end CircularHalfCycleJan2

namespace CircularHalfGraphJan2
open Finset SimpleGraph CircularHalfCycleJan2
theorem window_edges {V:Type} [Fintype V] (G:SimpleGraph V) (u:ℕ→ V) (n m r:ℕ) (hm:m≤ n)
 (d:ℕ→ℕ) (close:∀i l,0< l→ l≤ d i→¬G.Adj (u i) (u (i+l)))
 (inj:∀x y,x< n→ y< n→ u (r+x)=u (r+y)→ x=y):
 ∃T:Finset V,T.card=m ∧ (G.induce (T:Set V)).edgeSet.ncard≤∑j∈range m, (m-(j+1+d (r+j))):=by
 classical
 let v:=fun j=> u (r+j)
 let T:Finset V:=(range m).image v
 have ct:T.card=m:=by
  rw[Finset.card_image_of_injOn];exact Finset.card_range m
  intro i hi j hj E; exact inj i j (lt_of_lt_of_le (mem_range.mp hi) hm) (lt_of_lt_of_le (mem_range.mp hj) hm) E
 let B:Finset (Σ_:ℕ,ℕ):=(range m).sigma (fun j=> Ico (j+1+d (r+j)) m)
 let P:=B.image (fun z=> s(v z.1,v z.2))
 have valid (j k:ℕ) (hj:j< m) (hk:k< m) (jk:j< k) (g:G.Adj (v j) (v k)):s(v j,v k)∈P:=by
  have far:d (r+j)< k-j:=by
   by_contra! h
   apply close (r+j) (k-j) (by omega) h
   have e:r+j+(k-j)=r+k:=by omega
   simpa only[e] using g
  apply mem_image.mpr
  refine ⟨⟨j,k⟩,mem_sigma.mpr ⟨mem_range.mpr hj,mem_Ico.mpr ⟨by change j+1+d (r+j)≤ k;omega,hk⟩⟩,rfl⟩
 have sub:(G.edgeFinset.filter (fun e=> e.toFinset⊆T))⊆P:=by
  intro e h
  obtain ⟨⟨x,y⟩,rfl⟩:=Sym2.mk_surjective e
  obtain ⟨eg,st⟩:=mem_filter.mp h
  have g:G.Adj x y:=by simpa using eg
  obtain ⟨j,hj,rfl⟩:=mem_image.mp (st (by simp : x∈(s(x,y):Sym2 V).toFinset))
  obtain ⟨k,hk,rfl⟩:=mem_image.mp (st (by simp : y∈(s(v j,y):Sym2 V).toFinset))
  rcases lt_trichotomy j k with jk|jk|kj
  · exact valid _ _ (mem_range.mp hj) (mem_range.mp hk) jk g
  · subst k;exact (g.ne rfl).elim
  · change s(v j,v k)∈P;rw[Sym2.eq_swap];exact valid _ _ (mem_range.mp hk) (mem_range.mp hj) kj g.symm
 have bound:=le_trans (card_le_card sub) (card_image_le (s:=B) (f:=fun z=> s(v z.1,v z.2)))
 rw[card_filter_edgeFinset_toFinset_subset] at bound
 have ec:(G.induce (T:Set V)).edgeSet.ncard=(G.induce (T:Set V)).edgeFinset.card:=Set.ncard_eq_toFinset_card' _
 refine ⟨T,ct,?_⟩
 rw[ec]
 simpa only[B,card_sigma,Nat.card_Ico] using bound

theorem actual {V:Type} [Fintype V] (G:SimpleGraph V) (u:ℕ→ V) (d:ℕ→ℕ)
 (pos:0< Fintype.card V) (period:∀i,d (Fintype.card V+i)=d i)
 (mono:∀i,d i≤1+d (i+1))
 (dense:0≤ pref (fun i=>(10:ℤ)*d i+5-3*Fintype.card V) (Fintype.card V))
 (close:∀i l,0< l→ l≤ d i→¬G.Adj (u i) (u (i+l)))
 (inj:∀r x y,x< Fintype.card V→ y< Fintype.card V→ u (r+x)=u (r+y)→ x=y):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 obtain ⟨r,_,h⟩:=window _ pos d period mono dense
 obtain ⟨T,c,b⟩:=window_edges G u (Fintype.card V) (Fintype.card V/2) r (Nat.div_le_self _ _) d close (inj r)
 exact ⟨T,c,le_trans (Nat.mul_le_mul_left 50 b) h⟩
end CircularHalfGraphJan2

namespace CircularHalfOrderJan2
open Finset
private structure OrderData (n:ℕ) where
 t:ℕ
 ht:0< t
 loc:Fin n→ℕ
 bound:∀i,loc i<3*t
 inc:StrictMono loc
namespace OrderData
variable {n:ℕ} [NeZero n] (H:OrderData n)
private def ix (k:ℕ):Fin n:=⟨k%n,Nat.mod_lt _ (NeZero.pos n)⟩
private def lift (k:ℕ):ℕ:=(3*H.t)*(k/n)+H.loc (ix k)
lemma lift_small (i:Fin n):H.lift i.val=H.loc i:=by
 have e:ix i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
 simp only[lift,Nat.div_eq_of_lt i.isLt,Nat.mul_zero,Nat.zero_add,e]
lemma lift_period (k:ℕ):H.lift (n+k)=H.lift k+3*H.t:=by
 have e:(ix (n+k):Fin n)=ix k:=by apply Fin.ext;dsimp[ix];rw[Nat.add_comm n k,Nat.add_mod_right]
 have h:(n+k)/n=k/n+1:=by rw[Nat.add_comm n k,Nat.add_div_right _ (NeZero.pos n)]
 simp only[lift,e,h];ring
lemma lift_inc:StrictMono H.lift:=by
 intro a b ab
 have dl:a/n≤ b/n:=Nat.div_le_div_right ab.le
 rcases lt_or_eq_of_le dl with l|l
 · have b1:=H.bound (ix a)
   have b2:=Nat.mul_le_mul_left (3*H.t) (Nat.succ_le_of_lt l)
   dsimp only[lift];rw[Nat.mul_succ] at b2;omega
 · have r1:=Nat.mod_add_div a n;have r2:=Nat.mod_add_div b n;rw[l]at r1
   have e:(ix a:Fin n)< ix b:=by change a%n< b%n;omega
   dsimp only[lift];rw[l];exact Nat.add_lt_add_left (H.inc e) _
private lemma exists_far (i:ℕ):∃j,H.lift i+H.t< H.lift (i+j):=by
 refine ⟨n,?_⟩;rw[Nat.add_comm i n,H.lift_period];have h:=H.ht;omega
private def first (i:ℕ):ℕ:=Nat.find (H.exists_far i)
private def d (i:ℕ):ℕ:=H.first i-1
private lemma first_p (i:ℕ):H.lift i+H.t< H.lift (i+H.first i):=Nat.find_spec (H.exists_far i)
private lemma first_pos (i:ℕ):0< H.first i:=by
 by_contra! h;have e:H.first i=0:=by omega
 have p:=H.first_p i;rw[e,Nat.add_zero]at p;omega
lemma d_lt (i:ℕ):H.d i< n:=by
 have f:H.first i≤ n:=Nat.find_min' (H.exists_far i) (by rw[Nat.add_comm i n,H.lift_period];have h:=H.ht;omega)
 have p:=H.first_pos i;unfold d;omega
lemma d_iff (i j:ℕ):j≤ H.d i↔H.lift (i+j)≤ H.lift i+H.t:=by
 have z:=H.first_pos i
 constructor
 · intro h;have h':j< H.first i:=by unfold d at h;omega
   exact le_of_not_gt (Nat.find_min (H.exists_far i) h')
 · intro h;by_contra! ng
   have h':H.first i≤ j:=by unfold d at ng;omega
   have l:=H.lift_inc.monotone (Nat.add_le_add_left h' i)
   have p:=H.first_p i;omega
lemma periodic (i:ℕ):H.d (n+i)=H.d i:=by
 have iff (j:ℕ):j≤ H.d (n+i)↔j≤ H.d i:=by
  rw[H.d_iff,H.d_iff,Nat.add_assoc,H.lift_period,H.lift_period];omega
 exact Nat.le_antisymm ((iff _).mp le_rfl) ((iff _).mpr le_rfl)
lemma slowly (i:ℕ):H.d i≤1+H.d (i+1):=by
 by_cases z:H.d i=0
 · omega
 · have e:i+1+(H.d i-1)=i+H.d i:=by omega
   have a:=(H.d_iff i (H.d i)).mp le_rfl
   have b:H.lift i≤ H.lift (i+1):=H.lift_inc.monotone (Nat.le_succ i)
   have c:H.d i-1≤ H.d (i+1):=(H.d_iff _ _).mpr (by rw[e];omega)
   omega
private def dist (i j:Fin n):ℕ:=if i≤ j then H.loc j-H.loc i else 3*H.t+H.loc j-H.loc i
lemma delta_val (i j:Fin n):(j-i).val=if i≤ j then j.val-i.val else n+j.val-i.val:=by
 rw[Fin.val_sub];split_ifs with le
 · have eq:n-i.val+j.val=(j.val-i.val)+n:=by have:=i.isLt;change i.val≤ j.val at le;omega
   rw[eq,Nat.add_mod_right,Nat.mod_eq_of_lt (by have:=j.isLt;omega)]
 · have li:j.val< i.val:=lt_of_not_ge le
   have e:n-i.val+j.val=n+j.val-i.val:=by have:=i.isLt;omega
   rw[e,Nat.mod_eq_of_lt (by omega)]
lemma lift_delta (i j:Fin n):H.lift (i.val+(j-i).val)=H.lift i.val+H.dist i j:=by
 rw[delta_val];unfold dist;split_ifs with h
 · have e:i.val+(j.val-i.val)=j.val:=by change i.val≤ j.val at h;omega
   rw[e,H.lift_small,H.lift_small];have l:=H.inc.monotone h;omega
 · have e:i.val+(n+j.val-i.val)=n+j.val:=by have:=i.isLt;omega
   rw[e,H.lift_period,H.lift_small,H.lift_small];have b:=H.bound i;omega
lemma dist_d (i j:Fin n):(j-i).val≤ H.d i.val↔H.dist i j≤ H.t:=by rw[H.d_iff,H.lift_delta];omega
lemma dist_sum (i j:Fin n) (ne:i≠ j):H.dist i j+H.dist j i=3*H.t:=by
 rcases lt_or_gt_of_ne ne with h|h
 · have a:=H.inc h;have b:=H.bound j;simp only[dist,if_pos h.le,if_neg (not_le_of_gt h)];omega
 · have a:=H.inc h;have b:=H.bound i;simp only[dist,if_pos h.le,if_neg (not_le_of_gt h)];omega
end OrderData
export OrderData (ix dist)
end CircularHalfOrderJan2

namespace CircularHalfCountJan2
open Finset CircularHalfOrderJan2 CircularHalfCycleJan2
variable {n:ℕ}[NeZero n] (H:OrderData n)
private def near (i j:Fin n):Prop:=i≠ j ∧ H.dist i j≤ H.t
private instance (i j:Fin n):Decidable (near H i j):=by unfold near;infer_instance
private def zone (i j:Fin n):Prop:=H.t< H.dist i j ∧ H.t< H.dist j i
private instance (i j:Fin n):Decidable (zone H i j):=by unfold zone;infer_instance
private def opp (i:Fin n):Finset (Fin n):=univ.filter (zone H i)
lemma dist_self (i:Fin n):H.dist i i=0:=by simp[CircularHalfOrderJan2.dist]
lemma row (i:Fin n): (∑j:Fin n, if near H i j then (1:ℤ) else 0)=H.d i.val:=by
 let w:=fun l:ℕ=> if 0< l ∧ l≤ H.d i.val then (1:ℤ) else 0
 have e (j:Fin n):(if near H i j then (1:ℤ) else 0)=w (j-i).val:=by
  have E:(0<(j-i).val)↔i≠ j:=by
   rw[Nat.pos_iff_ne_zero];constructor
   · intro h eq;subst j;simpa using h
   · intro h z;have u:j-i=0:=Fin.ext (by simpa using z)
     exact h (sub_eq_zero.mp u).symm
  simp only[w,near,E,H.dist_d]
 have h:=Equiv.sum_comp (Equiv.subRight i) (fun j:Fin n=> w j.val)
 simp only [Equiv.subRight_apply] at h
 have R:((range n).filter (fun l=>0< l ∧ l≤ H.d i.val))=Icc 1 (H.d i.val):=by
  ext j;simp only[mem_filter,mem_range,mem_Icc];have z:=H.d_lt i.val;omega
 simp_rw[e];rw[h,Fin.sum_univ_eq_sum_range];unfold w
 rw[←sum_filter,R];simp
lemma partition (i j:Fin n): (if i=j then (1:ℤ) else 0)+(if near H i j then 1 else 0)+
 (if near H j i then 1 else 0)+(if zone H i j then 1 else 0)=1:=by
 by_cases e:i=j
 · subst j;simp [near,zone,dist_self]
 · have eo:=Ne.symm e;have ds:=H.dist_sum i j e;have hp:=H.ht
   unfold near zone
   by_cases f:H.dist i j≤ H.t <;> by_cases b:H.dist j i≤ H.t <;> simp_all <;> omega
lemma zone_sum (i:Fin n):(∑j:Fin n,if zone H i j then (1:ℤ) else 0)=(opp H i).card:=by
 rw[←sum_filter];simp only[opp,sum_const,nsmul_eq_mul,mul_one]
theorem dense (cap:∀i:Fin n,5*(opp H i).card≤2*n):
 0≤ pref (fun j=>(10:ℤ)*H.d j+5-3*n) n:=by
 have p (i:Fin n):
  1+(H.d i.val:ℤ)+(∑j:Fin n,if near H j i then (1:ℤ) else 0)+(opp H i).card=n:=by
  have s:=sum_congr (rfl : (univ:Finset (Fin n))=univ) (fun j _=> partition H i j)
  simp only[sum_add_distrib,row,zone_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at s
  simpa using s
 have p':=sum_congr (rfl : (univ:Finset (Fin n))=univ) (fun i _=> p i)
 have swapped:(∑i:Fin n,∑j:Fin n,if near H j i then (1:ℤ) else 0)=∑i:Fin n,(H.d i.val:ℤ):=by
  rw[sum_comm];simp_rw[row]
 simp only[sum_add_distrib,swapped,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at p'
 have q (i:Fin n):(5:ℤ)*(opp H i).card≤2*n:=by exact_mod_cast cap i
 have u:=sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _=> q i)
 simp only[←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
 unfold pref;rw[←Fin.sum_univ_eq_sum_range]
 simp only[sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 linarith only[p',u]
theorem zone_short (i a b:Fin n) (ha:zone H i a) (hb:zone H i b):
 H.dist a b≤ H.t∨H.dist b a≤ H.t:=by
 have na:i≠ a:=by rintro rfl;have h:=ha.1;rw[dist_self]at h;omega
 have nb:i≠ b:=by rintro rfl;have h:=hb.1;rw[dist_self]at h;omega
 have da:=H.dist_sum i a na;have db:=H.dist_sum i b nb
 have af:=ha.1;have ag:=ha.2;have bf:=hb.1;have bg:=hb.2
 have ia:=H.bound i;have aa:=H.bound a;have ba:=H.bound b
 unfold CircularHalfOrderJan2.dist at *
 simp only[←H.inc.le_iff_le] at *
 split_ifs at * <;> omega
end CircularHalfCountJan2

/- Real-valued extension of merged @bigdegenenergy/#260573 rounding,
 adapted from the Apache-2.0 OMA pentagon-edit proof. -/
namespace ErdosRealHalfRound29
open Finset SimpleGraph
open scoped Classical
section Count
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Twice the number of edges of the induced graph on S is the sum of degrees inside S.
omit [Fintype V] [DecidableEq V] in
lemma two_mul_induce (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeSet.ncard = ∑ v ∈ S, (S.filter (G.Adj v)).card := by
  classical
  set H := G.induce (S : Set V)
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset, ← H.sum_degrees_eq_twice_card_edges]
  rw [← Finset.sum_coe_sort S]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun v => ?_
  simp only [Equiv.refl_apply]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => (w : V)) ?_ ?_ ?_
  · intro w hw
    simp only [SimpleGraph.mem_neighborFinset, H, SimpleGraph.comap_adj,
      Function.Embedding.coe_subtype] at hw
    exact mem_filter.mpr ⟨by simp, hw⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro w hw
    obtain ⟨hwS, hadj⟩ := mem_filter.mp hw
    refine ⟨⟨w, by simp [hwS]⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact hadj
end Count
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma quad_transfer {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) {a b : V} (hab : a ≠ b) (t : ℝ) :
    let xt : V → ℝ := fun v => if v = a then x a + t else if v = b then x b - t else x v
    (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      2 * t * ((∑ v : V, if G.Adj a v then x v else 0) -
               (∑ v : V, if G.Adj b v then x v else 0)) -
      2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
  intro xt
  let δ : V → ℝ := fun v => if v = a then t else if v = b then -t else 0
  have hxt : ∀ v, xt v = x v + δ v := by
    intro v
    by_cases hva : v = a
    · subst hva; simp [xt, δ]
    · by_cases hvb : v = b
      · subst hvb; simp [xt, δ, hva]; ring
      · simp [xt, δ, hva, hvb]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then xt u * xt v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) +
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    by_cases h : G.Adj u v
    · simp only [h, ↓reduceIte, hxt u, hxt v]; ring
    · simp [h]
  have hlin1 : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) =
      t * ((∑ v : V, if G.Adj a v then x v else 0) -
           (∑ v : V, if G.Adj b v then x v else 0)) := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * x v else 0) =
        δ u * (∑ v : V, if G.Adj u v then x v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have hsum : ∑ u : V, δ u * (∑ v : V, if G.Adj u v then x v else 0) =
        ∑ u : V, ((if u = a then t * (∑ v : V, if G.Adj u v then x v else 0) else 0) +
                  (if u = b then (-t) * (∑ v : V, if G.Adj u v then x v else 0) else 0)) := by
      apply Finset.sum_congr rfl; intro u _
      dsimp [δ]
      by_cases hua : u = a
      · subst hua; simp [hab]
      · by_cases hub : u = b
        · subst hub; simp [hua]
        · simp [hua, hub]
    rw [hsum, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  have hlin2 : (∑ u : V, ∑ v : V, if G.Adj u v then x u * δ v else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then δ u * x v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro v _
    apply Finset.sum_congr rfl; intro u _
    have hcomm : G.Adj u v ↔ G.Adj v u := G.adj_comm u v
    by_cases h : G.Adj v u
    · simp [h, hcomm.mpr h, mul_comm]
    · simp [h, mt hcomm.mp h]
  have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then δ u * δ v else 0) =
      -2 * (if G.Adj a b then (1 : ℝ) else 0) * t ^ 2 := by
    have hinner : ∀ u : V, (∑ v : V, if G.Adj u v then δ u * δ v else 0) =
        δ u * (∑ v : V, if G.Adj u v then δ v else 0) := by
      intro u; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro v _; split_ifs <;> ring
    simp_rw [hinner]
    have houter : ∀ f : V → ℝ, (∑ u : V, δ u * f u) = t * f a - t * f b := by
      intro f
      have : (∑ u : V, δ u * f u) =
          ∑ u : V, ((if u = a then t * f u else 0) + (if u = b then (-t) * f u else 0)) := by
        apply Finset.sum_congr rfl; intro u _
        dsimp [δ]
        by_cases hua : u = a
        · subst hua; simp [hab]
        · by_cases hub : u = b
          · subst hub; simp [hua]
          · simp [hua, hub]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
    rw [houter]
    have hfa : (∑ v : V, if G.Adj a v then δ v else 0) = if G.Adj a b then -t else 0 := by
      have : (∑ v : V, if G.Adj a v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj a v then t else 0) else 0) +
                    (if v = b then (if G.Adj a v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl a, zero_add]
    have hfb : (∑ v : V, if G.Adj b v then δ v else 0) = if G.Adj b a then t else 0 := by
      have : (∑ v : V, if G.Adj b v then δ v else 0) =
          ∑ v : V, ((if v = a then (if G.Adj b v then t else 0) else 0) +
                    (if v = b then (if G.Adj b v then -t else 0) else 0)) := by
        apply Finset.sum_congr rfl; intro v _
        dsimp [δ]
        by_cases hva : v = a
        · subst hva; simp [hab]
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      rw [this, Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, G.loopless.irrefl b, add_zero]
    rw [hfa, hfb]
    have hcomm : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
    by_cases h : G.Adj a b
    · simp [h, hcomm.mpr h]; ring
    · simp [h, mt hcomm.mp h]
  rw [hsplit, hlin2, hlin1, hquad]
  ring

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private lemma fractional_round_exact {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    ∀ (m : ℕ) (x : V → ℝ),
      #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) ≤ m →
      (∀ v, 0 ≤ x v ∧ x v ≤ 1) →
      (∑ v : V, x v) = (k : ℝ) →
      ∃ S : Finset V, #S = k ∧
        ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) ≤
          ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
  intro m
  induction m with
  | zero =>
    intro x hm hbox hsum
    have hall01 : ∀ v : V, x v = 0 ∨ x v = 1 := by
      intro v
      have hnot : ¬ (0 < x v ∧ x v < 1) := by
        intro hv
        have hmem : v ∈ (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hpos : 0 < #((Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)) :=
          Finset.card_pos.mpr ⟨v, hmem⟩
        omega
      rcases hbox v with ⟨h0, h1⟩
      by_cases hz : x v = 0
      · exact Or.inl hz
      · by_cases ho : x v = 1
        · exact Or.inr ho
        · exact (hnot ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
    let S : Finset V := (Finset.univ : Finset V).filter (fun v => x v = 1)
    have hcard : (#S : ℝ) = (k : ℝ) := by
      rw [← hsum]
      have h1 : (∑ v : V, x v) = ∑ v : V, if x v = 1 then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
      rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    refine ⟨S, by exact_mod_cast hcard, ?_⟩
    have heq : ((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ) =
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      push_cast
      have hL : (∑ u ∈ S, (#(S.filter (G.Adj u)) : ℝ)) =
          ∑ u : V, if x u = 1 then (∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0) else 0 := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr rfl; intro u _
        have : (#(S.filter (G.Adj u)) : ℝ) =
            ∑ v : V, if G.Adj u v then (if x v = 1 then (1 : ℝ) else 0) else 0 := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]
          simp only [Nat.cast_one]
          rw [Finset.sum_filter]
          have : ∑ v ∈ S, (if G.Adj u v then (1 : ℝ) else 0) =
              ∑ v : V, if x v = 1 then (if G.Adj u v then (1 : ℝ) else 0) else 0 :=
            Finset.sum_filter _ _
          rw [this]
          apply Finset.sum_congr rfl; intro v _
          split_ifs <;> rfl
        exact this
      rw [hL]
      apply Finset.sum_congr rfl; intro u _
      rcases hall01 u with hu0 | hu1
      · simp [hu0]
      · simp only [hu1, ↓reduceIte, one_mul]
        apply Finset.sum_congr rfl; intro v _
        rcases hall01 v with hv | hv <;> simp [hv]
    exact le_of_eq heq
  | succ m ih =>
    intro x hm hbox hsum
    let F : Finset V := (Finset.univ : Finset V).filter (fun v => 0 < x v ∧ x v < 1)
    have hFm : #F ≤ m + 1 := hm
    by_cases hF0 : #F = 0
    · exact ih x (show #F ≤ m by omega) hbox hsum
    · have hF2 : 2 ≤ #F := by
        by_contra hlt
        have hF1 : #F = 1 := by omega
        obtain ⟨a, haF⟩ := Finset.card_eq_one.mp hF1
        have hmem_a : a ∈ F := by rw [haF]; exact Finset.mem_singleton_self a
        have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp hmem_a).2
        have hother : ∀ v : V, v ≠ a → x v = 0 ∨ x v = 1 := by
          intro v hva
          have hnot : v ∉ F := by rw [haF]; exact Finset.notMem_singleton.mpr hva
          have hnf : ¬ (0 < x v ∧ x v < 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩)
          rcases hbox v with ⟨h0, h1⟩
          by_cases hz : x v = 0
          · exact Or.inl hz
          · by_cases ho : x v = 1
            · exact Or.inr ho
            · exact (hnf ⟨lt_of_le_of_ne h0 (Ne.symm hz), lt_of_le_of_ne h1 ho⟩).elim
        let S1 : Finset V := ((Finset.univ : Finset V).erase a).filter (fun v => x v = 1)
        have hsum_er : ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (#S1 : ℝ) := by
          have : ∑ v ∈ (Finset.univ : Finset V).erase a, x v =
              ∑ v ∈ (Finset.univ : Finset V).erase a, if x v = 1 then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl; intro v hv
            rcases hother v (Finset.ne_of_mem_erase hv) with hv' | hv' <;> simp [hv']
          rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hsplit_sum : x a + ∑ v ∈ (Finset.univ : Finset V).erase a, x v = (k : ℝ) := by
          rw [Finset.add_sum_erase _ _ (Finset.mem_univ a), hsum]
        rw [hsum_er] at hsplit_sum
        have hxa_eq : x a = (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by push_cast; linarith
        have h1 : (0 : ℤ) < (k : ℤ) - (#S1 : ℤ) := by
          have : (0 : ℝ) < (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) := by linarith [ha_frac.1, hxa_eq]
          exact_mod_cast this
        have h2 : (k : ℤ) - (#S1 : ℤ) < 1 := by
          have : (((k : ℤ) - (#S1 : ℤ) : ℤ) : ℝ) < (1 : ℝ) := by linarith [ha_frac.2, hxa_eq]
          exact_mod_cast this
        omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < #F)
      have ha_frac : 0 < x a ∧ x a < 1 := (Finset.mem_filter.mp haF).2
      have hb_frac : 0 < x b ∧ x b < 1 := (Finset.mem_filter.mp hbF).2
      let d1 : ℝ := min (x a) (1 - x b)
      let d2 : ℝ := min (1 - x a) (x b)
      have hd1_pos : 0 < d1 := lt_min ha_frac.1 (by linarith)
      have hd2_pos : 0 < d2 := lt_min (by linarith) hb_frac.1
      let step : ℝ → (V → ℝ) := fun t v =>
        if v = a then x a + t else if v = b then x b - t else x v
      have hstep_sum : ∀ t : ℝ, ∑ v : V, step t v = (k : ℝ) := by
        intro t
        have hdiff : ∑ v : V, (step t v - x v) = 0 := by
          have : ∑ v : V, (step t v - x v) =
              ∑ v : V, ((if v = a then t else 0) + (if v = b then -t else 0)) := by
            apply Finset.sum_congr rfl; intro v _
            dsimp [step]
            by_cases hva : v = a
            · subst hva; simp [hab]
            · by_cases hvb : v = b
              · subst hvb; simp [hva]
              · simp [hva, hvb]
          rw [this, Finset.sum_add_distrib]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
        rw [Finset.sum_sub_distrib] at hdiff; linarith
      have hstep_box : ∀ t : ℝ, -d1 ≤ t → t ≤ d2 → ∀ v, 0 ≤ step t v ∧ step t v ≤ 1 := by
        intro t ht1 ht2 v
        dsimp [step]
        by_cases hva : v = a
        · rw [hva]; simp only [↓reduceIte]
          have h1 : d1 ≤ x a := min_le_left (x a) (1 - x b)
          have h2 : d2 ≤ 1 - x a := min_le_left (1 - x a) (x b)
          constructor <;> linarith
        · by_cases hvb : v = b
          · rw [hvb]; simp only [hab.symm, ↓reduceIte]
            have h1 : d1 ≤ 1 - x b := min_le_right (x a) (1 - x b)
            have h2 : d2 ≤ x b := min_le_right (1 - x a) (x b)
            constructor <;> linarith
          · simp only [hva, hvb, ↓reduceIte]; exact hbox v
      have hcard_drop : ∀ t : ℝ, (t = -d1 ∨ t = d2) →
          #((Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)) ≤ m := by
        intro t ht
        let F' := (Finset.univ : Finset V).filter (fun v => 0 < step t v ∧ step t v < 1)
        have hsub : F' ⊆ F := by
          intro v hv
          have hv' := (Finset.mem_filter.mp hv).2
          by_cases hva : v = a
          · subst hva; exact haF
          · by_cases hvb : v = b
            · subst hvb; exact hbF
            · have : step t v = x v := by dsimp [step]; simp [hva, hvb]
              rw [this] at hv'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv'⟩
        have hssub : F' ⊂ F := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hsub, ?_⟩
          intro heq
          rcases ht with rfl | rfl
          · rcases min_choice (x a) (1 - x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.1
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.2
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
          · rcases min_choice (1 - x a) (x b) with hmin | hmin
            · have ha' : a ∈ F' := heq.symm ▸ haF
              have := (Finset.mem_filter.mp ha').2.2
              dsimp [step] at this; simp only [↓reduceIte] at this; linarith
            · have hb' : b ∈ F' := heq.symm ▸ hbF
              have := (Finset.mem_filter.mp hb').2.1
              dsimp [step] at this; simp only [hab.symm, ↓reduceIte] at this; linarith
        have hlt : #F' < #F := Finset.card_lt_card hssub
        exact show #F' ≤ m by omega
      let Q : ℝ → ℝ := fun t => ∑ u : V, ∑ v : V, if G.Adj u v then step t u * step t v else 0
      let L : ℝ := (∑ v : V, if G.Adj a v then x v else 0) -
                   (∑ v : V, if G.Adj b v then x v else 0)
      let c : ℝ := if G.Adj a b then 1 else 0
      have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
      have hstep0 : ∀ v : V, step 0 v = x v := by
        intro v; dsimp [step]; by_cases hva : v = a
        · subst hva; simp
        · by_cases hvb : v = b
          · subst hvb; simp [hva]
          · simp [hva, hvb]
      have hQ0_eq : Q 0 = ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
        dsimp [Q]; apply Finset.sum_congr rfl; intro u _
        apply Finset.sum_congr rfl; intro v _; rw [hstep0 u, hstep0 v]
      have hQ1 : Q (-d1) = Q 0 + 2 * (-d1) * L - 2 * c * (-d1) ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab (-d1)
      have hQ2 : Q d2 = Q 0 + 2 * d2 * L - 2 * c * d2 ^ 2 := by
        rw [hQ0_eq]; exact quad_transfer G x hab d2
      have hcomb : d2 * Q (-d1) + d1 * Q d2 ≤ (d1 + d2) * Q 0 := by
        rw [hQ1, hQ2]
        have hsq : 0 ≤ 2 * c * d1 * d2 * (d1 + d2) := by positivity
        nlinarith
      by_cases h1 : Q (-d1) ≤ Q 0
      · obtain ⟨S, hSk, hSQ⟩ := ih (step (-d1)) (hcard_drop (-d1) (Or.inl rfl))
          (hstep_box (-d1) (le_refl _) (by linarith)) (hstep_sum (-d1))
        exact ⟨S, hSk, hSQ.trans (h1.trans (le_of_eq hQ0_eq))⟩
      · have h2 : Q d2 ≤ Q 0 := by nlinarith
        obtain ⟨S, hSk, hSQ⟩ := ih (step d2) (hcard_drop d2 (Or.inr rfl))
          (hstep_box d2 (by linarith) (le_refl _)) (hstep_sum d2)
        exact ⟨S, hSk, hSQ.trans (h2.trans (le_of_eq hQ0_eq))⟩

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem round_to {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (L:ℝ) (hL:0≤ L)
    (hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1) (hm:(Fintype.card V:ℝ)/2≤∑v:V,x v)
    (hedge : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) ≤ 2*L) :
    ∃ S : Finset V, S.card=Fintype.card V/2 ∧ ((G.induce (S:Set V)).edgeSet.ncard:ℝ)≤ L := by
  have hh : (2:ℕ)*(Fintype.card V/2) ≤ Fintype.card V := Nat.mul_div_le _ _
  have hhq : (2:ℝ)*((Fintype.card V/2:ℕ):ℝ)≤(Fintype.card V:ℝ):=by exact_mod_cast hh
  have hsum : ((Fintype.card V/2:ℕ):ℝ)≤∑v:V,x v:=by linarith
  set n := Fintype.card V
  set k := n / 2
  by_cases hk0 : k = 0
  · refine ⟨∅, by rw[hk0];rfl, ?_⟩
    have eq:=two_mul_induce G (∅:Finset V)
    simp only [sum_empty] at eq
    have he:(G.induce ((∅:Finset V):Set V)).edgeSet.ncard=0:=by omega
    rw[he];exact_mod_cast hL
  · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hS_pos : (0 : ℝ) < ∑ v : V, x v := lt_of_lt_of_le hk_pos hsum
    let c : ℝ := (k : ℝ) / (∑ v : V, x v)
    have hc_pos : 0 < c := div_pos hk_pos hS_pos
    have hc_le1 : c ≤ 1 := (div_le_one hS_pos).mpr hsum
    let y : V → ℝ := fun v => c * x v
    have hy_box : ∀ v, 0 ≤ y v ∧ y v ≤ 1 := by
      intro v; rcases hbox v with ⟨h0, h1⟩
      exact ⟨mul_nonneg hc_pos.le h0, by nlinarith⟩
    have hy_sum : ∑ v : V, y v = (k : ℝ) := by
      dsimp [y, c]; rw [← Finset.mul_sum]; field_simp [hS_pos.ne']
    have hy_edge : (∑ u : V, ∑ v : V, if G.Adj u v then y u * y v else 0) ≤
        ∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0 := by
      apply Finset.sum_le_sum; intro u _
      apply Finset.sum_le_sum; intro v _
      split_ifs
      · dsimp [y]
        have hu0 := (hbox u).1; have hv0 := (hbox v).1
        have hc2 : c * c ≤ 1 := by nlinarith
        nlinarith [mul_nonneg hu0 hv0]
      · exact le_refl 0
    obtain ⟨S, hSk, hSQ⟩ := fractional_round_exact G k n y
      (Finset.card_le_univ _) hy_box hy_sum
    refine ⟨S,hSk,?_⟩
    have eq: (2:ℝ)*((G.induce (S:Set V)).edgeSet.ncard:ℝ)=((∑ u ∈ S, #(S.filter (G.Adj u)) : ℕ) : ℝ):=by
      exact_mod_cast two_mul_induce G S
    linarith [hSQ,hy_edge,hedge]

end ErdosRealHalfRound29

namespace CircularHalfLargeJan2
open Finset SimpleGraph
theorem large {V:Type} [Fintype V] (G:SimpleGraph V)
 (tf:∀x y z,G.Adj x y→ G.Adj y z→¬G.Adj x z)
 (hn:0< Fintype.card V) (I:Finset V) (ind:∀x∈I,∀y∈I,¬G.Adj x y)
 (big:2*Fintype.card V≤5*I.card):
 ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2:=by
 classical
 let n:ℝ:=Fintype.card V
 have np:0< n:=by dsimp only [n];exact_mod_cast hn
 let w:=fun _:V=>(1:ℝ)/n
 have wn (i:V):0≤ w i:=by dsimp only[w];positivity
 have ws:(∑i:V,w i)=1:=by simp only[w,sum_const,card_univ,nsmul_eq_mul];change n*(1/n)=1;field_simp
 have ib:(2:ℝ)/5≤∑i∈I,w i:=by
  simp only[w,sum_const,nsmul_eq_mul];rw[←mul_div_assoc,mul_one]
  rw[le_div_iff₀ np];have c:(2:ℝ)*n≤5*(I.card:ℝ):=by dsimp only [n];exact_mod_cast big
  linarith
 obtain ⟨s,box,mass,cost⟩:=R27HighAlphaJan2.continuous_razborov_two_fifths G.Adj (fun _ _ h=> h.symm) tf w wn ws I ind ib
 let x:=fun i=> n*s i
 have b (i):0≤ x i ∧ x i≤1:=by
  have t: s i*n≤1:=(le_div_iff₀ np).mp (box i).2
  exact ⟨mul_nonneg np.le (box i).1,by simpa[x,mul_comm] using t⟩
 have size:(∑i:V,x i)=n/2:=by simp only[x,←mul_sum,mass];ring
 have tr (i j:V):(if G.Adj i j then x i*x j else 0) =n^2*(if G.Adj i j then s i*s j else 0):=by
  by_cases e:G.Adj i j <;> simp[e,x] <;> ring
 have calc':(∑i:V,∑j:V,if G.Adj i j then x i*x j else 0)=n^2*(∑i:V,∑j:V,if G.Adj i j then s i*s j else 0):=by simp_rw[tr,←mul_sum]
 have pay:(∑i:V,∑j:V,if G.Adj i j then x i*x j else 0)≤2*(n^2/50):=by
  rw[calc'];nlinarith only[mul_le_mul_of_nonneg_left cost (sq_nonneg n)]
 obtain ⟨T,ts,tc⟩:=ErdosRealHalfRound29.round_to G x (n^2/50) (by positivity) b size.ge pay
 refine ⟨T,ts,?_⟩;have c:(50:ℝ)*(G.induce (T:Set V)).edgeSet.ncard≤ n^2:=by linarith
 dsimp only [n] at c
 exact_mod_cast c
end CircularHalfLargeJan2

namespace CircularHalfActualJan2
open Finset SimpleGraph CircularHalfOrderJan2 CircularHalfCountJan2
variable {n : ℕ} [NeZero n]
private lemma iadd (r j : ℕ) : (ix (r+j) : Fin n) = ix r + ix j := by
  apply Fin.ext
  exact Nat.add_mod r j n
private lemma dmod (H : OrderData n) (r : ℕ) : H.d r = H.d (r%n) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases small : r < n
    · rw [Nat.mod_eq_of_lt small]
    · have hp := NeZero.pos n
      have e : r = n + (r-n) := by omega
      have m : r%n = (r-n)%n := calc
        r%n = (n+(r-n))%n := congrArg (·%n) e
        _ = (r-n)%n := by rw [Nat.add_comm n _,Nat.add_mod_right]
      calc
        H.d r = H.d (n+(r-n)) := congrArg H.d e
        _ = H.d (r-n) := H.periodic _
        _ = H.d ((r-n)%n) := ih _ (by omega)
        _ = H.d (r%n) := congrArg H.d m.symm

theorem ordered {V : Type} [Fintype V] [NeZero (Fintype.card V)]
    (G : SimpleGraph V) (H : OrderData (Fintype.card V))
    (v : Fin (Fintype.card V) ≃ V)
    (safe : ∀ i j, G.Adj (v i) (v j) → H.t < H.dist i j) :
    ∃ T : Finset V, T.card = Fintype.card V/2 ∧
      50*(G.induce (T:Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  have adjzone (i j) (e : G.Adj (v i) (v j)) : zone H i j := ⟨safe _ _ e,safe _ _ e.symm⟩
  have dis (i a b) (ha : zone H i a) (hb : zone H i b) : ¬G.Adj (v a) (v b) := by
    intro e
    rcases zone_short H i a b ha hb with x|x
    · exact (not_lt_of_ge x) (safe _ _ e)
    · exact (not_lt_of_ge x) (safe _ _ e.symm)
  by_cases cap : ∀ i, 5*(opp H i).card ≤ 2*Fintype.card V
  · apply CircularHalfGraphJan2.actual G (fun k => v (ix k)) H.d (NeZero.pos _) H.periodic H.slowly (dense H cap)
    · intro r j _ hj e
      have dj := H.d_lt r
      have eq : ((ix (r+j) : Fin (Fintype.card V)) - ix r).val = j := by
        rw [iadd,add_sub_cancel_left];exact Nat.mod_eq_of_lt (by omega)
      have hd : ((ix (r+j) : Fin (Fintype.card V)) - ix r).val ≤ H.d (ix r : Fin (Fintype.card V)).val := by
        rw [eq];change j ≤ H.d (r%(Fintype.card V));rwa [←dmod]
      exact (not_lt_of_ge ((H.dist_d _ _).mp hd)) (safe _ _ e)
    · intro r x y hx hy eq
      have ee := v.injective eq
      rw [iadd,iadd,add_left_cancel_iff] at ee
      have zz := congrArg Fin.val ee
      simpa only [ix,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using zz
  · obtain ⟨i,hi⟩ := not_forall.mp cap
    let I := (opp H i).map v.toEmbedding
    apply CircularHalfLargeJan2.large G _ (NeZero.pos _) I _ _
    · intro x y z xy yz xz
      rcases v.surjective x with ⟨a,rfl⟩
      rcases v.surjective y with ⟨b,rfl⟩
      rcases v.surjective z with ⟨c,rfl⟩
      exact dis b a c (adjzone _ _ xy.symm) (adjzone _ _ yz) xz
    · intro x hx y hy
      obtain ⟨a,ma,rfl⟩ := mem_map.mp hx
      obtain ⟨b,mb,rfl⟩ := mem_map.mp hy
      exact dis i a b (mem_filter.mp ma).2 (mem_filter.mp mb).2
    · have t := (lt_of_not_ge hi).le
      simpa only [I,card_map] using t

private def distance (t x y : ℕ) := if x≤ y then y-x else 3*t+y-x

theorem placed {V : Type} [Fintype V] [NeZero (Fintype.card V)] (G : SimpleGraph V)
    (t : ℕ) (ht : 0< t) (p : V → ℕ) (inj : Function.Injective p)
    (bound : ∀ v, p v < 3*t) (safe : ∀ x y, G.Adj x y → t < distance t (p x) (p y)) :
    ∃ T : Finset V, T.card = Fintype.card V/2 ∧
      50*(G.induce (T:Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  letI : LinearOrder V := LinearOrder.lift' p inj
  let v := Fintype.orderIsoFinOfCardEq V rfl
  let H : OrderData (Fintype.card V) := ⟨t,ht,fun j=> p (v j),fun j=> bound (v j),fun _ _ h=> v.strictMono h⟩
  apply ordered G H v.toEquiv
  intro i j e
  have h := safe (v i) (v j) e
  change t < (if i≤ j then p (v j)-p (v i) else 3*t+p (v j)-p (v i))
  have ee : i≤ j ↔ p (v i)≤ p (v j) := H.inc.le_iff_le.symm
  simpa only [distance,←ee] using h
end CircularHalfActualJan2

namespace CircularHalfBudgetJan2
open Finset CircularHalfCycleJan2

/-- A sharp charge bound for any retained mass and any target scale, not just half the circle. -/
theorem budget (n m D:ℕ) (hn:0< n) (hm:m≤ n) (d:ℕ→ℕ)
    (period:∀i,d (n+i)=d i) (mono:∀i,d i≤1+d (i+1))
    (dense:0≤ pref (fun i=>(10:ℤ)*d i+5-10*m+2*D) n):
    ∃r< n,50*(∑j∈range m, (m-(j+1+d (r+j))))≤ D^2:=by
  obtain ⟨r,hr,good⟩:=good_rotation n hn (fun i=>(10:ℤ)*d i+5-10*m+2*D) (by intro j;rw[period]) dense
  have mo:Monotone (fun j:ℕ=> j+1+d (r+j)):=by
    apply monotone_nat_of_le_succ;intro j;have h:=mono (r+j);rw [Nat.add_assoc] at h;omega
  have ex:∃j:ℕ,m≤ j+1+d (r+j):=⟨m,by omega⟩
  let t:=Nat.find ex
  have ht:m≤ t+1+d (r+t):=Nat.find_spec ex
  have tm:t≤ m:=Nat.find_min' ex (by omega)
  have bef:∀j< t,j+1+d (r+j)< m:=by intro j h;exact lt_of_not_ge (Nat.find_min ex h)
  have aft:∀j,t≤ j→m≤ j+1+d (r+j):=fun j h=> le_trans ht (mo h)
  let c:=∑j∈range m, (m-(j+1+d (r+j)))
  have ce:c=∑j∈range t,(m-(j+1+d (r+j))):=by
    unfold c
    apply (sum_subset (range_mono tm) ?_).symm
    intro j _ nj;exact Nat.sub_eq_zero_of_le (aft j (by simpa only[mem_range,not_lt] using nj))
  have ce':(c:ℤ)=∑j∈range t,((m:ℤ)-(j:ℤ)-1-(d (r+j):ℤ)):=by
    rw[ce,Nat.cast_sum];apply sum_congr rfl;intro j hj
    rw[Nat.cast_sub (bef j (mem_range.mp hj)).le];push_cast;ring
  have pos:=good t (le_trans tm hm)
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul] at ce' pos
  have li:=linear_sum t
  refine ⟨r,hr,?_⟩
  change 50*c≤ D^2
  zify;push_cast
  nlinarith only[ce',pos,li,sq_nonneg ((D:ℤ)-5*t)]
end CircularHalfBudgetJan2

namespace VegaNamedWindowJan2
open scoped Classical
open Finset SimpleGraph CircularHalfCycleJan2
theorem named {V:Type} [Fintype V] (G:SimpleGraph V) (u:ℕ→ V) (n m r:ℕ) (hm:m≤ n)
 (d:ℕ→ℕ) (close:∀i l,0< l→ l≤ d i→¬G.Adj (u i) (u (i+l)))
 (inj:∀x y,x< n→ y< n→ u (r+x)=u (r+y)→ x=y):
 let T : Finset V := (range m).image (fun j=> u (r+j))
 T.card=m ∧ (G.induce (T:Set V)).edgeSet.ncard≤∑j∈range m, (m-(j+1+d (r+j))):=by
 classical
 let v:=fun j=> u (r+j)
 let T:Finset V:=(range m).image v
 have ct:T.card=m:=by
  rw[Finset.card_image_of_injOn];exact Finset.card_range m
  intro i hi j hj E; exact inj i j (lt_of_lt_of_le (mem_range.mp hi) hm) (lt_of_lt_of_le (mem_range.mp hj) hm) E
 let B:Finset (Σ_:ℕ,ℕ):=(range m).sigma (fun j=> Ico (j+1+d (r+j)) m)
 let P:=B.image (fun z=> s(v z.1,v z.2))
 have valid (j k:ℕ) (hj:j< m) (hk:k< m) (jk:j< k) (g:G.Adj (v j) (v k)):s(v j,v k)∈P:=by
  have far:d (r+j)< k-j:=by
   by_contra! h
   apply close (r+j) (k-j) (by omega) h
   have e:r+j+(k-j)=r+k:=by omega
   simpa only[e] using g
  apply mem_image.mpr
  refine ⟨⟨j,k⟩,mem_sigma.mpr ⟨mem_range.mpr hj,mem_Ico.mpr ⟨by change j+1+d (r+j)≤ k;omega,hk⟩⟩,rfl⟩
 have sub:(G.edgeFinset.filter (fun e=> e.toFinset⊆T))⊆P:=by
  intro e h
  obtain ⟨⟨x,y⟩,rfl⟩:=Sym2.mk_surjective e
  obtain ⟨eg,st⟩:=mem_filter.mp h
  have g:G.Adj x y:=by simpa using eg
  obtain ⟨j,hj,rfl⟩:=mem_image.mp (st (by simp : x∈(s(x,y):Sym2 V).toFinset))
  obtain ⟨k,hk,rfl⟩:=mem_image.mp (st (by simp : y∈(s(v j,y):Sym2 V).toFinset))
  rcases lt_trichotomy j k with jk|jk|kj
  · exact valid _ _ (mem_range.mp hj) (mem_range.mp hk) jk g
  · subst k;exact (g.ne rfl).elim
  · change s(v j,v k)∈P;rw[Sym2.eq_swap];exact valid _ _ (mem_range.mp hk) (mem_range.mp hj) kj g.symm
 have bound:=le_trans (card_le_card sub) (card_image_le (s:=B) (f:=fun z=> s(v z.1,v z.2)))
 rw[card_filter_edgeFinset_toFinset_subset] at bound
 have ec:(G.induce (T:Set V)).edgeSet.ncard=(G.induce (T:Set V)).edgeFinset.card:=Set.ncard_eq_toFinset_card' _
 refine ⟨ct,?_⟩
 rw[ec]
 simpa only[B,card_sigma,Nat.card_Ico] using bound

end VegaNamedWindowJan2

namespace VegaCyclicFaceJan2
open Finset
private def inside (n r m k:ℕ) : Prop := (r ≤ k ∧ k < r+m) ∨ n+k < r+m
theorem iff_index {n m r k:ℕ} (rk:r< n) (hk:k< n) (hm:m≤ n) :
    inside n r m k ↔ ∃ j< m,(r+j)%n=k := by
  constructor
  · intro h
    rcases h with ⟨lo,hi⟩ | lo
    · refine ⟨k-r,by omega,?_⟩
      rw [show r+(k-r)=k by omega,Nat.mod_eq_of_lt hk]
    · refine ⟨n+k-r,by omega,?_⟩
      rw [show r+(n+k-r)=k+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt hk]
  · rintro ⟨j,hj,e⟩
    by_cases h:r+j< n
    · rw [Nat.mod_eq_of_lt h] at e
      exact Or.inl ⟨by omega,by omega⟩
    · have h' : (r+j)%n=r+j-n := by
        rw [Nat.mod_eq_sub_mod (by omega : n≤ r+j),Nat.mod_eq_of_lt (by omega)]
      rw [h'] at e
      exact Or.inr (by omega)

/-- A single cyclic interval on a linearly sorted three-colour block order always
contains a whole colour class or omits a whole class, including empty classes. -/
theorem face {n m r:ℕ} (hr:r< n) (hm:m≤ n) (c:Fin n→Fin 3) (mono:Monotone c) :
    ∃ i:Fin 3,(∀ j,c j=i→¬inside n r m j.val) ∨ (∀ j,c j=i→inside n r m j.val) := by
  classical
  by_contra! h
  obtain ⟨⟨a₀,ca₀,ia₀⟩,⟨b₀,cb₀,ib₀⟩⟩ := h 0
  obtain ⟨⟨a₁,ca₁,ia₁⟩,⟨b₁,cb₁,ib₁⟩⟩ := h 1
  obtain ⟨⟨a₂,ca₂,ia₂⟩,⟨b₂,cb₂,ib₂⟩⟩ := h 2
  have ord (u v:Fin n)(hh:c u< c v) : u.val< v.val :=
    show u< v from lt_of_not_ge (fun vv => (not_le_of_gt hh) (mono vv))
  have p := ord a₀ b₁ (by rw [ca₀,cb₁];decide)
  have q := ord b₁ a₂ (by rw [cb₁,ca₂];decide)
  have s := ord b₀ a₁ (by rw [cb₀,ca₁];decide)
  have t := ord a₁ b₂ (by rw [ca₁,cb₂];decide)
  simp only [inside] at ia₀ ia₁ ia₂ ib₀ ib₁ ib₂
  by_cases wrap:r+m≤ n <;> omega
end VegaCyclicFaceJan2

namespace VegaGuardedWindowJan2
open Finset SimpleGraph CircularHalfOrderJan2 CircularHalfCountJan2 CircularHalfCycleJan2 VegaCyclicFaceJan2
variable {n:ℕ} [NeZero n]
theorem dense_cap (H:OrderData n) (m D P:ℕ) (cap:∀i,(opp H i).card≤ P)
    (avg:5*(P+2*m)≤5*n+2*D) :
    0≤ pref (fun j=>(10:ℤ)*H.d j+5-10*m+2*D) n:=by
 have p (i:Fin n):
  1+(H.d i.val:ℤ)+(∑j:Fin n,if near H j i then (1:ℤ) else 0)+(opp H i).card=n:=by
  have s:=sum_congr (rfl : (univ:Finset (Fin n))=univ) (fun j _=> partition H i j)
  simp only[sum_add_distrib,row,zone_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at s
  simpa using s
 have p':=sum_congr (rfl : (univ:Finset (Fin n))=univ) (fun i _=> p i)
 have swapped:(∑i:Fin n,∑j:Fin n,if near H j i then (1:ℤ) else 0)=∑i:Fin n,(H.d i.val:ℤ):=by
  rw[sum_comm];simp_rw[row]
 simp only[sum_add_distrib,swapped,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at p'
 have q (i:Fin n):((opp H i).card:ℤ)≤ P:=by exact_mod_cast cap i
 have u:=sum_le_sum (s:=(univ:Finset (Fin n))) (fun i _=> q i)
 simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at u
 have av : (5:ℤ)*(P+2*(m:ℤ))≤5*(n:ℤ)+2*D:=by exact_mod_cast avg
 have prod:=mul_le_mul_of_nonneg_right av (show (0:ℤ)≤ n by positivity)
 unfold pref;rw [←Fin.sum_univ_eq_sum_range]
 simp only[sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 linarith only[p',u,prod]
private lemma iadd (r j : ℕ) : (ix (r+j) : Fin n) = ix r + ix j := by
  apply Fin.ext
  exact Nat.add_mod r j n
private lemma dmod (H : OrderData n) (r : ℕ) : H.d r = H.d (r%n) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases small : r < n
    · rw [Nat.mod_eq_of_lt small]
    · have hp := NeZero.pos n
      have e : r = n + (r-n) := by omega
      have m : r%n = (r-n)%n := calc
        r%n = (n+(r-n))%n := congrArg (·%n) e
        _ = (r-n)%n := by rw [Nat.add_comm n _,Nat.add_mod_right]
      calc
        H.d r = H.d (n+(r-n)) := congrArg H.d e
        _ = H.d (r-n) := H.periodic _
        _ = H.d ((r-n)%n) := ih _ (by omega)
        _ = H.d (r%n) := congrArg H.d m.symm

/-- A named contiguous window of arbitrary integer mass, with a monochrome whole/empty
face available at the same time as the general Bedenknecht–Mota–Reiher–Schacht price. -/
theorem ordered {V:Type} [Fintype V] (G:SimpleGraph V) (H:OrderData n) (v:Fin n≃V)
    (m D P:ℕ) (hm:m≤ n) (cap:∀i,(opp H i).card≤ P) (avg:5*(P+2*m)≤5*n+2*D)
    (safe:∀i j,G.Adj (v i) (v j)→H.t< H.dist i j)
    (c:V→Fin 3) (mono:Monotone (fun j => c (v j))) :
    ∃T:Finset V,T.card=m ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ D^2 ∧
        ∃k:Fin 3,(∀u,c u=k→u∉T) ∨ (∀u,c u=k→u∈T) := by
  classical
  obtain ⟨r,hr,hcost⟩:=CircularHalfBudgetJan2.budget n m D (NeZero.pos n) hm H.d H.periodic H.slowly
    (dense_cap H m D P cap avg)
  let T:Finset V:=(range m).image (fun j=> v (ix (r+j)))
  have inc : ∀ x y, x < n → y < n → v (ix (r+x))=v (ix (r+y)) → x=y := by
    intro x y hx hy eq
    have ee:=v.injective eq
    rw [iadd,iadd,add_left_cancel_iff] at ee
    have zz:=congrArg Fin.val ee
    simpa only[ix,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using zz
  have sm : ∀i l,0< l→l≤ H.d i→¬G.Adj (v (ix i)) (v (ix (i+l))) := by
    intro i j _ hj e
    have dj := H.d_lt i
    have eq : ((ix (i+j) : Fin n) - ix i).val = j := by
      rw [iadd,add_sub_cancel_left];exact Nat.mod_eq_of_lt (by omega)
    have hd : ((ix (i+j) : Fin n) - ix i).val ≤ H.d (ix i : Fin n).val := by
      rw [eq];change j ≤ H.d (i%n);rwa [←dmod]
    exact (not_lt_of_ge ((H.dist_d _ _).mp hd)) (safe _ _ e)
  have byname:=VegaNamedWindowJan2.named G (fun j=> v (ix j)) n m r hm H.d sm inc
  change T.card=m ∧ (G.induce (T:Set V)).edgeSet.ncard≤_ at byname
  have member (j:Fin n) : v j∈T ↔ inside n r m j.val := by
    rw [iff_index hr j.isLt hm]
    constructor
    · intro h
      obtain ⟨a,ma,e⟩:=mem_image.mp h
      exact ⟨a,mem_range.mp ma,congrArg Fin.val (v.injective e)⟩
    · rintro ⟨a,ma,e⟩
      exact mem_image.mpr ⟨a,mem_range.mpr ma,congrArg v (Fin.ext e)⟩
  obtain ⟨k,none|all⟩:=face hr hm _ mono
  · refine ⟨T,byname.1,(Nat.mul_le_mul_left 50 byname.2).trans hcost,k,Or.inl ?_⟩
    intro u cu mt
    obtain ⟨j,rfl⟩:=v.surjective u
    exact none j cu ((member j).mp mt)
  · refine ⟨T,byname.1,(Nat.mul_le_mul_left 50 byname.2).trans hcost,k,Or.inr ?_⟩
    intro u cu
    obtain ⟨j,rfl⟩:=v.surjective u
    exact (member j).mpr (all j cu)
end VegaGuardedWindowJan2

namespace CircularHalfAndrasfaiJan2
open Finset SimpleGraph CircularHalfActualJan2 CircularHalfBlowJan2 VegaRankJan2

/-- All Andrásfai-homomorphic finite graphs, including unequal, empty, odd, and incomplete fibres.
This is Bedenknecht–Mota–Reiher–Schacht's theorem, with a discrete minimum-prefix proof. -/
theorem finite {V : Type} [Fintype V] (G : SimpleGraph V) (i : ℕ) (hi : 0 < i)
    (c : V → Core i) (hom : ∀ a b, G.Adj a b → circ i (c a) (c b)) :
    ∃ T : Finset V,T.card = Fintype.card V/2 ∧
        50*(G.induce (T:Set V)).edgeSet.ncard ≤ (Fintype.card V)^2 := by
  classical
  by_cases z : Fintype.card V=0
  · refine ⟨∅,by simp[z],?_⟩
    let _ : IsEmpty V := Fintype.card_eq_zero_iff.mp z
    have e : G.induce ((∅ : Finset V) : Set V) = ⊥ := Subsingleton.elim _ _
    rw [e, SimpleGraph.edgeSet_bot, Set.ncard_empty, mul_zero]
    exact Nat.zero_le _
  letI : NeZero (Fintype.card V) := ⟨z⟩
  let W := Fintype.card V+1
  let lab := Fintype.equivFin V
  have sm (v : V) : (lab v).val< W := by have := (lab v).isLt;unfold W;omega
  let p := fun v : V => pos W (c v).val (lab v).val
  apply placed G ((3*i-1)*W) (Nat.mul_pos (by omega) (by unfold W;omega)) p
  · intro x y he
    have e := (CircularHalfBlowJan2.inj (sm x) (sm y) he).2
    exact lab.injective (Fin.ext e)
  · intro v
    exact CircularHalfBlowJan2.bound (c v).isLt (sm v)
  · intro a b h
    exact separated hi (c a).isLt (c b).isLt (sm a) (sm b) (hom a b h).1
end CircularHalfAndrasfaiJan2

namespace TemplateRealGammaJan2
open Finset SimpleGraph VegaRankJan2 TemplateRealGraphLiftJan2 TemplateRealLiftJan2
open scoped Classical
private def graph (i:ℕ)(hi:0< i) : SimpleGraph (Core i) where
  Adj:=circ i
  symm:=by constructor;intro a b h; exact (circ_iff i hi b a).mpr (Or.symm ((circ_iff i hi a b).mp h))
  loopless:=by constructor;intro a h
               have q:step (time i a) (time i a):=((circ_iff i hi a a).mp h).elim id id
               exact (lt_irrefl _ q.2)
theorem weighted (i:ℕ)(hi:0< i)(w:Core i→ℝ)(wn:∀j,0≤ w j) :
  ∃s:Core i→ℝ,(∀j,0≤ s j ∧ s j≤ w j) ∧ (∑j,s j)=(∑j,w j)/2 ∧
    25*cost (circ i) s≤(∑j,w j)^2 := by
  classical
  let m:=∑j,w j
  have mn:0≤ m:=sum_nonneg fun j _=> wn j
  by_cases z:m=0
  · refine ⟨0,fun j=>⟨by simp,wn j⟩,?_,?_⟩
    · change ∑_j:Core i,(0:ℝ)=m/2; simp[z]
    · change 25*cost (circ i) 0≤ m^2;simp [cost,z]
  have mp:0< m:=lt_of_le_of_ne mn (Ne.symm z)
  let v:=fun j=> m⁻¹*w j
  have nv(j):0≤ v j:=mul_nonneg (inv_nonneg.mpr mn) (wn j)
  have vs:(∑j,v j)=1:=by dsimp only[v];rw[←mul_sum]; exact inv_mul_cancel₀ z
  obtain ⟨x,box,half,pay⟩:=lift_graph (graph i hi) v nv vs (by
    intro n hn
    let c:=fun j=>⌊(n:ℝ)*v j⌋₊
    exact CircularHalfAndrasfaiJan2.finite ((graph i hi).comap Sigma.fst) i hi (fun a:Clone c=> a.1) (fun _ _ h=> h))
  refine ⟨fun j=> m*x j,fun j=>⟨mul_nonneg mn (box j).1,?_⟩,?_,?_⟩
  · have hh:=mul_le_mul_of_nonneg_left (box j).2 mn
    simpa [v,←mul_assoc,mul_inv_cancel₀ z] using hh
  · rw[←mul_sum,half];change m*(1/2)=m/2;ring
  · change 25*cost (circ i) x≤1 at pay
    rw [scaling]
    change 25*(m^2*_)≤ m^2
    nlinarith only[mul_le_mul_of_nonneg_left pay (sq_nonneg m)]
end TemplateRealGammaJan2

namespace VegaFaceGraphJan2
open Finset SimpleGraph CircularHalfBlowJan2 CircularHalfOrderJan2 CircularHalfCountJan2 VegaRankJan2
open scoped Classical
private lemma shaded {i:ℕ} (a b:Core i) (h:a.val≤ b.val) : shade i a≤ shade i b := by
  unfold shade
  split_ifs <;> first | decide | omega
/-- For every finite graph mapping into an Andrásfai graph, but with the degree
cap imposed on the filled fibres, find a priced contiguous window meeting one of
the six whole-colour/empty-colour faces simultaneously. -/
theorem finite {V:Type} [Fintype V] (G:SimpleGraph V) (i:ℕ) (hi:0< i) (a:V→ Core i)
    (hom:∀ u v,G.Adj u v→ circ i (a u) (a v)) (m D P:ℕ)
    (hm:m≤ Fintype.card V) (cap:∀u,((univ:Finset V).filter (fun v=> circ i (a u) (a v))).card≤ P)
    (avg:5*(P+2*m)≤5*Fintype.card V+2*D) :
    ∃T:Finset V,T.card=m ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤ D^2 ∧
        ∃k:Fin 3,(∀u,shade i (a u)=k→ u∉T) ∨ (∀u,shade i (a u)=k→ u∈T) := by
  classical
  by_cases zero : Fintype.card V=0
  · have eq:m=0:=by omega
    letI : IsEmpty V:=Fintype.card_eq_zero_iff.mp zero
    have ed:G.induce ((∅:Finset V):Set V)=⊥:=Subsingleton.elim _ _
    exact ⟨∅,by simp[eq],by simp [ed],0,Or.inl (by simp)⟩
  letI : NeZero (Fintype.card V):=⟨zero⟩
  let W:=Fintype.card V+1
  let lab:=Fintype.equivFin V
  have sm (v:V):(lab v).val< W:=by have:= (lab v).isLt;unfold W;omega
  let p:=fun v:V=> pos W (a v).val (lab v).val
  have pinj : Function.Injective p:=fun x y eq=> lab.injective (Fin.ext (CircularHalfBlowJan2.inj (sm x) (sm y) eq).2)
  letI : LinearOrder V := LinearOrder.lift' p pinj
  let v:=Fintype.orderIsoFinOfCardEq V rfl
  let T:=(3*i-1)*W
  have tp:0< T:=Nat.mul_pos (by omega) (by unfold W;omega)
  let H:OrderData (Fintype.card V):=⟨T,tp,fun j=> p (v j),fun j=> bound (a (v j)).isLt (sm _),
    fun _ _ h=> v.strictMono h⟩
  have eqd (j k:Fin (Fintype.card V)):H.dist j k=delta T (p (v j)) (p (v k)) := by
    have e:j≤ k ↔ p (v j)≤ p (v k):=H.inc.le_iff_le.symm
    change (if j≤ k then p (v k)-p (v j) else 3*T+p (v k)-p (v j))=_
    simp only [delta,←e]
  apply VegaGuardedWindowJan2.ordered G H v.toEquiv m D P hm ?_ avg ?_ (fun u=> shade i (a u)) ?_
  · intro j
    have ss:(opp H j).map v.toEquiv.toEmbedding⊆univ.filter (fun u=> circ i (a (v j)) (a u)):=by
      intro u mem
      obtain ⟨k,mk,rfl⟩:=mem_map.mp mem
      have e:zone H j k:=(mem_filter.mp mk).2
      have f:=e.1;have g:=e.2
      rw [eqd] at f g
      exact mem_filter.mpr ⟨mem_univ _,VegaCircularExactJan2.original hi _ _ (sm _) (sm _) f g⟩
    have h:=(card_le_card ss).trans (cap (v j))
    simpa only[card_map] using h
  · intro j k e
    rw [eqd]
    exact separated hi (a (v j)).isLt (a (v k)).isLt (sm _) (sm _) (hom _ _ e).1
  · intro j k h
    apply shaded
    have z:p (v j)≤ p (v k):=H.inc.monotone h
    by_contra! h
    exact (not_lt_of_ge z) (lexlt W _ _ _ _ h (sm _))
end VegaFaceGraphJan2

namespace VegaFaceCloneJan2
open Finset SimpleGraph TemplateRealGraphLiftJan2 TemplateRealLiftJan2 VegaRankJan2
open scoped Classical
variable {I:Type} [Fintype I] [DecidableEq I]
theorem gather_face (G:SimpleGraph I)(c:I→ℕ)(T:Finset (Clone c)) (fcol:I→ Fin 3)
    (face:∃k:Fin 3,(∀u:Clone c,fcol u.1=k→ u∉T) ∨ (∀u:Clone c,fcol u.1=k→ u∈T)) :
    ∃z:I→ℕ,(∀j,z j≤ c j) ∧ (∑j,z j)=T.card ∧
      counts G.Adj z=2*((G.comap Sigma.fst).induce (T:Set (Clone c))).edgeSet.ncard ∧
      ∃k:Fin 3,(∀j,fcol j=k→ z j=0) ∨ (∀j,fcol j=k→ z j=c j) := by
  classical
  let f : Clone c→ℕ := fun v=> if v∈T then 1 else 0
  let z : I→ℕ := fun i=>∑j:Fin (c i), f ⟨i,j⟩
  have sm:(∑i,z i)=T.card := by
    change (∑i,∑j:Fin (c i),f ⟨i,j⟩)=T.card
    rw [←Fintype.sum_sigma];simp[f]
  have zb(i:I):z i≤ c i:=by
    have le (k:Fin (c i)): f ⟨i,k⟩≤1:=by unfold f; split_ifs <;> omega
    simpa [z] using (sum_le_sum (s:=univ) (fun k _=> le k))
  let H : SimpleGraph (Clone c) := G.comap Sigma.fst
  have cube : (∑v:Clone c,∑u:Clone c,if H.Adj v u then f v*f u else 0)=counts G.Adj z := by
    rw [Fintype.sum_sigma];simp_rw [Fintype.sum_sigma (fun u:Clone c=>_)]
    unfold counts
    apply sum_congr rfl;intro i _
    rw [sum_comm]
    apply sum_congr rfl;intro j _
    by_cases edge:G.Adj i j
    · simp [H, SimpleGraph.comap_adj,edge,z,sum_mul,mul_sum]; exact sum_comm
    · simp [H, SimpleGraph.comap_adj,edge]
  have graph : (∑v:Clone c,∑u:Clone c,if H.Adj v u then f v*f u else 0)=
      2*(H.induce (T:Set (Clone c))).edgeSet.ncard := by
    rw [GammaWindowJan2.two_mul_induce_edgeSet_ncard]
    have line(v:Clone c):(∑u:Clone c,if H.Adj v u then f v*f u else 0)=
        (if v∈T then (T.filter (H.Adj v)).card else 0) := by
      by_cases hv:v∈T
      · rw [if_pos hv]
        have hh(u:Clone c) : (if H.Adj v u then f v*f u else 0)=(if u∈T.filter (H.Adj v) then 1 else 0):=by
          by_cases e:H.Adj v u <;> by_cases q:u∈T <;> simp [e,q,hv,f]
        simp_rw[hh]; generalize T.filter (H.Adj v)=B; simp
      · simp [hv,f]
    simp_rw [line]; rw[←sum_filter];simp
  refine ⟨z,zb,sm,by rw [←cube,graph],?_⟩
  rcases face with ⟨k,none|all⟩
  · refine ⟨k,Or.inl ?_⟩
    intro j h
    apply sum_eq_zero
    intro q _
    simp [f,none ⟨j,q⟩ h]
  · refine ⟨k,Or.inr ?_⟩
    intro j h
    have ea (q:Fin (c j)): f ⟨j,q⟩=1:=by simp [f,all ⟨j,q⟩ h]
    simp [z,ea]
theorem natural (i:ℕ)(hi:0< i)(c:Core i→ℕ)(m D P:ℕ)
    (hm:m≤∑ j,c j) (cap:∀u:Core i,(∑j,if circ i u j then c j else 0)≤ P)
    (avg:5*(P+2*m)≤5*(∑j,c j)+2*D) :
    ∃z:Core i→ℕ,(∀j,z j≤ c j) ∧ (∑j,z j)=m ∧ 25*counts (circ i) z≤ D^2 ∧
      ∃k:Fin 3,(∀j,shade i j=k→ z j=0) ∨ (∀j,shade i j=k→ z j=c j) := by
  classical
  let G:=TemplateRealGammaJan2.graph i hi
  let H:=G.comap (Sigma.fst:Clone c→ Core i)
  have size:Fintype.card (Clone c)=∑j,c j:=by simp [Clone]
  have bd(u:Clone c):((univ:Finset (Clone c)).filter (fun v=> circ i u.1 v.1)).card≤ P:=by
    calc
      _ = ∑v:Clone c, if circ i u.1 v.1 then 1 else 0 := by rw [card_filter]
      _ = ∑j,if circ i u.1 j then c j else 0 := by
        rw [Fintype.sum_sigma];apply sum_congr rfl;intro j _
        by_cases e:circ i u.1 j <;> simp [e]
      _ ≤ P :=cap _
  obtain ⟨T,sz,pay,fc⟩:=VegaFaceGraphJan2.finite H i hi (fun v:Clone c=> v.1) (fun _ _ h=> h) m D P
    (by simpa only[size] using hm) bd (by simpa only[size] using avg)
  obtain ⟨z,b,t,o,k,ff⟩:=gather_face G c T (shade i) fc
  change counts (circ i) z=2*(H.induce (T:Set (Clone c))).edgeSet.ncard at o
  exact ⟨z,b,t.trans sz,by omega,k,ff⟩
end VegaFaceCloneJan2

namespace VegaFaceApproxJan2
open Finset Filter Topology
private def scale (n:ℕ):ℝ:=(n:ℝ)+1
lemma pos (n:ℕ):0< scale n:=by unfold scale;positivity
private noncomputable def down (x:ℝ)(n:ℕ) : ℕ := ⌊scale n*x⌋₊
private noncomputable def up (x:ℝ)(n:ℕ) : ℕ := ⌈scale n*x⌉₊
lemma down_le {x:ℝ}(hx:0≤ x)(n:ℕ):(down x n:ℝ)≤ scale n*x:=Nat.floor_le (mul_nonneg (pos n).le hx)
lemma le_down_add (x:ℝ)(n:ℕ):scale n*x≤(down x n:ℝ)+1:=(Nat.lt_floor_add_one _).le
lemma le_up (x:ℝ)(n:ℕ):scale n*x≤(up x n:ℝ):=Nat.le_ceil _
lemma up_le {x:ℝ}(hx:0≤ x)(n:ℕ):(up x n:ℝ)≤ scale n*x+1:=(Nat.ceil_lt_add_one (mul_nonneg (pos n).le hx)).le
lemma vanish : Tendsto (fun n:ℕ=>1/scale n) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
theorem down_limit (x:ℝ)(hx:0≤ x):Tendsto (fun n:ℕ=>(down x n:ℝ)/scale n) atTop (𝓝 x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun n=> x-1/scale n) (h:=fun _ => x)
  · simpa only[sub_zero] using (tendsto_const_nhds (x:=x)).sub vanish
  · exact tendsto_const_nhds
  · intro n
    apply (le_div_iff₀ (pos n)).mpr
    rw [sub_mul,div_mul_cancel₀ _ (pos n).ne']
    linarith only[le_down_add x n]
  · intro n;apply (div_le_iff₀ (pos n)).mpr; simpa only[mul_comm] using down_le hx n
theorem up_limit (x:ℝ)(hx:0≤ x):Tendsto (fun n:ℕ=>(up x n:ℝ)/scale n) atTop (𝓝 x) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _=> x) (h:=fun n=> x+1/scale n)
  · exact tendsto_const_nhds
  · simpa only[add_zero] using (tendsto_const_nhds (x:=x)).add vanish
  · intro n;apply (le_div_iff₀ (pos n)).mpr; simpa only[mul_comm] using le_up x n
  · intro n
    apply (div_le_iff₀ (pos n)).mpr
    rw [add_mul,div_mul_cancel₀ _ (pos n).ne']
    linarith only[up_le hx n]
end VegaFaceApproxJan2

namespace VegaFaceRealJan2
open Finset Filter Topology VegaRankJan2 VegaFaceApproxJan2 VegaFaceLimitJan2 TemplateRealLiftJan2
open scoped Classical

/-- Arbitrary real capacities, not just integer-sized or equal circular fibres. The
window of prescribed mass simultaneously has low cost and some whole/empty colour. -/
theorem weighted (i:ℕ)(hi:0< i)(w:Core i→ℝ)(wn:∀j,0≤ w j)(m P:ℝ)(mn:0≤ m)
    (mx:m≤∑j,w j)(pn:0≤ P)(row:∀a:Core i,(∑j,if circ i a j then w j else 0)≤ P) :
    ∃s:Core i→ℝ,(∀j,0≤ s j ∧ s j≤ w j) ∧ (∑j,s j)=m ∧
      4*cost (circ i) s≤(max 0 (P+2*m-(∑j,w j)))^2 ∧ Face (shade i) w s := by
  classical
  let I:=Core i
  let x:=∑j,w j
  let a:=max 0 (P+2*m-x)
  let d:ℝ:=(5/2)*a
  let K:=Fintype.card I
  let C (n:ℕ)(j:I):ℕ:=down (w j) n
  let N (n:ℕ):ℕ:=∑j,C n j
  let M (n:ℕ):ℕ:=min (down m n) (N n)
  let D (n:ℕ):ℕ:=up d n + 3*K
  have an:0≤ a:=le_max_left _ _
  have dn:0≤ d:=mul_nonneg (by norm_num) an
  have de : 5*(P+2*m-x)≤2*d:=by
    have q:=le_max_right 0 (P+2*m-x)
    change 5*(P+2*m-x)≤2*((5/2)*max 0 (P+2*m-x));linarith
  have cb (n:ℕ)(t:I):(C n t:ℝ)≤ scale n*w t:=down_le (wn _) n
  have nm (n:ℕ):(scale n)*x≤(N n:ℝ)+K:=by
    have h:=sum_le_sum (s:=(univ:Finset I)) (fun j _=> le_down_add (w j) n)
    simpa only[N,x,K,C,Nat.cast_sum,←mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] using h
  have mb (n:ℕ):(M n:ℝ)≤ scale n*m:=by
    exact (by exact_mod_cast min_le_left (down m n) (N n) : (M n:ℝ)≤(down m n:ℝ)).trans (down_le mn n)
  have bd (n:ℕ)(t:I):(∑j,if circ i t j then C n j else 0)≤ down P n:=by
    apply (Nat.le_floor_iff (mul_nonneg (pos n).le pn)).mpr
    push_cast
    calc
      _ ≤ ∑j,scale n*(if circ i t j then w j else 0) := by
        apply sum_le_sum;intro j _
        by_cases e:circ i t j <;> simp only[e,if_true,if_false,mul_zero,Nat.cast_zero] <;> first | exact cb n j | rfl
      _ ≤ scale n*P := by rw[←mul_sum];exact mul_le_mul_of_nonneg_left (row t) (pos n).le
  have av (n:ℕ):5*(down P n+2*M n)≤5*N n+2*D n:=by
    have t:=mul_le_mul_of_nonneg_left de (pos n).le
    have b:=le_up d n
    have h: (5:ℝ)*((down P n:ℝ)+2*(M n:ℝ))≤5*(N n:ℝ)+2*(D n:ℝ):=by
      dsimp only[D];push_cast
      nlinarith only[t,b,down_le pn n,mb n,nm n,Nat.cast_nonneg (α:=ℝ) K]
    exact_mod_cast h
  have ex (n:ℕ):∃z:I→ℕ,(∀j,z j≤ C n j) ∧ (∑j,z j)=M n ∧ 25*counts (circ i) z≤(D n)^2 ∧
        ∃k:Fin 3,(∀j,shade i j=k→ z j=0) ∨ (∀j,shade i j=k→ z j=C n j) :=
    VegaFaceCloneJan2.natural i hi (C n) (M n) (D n) (down P n) (min_le_right _ _) (bd n) (av n)
  choose z bz mz ez fz using ex
  let S (n:ℕ)(j:I):ℝ:=(z n j:ℝ)/scale n
  let W (n:ℕ)(j:I):ℝ:=(C n j:ℝ)/scale n
  let B (n:ℕ):ℝ:=(D n:ℝ)/scale n
  have bS (n:ℕ)(j:I):0≤ S n j ∧ S n j≤ w j:=by
    refine ⟨div_nonneg (Nat.cast_nonneg _) (pos n).le,(div_le_iff₀ (pos n)).mpr ?_⟩
    have zz:(z n j:ℝ)≤ C n j:=by exact_mod_cast bz n j
    rw[mul_comm];exact zz.trans (cb n j)
  have ff (n:ℕ):Face (shade i) (W n) (S n):=by
    rcases fz n with ⟨k,none|all⟩
    · exact ⟨k,Or.inl (fun j h=> by simp [S,none j h])⟩
    · exact ⟨k,Or.inr (fun j h=> by simp [S,W,all j h])⟩
  have tw:Tendsto W atTop (𝓝 w):=tendsto_pi_nhds.mpr (fun j=> down_limit (w j) (wn j))
  have ts:Tendsto (fun n=>(N n:ℝ)/scale n) atTop (𝓝 x):=by
    have h:=tendsto_finsetSum (univ:Finset I) (fun j _=> down_limit (w j) (wn j))
    simpa only[N,C,x,Nat.cast_sum,sum_div] using h
  have mt:Tendsto (fun n=>(M n:ℝ)/scale n) atTop (𝓝 m):=by
    have u: Tendsto (fun n=> min ((down m n:ℝ)/scale n) ((N n:ℝ)/scale n)) atTop (𝓝 m):=by
      simpa only[min_eq_left (show m≤ x from mx)] using (down_limit m mn).min ts
    apply u.congr;intro n
    by_cases h:down m n≤ N n
    · have h':(down m n:ℝ)≤ N n:=by exact_mod_cast h
      rw [min_eq_left (div_le_div_of_nonneg_right h' (pos n).le)];simp only[M,min_eq_left h]
    · have v: N n≤ down m n:=by omega
      have v':(N n:ℝ)≤ down m n:=by exact_mod_cast v
      rw [min_eq_right (div_le_div_of_nonneg_right v' (pos n).le)];simp only[M,min_eq_right v]
  have tm:Tendsto (fun n=>∑j,S n j) atTop (𝓝 m):=by
    apply mt.congr;intro n
    dsimp only[S];rw [←sum_div,←Nat.cast_sum,mz]
  have tb:Tendsto B atTop (𝓝 d):=by
    have sm : Tendsto (fun n:ℕ=>((up d n:ℝ)/scale n)+(3*(K:ℝ))*(1/scale n)) atTop (𝓝 d):=by
      simpa only[mul_zero,add_zero] using (up_limit d dn).add ((tendsto_const_nhds (x:=3*(K:ℝ))).mul vanish)
    apply sm.congr;intro n;dsimp only[B,D];push_cast;ring
  have pay (n:ℕ):25*cost (circ i) (S n)≤(B n)^2:=by
    have re:25*(counts (circ i) (z n):ℝ)≤(D n:ℝ)^2:=by exact_mod_cast ez n
    have fn:S n=fun j=> (scale n)⁻¹*(z n j:ℝ):=by funext j;dsimp only[S];rw[div_eq_inv_mul]
    rw [fn,scaling,←counts_cast]
    dsimp only[B]
    calc
      _=(25*(counts (circ i) (z n):ℝ))/(scale n)^2:=by ring
      _≤(D n:ℝ)^2/(scale n)^2:=div_le_div_of_nonneg_right re (sq_nonneg _)
      _= _:=by ring
  obtain ⟨y,box,sz,fee,face⟩:=lift_sequence (shade i) (circ i) w m d S W B bS ff tw tm tb pay
  refine ⟨y,box,sz,?_,face⟩
  change 4*cost (circ i) y≤ a^2
  change 25*cost (circ i) y≤((5/2:ℝ)*a)^2 at fee
  linarith only[fee]
end VegaFaceRealJan2

namespace VegaHybridModelJan2
open Finset VegaRankJan2 VegaChronGeomJan2 VegaChronTemplateJan2 VegaChronLabelsJan2
open VegaChronSymJan2 VegaChronSortRealJan2 VegaHybridShellJan2 VegaHybridIndJan2 VegaHybridPlanJan2
open scoped Classical
private lemma move_small {U:Type} [Fintype U](E:U≃U)(R:U→ U→ Prop)(w:U→ℝ)(h:Small R w):
    Small (fun u v=> R (E.symm u) (E.symm v)) (fun v=> w (E.symm v)):=by
  intro J law
  have sm:=h (J.map E.symm.toEmbedding) (by
    intro x hx y hy;rcases mem_map.mp hx with ⟨v,hv,rfl⟩;rcases mem_map.mp hy with ⟨u,hu,rfl⟩
    exact law v hv u hu)
  simpa only[sum_map,Equiv.coe_toEmbedding,Function.comp_apply] using sm
private lemma move_result {I:Type} [Fintype I](E:V I≃V I)(R:V I→ V I→ Prop) [DecidableRel R]
    (w:V I→ℝ)(h:Result (fun u v=> R (E.symm u) (E.symm v)) (fun u=> w (E.symm u))):Result R w:=by
  classical
  rcases h with ⟨s,box,sz,pay⟩
  refine ⟨fun v=> s (E v),?_,(E.sum_comp s).trans sz,?_⟩
  · intro j;simpa only[Equiv.symm_apply_apply] using box (E j)
  · let Q:=fun v u=> if R (E.symm v) (E.symm u) then s v*s u else 0
    have q (v u:V I): (if R v u then s (E v)*s (E u) else 0)=Q (E v) (E u):=by simp [Q]
    unfold TemplateRealLiftJan2.cost
    simp_rw [q];simp only[E.sum_comp];rw [E.sum_comp (fun j=>∑u,Q j u)]
    exact pay
private lemma reface {I:Type} [Fintype I](a:Fin 3)(r:Bool)(c:I→ Fin 3)(w s:I→ℝ)
    (F:VegaFaceLimitJan2.Face c w s):VegaFaceLimitJan2.Face (fun j=> col a r (c j)) w s:=by
  have inj:∀a:Fin 3,∀r:Bool,∀i j:Fin 3,col a r i=col a r j→ i=j:=by decide +kernel
  obtain ⟨k,none|all⟩:=F
  · exact ⟨col a r k,Or.inl (fun j e=> none j (inj _ _ _ _ e))⟩
  · exact ⟨col a r k,Or.inr (fun j e=> all j (inj _ _ _ _ e))⟩

/-- Turn the exact sorted colour-mass policy into a true weighted sparse half,
including the whole/empty-colour boundary case. -/
theorem weighted (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
    (cap:∀p:Fin 8,99*(∑q:Fin 8,w (.inr q))≤800*w (.inr p))
    (xl:4/5≤∑p:Core i,w (.inl p))
    (pick:∀a b c t:ℝ,b≤ a→ c≤ b→0≤ c→8*t+99/100*(a+b+c)=99/100→
      a+b+c=(∑p:Core i,w (.inl p))→ route a b c t):Result (adjV i) w:=by
  classical
  by_contra bad
  have sm:=VegaHybridStructureJan2.no_large i hi w wn one bad
  let c:=shade i
  let k:=whenAt i
  let x:=∑p:Core i,w (.inl p)
  let B:ℝ:=(∑p:Fin 8,w (.inr p))/8
  let t:ℝ:=(99/100)*B
  have xb:x+8*B=1:=by dsimp only[x,B];rw [Fintype.sum_sum_type] at one;linarith only[one]
  have bn:0≤ B:=div_nonneg (sum_nonneg (fun _ _=> wn _)) (by norm_num)
  have outs(p:Fin 8): t≤ w (.inr p):=by dsimp only[t,B];linarith only[cap p]
  obtain ⟨a,r,sb,sc⟩:=sorted (X w c)
  let E: V (Core i)≃V (Core i):=e a r
  let w':V (Core i)→ℝ:=fun v=> w (E.symm v)
  let M:=∑p,k p
  let k':Core i→ℕ:=fun p=> if r then M-k p else k p
  let c':Core i→Fin 3:=fun p=> col a r (c p)
  let R':V (Core i)→V (Core i)→Prop:=fun v u=> adjV i (E.symm v) (E.symm u)
  have bd(p:Core i):k p≤ M:=single_le_sum (f:=k) (fun _ _=> Nat.zero_le _) (mem_univ p)
  have ins(v:V (Core i)):inside M (liftClk c k v):=by cases v with
    | inl p=> exact bd p
    | inr p=> trivial
  have he(v:V (Core i)):liftClk c' k' v=clk a r M (liftClk c k (E.symm v)):=by
    obtain ⟨j,rfl⟩:=E.surjective v
    simpa only [Equiv.symm_apply_apply] using lift_eq c k a r M j
  have comp(v u:V (Core i))(h:R' v u):edge (liftClk c' k' v) (liftClk c' k' u):=by
    rw [he,he];exact edge_map _ _ _ _ _ (ins _) (ins _) (hom i hi _ _ h)
  have eq(j:Fin 3):X w' c' j=X w c (col (ax a r) r j):=colsum w c a r j
  have pos : 0≤ X w' c' 2:=by
    apply sum_nonneg;intro p _;dsimp only [group];split <;> first | exact wn _ | exact le_rfl
  have sz:X w' c' 0+X w' c' 1+X w' c' 2=x:=total w' c'
  have bal:8*t+99/100*(X w' c' 0+X w' c' 1+X w' c' 2)=99/100:=by rw[sz];dsimp only[t];linarith only[xb]
  have pl:=pick (X w' c' 0) (X w' c' 1) (X w' c' 2) t (by rwa [eq,eq]) (by rwa [eq,eq]) pos bal sz
  apply bad
  apply move_result E (adjV i) w
  change Result R' w'
  rcases pl with median|heavy|⟨count,counts,offerp⟩
  · exact VegaHybridIndJan2.payload R' w' c' k' (fun v=> wn _) comp t (fun p=> outs _) (move_small E (adjV i) w sm) median
  · have ng:=VegaHybridSidesJan2.colours i hi w wn sm t outs (col (ax a r) r 0)
    rw [eq] at heavy
    exact False.elim ((not_le_of_gt ng) heavy)
  · let q:ℝ:=99/100
    let Z:ℝ:=4-(count:ℝ)*q
    let m:ℝ:=x/2+Z*B
    let P:ℝ:=2/5-2*q*B
    have sbnd:0≤ m ∧ m≤ x ∧ 0≤ P ∧ 0≤ P+2*m-x:=by
      change 4/5≤ x at xl
      rcases counts with h|h <;> subst count <;> refine ⟨?_,?_,?_,?_⟩ <;>
        dsimp only[m,P,Z,q] <;> push_cast <;> linarith only[xl,xb,bn]
    have row(p:Core i):(∑j,if circ i p j then w (.inl j) else 0)≤ P:=by
      have h:=VegaHybridSidesJan2.rows i hi w wn sm t outs p
      dsimp only[P,q]
      dsimp only[t] at h;linarith only[h]
    obtain ⟨v,vb,vs,vc,face⟩:=VegaFaceRealJan2.weighted i hi (fun j=> w (.inl j)) (fun j=> wn _) m P sbnd.1 sbnd.2.1 sbnd.2.2.1 row
    change 4*TemplateRealLiftJan2.cost (circ i) v≤(max 0 (P+2*m-x))^2 at vc
    rw[max_eq_right sbnd.2.2.2] at vc
    have star:4*TemplateRealLiftJan2.cost (fun u j:Core i=> R' (.inl u) (.inl j)) v≤(2/5-2*q*B+2*Z*B)^2:=by
      change 4*TemplateRealLiftJan2.cost (circ i) v≤_
      convert vc using 1 <;> dsimp only[m,P] <;> ring
    let H:=VegaHybridShellJan2.parts c' v
    have bound(j:Fin 3):0≤ H j ∧ H j≤ X w' c' j:=part_box c' (fun j=> w (.inl j)) v vb j
    have ff:H 0=0 ∨ H 0=X w' c' 0 ∨ H 1=0 ∨ H 1=X w' c' 1 ∨ H 2=0 ∨ H 2=X w' c' 2:=
      part_face c' (fun j=> w (.inl j)) v (reface a r c _ _ face)
    have hsum:H 0+H 1+H 2=(X w' c' 0+X w' c' 1+X w' c' 2)/2+Z*B:=by
      rw [sz];exact (part_sum c' v).trans vs
    have be:100*t/99=B:=by dsimp only[t];ring
    rw[be] at offerp
    obtain ⟨n,cut,pay⟩:=offerp (H 0) (H 1) (H 2) (bound 0).1 (bound 0).2 (bound 1).1 (bound 1).2 (bound 2).1 (bound 2).2 hsum ff
    rw[sz] at pay
    apply VegaHybridShellJan2.join R' w' c' (fun v=> wn _) (fun u p h=> comp (.inl u) (.inr p) h)
      (fun u p h=> comp (.inr p) (.inl u) h) (fun p j h=> comp (.inr p) (.inr j) h)
      x B q Z xb bn (by norm_num[q]) (fun p=> outs _) v vb vs star n
    · simp only[Z,cut]
    · exact pay
end VegaHybridModelJan2

namespace VegaHybridChunkJan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaHybridGridJan2
/-- A proof-carrying subchart: local rational checks compose along a split. -/
private structure Certified (p:P)(l h:N) where
  tree : Scheme
  verifies : pass p l h tree=true
private def packProof {p:P}{l h:N}(s:Scheme)(ok:pass p l h s=true):Certified p l h:=⟨s,ok⟩
private def split {p:P}{l h:N}(j:Fin 3)(m:ℕ)(hm:m≤ h j)
    (a:Certified p l (Function.update h j m))(b:Certified p (Function.update l j m) h):
    Certified p l h:=
  ⟨.fork j m a.tree b.tree, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true hm,a.verifies⟩,b.verifies⟩⟩
end VegaHybridChunkJan2

namespace VegaHybridEightNineV2Tile88Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨4000,4,![1150,1150,900],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 2) (upper pg 0 2) := (VegaHybridChunkJan2.packProof (.fork 1 2 (.fork 2 2 (.leaf 4000 7561 5) (.fork 1 1 (.leaf 8000 7124 13) (.leaf 8000 7595 13))) (.leaf 4000 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 2 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile88Jan2

namespace VegaHybridEightNineV2Tile356Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨32000,8,![9200,8400,6400],693⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 32000 13741 11) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.leaf 32000 13172 11) (.fork 2 5 (.leaf 32000 15785 1) (.leaf 32000 7126 13))) (.leaf 32000 8180 0)) (.fork 2 6 (.leaf 32000 15755 5) (.fork 1 3 (.leaf 32000 7030 13) (.leaf 32000 15753 1))))) (.leaf 32000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile356Jan2

namespace VegaHybridEightNineV2Tile357Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨16000,32,![5000,3800,2800],297⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 16) (upper pg 0 16) := (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 2 16 (.leaf 16000 7597 13) (.fork 1 8 (.fork 2 24 (.fork 1 4 (.fork 2 20 (.leaf 16000 15785 2) (.fork 1 2 (.fork 2 22 (.fork 1 1 (.leaf 64000 13172 11) (.leaf 64000 15787 2)) (.leaf 32000 14198 7)) (.fork 2 22 (.leaf 32000 15787 2) (.fork 1 3 (.leaf 64000 13174 11) (.leaf 64000 15787 2))))) (.leaf 16000 15787 2)) (.fork 1 4 (.fork 2 28 (.leaf 16000 16244 7) (.leaf 16000 8180 13)) (.fork 2 28 (.fork 1 6 (.fork 2 26 (.fork 1 5 (.leaf 64000 7030 13) (.leaf 64000 13174 11)) (.leaf 32000 13302 0)) (.leaf 32000 15787 4)) (.leaf 16000 16246 7)))) (.leaf 16000 15755 4))) (.leaf 16000 6447 13)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 16 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile357Jan2

namespace VegaHybridEightNineV2Tile716Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨4000,2,![1250,1250,700],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 1) (upper pg 0 1) := (VegaHybridChunkJan2.packProof (.leaf 4000 15853 9) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 1 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile716Jan2

namespace VegaHybridEightNineV2Tile717Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨16000,32,![5000,4600,2000],297⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 16) (upper pg 0 16) := (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 1 8 (.fork 2 16 (.leaf 16000 15785 6) (.fork 1 4 (.fork 2 24 (.fork 1 2 (.fork 2 20 (.fork 1 1 (.leaf 64000 15222 0) (.fork 2 18 (.leaf 64000 15787 2) (.leaf 64000 13174 11))) (.leaf 32000 13302 11)) (.fork 2 20 (.leaf 32000 15787 2) (.leaf 32000 16214 5))) (.leaf 16000 16340 0)) (.fork 2 24 (.leaf 16000 15787 2) (.fork 1 6 (.leaf 32000 14326 11) (.leaf 32000 16246 0))))) (.leaf 16000 15759 4)) (.leaf 16000 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 16 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile717Jan2

namespace VegaHybridEightNineV2Tile1436Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨32000,8,![9200,9200,5600],693⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 32000 7597 13) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.leaf 32000 7028 13) (.leaf 32000 16214 5)) (.leaf 32000 8180 0)) (.fork 2 6 (.leaf 32000 15755 5) (.fork 1 3 (.leaf 32000 7030 7) (.leaf 32000 6539 13))))) (.leaf 32000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile1436Jan2

namespace VegaHybridEightNineV2Tile2874Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨32000,8,![9200,9200,6400],693⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 32000 13741 11) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.leaf 32000 4052 12) (.leaf 32000 7126 13)) (.leaf 32000 596 14)) (.fork 2 6 (.leaf 32000 15755 5) (.fork 1 3 (.leaf 32000 2902 12) (.leaf 32000 6539 13))))) (.leaf 32000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2874Jan2

namespace VegaHybridEightNineV2Tile2875Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨16000,16,![4800,4600,3200],297⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 16000 13741 11) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 16000 7028 13) (.fork 2 10 (.fork 1 3 (.leaf 32000 13142 5) (.leaf 32000 13142 5)) (.leaf 16000 7028 13))) (.leaf 16000 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.fork 1 5 (.leaf 32000 16214 0) (.leaf 32000 7563 13)) (.leaf 16000 15190 5)) (.leaf 16000 6539 13)) (.fork 1 6 (.leaf 16000 7030 3) (.leaf 16000 6539 13))))) (.leaf 16000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2875Jan2

namespace VegaHybridEightNineV2Tile2876Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨16000,8,![5000,4600,2800],297⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 16000 7597 13) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.fork 2 5 (.leaf 16000 15785 2) (.leaf 16000 7028 0)) (.leaf 16000 7595 13)) (.leaf 16000 16340 0)) (.leaf 16000 15755 2))) (.leaf 16000 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2876Jan2

namespace VegaHybridEightNineV2Tile2877Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨6400,64,![2000,1840,1280],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 32) (upper pg 0 32) := (VegaHybridChunkJan2.packProof (.fork 1 32 (.fork 2 32 (.leaf 6400 13741 11) (.fork 1 16 (.fork 2 48 (.fork 1 8 (.fork 2 40 (.fork 1 4 (.leaf 6400 596 14) (.leaf 6400 13142 5)) (.leaf 6400 596 14)) (.fork 2 40 (.fork 1 12 (.leaf 6400 16214 5) (.fork 2 36 (.fork 1 14 (.leaf 12800 14294 11) (.leaf 12800 15190 5)) (.leaf 6400 16214 3))) (.leaf 6400 8150 13))) (.leaf 6400 16340 0)) (.fork 2 48 (.fork 1 24 (.fork 2 40 (.fork 1 20 (.fork 2 36 (.fork 1 18 (.fork 2 34 (.leaf 12800 15785 1) (.leaf 12800 16214 5)) (.fork 2 34 (.leaf 12800 15785 1) (.fork 1 19 (.leaf 25600 16214 0) (.leaf 25600 16214 3)))) (.fork 1 18 (.leaf 12800 16214 0) (.leaf 12800 16214 0))) (.leaf 6400 15755 5)) (.fork 1 20 (.leaf 6400 7126 13) (.leaf 6400 15755 5))) (.leaf 6400 15753 1)) (.fork 1 24 (.leaf 6400 13270 11) (.leaf 6400 15753 1))))) (.leaf 6400 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 32 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2877Jan2

namespace VegaHybridEightNineV2Tile2878Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨6400,32,![2000,2000,1120],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 16) (upper pg 0 16) := (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 2 16 (.fork 1 8 (.fork 2 8 (.leaf 6400 15757 5) (.fork 1 4 (.fork 2 12 (.leaf 6400 15755 5) (.fork 1 2 (.leaf 6400 16214 5) (.fork 2 14 (.leaf 6400 7593 13) (.leaf 6400 16214 0)))) (.fork 2 12 (.leaf 6400 15753 5) (.fork 1 6 (.fork 2 14 (.leaf 6400 7593 13) (.leaf 6400 16214 5)) (.fork 2 14 (.leaf 6400 7593 13) (.fork 1 7 (.leaf 12800 8150 13) (.leaf 12800 8150 13))))))) (.fork 2 8 (.leaf 6400 15757 5) (.fork 1 12 (.fork 2 12 (.leaf 6400 15753 5) (.fork 1 10 (.fork 2 14 (.leaf 6400 7593 13) (.fork 1 9 (.leaf 12800 16214 3) (.leaf 12800 15755 5))) (.leaf 6400 7563 13))) (.leaf 6400 15753 1)))) (.fork 1 8 (.fork 2 24 (.fork 1 4 (.leaf 6400 16214 5) (.fork 2 20 (.fork 1 6 (.leaf 6400 8150 13) (.leaf 6400 8150 13)) (.leaf 6400 6774 13))) (.leaf 6400 16340 0)) (.fork 2 24 (.fork 1 12 (.fork 2 20 (.fork 1 10 (.leaf 6400 15190 5) (.leaf 6400 7563 13)) (.fork 1 10 (.leaf 6400 6998 5) (.leaf 6400 7563 13))) (.leaf 6400 15753 1)) (.fork 1 12 (.leaf 6400 13174 3) (.leaf 6400 15753 1))))) (.leaf 6400 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 16 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2878Jan2

namespace VegaHybridEightNineV2Tile5758Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨6400,16,![2000,2000,1280],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 6400 13741 11) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 6400 596 14) (.leaf 6400 16214 5)) (.leaf 6400 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.fork 1 5 (.leaf 6400 7126 13) (.leaf 6400 7126 13)) (.leaf 6400 7126 13)) (.leaf 6400 15753 1)) (.fork 1 6 (.leaf 6400 982 12) (.leaf 6400 15753 1))))) (.leaf 6400 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile5758Jan2

namespace VegaHybridEightNineV2Tile5759Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨8000,64,![2600,2500,1600],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 32) (upper pg 0 32) := (VegaHybridChunkJan2.split 1 32 (by decide +kernel) (VegaHybridChunkJan2.split 2 32 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 2 16 (.leaf 8000 15757 5) (.fork 1 8 (.fork 2 24 (.leaf 16000 15755 5) (.fork 1 4 (.fork 2 28 (.leaf 32000 15755 5) (.leaf 32000 596 14)) (.fork 2 28 (.leaf 32000 15753 5) (.leaf 32000 16214 5)))) (.fork 2 24 (.leaf 16000 15753 5) (.fork 1 12 (.fork 2 28 (.leaf 32000 15753 5) (.fork 1 10 (.leaf 64000 16214 3) (.leaf 64000 16214 5))) (.fork 2 28 (.leaf 32000 15753 5) (.fork 1 14 (.leaf 64000 15190 5) (.fork 2 30 (.leaf 64000 15753 5) (.leaf 64000 16214 3)))))))) (.fork 2 16 (.leaf 8000 15757 5) (.fork 1 24 (.fork 2 24 (.leaf 16000 15753 5) (.fork 1 20 (.fork 2 28 (.leaf 32000 15753 5) (.fork 1 18 (.fork 2 30 (.leaf 64000 15753 5) (.fork 1 17 (.leaf 128000 8150 13) (.leaf 128000 8150 13))) (.fork 2 30 (.leaf 64000 15753 5) (.fork 1 19 (.leaf 128000 16214 3) (.fork 2 31 (.leaf 128000 15753 5) (.leaf 128000 16214 3)))))) (.fork 2 28 (.leaf 32000 15753 5) (.fork 1 22 (.fork 2 30 (.leaf 64000 15753 5) (.fork 1 21 (.fork 2 31 (.leaf 128000 15753 5) (.leaf 128000 15190 3)) (.leaf 128000 15753 1))) (.leaf 64000 15753 1))))) (.leaf 16000 15753 1)))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 2 48 (.fork 1 8 (.leaf 16000 16214 5) (.fork 2 40 (.fork 1 12 (.leaf 32000 13142 5) (.leaf 32000 16214 5)) (.leaf 16000 13172 1))) (.leaf 8000 596 14)) (.fork 2 48 (.fork 1 24 (.fork 2 40 (.fork 1 20 (.fork 2 36 (.fork 1 18 (.leaf 64000 8150 13) (.leaf 64000 15190 5)) (.leaf 32000 16214 3)) (.fork 2 36 (.fork 1 22 (.fork 2 34 (.fork 1 21 (.leaf 128000 16214 3) (.leaf 128000 15753 1)) (.leaf 64000 16214 3)) (.leaf 64000 15753 1)) (.fork 1 22 (.leaf 64000 7126 13) (.leaf 64000 13270 11)))) (.fork 1 20 (.leaf 32000 6998 5) (.leaf 32000 13270 11))) (.leaf 16000 15753 1)) (.fork 1 24 (.leaf 16000 7126 13) (.leaf 16000 15753 1)))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.leaf 8000 15757 1) (by decide +kernel)))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 32 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile5759Jan2

namespace VegaHybridEightNineV2Tile2898Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨256000,64,![86400,57600,44800],4059⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 32) (upper pg 0 32) := (VegaHybridChunkJan2.packProof (.fork 1 32 (.fork 2 32 (.leaf 256000 3497 12) (.fork 1 16 (.fork 2 48 (.leaf 256000 15785 2) (.fork 1 8 (.fork 2 56 (.fork 1 4 (.fork 2 52 (.fork 1 2 (.fork 2 50 (.fork 1 1 (.leaf 256000 7158 13) (.leaf 256000 13302 11)) (.leaf 256000 14324 0)) (.fork 2 50 (.leaf 256000 15787 2) (.leaf 256000 16246 7))) (.leaf 256000 8180 13)) (.fork 2 52 (.leaf 256000 15787 2) (.fork 1 6 (.leaf 256000 16246 7) (.fork 2 54 (.leaf 256000 15787 2) (.leaf 256000 16246 0))))) (.fork 1 4 (.leaf 256000 16340 0) (.fork 2 60 (.leaf 256000 8182 13) (.leaf 256000 8182 13)))) (.fork 2 56 (.leaf 256000 15787 2) (.fork 1 12 (.fork 2 60 (.fork 1 10 (.leaf 256000 16246 7) (.leaf 256000 15787 2)) (.leaf 256000 8182 13)) (.leaf 256000 15755 4))))) (.leaf 256000 8075 13))) (.leaf 256000 6541 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 32 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2898Jan2

namespace VegaHybridEightNineV2Tile2900Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨6400,128,![2160,1800,760],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 2 96) (upper pg 2 96) := (VegaHybridChunkJan2.split 0 64 (by decide +kernel) (VegaHybridChunkJan2.split 1 64 (by decide +kernel) (VegaHybridChunkJan2.split 0 32 (by decide +kernel) (VegaHybridChunkJan2.split 1 32 (by decide +kernel) (VegaHybridChunkJan2.split 0 16 (by decide +kernel) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 8 (.fork 1 8 (.fork 0 4 (.fork 1 4 (.leaf 25600 16244 3) (.leaf 25600 16247 3)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 4 (.fork 1 12 (.fork 0 2 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 2 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15754 4)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15755 4)))) (.fork 1 12 (.fork 0 6 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 6 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15755 4)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15755 4)))))) (.fork 1 8 (.fork 0 12 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 12 (.fork 1 12 (.fork 0 10 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 10 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15755 4)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15755 4)))) (.fork 1 12 (.fork 0 14 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 14 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15755 4)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15755 4))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 8 (.fork 1 24 (.fork 0 4 (.leaf 12800 15754 4) (.leaf 12800 15755 4)) (.leaf 12800 2314 14)) (.fork 1 24 (.fork 0 12 (.leaf 12800 15755 4) (.fork 1 20 (.fork 0 14 (.leaf 25600 15755 2) (.leaf 25600 15755 2)) (.leaf 25600 15755 2))) (.leaf 12800 15755 2))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 24 (.fork 1 8 (.fork 0 20 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 20 (.fork 1 12 (.fork 0 18 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 18 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15755 4)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))) (.fork 1 12 (.fork 0 22 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 22 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))))) (.fork 1 8 (.fork 0 28 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 28 (.fork 1 12 (.fork 0 26 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 26 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))) (.fork 1 12 (.fork 0 30 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 30 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 24 (.fork 1 24 (.fork 0 20 (.fork 1 20 (.fork 0 18 (.leaf 25600 15755 4) (.leaf 25600 15755 4)) (.leaf 25600 15755 2)) (.fork 1 20 (.fork 0 22 (.leaf 25600 15755 4) (.leaf 25600 15755 4)) (.leaf 25600 15755 2))) (.leaf 12800 15755 4)) (.fork 1 24 (.fork 0 28 (.fork 1 20 (.fork 0 26 (.leaf 25600 15755 4) (.leaf 25600 15755 4)) (.leaf 25600 15755 4)) (.fork 1 20 (.fork 0 30 (.leaf 25600 15755 4) (.leaf 25600 15755 4)) (.leaf 25600 15755 4))) (.leaf 12800 15755 4))) (by decide +kernel)))) (VegaHybridChunkJan2.packProof (.fork 0 16 (.leaf 6400 15754 4) (.fork 1 48 (.fork 0 24 (.leaf 6400 8075 4) (.leaf 6400 8139 13)) (.leaf 6400 3499 12))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 32 (by decide +kernel) (VegaHybridChunkJan2.split 0 48 (by decide +kernel) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 40 (.fork 1 8 (.fork 0 36 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 36 (.fork 1 12 (.fork 0 34 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 34 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))) (.fork 1 12 (.fork 0 38 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 38 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))))) (.fork 1 8 (.fork 0 44 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 44 (.fork 1 12 (.fork 0 42 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 42 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))) (.fork 1 12 (.fork 0 46 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 46 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 40 (.fork 1 24 (.fork 0 36 (.fork 1 20 (.fork 0 34 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15755 4)) (.fork 1 20 (.fork 0 38 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 2))) (.fork 0 36 (.leaf 12800 8139 13) (.leaf 12800 8139 13))) (.fork 1 24 (.fork 0 44 (.fork 1 20 (.fork 0 42 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 2)) (.fork 1 20 (.fork 0 46 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 2))) (.fork 0 44 (.leaf 12800 7595 13) (.leaf 12800 7595 13)))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 56 (.fork 1 8 (.fork 0 52 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 52 (.fork 1 12 (.fork 0 50 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 50 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))) (.fork 1 12 (.fork 0 54 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 54 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))))) (.fork 1 8 (.fork 0 60 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 60 (.fork 1 12 (.fork 0 58 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 58 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)))) (.fork 1 12 (.fork 0 62 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 62 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 56 (.fork 1 24 (.fork 0 52 (.fork 1 20 (.fork 0 50 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 2)) (.fork 1 20 (.fork 0 54 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 2))) (.fork 0 52 (.leaf 12800 7595 13) (.leaf 12800 7595 13))) (.fork 1 24 (.fork 0 60 (.fork 1 20 (.fork 0 58 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 2)) (.fork 1 20 (.fork 0 62 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 2))) (.fork 0 60 (.leaf 12800 7595 13) (.leaf 12800 7595 13)))) (by decide +kernel)))) (VegaHybridChunkJan2.packProof (.fork 0 48 (.fork 1 48 (.fork 0 40 (.leaf 6400 7595 13) (.leaf 6400 13739 11)) (.leaf 6400 8075 13)) (.fork 1 48 (.fork 0 56 (.leaf 6400 15755 4) (.leaf 6400 15755 5)) (.fork 0 56 (.leaf 6400 7563 2) (.leaf 6400 7563 13)))) (by decide +kernel)))) (VegaHybridChunkJan2.packProof (.fork 0 32 (.leaf 6400 2314 14) (.fork 1 96 (.fork 0 48 (.leaf 6400 3467 2) (.leaf 6400 15754 0)) (.leaf 6400 2314 14))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 64 (by decide +kernel) (VegaHybridChunkJan2.split 0 96 (by decide +kernel) (VegaHybridChunkJan2.split 1 32 (by decide +kernel) (VegaHybridChunkJan2.split 0 80 (by decide +kernel) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.split 0 72 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 0 68 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 68 (.fork 1 12 (.fork 0 66 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 66 (.fork 1 14 (.leaf 51200 16214 5) (.leaf 51200 15787 6)) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 67 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))) (.fork 1 12 (.fork 0 70 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 70 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 69 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 71 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 0 76 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 76 (.fork 1 12 (.fork 0 74 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 74 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 73 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 75 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))) (.fork 1 12 (.fork 0 78 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 78 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 77 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 79 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 0 72 (.fork 1 24 (.fork 0 68 (.fork 1 20 (.fork 0 66 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 4)) (.fork 1 20 (.fork 0 70 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.leaf 25600 15787 6))) (.fork 0 68 (.leaf 12800 7595 13) (.leaf 12800 7595 13))) (.fork 1 24 (.fork 0 76 (.fork 1 20 (.fork 0 74 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.fork 0 74 (.leaf 25600 15787 2) (.leaf 25600 15787 2))) (.fork 1 20 (.fork 0 78 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.fork 0 78 (.leaf 25600 15787 2) (.leaf 25600 15787 2)))) (.fork 0 76 (.leaf 12800 7595 13) (.leaf 12800 13739 11)))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.split 0 88 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 0 84 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 84 (.fork 1 12 (.fork 0 82 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 82 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 81 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 83 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))) (.fork 1 12 (.fork 0 86 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 86 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 85 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 87 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 0 92 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 92 (.fork 1 12 (.fork 0 90 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 90 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 89 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 91 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))) (.fork 1 12 (.fork 0 94 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 94 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 93 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 95 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 0 88 (.fork 1 24 (.fork 0 84 (.fork 1 20 (.fork 0 82 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.fork 0 82 (.leaf 25600 15787 2) (.leaf 25600 15787 2))) (.fork 1 20 (.fork 0 86 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.fork 0 86 (.leaf 25600 15787 2) (.leaf 25600 15787 2)))) (.fork 0 84 (.leaf 12800 15755 5) (.leaf 12800 15785 1))) (.fork 1 24 (.fork 0 92 (.fork 1 20 (.fork 0 90 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.fork 0 90 (.leaf 25600 15787 2) (.leaf 25600 15787 2))) (.fork 1 20 (.fork 0 94 (.leaf 25600 15787 2) (.leaf 25600 15787 2)) (.fork 0 94 (.leaf 25600 15787 2) (.leaf 25600 15787 2)))) (.fork 0 92 (.fork 1 28 (.fork 0 90 (.leaf 25600 15755 5) (.leaf 25600 15755 5)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 28 (.fork 0 94 (.leaf 25600 15755 5) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (by decide +kernel)))) (VegaHybridChunkJan2.split 0 80 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 48 (.fork 0 72 (.fork 1 40 (.fork 0 68 (.leaf 12800 15755 2) (.leaf 12800 15755 5)) (.leaf 12800 15755 5)) (.fork 1 40 (.fork 0 76 (.leaf 12800 15755 5) (.leaf 12800 15785 1)) (.fork 0 76 (.leaf 12800 15753 1) (.leaf 12800 15785 1)))) (.fork 0 72 (.leaf 6400 15753 1) (.fork 1 56 (.fork 0 76 (.leaf 12800 15753 1) (.leaf 12800 15785 1)) (.fork 0 76 (.leaf 12800 15753 1) (.leaf 12800 15785 1))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 48 (.fork 0 88 (.fork 1 40 (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1)) (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1))) (.fork 1 40 (.fork 0 92 (.fork 1 36 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 36 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 92 (.fork 1 44 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 44 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (.fork 0 88 (.fork 1 56 (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1)) (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1))) (.fork 1 56 (.fork 0 92 (.fork 1 52 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 52 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 92 (.fork 1 60 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 60 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1))))))) (by decide +kernel)))) (VegaHybridChunkJan2.split 1 32 (by decide +kernel) (VegaHybridChunkJan2.split 0 112 (by decide +kernel) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.split 0 104 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 0 100 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 100 (.fork 1 12 (.fork 0 98 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 98 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 97 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 99 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))) (.fork 1 12 (.fork 0 102 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 102 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 101 (.leaf 51200 15787 2) (.leaf 51200 15787 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 103 (.leaf 51200 15787 2) (.leaf 51200 15787 2))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 0 108 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 108 (.fork 1 12 (.fork 0 106 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 106 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 105 (.leaf 51200 15785 2) (.leaf 51200 15785 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 107 (.leaf 51200 15785 2) (.leaf 51200 15785 2))))) (.fork 1 12 (.fork 0 110 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11))) (.fork 0 110 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 109 (.leaf 51200 15785 2) (.leaf 51200 15785 2))) (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 111 (.leaf 51200 15785 2) (.leaf 51200 15785 2))))))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 0 104 (.fork 1 24 (.fork 0 100 (.fork 1 20 (.fork 0 98 (.leaf 25600 15787 4) (.leaf 25600 15787 4)) (.fork 0 98 (.leaf 25600 15787 2) (.leaf 25600 15787 2))) (.fork 1 20 (.fork 0 102 (.leaf 25600 15787 6) (.leaf 25600 15787 6)) (.fork 0 102 (.leaf 25600 15787 2) (.leaf 25600 15787 2)))) (.fork 0 100 (.fork 1 28 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 28 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1))))) (.fork 1 24 (.fork 0 108 (.fork 1 20 (.fork 0 106 (.leaf 25600 15787 6) (.leaf 25600 15787 6)) (.fork 0 106 (.leaf 25600 15787 2) (.leaf 25600 15787 2))) (.fork 1 20 (.fork 0 110 (.leaf 25600 15787 6) (.fork 1 18 (.fork 0 111 (.leaf 51200 15785 2) (.leaf 51200 15785 2)) (.leaf 51200 15787 4))) (.fork 0 110 (.leaf 25600 15787 2) (.leaf 25600 15787 2)))) (.fork 0 108 (.fork 1 28 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 28 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 120 (.fork 1 8 (.fork 0 116 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0))) (.fork 0 116 (.fork 1 12 (.fork 0 114 (.fork 1 10 (.leaf 51200 7158 13) (.leaf 51200 13302 11)) (.leaf 25600 15785 2)) (.fork 0 114 (.fork 1 14 (.leaf 51200 16214 5) (.fork 0 113 (.leaf 51200 15785 2) (.leaf 51200 15785 2))) (.leaf 25600 15785 2))) (.fork 1 12 (.fork 0 118 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 2) (.leaf 25600 15785 2))))) (.fork 1 8 (.fork 0 124 (.fork 1 4 (.leaf 25600 16244 0) (.leaf 25600 16246 0)) (.fork 1 4 (.leaf 25600 16254 0) (.leaf 25600 16254 0))) (.fork 0 124 (.fork 1 12 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 12 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 120 (.fork 1 24 (.fork 0 116 (.fork 1 20 (.fork 0 114 (.fork 1 18 (.fork 0 113 (.leaf 51200 15785 2) (.leaf 51200 15785 2)) (.leaf 51200 15787 6)) (.leaf 25600 15785 2)) (.fork 0 114 (.leaf 25600 15787 2) (.leaf 25600 15785 2))) (.fork 1 20 (.fork 0 118 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))) (.fork 0 116 (.fork 1 28 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 28 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2))))) (.fork 1 24 (.fork 0 124 (.fork 1 20 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 20 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))) (.fork 0 124 (.fork 1 28 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 28 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))))) (by decide +kernel)))) (VegaHybridChunkJan2.split 0 112 (by decide +kernel) (VegaHybridChunkJan2.split 1 48 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 104 (.fork 1 40 (.fork 0 100 (.fork 1 36 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 36 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 100 (.fork 1 44 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 44 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1))))) (.fork 1 40 (.fork 0 108 (.fork 1 36 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 36 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 108 (.fork 1 44 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 44 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 104 (.fork 1 56 (.fork 0 100 (.fork 1 52 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 52 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 100 (.fork 1 60 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 60 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1))))) (.fork 1 56 (.fork 0 108 (.fork 1 52 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 52 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 108 (.fork 1 60 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 60 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 48 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 120 (.fork 1 40 (.fork 0 116 (.fork 1 36 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 36 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)))) (.fork 0 116 (.fork 1 44 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 44 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2))))) (.fork 1 40 (.fork 0 124 (.fork 1 36 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 36 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))) (.fork 0 124 (.fork 1 44 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 44 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 120 (.fork 1 56 (.fork 0 116 (.fork 1 52 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 52 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)))) (.fork 0 116 (.fork 1 60 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 60 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2))))) (.fork 1 56 (.fork 0 124 (.fork 1 52 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 52 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))) (.fork 0 124 (.fork 1 60 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 60 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))))) (by decide +kernel)))))) (VegaHybridChunkJan2.split 0 96 (by decide +kernel) (VegaHybridChunkJan2.split 1 96 (by decide +kernel) (VegaHybridChunkJan2.split 0 80 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 80 (.fork 0 72 (.leaf 6400 15753 1) (.fork 1 72 (.fork 0 76 (.leaf 12800 15753 1) (.leaf 12800 15785 1)) (.fork 0 76 (.leaf 12800 15753 1) (.leaf 12800 15785 1)))) (.fork 0 72 (.leaf 6400 15753 1) (.fork 1 88 (.fork 0 76 (.leaf 12800 15753 1) (.leaf 12800 15785 1)) (.leaf 12800 16218 0)))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 80 (.fork 0 88 (.fork 1 72 (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1)) (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1))) (.fork 1 72 (.fork 0 92 (.fork 1 68 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 68 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 92 (.fork 1 76 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 76 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (.fork 0 88 (.fork 1 88 (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1)) (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1))) (.fork 1 88 (.fork 0 92 (.fork 1 84 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 84 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 92 (.fork 1 92 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 92 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1))))))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 0 80 (.fork 1 112 (.leaf 6400 16218 0) (.leaf 6400 2314 14)) (.fork 1 112 (.fork 0 88 (.fork 1 104 (.fork 0 84 (.leaf 12800 15785 1) (.leaf 12800 15785 1)) (.leaf 12800 15194 0)) (.fork 1 104 (.fork 0 92 (.fork 1 100 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 100 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 92 (.fork 1 108 (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 90 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 108 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (.fork 0 88 (.fork 1 120 (.leaf 12800 15706 0) (.leaf 12800 2314 14)) (.fork 1 120 (.fork 0 92 (.fork 1 116 (.leaf 25600 16218 0) (.leaf 25600 16218 0)) (.fork 1 116 (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 94 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 92 (.leaf 12800 16218 0) (.fork 1 124 (.fork 0 94 (.leaf 25600 15801 1) (.leaf 25600 15801 1)) (.leaf 25600 16218 0))))))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 96 (by decide +kernel) (VegaHybridChunkJan2.split 0 112 (by decide +kernel) (VegaHybridChunkJan2.split 1 80 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 104 (.fork 1 72 (.fork 0 100 (.fork 1 68 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 68 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 100 (.fork 1 76 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 76 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1))))) (.fork 1 72 (.fork 0 108 (.fork 1 68 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 68 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 108 (.fork 1 76 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 76 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 104 (.fork 1 88 (.fork 0 100 (.fork 1 84 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 84 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 100 (.fork 1 92 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 92 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1))))) (.fork 1 88 (.fork 0 108 (.fork 1 84 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 84 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 108 (.fork 1 92 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 92 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 80 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 120 (.fork 1 72 (.fork 0 116 (.fork 1 68 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 68 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)))) (.fork 0 116 (.fork 1 76 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 76 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2))))) (.fork 1 72 (.fork 0 124 (.fork 1 68 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 68 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))) (.fork 0 124 (.fork 1 76 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 76 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 120 (.fork 1 88 (.fork 0 116 (.fork 1 84 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 84 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)))) (.fork 0 116 (.fork 1 92 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 92 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2))))) (.fork 1 88 (.fork 0 124 (.fork 1 84 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 84 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))) (.fork 0 124 (.fork 1 92 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 92 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))))) (by decide +kernel)))) (VegaHybridChunkJan2.split 0 112 (by decide +kernel) (VegaHybridChunkJan2.split 1 112 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 104 (.fork 1 104 (.fork 0 100 (.fork 1 100 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 100 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 100 (.fork 1 108 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 108 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1))))) (.fork 1 104 (.fork 0 108 (.fork 1 100 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 100 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 108 (.fork 1 108 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 108 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 104 (.fork 1 120 (.fork 0 100 (.fork 1 116 (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 98 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 116 (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 102 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 100 (.fork 1 124 (.fork 0 98 (.leaf 25600 15801 1) (.leaf 25600 15801 1)) (.fork 0 98 (.leaf 25600 15801 1) (.leaf 25600 15801 1))) (.fork 1 124 (.fork 0 102 (.leaf 25600 15801 1) (.leaf 25600 15801 1)) (.fork 0 102 (.leaf 25600 15801 1) (.leaf 25600 15801 1))))) (.fork 1 120 (.fork 0 108 (.fork 1 116 (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 116 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)))) (.fork 0 108 (.fork 1 124 (.fork 0 106 (.leaf 25600 15801 1) (.leaf 25600 15785 1)) (.fork 0 106 (.leaf 25600 15801 1) (.leaf 25600 15801 1))) (.fork 1 124 (.fork 0 110 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 110 (.leaf 25600 15801 1) (.leaf 25600 15801 1)))))) (by decide +kernel))) (VegaHybridChunkJan2.split 1 112 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 120 (.fork 1 104 (.fork 0 116 (.fork 1 100 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 100 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)))) (.fork 0 116 (.fork 1 108 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 108 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2))))) (.fork 1 104 (.fork 0 124 (.fork 1 100 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 100 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))) (.fork 0 124 (.fork 1 108 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2))) (.fork 1 108 (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 126 (.leaf 25600 15785 2) (.leaf 25600 15785 2)))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 120 (.fork 1 120 (.fork 0 116 (.fork 1 116 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1))) (.fork 1 116 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)) (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15785 2)))) (.fork 0 116 (.fork 1 124 (.fork 0 114 (.leaf 25600 15785 1) (.leaf 25600 15785 1)) (.fork 0 114 (.leaf 25600 15801 1) (.leaf 25600 15801 1))) (.fork 1 124 (.fork 0 118 (.leaf 25600 15785 1) (.leaf 25600 15801 2)) (.fork 0 118 (.leaf 25600 15801 1) (.leaf 25600 15801 2))))) (.fork 1 120 (.fork 0 124 (.fork 1 116 (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15785 2)) (.fork 0 122 (.leaf 25600 15785 2) (.leaf 25600 15801 2))) (.fork 1 116 (.fork 0 126 (.leaf 25600 15801 2) (.leaf 25600 15793 2)) (.fork 0 126 (.leaf 25600 15801 2) (.leaf 25600 15793 2)))) (.fork 0 124 (.fork 1 124 (.fork 0 122 (.leaf 25600 15801 2) (.leaf 25600 15801 2)) (.fork 0 122 (.leaf 25600 15801 2) (.leaf 25600 15801 2))) (.fork 1 124 (.fork 0 126 (.leaf 25600 15801 2) (.leaf 25600 15793 2)) (.fork 0 126 (.leaf 25600 15801 2) (.leaf 25600 15793 2)))))) (by decide +kernel))))))))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 2 96 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2900Jan2

namespace VegaHybridEightNineV2Tile1451Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨8000,128,![2700,2250,1375],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 64) (upper pg 0 64) := (VegaHybridChunkJan2.split 1 64 (by decide +kernel) (VegaHybridChunkJan2.split 2 64 (by decide +kernel) (VegaHybridChunkJan2.packProof (.leaf 16000 15785 4) (by decide +kernel)) (VegaHybridChunkJan2.split 1 32 (by decide +kernel) (VegaHybridChunkJan2.split 2 96 (by decide +kernel) (VegaHybridChunkJan2.split 1 16 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 2 80 (.fork 1 8 (.fork 2 72 (.fork 1 4 (.fork 2 68 (.leaf 256000 15785 2) (.fork 1 2 (.fork 2 70 (.leaf 512000 15785 2) (.leaf 512000 15188 5)) (.leaf 256000 15787 2))) (.leaf 128000 15787 2)) (.fork 1 4 (.fork 2 76 (.fork 1 2 (.leaf 256000 16214 5) (.leaf 256000 16214 5)) (.leaf 256000 16214 5)) (.fork 2 76 (.fork 1 6 (.fork 2 74 (.fork 1 5 (.leaf 512000 16214 5) (.leaf 512000 15787 2)) (.leaf 512000 16214 5)) (.fork 2 74 (.leaf 512000 15787 2) (.leaf 512000 16214 5))) (.leaf 256000 16214 5)))) (.fork 2 72 (.leaf 128000 13739 11) (.fork 1 12 (.fork 2 76 (.leaf 256000 15787 2) (.fork 1 10 (.leaf 256000 16214 5) (.leaf 256000 15787 2))) (.leaf 128000 15755 5)))) (.fork 1 8 (.leaf 64000 7158 13) (.fork 2 88 (.fork 1 12 (.leaf 128000 16214 5) (.fork 2 84 (.fork 1 14 (.leaf 256000 16214 5) (.leaf 256000 15755 5)) (.leaf 256000 16214 5))) (.leaf 128000 14198 11)))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 2 80 (.leaf 64000 15785 1) (.fork 1 24 (.fork 2 88 (.fork 1 20 (.fork 2 84 (.leaf 256000 15785 1) (.leaf 256000 15190 5)) (.fork 2 84 (.leaf 256000 15785 1) (.fork 1 22 (.leaf 256000 16214 5) (.fork 2 86 (.leaf 512000 15785 1) (.leaf 512000 16214 5))))) (.fork 1 20 (.leaf 128000 13174 10) (.leaf 128000 16214 5))) (.fork 2 88 (.fork 1 28 (.fork 2 84 (.leaf 256000 15785 1) (.fork 1 26 (.fork 2 86 (.leaf 512000 15785 1) (.fork 1 25 (.leaf 512000 16214 5) (.leaf 512000 15755 5))) (.leaf 256000 15755 5))) (.leaf 128000 15755 5)) (.fork 1 28 (.fork 2 92 (.fork 1 26 (.leaf 256000 16214 5) (.leaf 256000 15755 5)) (.leaf 256000 16214 5)) (.leaf 128000 15755 5))))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 2 112 (.leaf 64000 16374 0) (.leaf 64000 596 14)) (.fork 2 112 (.fork 1 24 (.leaf 64000 7158 13) (.fork 2 104 (.fork 1 28 (.leaf 128000 8150 13) (.leaf 128000 8150 13)) (.leaf 128000 8150 13))) (.leaf 64000 16342 0))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 2 96 (.leaf 32000 15755 5) (.fork 1 48 (.fork 2 112 (.leaf 64000 15755 5) (.fork 1 40 (.leaf 64000 7126 13) (.leaf 64000 15755 2))) (.leaf 32000 6539 13))) (by decide +kernel)))) (VegaHybridChunkJan2.packProof (.leaf 8000 15757 1) (by decide +kernel)))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 64 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile1451Jan2

namespace VegaHybridEightNineV2Tile183Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨8000,128,![2700,2700,900],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 1 32) (upper pg 1 32) := (VegaHybridChunkJan2.split 0 64 (by decide +kernel) (VegaHybridChunkJan2.split 0 32 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 2 64 (.fork 0 16 (.leaf 16000 2314 14) (.fork 2 32 (.fork 0 24 (.leaf 32000 8079 4) (.leaf 32000 15759 4)) (.fork 0 24 (.leaf 32000 8075 4) (.leaf 32000 15755 2)))) (.leaf 8000 16247 3)) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 2 64 (.fork 0 48 (.fork 2 32 (.fork 0 40 (.leaf 32000 15759 4) (.fork 2 16 (.fork 0 44 (.leaf 64000 15759 4) (.leaf 64000 15759 4)) (.fork 0 44 (.leaf 64000 15759 4) (.leaf 64000 15759 4)))) (.fork 0 40 (.leaf 32000 15755 4) (.fork 2 48 (.fork 0 44 (.leaf 64000 15755 2) (.leaf 64000 15755 2)) (.fork 0 44 (.leaf 64000 15755 2) (.leaf 64000 15755 2))))) (.fork 2 32 (.fork 0 56 (.fork 2 16 (.fork 0 52 (.leaf 64000 15759 4) (.leaf 64000 15759 4)) (.fork 0 52 (.leaf 64000 15755 4) (.leaf 64000 15755 4))) (.fork 2 16 (.fork 0 60 (.leaf 64000 15759 5) (.fork 2 8 (.fork 0 62 (.leaf 128000 15757 5) (.leaf 128000 13741 1)) (.fork 0 62 (.leaf 128000 15755 4) (.leaf 128000 7593 13)))) (.fork 0 60 (.leaf 64000 15755 5) (.fork 2 24 (.fork 0 62 (.leaf 128000 15755 4) (.leaf 128000 15755 5)) (.fork 0 62 (.leaf 128000 15755 4) (.leaf 128000 15755 5)))))) (.fork 0 56 (.fork 2 48 (.fork 0 52 (.leaf 64000 15755 4) (.leaf 64000 15755 4)) (.fork 0 52 (.leaf 64000 15755 4) (.leaf 64000 15755 4))) (.fork 2 48 (.fork 0 60 (.leaf 64000 15755 5) (.fork 2 40 (.fork 0 62 (.leaf 128000 15755 4) (.leaf 128000 15755 5)) (.fork 0 62 (.leaf 128000 15755 4) (.leaf 128000 15755 5)))) (.fork 0 60 (.leaf 64000 15755 5) (.fork 2 56 (.fork 0 62 (.leaf 128000 15755 4) (.leaf 128000 15755 5)) (.leaf 64000 16214 3))))))) (.leaf 8000 16246 3)) (by decide +kernel))) (VegaHybridChunkJan2.split 0 96 (by decide +kernel) (VegaHybridChunkJan2.split 2 64 (by decide +kernel) (VegaHybridChunkJan2.split 0 80 (by decide +kernel) (VegaHybridChunkJan2.split 2 32 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 0 72 (.fork 2 16 (.fork 0 68 (.leaf 64000 15785 1) (.leaf 64000 15785 1)) (.fork 0 68 (.fork 2 24 (.leaf 64000 15785 1) (.fork 0 66 (.leaf 128000 15755 5) (.leaf 128000 15785 1))) (.leaf 64000 15785 1))) (.fork 2 16 (.leaf 32000 15785 1) (.fork 0 76 (.leaf 64000 15785 1) (.leaf 64000 15785 1)))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 0 72 (.fork 2 48 (.fork 0 68 (.fork 2 40 (.fork 0 66 (.leaf 128000 15755 5) (.leaf 128000 15785 1)) (.fork 0 66 (.leaf 128000 15755 5) (.fork 2 44 (.leaf 128000 15785 1) (.fork 0 67 (.leaf 256000 15755 5) (.leaf 256000 15755 5))))) (.fork 2 40 (.fork 0 70 (.leaf 128000 15785 1) (.leaf 128000 15785 1)) (.fork 0 70 (.leaf 128000 15785 1) (.leaf 128000 15785 1)))) (.fork 0 68 (.fork 2 56 (.fork 0 66 (.leaf 128000 15755 5) (.fork 2 52 (.fork 0 67 (.leaf 256000 15755 5) (.leaf 256000 15755 5)) (.leaf 128000 15190 3))) (.leaf 64000 16214 3)) (.fork 2 56 (.fork 0 70 (.fork 2 52 (.fork 0 69 (.leaf 256000 15785 1) (.leaf 256000 15785 1)) (.leaf 128000 15190 3)) (.fork 2 52 (.leaf 128000 15785 1) (.leaf 128000 15190 3))) (.leaf 64000 16214 3)))) (.fork 2 48 (.fork 0 76 (.fork 2 40 (.leaf 64000 15785 1) (.fork 0 74 (.leaf 128000 15785 1) (.leaf 128000 15785 1))) (.fork 2 40 (.leaf 64000 15785 1) (.fork 0 78 (.leaf 128000 15785 1) (.leaf 128000 15785 1)))) (.fork 0 76 (.fork 2 56 (.fork 0 74 (.fork 2 52 (.leaf 128000 15785 1) (.leaf 128000 15190 3)) (.leaf 128000 15785 1)) (.leaf 64000 16214 3)) (.fork 2 56 (.fork 0 78 (.leaf 128000 15785 1) (.leaf 128000 15785 1)) (.leaf 64000 16214 3))))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 2 32 (.fork 0 88 (.fork 2 16 (.leaf 32000 8105 13) (.fork 0 84 (.leaf 64000 15785 1) (.leaf 64000 14249 1))) (.leaf 32000 15785 1)) (.fork 0 88 (.fork 2 48 (.fork 0 84 (.leaf 64000 15785 1) (.leaf 64000 15785 1)) (.fork 0 84 (.fork 2 56 (.fork 0 82 (.leaf 128000 15785 1) (.leaf 128000 15785 1)) (.leaf 64000 16214 3)) (.fork 2 56 (.fork 0 86 (.leaf 128000 15785 1) (.leaf 128000 15785 1)) (.leaf 64000 16214 3)))) (.fork 2 48 (.fork 0 92 (.leaf 64000 15785 1) (.leaf 64000 15785 1)) (.fork 0 92 (.fork 2 56 (.fork 0 90 (.leaf 128000 15785 1) (.leaf 128000 15785 1)) (.leaf 64000 16214 3)) (.fork 2 56 (.leaf 64000 15785 1) (.leaf 64000 16214 3)))))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.leaf 8000 16246 3) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 2 64 (.fork 0 112 (.fork 2 32 (.fork 0 104 (.leaf 32000 15785 1) (.leaf 32000 8173 1)) (.fork 0 104 (.fork 2 48 (.fork 0 100 (.leaf 64000 15785 1) (.leaf 64000 15785 1)) (.fork 0 100 (.fork 2 56 (.leaf 64000 15785 1) (.leaf 64000 16214 3)) (.fork 2 56 (.leaf 64000 15785 1) (.leaf 64000 16214 3)))) (.fork 2 48 (.leaf 32000 8109 13) (.fork 0 108 (.fork 2 56 (.leaf 64000 13741 11) (.leaf 64000 16214 3)) (.leaf 64000 15789 1))))) (.fork 2 32 (.leaf 16000 1185 14) (.fork 0 120 (.fork 2 48 (.leaf 32000 8109 13) (.fork 0 116 (.leaf 64000 15789 1) (.leaf 64000 15789 1))) (.fork 2 48 (.leaf 32000 1185 14) (.fork 0 124 (.leaf 64000 15785 1) (.leaf 64000 1185 14)))))) (.leaf 8000 16350 0)) (by decide +kernel))))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 1 32 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile183Jan2

namespace VegaHybridEightNineV2Tile2980Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨512000,32,![144000,129600,115200],10791⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 16) (upper pg 0 16) := (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 2 16 (.leaf 512000 15757 5) (.fork 1 8 (.fork 2 24 (.fork 1 4 (.leaf 512000 8150 13) (.fork 2 20 (.fork 1 6 (.leaf 512000 13142 5) (.leaf 512000 15190 5)) (.leaf 512000 7126 13))) (.leaf 512000 596 14)) (.fork 2 24 (.fork 1 12 (.fork 2 20 (.fork 1 10 (.fork 2 18 (.leaf 512000 15753 5) (.leaf 512000 15190 3)) (.fork 2 18 (.leaf 512000 15753 5) (.fork 1 11 (.leaf 512000 15190 0) (.leaf 512000 15190 5)))) (.fork 1 10 (.leaf 512000 6998 13) (.leaf 512000 6998 13))) (.leaf 512000 15753 1)) (.fork 1 12 (.leaf 512000 7030 13) (.leaf 512000 15753 1))))) (.leaf 512000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 16 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2980Jan2

namespace VegaHybridEightNineV2Tile2981Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨5120,16,![1512,1296,1152],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 5120 13705 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 5120 15188 5) (.fork 2 10 (.leaf 5120 15785 1) (.leaf 5120 13172 1))) (.leaf 5120 8180 0)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.leaf 5120 15785 1) (.fork 1 5 (.leaf 5120 15190 0) (.leaf 5120 15755 5))) (.leaf 5120 7563 13)) (.fork 1 6 (.leaf 5120 7030 13) (.leaf 5120 7595 13))))) (.leaf 5120 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2981Jan2

namespace VegaHybridEightNineV2Tile746Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨5120,8,![1584,1152,1152],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 5120 7561 5) (.fork 1 2 (.fork 2 6 (.leaf 5120 15785 2) (.fork 1 1 (.leaf 5120 596 14) (.leaf 5120 7126 13))) (.leaf 5120 15755 4))) (.leaf 5120 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile746Jan2

namespace VegaHybridEightNineV2Tile2988Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨512000,8,![158400,129600,115200],9009⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 512000 13729 3) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.fork 2 5 (.leaf 512000 15785 2) (.leaf 512000 6998 5)) (.leaf 512000 15785 1)) (.leaf 512000 14324 0)) (.fork 2 6 (.leaf 512000 15755 5) (.fork 1 3 (.leaf 512000 15190 7) (.leaf 512000 7595 13))))) (.leaf 512000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2988Jan2

namespace VegaHybridEightNineV2Tile2989Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨256000,8,![82800,64800,57600],4059⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 256000 7561 5) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.fork 2 5 (.leaf 256000 7595 13) (.leaf 256000 7028 13)) (.leaf 256000 13739 11)) (.fork 1 1 (.leaf 256000 596 14) (.leaf 256000 4054 12))) (.fork 2 6 (.leaf 256000 15755 5) (.fork 1 3 (.fork 2 7 (.leaf 256000 15755 5) (.leaf 256000 7030 13)) (.leaf 256000 7595 13))))) (.leaf 256000 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile2989Jan2

namespace VegaHybridEightNineV2Tile5984Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨512000,16,![144000,144000,115200],10791⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 512000 15757 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 512000 596 14) (.leaf 512000 7126 13)) (.leaf 512000 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.fork 1 5 (.leaf 512000 6998 13) (.leaf 512000 6998 13)) (.leaf 512000 6998 5)) (.leaf 512000 15753 1)) (.fork 1 6 (.leaf 512000 2902 12) (.leaf 512000 12886 0))))) (.leaf 512000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile5984Jan2

namespace VegaHybridEightNineV2Tile11972Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨5120,8,![1512,1440,1152],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 5120 13705 5) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.leaf 5120 6998 5) (.leaf 5120 13142 5)) (.leaf 5120 596 14)) (.fork 2 6 (.fork 1 3 (.fork 2 5 (.leaf 5120 15785 1) (.leaf 5120 6998 13)) (.leaf 5120 15753 1)) (.fork 1 3 (.leaf 5120 2902 12) (.leaf 5120 15753 1))))) (.leaf 5120 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile11972Jan2

namespace VegaHybridEightNineV2Tile23948Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨5120,8,![1512,1512,1152],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 5120 13705 5) (.fork 1 2 (.fork 2 6 (.leaf 5120 15188 5) (.leaf 5120 596 14)) (.fork 2 6 (.fork 1 3 (.leaf 5120 15190 3) (.leaf 5120 15753 1)) (.fork 1 3 (.leaf 5120 886 11) (.leaf 5120 4726 13))))) (.leaf 5120 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile23948Jan2

namespace VegaHybridEightNineV2Tile23949Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨512000,8,![154800,151200,115200],9009⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 512000 15757 5) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.leaf 512000 596 14) (.leaf 512000 13142 5)) (.leaf 512000 596 14)) (.fork 2 6 (.fork 1 3 (.fork 2 5 (.leaf 512000 15785 1) (.leaf 512000 6998 13)) (.leaf 512000 15753 1)) (.fork 1 3 (.leaf 512000 2902 3) (.leaf 512000 15753 1))))) (.leaf 512000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile23949Jan2

namespace VegaHybridEightNineV2Tile11984Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨256000,32,![79200,72000,57600],4059⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 16) (upper pg 0 16) := (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 2 16 (.leaf 256000 15757 5) (.fork 1 8 (.fork 2 24 (.fork 1 4 (.leaf 256000 13172 7) (.fork 2 20 (.fork 1 6 (.leaf 256000 8150 13) (.leaf 256000 16214 5)) (.leaf 256000 7028 13))) (.leaf 256000 596 14)) (.fork 2 24 (.fork 1 12 (.fork 2 20 (.fork 1 10 (.fork 2 18 (.leaf 256000 7593 13) (.leaf 256000 7126 13)) (.fork 2 18 (.leaf 256000 7593 13) (.fork 1 11 (.leaf 256000 15190 0) (.leaf 256000 7563 13)))) (.fork 1 10 (.leaf 256000 13142 3) (.leaf 256000 15190 0))) (.leaf 256000 15753 1)) (.fork 1 12 (.leaf 256000 7030 7) (.leaf 256000 15753 1))))) (.leaf 256000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 16 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile11984Jan2

namespace VegaHybridEightNineV2Tile23970Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨256000,16,![79200,75600,57600],4059⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 256000 15757 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 256000 596 14) (.leaf 256000 16214 5)) (.leaf 256000 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.fork 1 5 (.leaf 256000 7126 13) (.leaf 256000 15755 5)) (.leaf 256000 13142 5)) (.leaf 256000 15753 1)) (.fork 1 6 (.leaf 256000 1878 13) (.leaf 256000 15753 1))))) (.leaf 256000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile23970Jan2

namespace VegaHybridEightNineV2Tile11986Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨512000,16,![165600,144000,115200],7227⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 512000 13705 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.fork 2 10 (.fork 1 1 (.leaf 512000 596 14) (.leaf 512000 13142 5)) (.leaf 512000 596 14)) (.fork 2 10 (.leaf 512000 15785 1) (.leaf 512000 13172 1))) (.leaf 512000 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.leaf 512000 15785 1) (.fork 1 5 (.leaf 512000 7126 13) (.leaf 512000 15755 2))) (.leaf 512000 15754 0)) (.fork 1 6 (.leaf 512000 13270 0) (.leaf 512000 15754 0))))) (.leaf 512000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile11986Jan2

namespace VegaHybridEightNineV2Tile23974Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨512000,16,![165600,151200,115200],7227⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 512000 13705 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 512000 13172 0) (.fork 2 10 (.leaf 512000 15785 1) (.leaf 512000 7028 13))) (.leaf 512000 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.leaf 512000 15785 1) (.fork 1 5 (.leaf 512000 3926 12) (.leaf 512000 6998 13))) (.leaf 512000 15753 1)) (.fork 1 6 (.leaf 512000 7030 0) (.leaf 512000 15753 1))))) (.leaf 512000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile23974Jan2

namespace VegaHybridEightNineV2Tile23984Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨256000,16,![79200,79200,57600],4059⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 256000 15757 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 256000 596 14) (.leaf 256000 8150 13)) (.leaf 256000 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.fork 1 5 (.leaf 256000 6998 3) (.leaf 256000 7563 13)) (.leaf 256000 6998 3)) (.leaf 256000 15753 1)) (.fork 1 6 (.leaf 256000 886 7) (.leaf 256000 12884 1))))) (.leaf 256000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile23984Jan2

namespace VegaHybridEightNineV2Tile23985Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨512000,16,![162000,158400,115200],7227⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 512000 15757 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 512000 596 14) (.leaf 512000 16214 5)) (.leaf 512000 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.fork 1 5 (.leaf 512000 7126 13) (.leaf 512000 13270 11)) (.leaf 512000 13142 5)) (.leaf 512000 15753 1)) (.fork 1 6 (.leaf 512000 982 12) (.leaf 512000 15753 1))))) (.leaf 512000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile23985Jan2

namespace VegaHybridEightNineV2Tile47976Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨1024000,16,![331200,316800,230400],13563⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 1024000 15757 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 1024000 596 14) (.leaf 1024000 16214 5)) (.leaf 1024000 596 14)) (.fork 2 12 (.fork 1 6 (.fork 2 10 (.fork 1 5 (.leaf 1024000 16214 0) (.leaf 1024000 15755 2)) (.leaf 1024000 7126 13)) (.leaf 1024000 15753 1)) (.fork 1 6 (.leaf 1024000 982 12) (.leaf 1024000 15753 1))))) (.leaf 1024000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile47976Jan2

namespace VegaHybridEightNineV2Tile752Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨256000,8,![86400,57600,57600],4059⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 256000 7561 5) (.fork 1 2 (.fork 2 6 (.leaf 256000 8105 13) (.fork 1 1 (.leaf 256000 16340 0) (.fork 2 7 (.leaf 256000 8107 13) (.leaf 256000 7126 10)))) (.leaf 256000 8075 13))) (.leaf 256000 6541 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile752Jan2

namespace VegaHybridEightNineV2Tile753Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨8000,16,![2700,2025,1800],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 16000 13729 3) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.fork 2 10 (.leaf 64000 15785 2) (.fork 1 1 (.leaf 128000 596 14) (.leaf 128000 13174 7))) (.leaf 64000 15787 6)) (.fork 1 2 (.leaf 64000 596 14) (.fork 2 14 (.leaf 64000 13302 10) (.leaf 64000 596 14)))) (.fork 2 12 (.leaf 32000 15755 5) (.fork 1 6 (.fork 2 14 (.leaf 64000 15755 5) (.fork 1 5 (.leaf 128000 7030 0) (.leaf 128000 13174 7))) (.leaf 64000 7595 13))))) (.leaf 16000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile753Jan2

namespace VegaHybridEightNineV2Tile377Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨8000,2,![2925,1800,1800],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 1) (upper pg 0 1) := (VegaHybridChunkJan2.packProof (.leaf 16000 6281 14) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 1 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile377Jan2

namespace VegaHybridEightNineV2Tile189Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨8000,8,![2700,2250,1800],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 8000 13729 3) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.fork 2 5 (.leaf 32000 15785 2) (.leaf 32000 596 14)) (.leaf 32000 15785 1)) (.leaf 16000 596 14)) (.fork 2 6 (.leaf 16000 15755 5) (.fork 1 3 (.fork 2 7 (.leaf 32000 15755 5) (.leaf 32000 982 12)) (.leaf 32000 6539 13))))) (.leaf 8000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile189Jan2

namespace VegaHybridEightNineV2Tile3Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨8000,2,![3600,0,0],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 1) (upper pg 0 1) := (VegaHybridChunkJan2.packProof (.leaf 8000 1161 14) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 1 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridEightNineV2Tile3Jan2

namespace VegaHybridObstructionsJan2
open VegaHybridShellJan2
noncomputable section
private theorem ticket91 : size 91=5 ∧ cnt 91 0=2 ∧ cnt 91 1=2 ∧ cnt 91 2=0 ∧ twice 91=8 := by decide +kernel
private theorem ticket109 : size 109=5 ∧ cnt 109 0=2 ∧ cnt 109 1=0 ∧ cnt 109 2=2 ∧ twice 109=8 := by decide +kernel
private theorem ticket203 : size 203=5 ∧ cnt 203 0=2 ∧ cnt 203 1=1 ∧ cnt 203 2=0 ∧ twice 203=10 := by decide +kernel
private theorem ticket205 : size 205=5 ∧ cnt 205 0=2 ∧ cnt 205 1=0 ∧ cnt 205 2=1 ∧ twice 205=10 := by decide +kernel
private theorem ticket211 : size 211=5 ∧ cnt 211 0=1 ∧ cnt 211 1=2 ∧ cnt 211 2=0 ∧ twice 211=10 := by decide +kernel
private theorem ticket214 : size 214=5 ∧ cnt 214 0=0 ∧ cnt 214 1=2 ∧ cnt 214 2=1 ∧ twice 214=10 := by decide +kernel
private theorem ticket215 : size 215=6 ∧ cnt 215 0=1 ∧ cnt 215 1=2 ∧ cnt 215 2=1 ∧ twice 215=14 := by decide +kernel
private theorem ticket219 : size 219=6 ∧ cnt 219 0=2 ∧ cnt 219 1=2 ∧ cnt 219 2=0 ∧ twice 219=14 := by decide +kernel
private theorem ticket221 : size 221=6 ∧ cnt 221 0=2 ∧ cnt 221 1=1 ∧ cnt 221 2=1 ∧ twice 221=14 := by decide +kernel
private theorem ticket229 : size 229=5 ∧ cnt 229 0=1 ∧ cnt 229 1=0 ∧ cnt 229 2=2 ∧ twice 229=10 := by decide +kernel
private theorem ticket230 : size 230=5 ∧ cnt 230 0=0 ∧ cnt 230 1=1 ∧ cnt 230 2=2 ∧ twice 230=10 := by decide +kernel
private theorem ticket237 : size 237=6 ∧ cnt 237 0=2 ∧ cnt 237 1=0 ∧ cnt 237 2=2 ∧ twice 237=14 := by decide +kernel
private theorem ticket238 : size 238=6 ∧ cnt 238 0=1 ∧ cnt 238 1=1 ∧ cnt 238 2=2 ∧ twice 238=14 := by decide +kernel
private theorem ticket246 : size 246=6 ∧ cnt 246 0=0 ∧ cnt 246 1=2 ∧ cnt 246 2=2 ∧ twice 246=14 := by decide +kernel
theorem block0 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₀=0)(bound:(-3880 : ℝ)*a + (-3880 : ℝ)*b + (6020 : ℝ)*c + (36783 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 205 (ticket205).1
  rw [fee,dots,(ticket205).2.1,(ticket205).2.2.1,(ticket205).2.2.2.1,(ticket205).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block1 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₀=0)(bound:(-2810 : ℝ)*a + (-2810 : ℝ)*b + (-2810 : ℝ)*c + (64161 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 203 (ticket203).1
  rw [fee,dots,(ticket203).2.1,(ticket203).2.2.1,(ticket203).2.2.2.1,(ticket203).2.2.2.2,allowance] at h0
  norm_num at h0
  have h1 := h 205 (ticket205).1
  rw [fee,dots,(ticket205).2.1,(ticket205).2.2.1,(ticket205).2.2.2.1,(ticket205).2.2.2.2,allowance] at h1
  norm_num at h1
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0,h1]
theorem block2 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₀=a)(bound:(-22610 : ℝ)*a + (7090 : ℝ)*b + (7090 : ℝ)*c + (45351 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 214 (ticket214).1
  rw [fee,dots,(ticket214).2.1,(ticket214).2.2.1,(ticket214).2.2.2.1,(ticket214).2.2.2.2,allowance] at h0
  norm_num at h0
  have h1 := h 230 (ticket230).1
  rw [fee,dots,(ticket230).2.1,(ticket230).2.2.1,(ticket230).2.2.2.1,(ticket230).2.2.2.2,allowance] at h1
  norm_num at h1
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0,h1]
theorem block3 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₁=0)(bound:(-3880 : ℝ)*a + (-3880 : ℝ)*b + (6020 : ℝ)*c + (36783 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 214 (ticket214).1
  rw [fee,dots,(ticket214).2.1,(ticket214).2.2.1,(ticket214).2.2.2.1,(ticket214).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block4 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₁=0)(bound:(-2810 : ℝ)*a + (-2810 : ℝ)*b + (-2810 : ℝ)*c + (64161 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 211 (ticket211).1
  rw [fee,dots,(ticket211).2.1,(ticket211).2.2.1,(ticket211).2.2.2.1,(ticket211).2.2.2.2,allowance] at h0
  norm_num at h0
  have h1 := h 214 (ticket214).1
  rw [fee,dots,(ticket214).2.1,(ticket214).2.2.1,(ticket214).2.2.2.1,(ticket214).2.2.2.2,allowance] at h1
  norm_num at h1
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0,h1]
theorem block5 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₁=b)(bound:(1505 : ℝ)*a + (-3445 : ℝ)*b + (1505 : ℝ)*c + (2043 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 109 (ticket109).1
  rw [fee,dots,(ticket109).2.1,(ticket109).2.2.1,(ticket109).2.2.2.1,(ticket109).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block6 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₁=b)(bound:(2720 : ℝ)*a + (-7180 : ℝ)*b + (2720 : ℝ)*c + (24243 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 203 (ticket203).1
  rw [fee,dots,(ticket203).2.1,(ticket203).2.2.1,(ticket203).2.2.2.1,(ticket203).2.2.2.2,allowance] at h0
  norm_num at h0
  have h1 := h 229 (ticket229).1
  rw [fee,dots,(ticket229).2.1,(ticket229).2.2.1,(ticket229).2.2.2.1,(ticket229).2.2.2.2,allowance] at h1
  norm_num at h1
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0,h1]
theorem block7 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₁=b)(bound:(7090 : ℝ)*a + (-22610 : ℝ)*b + (7090 : ℝ)*c + (45351 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 205 (ticket205).1
  rw [fee,dots,(ticket205).2.1,(ticket205).2.2.1,(ticket205).2.2.2.1,(ticket205).2.2.2.2,allowance] at h0
  norm_num at h0
  have h1 := h 229 (ticket229).1
  rw [fee,dots,(ticket229).2.1,(ticket229).2.2.1,(ticket229).2.2.2.1,(ticket229).2.2.2.2,allowance] at h1
  norm_num at h1
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0,h1]
theorem block8 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₂=0)(bound:(-3880 : ℝ)*a + (6020 : ℝ)*b + (-3880 : ℝ)*c + (36783 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 230 (ticket230).1
  rw [fee,dots,(ticket230).2.1,(ticket230).2.2.1,(ticket230).2.2.2.1,(ticket230).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block9 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₂=0)(bound:(-2810 : ℝ)*a + (-2810 : ℝ)*b + (-2810 : ℝ)*c + (64161 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 229 (ticket229).1
  rw [fee,dots,(ticket229).2.1,(ticket229).2.2.1,(ticket229).2.2.2.1,(ticket229).2.2.2.2,allowance] at h0
  norm_num at h0
  have h1 := h 230 (ticket230).1
  rw [fee,dots,(ticket230).2.1,(ticket230).2.2.1,(ticket230).2.2.2.1,(ticket230).2.2.2.2,allowance] at h1
  norm_num at h1
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0,h1]
theorem block10 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₂=c)(bound:(1505 : ℝ)*a + (1505 : ℝ)*b + (-3445 : ℝ)*c + (2043 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 91 (ticket91).1
  rw [fee,dots,(ticket91).2.1,(ticket91).2.2.1,(ticket91).2.2.2.1,(ticket91).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block11 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₂=c)(bound:(2720 : ℝ)*a + (2720 : ℝ)*b + (-7180 : ℝ)*c + (24243 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 203 (ticket203).1
  rw [fee,dots,(ticket203).2.1,(ticket203).2.2.1,(ticket203).2.2.2.1,(ticket203).2.2.2.2,allowance] at h0
  norm_num at h0
  have h1 := h 214 (ticket214).1
  rw [fee,dots,(ticket214).2.1,(ticket214).2.2.1,(ticket214).2.2.2.1,(ticket214).2.2.2.2,allowance] at h1
  norm_num at h1
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0,h1]
theorem block12 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-19/20:ℝ)*B)(fc:h₂=c)(bound:(7090 : ℝ)*a + (7090 : ℝ)*b + (-22610 : ℝ)*c + (45351 : ℝ)*B≤0):
    ∃n:ℕ,size n=5 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(5:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 203 (ticket203).1
  rw [fee,dots,(ticket203).2.1,(ticket203).2.2.1,(ticket203).2.2.2.1,(ticket203).2.2.2.2,allowance] at h0
  norm_num at h0
  have h1 := h 211 (ticket211).1
  rw [fee,dots,(ticket211).2.1,(ticket211).2.2.1,(ticket211).2.2.2.1,(ticket211).2.2.2.2,allowance] at h1
  norm_num at h1
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0,h1]
theorem block13 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-97/50:ℝ)*B)(fc:h₀=0)(bound:(-11720 : ℝ)*a + (-11720 : ℝ)*b + (27880 : ℝ)*c + (129303 : ℝ)*B≤0):
    ∃n:ℕ,size n=6 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(6:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 237 (ticket237).1
  rw [fee,dots,(ticket237).2.1,(ticket237).2.2.1,(ticket237).2.2.2.1,(ticket237).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block14 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-97/50:ℝ)*B)(fc:h₀=0)(bound:(-1820 : ℝ)*a + (-1820 : ℝ)*b + (-1820 : ℝ)*c + (90891 : ℝ)*B≤0):
    ∃n:ℕ,size n=6 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(6:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 221 (ticket221).1
  rw [fee,dots,(ticket221).2.1,(ticket221).2.2.1,(ticket221).2.2.2.1,(ticket221).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block15 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-97/50:ℝ)*B)(fc:h₀=a)(bound:(-31520 : ℝ)*a + (8080 : ℝ)*b + (8080 : ℝ)*c + (52479 : ℝ)*B≤0):
    ∃n:ℕ,size n=6 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(6:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 246 (ticket246).1
  rw [fee,dots,(ticket246).2.1,(ticket246).2.2.1,(ticket246).2.2.2.1,(ticket246).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block16 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-97/50:ℝ)*B)(fc:h₁=0)(bound:(-11720 : ℝ)*a + (-11720 : ℝ)*b + (27880 : ℝ)*c + (129303 : ℝ)*B≤0):
    ∃n:ℕ,size n=6 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(6:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 246 (ticket246).1
  rw [fee,dots,(ticket246).2.1,(ticket246).2.2.1,(ticket246).2.2.2.1,(ticket246).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block17 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-97/50:ℝ)*B)(fc:h₁=0)(bound:(-1820 : ℝ)*a + (-1820 : ℝ)*b + (-1820 : ℝ)*c + (90891 : ℝ)*B≤0):
    ∃n:ℕ,size n=6 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(6:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 215 (ticket215).1
  rw [fee,dots,(ticket215).2.1,(ticket215).2.2.1,(ticket215).2.2.2.1,(ticket215).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block18 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-97/50:ℝ)*B)(fc:h₁=b)(bound:(8080 : ℝ)*a + (-31520 : ℝ)*b + (8080 : ℝ)*c + (52479 : ℝ)*B≤0):
    ∃n:ℕ,size n=6 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(6:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 237 (ticket237).1
  rw [fee,dots,(ticket237).2.1,(ticket237).2.2.1,(ticket237).2.2.2.1,(ticket237).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block19 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-97/50:ℝ)*B)(fc:h₂=0)(bound:(-1820 : ℝ)*a + (-1820 : ℝ)*b + (-1820 : ℝ)*c + (90891 : ℝ)*B≤0):
    ∃n:ℕ,size n=6 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(6:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 238 (ticket238).1
  rw [fee,dots,(ticket238).2.1,(ticket238).2.2.1,(ticket238).2.2.2.1,(ticket238).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
theorem block20 (a b c B h₀ h₁ h₂:ℝ)(a0:0≤ h₀)(a1:h₀≤ a)(b0:0≤ h₁)(b1:h₁≤ b)(c0:0≤ h₂)(c1:h₂≤ c)
    (sz:h₀+h₁+h₂=(a+b+c)/2+(-97/50:ℝ)*B)(fc:h₂=c)(bound:(8080 : ℝ)*a + (8080 : ℝ)*b + (-31520 : ℝ)*c + (52479 : ℝ)*B≤0):
    ∃n:ℕ,size n=6 ∧ fee n (99/100) B h₀ h₁ h₂≤ allowance (99/100) (4-(6:ℝ)*(99/100)) (a+b+c) B := by
  by_contra! h
  have h0 := h 219 (ticket219).1
  rw [fee,dots,(ticket219).2.1,(ticket219).2.2.1,(ticket219).2.2.2.1,(ticket219).2.2.2.2,allowance] at h0
  norm_num at h0
  linarith only[a0,a1,b0,b1,c0,c1,sz,fc,bound,h0]
end
end VegaHybridObstructionsJan2

namespace VegaHybridEightNineV2Exception10Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![448,160,160],![576,288,288]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (448 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 576 at A0
  have A1 := box 1
  change (160 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 288 at A1
  have A2 := box 2
  change (160 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 288 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception10Jan2

namespace VegaHybridEightNineV2Exception180Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![440,296,16],![576,432,152]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (440 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 576 at A0
  have A1 := box 1
  change (296 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 432 at A1
  have A2 := box 2
  change (16 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 152 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception180Jan2

namespace VegaHybridEightNineV2Exception1448Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![440,296,160],![504,360,224]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (440 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 504 at A0
  have A1 := box 1
  change (296 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 360 at A1
  have A2 := box 2
  change (160 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 224 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception1448Jan2

namespace VegaHybridEightNineV2Exception2899Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![468,288,224],![504,360,288]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (468 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 504 at A0
  have A1 := box 1
  change (288 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 360 at A1
  have A2 := box 2
  change (224 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 288 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception2899Jan2

namespace VegaHybridEightNineV2Exception2901Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![468,360,152],![504,432,220]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (468 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 504 at A0
  have A1 := box 1
  change (360 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 432 at A1
  have A2 := box 2
  change (152 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 220 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception2901Jan2

namespace VegaHybridEightNineV2Exception363Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![504,288,152],![576,432,288]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (504 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 576 at A0
  have A1 := box 1
  change (288 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 432 at A1
  have A2 := box 2
  change (152 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 288 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception363Jan2

namespace VegaHybridEightNineV2Exception728Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![440,440,16],![504,504,80]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (440 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 504 at A0
  have A1 := box 1
  change (440 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 504 at A1
  have A2 := box 2
  change (16 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 80 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception728Jan2

namespace VegaHybridEightNineV2Exception1458Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![432,432,88],![468,468,144]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (432 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 468 at A0
  have A1 := box 1
  change (432 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 468 at A1
  have A2 := box 2
  change (88 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 144 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception1458Jan2

namespace VegaHybridEightNineV2Exception1459Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![468,432,80],![504,504,144]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (468 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 504 at A0
  have A1 := box 1
  change (432 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 504 at A1
  have A2 := box 2
  change (80 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 144 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception1459Jan2

namespace VegaHybridEightNineV2Exception365Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![504,432,0],![576,576,144]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (504 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 576 at A0
  have A1 := box 1
  change (432 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 576 at A1
  have A2 := box 2
  change ((0:ℕ):ℝ) ≤ 1280*c ∧ 1280*c ≤ 144 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception365Jan2

namespace VegaHybridEightNineV2Exception370Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![360,332,332],![360,332,332]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (360 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 360 at A0
  have A1 := box 1
  change (332 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 332 at A1
  have A2 := box 2
  change (332 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 332 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block10 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception370Jan2

namespace VegaHybridEightNineV2Exception371Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![332,332,304],![360,360,360]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (332 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 360 at A0
  have A1 := box 1
  change (332 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 360 at A1
  have A2 := box 2
  change (304 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 360 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception371Jan2

namespace VegaHybridEightNineV2Exception744Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![376,304,304],![396,324,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (376 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 396 at A0
  have A1 := box 1
  change (304 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 324 at A1
  have A2 := box 2
  change (304 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block7 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception744Jan2

namespace VegaHybridEightNineV2Exception1491Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![360,324,324],![396,360,360]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (360 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 396 at A0
  have A1 := box 1
  change (324 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 360 at A1
  have A2 := box 2
  change (324 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 360 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block7 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception1491Jan2

namespace VegaHybridEightNineV2Exception1495Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![396,324,324],![432,360,360]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (396 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 432 at A0
  have A1 := box 1
  change (324 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 360 at A1
  have A2 := box 2
  change (324 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 360 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block7 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception1495Jan2

namespace VegaHybridEightNineV2Exception5985Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![360,360,306],![378,378,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (360 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 378 at A0
  have A1 := box 1
  change (360 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 378 at A1
  have A2 := box 2
  change (306 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception5985Jan2

namespace VegaHybridEightNineV2Exception11973Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![378,360,306],![396,378,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (378 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 396 at A0
  have A1 := box 1
  change (360 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 378 at A1
  have A2 := box 2
  change (306 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception11973Jan2

namespace VegaHybridEightNineV2Exception11975Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![378,378,306],![396,396,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (378 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 396 at A0
  have A1 := box 1
  change (378 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 396 at A1
  have A2 := box 2
  change (306 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block0 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block3 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception11975Jan2

namespace VegaHybridEightNineV2Exception1497Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![360,360,324],![396,396,360]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (360 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 396 at A0
  have A1 := box 1
  change (360 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 396 at A1
  have A2 := box 2
  change (324 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 360 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception1497Jan2

namespace VegaHybridEightNineV2Exception23971Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![396,378,306],![414,396,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (396 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 414 at A0
  have A1 := box 1
  change (378 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 396 at A1
  have A2 := box 2
  change (306 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block0 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block3 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception23971Jan2

namespace VegaHybridEightNineV2Exception23975Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![414,378,306],![432,396,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (414 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 432 at A0
  have A1 := box 1
  change (378 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 396 at A1
  have A2 := box 2
  change (306 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block0 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block3 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception23975Jan2

namespace VegaHybridEightNineV2Exception2997Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![396,360,324],![432,396,360]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (396 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 432 at A0
  have A1 := box 1
  change (360 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 396 at A1
  have A2 := box 2
  change (324 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 360 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block0 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block3 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception2997Jan2

namespace VegaHybridEightNineV2Exception11993Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![396,396,306],![414,414,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (396 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 414 at A0
  have A1 := box 1
  change (396 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 414 at A1
  have A2 := box 2
  change (306 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block0 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block3 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block5 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception11993Jan2

namespace VegaHybridEightNineV2Exception47977Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![423,396,288],![432,414,306]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (423 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 432 at A0
  have A1 := box 1
  change (396 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 414 at A1
  have A2 := box 2
  change (288 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 306 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception47977Jan2

namespace VegaHybridEightNineV2Exception23989Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![414,396,306],![432,414,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (414 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 432 at A0
  have A1 := box 1
  change (396 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 414 at A1
  have A2 := box 2
  change (306 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception23989Jan2

namespace VegaHybridEightNineV2Exception11995Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![414,414,288],![432,432,324]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (414 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 432 at A0
  have A1 := box 1
  change (414 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 432 at A1
  have A2 := box 2
  change (288 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 324 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception11995Jan2

namespace VegaHybridEightNineV2Exception2999Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![396,396,324],![432,432,360]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (396 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 432 at A0
  have A1 := box 1
  change (396 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 432 at A1
  have A2 := box 2
  change (324 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 360 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception2999Jan2

namespace VegaHybridEightNineV2Exception375Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![360,360,360],![432,432,432]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (360 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 432 at A0
  have A1 := box 1
  change (360 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 432 at A1
  have A2 := box 2
  change (360 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 432 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block6 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block11 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridEightNineV2Exception375Jan2

namespace VegaHybridEightNineV2Exception95Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![504,288,288],![576,360,360]⟩
private noncomputable def cert : Exception 1280 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (504 : ℝ) ≤ 1280*a ∧ 1280*a ≤ 576 at A0
  have A1 := box 1
  change (288 : ℝ) ≤ 1280*b ∧ 1280*b ≤ 360 at A1
  have A2 := box 2
  change (288 : ℝ) ≤ 1280*c ∧ 1280*c ≤ 360 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridEightNineV2Exception95Jan2

namespace VegaHybridEightNineV2Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2
set_option maxRecDepth 10000 in
private noncomputable def tree : Plan 1280 := (.fork 0 576 ⟨![0,0,0],![1152,1152,1152]⟩ (.fork 0 288 ⟨![0,0,0],![576,576,576]⟩ .dead (.fork 1 288 ⟨![288,0,0],![576,576,576]⟩ (.extra VegaHybridEightNineV2Exception10Jan2.cert) (.fork 2 288 ⟨![288,288,0],![576,576,576]⟩ (.fork 0 432 ⟨![288,288,0],![576,576,288]⟩ (.fork 0 368 ⟨![304,304,160],![432,432,288]⟩ (.atom VegaHybridEightNineV2Tile88Jan2.tile) (.fork 1 368 ⟨![368,304,160],![432,432,288]⟩ (.fork 0 400 ⟨![368,304,224],![432,368,288]⟩ (.atom VegaHybridEightNineV2Tile356Jan2.tile) (.atom VegaHybridEightNineV2Tile357Jan2.tile)) (.fork 2 224 ⟨![368,368,160],![432,432,288]⟩ (.fork 0 400 ⟨![368,368,160],![432,432,224]⟩ (.atom VegaHybridEightNineV2Tile716Jan2.tile) (.atom VegaHybridEightNineV2Tile717Jan2.tile)) (.fork 0 400 ⟨![368,368,224],![432,432,288]⟩ (.fork 2 256 ⟨![368,368,224],![400,400,288]⟩ (.atom VegaHybridEightNineV2Tile1436Jan2.tile) (.fork 0 384 ⟨![368,368,256],![400,400,288]⟩ (.atom VegaHybridEightNineV2Tile2874Jan2.tile) (.atom VegaHybridEightNineV2Tile2875Jan2.tile))) (.fork 1 400 ⟨![400,368,224],![432,432,288]⟩ (.fork 2 256 ⟨![400,368,224],![432,400,288]⟩ (.atom VegaHybridEightNineV2Tile2876Jan2.tile) (.atom VegaHybridEightNineV2Tile2877Jan2.tile)) (.fork 2 256 ⟨![400,400,224],![432,432,288]⟩ (.atom VegaHybridEightNineV2Tile2878Jan2.tile) (.fork 0 416 ⟨![400,400,256],![432,432,288]⟩ (.atom VegaHybridEightNineV2Tile5758Jan2.tile) (.atom VegaHybridEightNineV2Tile5759Jan2.tile)))))))) (.fork 1 432 ⟨![432,288,0],![576,576,288]⟩ (.fork 2 152 ⟨![432,288,16],![576,432,288]⟩ (.extra VegaHybridEightNineV2Exception180Jan2.cert) (.fork 0 504 ⟨![432,288,152],![576,432,288]⟩ (.fork 1 360 ⟨![432,288,152],![504,432,288]⟩ (.fork 2 224 ⟨![432,288,160],![504,360,288]⟩ (.extra VegaHybridEightNineV2Exception1448Jan2.cert) (.fork 0 468 ⟨![432,288,224],![504,360,288]⟩ (.atom VegaHybridEightNineV2Tile2898Jan2.tile) (.extra VegaHybridEightNineV2Exception2899Jan2.cert))) (.fork 2 220 ⟨![432,360,152],![504,432,288]⟩ (.fork 0 468 ⟨![432,360,152],![504,432,220]⟩ (.atom VegaHybridEightNineV2Tile2900Jan2.tile) (.extra VegaHybridEightNineV2Exception2901Jan2.cert)) (.atom VegaHybridEightNineV2Tile1451Jan2.tile))) (.extra VegaHybridEightNineV2Exception363Jan2.cert))) (.fork 2 144 ⟨![432,432,0],![576,576,288]⟩ (.fork 0 504 ⟨![432,432,0],![576,576,144]⟩ (.fork 2 80 ⟨![432,432,16],![504,504,144]⟩ (.extra VegaHybridEightNineV2Exception728Jan2.cert) (.fork 0 468 ⟨![432,432,80],![504,504,144]⟩ (.extra VegaHybridEightNineV2Exception1458Jan2.cert) (.extra VegaHybridEightNineV2Exception1459Jan2.cert))) (.extra VegaHybridEightNineV2Exception365Jan2.cert)) (.atom VegaHybridEightNineV2Tile183Jan2.tile)))) (.fork 0 432 ⟨![288,288,288],![576,576,576]⟩ (.fork 0 360 ⟨![288,288,288],![432,432,432]⟩ (.fork 0 332 ⟨![304,304,304],![360,360,360]⟩ .dead (.fork 1 332 ⟨![332,304,304],![360,360,360]⟩ (.extra VegaHybridEightNineV2Exception370Jan2.cert) (.extra VegaHybridEightNineV2Exception371Jan2.cert))) (.fork 1 360 ⟨![360,288,288],![432,432,432]⟩ (.fork 0 396 ⟨![360,288,288],![432,360,360]⟩ (.fork 1 324 ⟨![360,288,288],![396,360,360]⟩ (.extra VegaHybridEightNineV2Exception744Jan2.cert) (.fork 2 324 ⟨![360,324,288],![396,360,360]⟩ (.fork 0 378 ⟨![360,324,288],![396,360,324]⟩ (.atom VegaHybridEightNineV2Tile2980Jan2.tile) (.atom VegaHybridEightNineV2Tile2981Jan2.tile)) (.extra VegaHybridEightNineV2Exception1491Jan2.cert))) (.fork 1 324 ⟨![396,288,288],![432,360,360]⟩ (.atom VegaHybridEightNineV2Tile746Jan2.tile) (.fork 2 324 ⟨![396,324,288],![432,360,360]⟩ (.fork 0 414 ⟨![396,324,288],![432,360,324]⟩ (.atom VegaHybridEightNineV2Tile2988Jan2.tile) (.atom VegaHybridEightNineV2Tile2989Jan2.tile)) (.extra VegaHybridEightNineV2Exception1495Jan2.cert)))) (.fork 2 360 ⟨![360,360,288],![432,432,432]⟩ (.fork 0 396 ⟨![360,360,288],![432,432,360]⟩ (.fork 2 324 ⟨![360,360,288],![396,396,360]⟩ (.fork 0 378 ⟨![360,360,288],![396,396,324]⟩ (.fork 2 306 ⟨![360,360,288],![378,378,324]⟩ (.atom VegaHybridEightNineV2Tile5984Jan2.tile) (.extra VegaHybridEightNineV2Exception5985Jan2.cert)) (.fork 1 378 ⟨![378,360,288],![396,396,324]⟩ (.fork 2 306 ⟨![378,360,288],![396,378,324]⟩ (.atom VegaHybridEightNineV2Tile11972Jan2.tile) (.extra VegaHybridEightNineV2Exception11973Jan2.cert)) (.fork 2 306 ⟨![378,378,288],![396,396,324]⟩ (.fork 0 387 ⟨![378,378,288],![396,396,306]⟩ (.atom VegaHybridEightNineV2Tile23948Jan2.tile) (.atom VegaHybridEightNineV2Tile23949Jan2.tile)) (.extra VegaHybridEightNineV2Exception11975Jan2.cert)))) (.extra VegaHybridEightNineV2Exception1497Jan2.cert)) (.fork 1 396 ⟨![396,360,288],![432,432,360]⟩ (.fork 2 324 ⟨![396,360,288],![432,396,360]⟩ (.fork 0 414 ⟨![396,360,288],![432,396,324]⟩ (.fork 1 378 ⟨![396,360,288],![414,396,324]⟩ (.atom VegaHybridEightNineV2Tile11984Jan2.tile) (.fork 2 306 ⟨![396,378,288],![414,396,324]⟩ (.atom VegaHybridEightNineV2Tile23970Jan2.tile) (.extra VegaHybridEightNineV2Exception23971Jan2.cert))) (.fork 1 378 ⟨![414,360,288],![432,396,324]⟩ (.atom VegaHybridEightNineV2Tile11986Jan2.tile) (.fork 2 306 ⟨![414,378,288],![432,396,324]⟩ (.atom VegaHybridEightNineV2Tile23974Jan2.tile) (.extra VegaHybridEightNineV2Exception23975Jan2.cert)))) (.extra VegaHybridEightNineV2Exception2997Jan2.cert)) (.fork 2 324 ⟨![396,396,288],![432,432,360]⟩ (.fork 0 414 ⟨![396,396,288],![432,432,324]⟩ (.fork 2 306 ⟨![396,396,288],![414,414,324]⟩ (.fork 0 405 ⟨![396,396,288],![414,414,306]⟩ (.atom VegaHybridEightNineV2Tile23984Jan2.tile) (.atom VegaHybridEightNineV2Tile23985Jan2.tile)) (.extra VegaHybridEightNineV2Exception11993Jan2.cert)) (.fork 1 414 ⟨![414,396,288],![432,432,324]⟩ (.fork 2 306 ⟨![414,396,288],![432,414,324]⟩ (.fork 0 423 ⟨![414,396,288],![432,414,306]⟩ (.atom VegaHybridEightNineV2Tile47976Jan2.tile) (.extra VegaHybridEightNineV2Exception47977Jan2.cert)) (.extra VegaHybridEightNineV2Exception23989Jan2.cert)) (.extra VegaHybridEightNineV2Exception11995Jan2.cert))) (.extra VegaHybridEightNineV2Exception2999Jan2.cert)))) (.extra VegaHybridEightNineV2Exception375Jan2.cert)))) (.fork 0 504 ⟨![432,288,288],![576,432,432]⟩ (.fork 1 360 ⟨![432,288,288],![504,432,432]⟩ (.fork 0 468 ⟨![432,288,288],![504,360,360]⟩ (.fork 1 324 ⟨![432,288,288],![468,360,360]⟩ (.atom VegaHybridEightNineV2Tile752Jan2.tile) (.atom VegaHybridEightNineV2Tile753Jan2.tile)) (.atom VegaHybridEightNineV2Tile377Jan2.tile)) (.atom VegaHybridEightNineV2Tile189Jan2.tile)) (.extra VegaHybridEightNineV2Exception95Jan2.cert)))))) (.atom VegaHybridEightNineV2Tile3Jan2.tile))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem complete : tree.ok 1280 1024 1152 99 100 (root 1152)=true := by decide +kernel
theorem all (a b c t:ℝ)(hba:b≤ a)(hcb:c≤ b)(hc:0≤ c)(bal:8*t+99/100*(a+b+c)=99/100)(lo:(4/5:ℝ)≤ a+b+c)(hi:a+b+c≤(9/10:ℝ)):route a b c t:=by
 apply finish 1280 1024 1152 99 100 (by decide) (by decide) (by decide) tree complete a b c t hba hcb hc
 · norm_num;linarith only[lo]
 · norm_num;linarith only[hi]
 · norm_num;linarith only[bal]
end VegaHybridEightNineV2Jan2

namespace VegaHybridNineNineteenV2Tile717Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨32000,128,![11000,10600,6000],297⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 64) (upper pg 0 64) := (VegaHybridChunkJan2.split 1 64 (by decide +kernel) (VegaHybridChunkJan2.split 2 64 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 32 (.fork 2 32 (.leaf 32000 15757 5) (.fork 1 16 (.fork 2 48 (.leaf 32000 15755 5) (.fork 1 8 (.fork 2 56 (.leaf 64000 15755 5) (.leaf 64000 596 14)) (.fork 2 56 (.leaf 64000 15753 5) (.fork 1 12 (.leaf 128000 596 14) (.leaf 128000 16214 5))))) (.fork 2 48 (.leaf 32000 15753 5) (.fork 1 24 (.fork 2 56 (.leaf 64000 15753 5) (.fork 1 20 (.leaf 128000 16214 5) (.fork 2 60 (.leaf 128000 15785 1) (.leaf 128000 16214 3)))) (.fork 2 56 (.leaf 64000 15753 5) (.fork 1 28 (.fork 2 60 (.leaf 128000 15785 1) (.leaf 128000 16214 5)) (.fork 2 60 (.leaf 128000 15785 1) (.fork 1 30 (.leaf 256000 16214 3) (.leaf 256000 16214 3))))))))) (.fork 2 32 (.leaf 32000 15757 5) (.fork 1 48 (.fork 2 48 (.leaf 32000 15753 5) (.fork 1 40 (.fork 2 56 (.leaf 64000 15753 5) (.fork 1 36 (.fork 2 60 (.leaf 128000 15785 1) (.fork 1 34 (.leaf 256000 15190 5) (.fork 2 62 (.fork 1 35 (.leaf 512000 16214 3) (.leaf 512000 16214 3)) (.leaf 256000 16214 3)))) (.fork 2 60 (.leaf 128000 15785 1) (.fork 1 38 (.fork 2 62 (.fork 1 37 (.leaf 512000 15190 3) (.fork 2 61 (.leaf 512000 15785 1) (.leaf 512000 16214 3))) (.fork 1 37 (.leaf 512000 16214 3) (.leaf 512000 16214 3))) (.leaf 256000 15755 5))))) (.leaf 64000 15753 1))) (.leaf 32000 15753 1)))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 32 (.fork 2 96 (.fork 1 16 (.leaf 32000 596 14) (.fork 2 80 (.fork 1 24 (.leaf 64000 16214 5) (.fork 2 72 (.fork 1 28 (.leaf 128000 13142 5) (.leaf 128000 16214 3)) (.leaf 64000 13142 5))) (.leaf 32000 16214 5))) (.leaf 32000 596 14)) (.fork 2 96 (.fork 1 48 (.fork 2 80 (.fork 1 40 (.fork 2 72 (.fork 1 36 (.fork 2 68 (.fork 1 34 (.leaf 256000 16214 3) (.leaf 256000 16214 3)) (.leaf 128000 16214 3)) (.fork 2 68 (.fork 1 38 (.leaf 256000 16214 3) (.leaf 256000 15755 5)) (.leaf 128000 16214 3))) (.fork 1 36 (.leaf 128000 8150 13) (.leaf 128000 8150 13))) (.leaf 64000 15753 1)) (.fork 1 40 (.leaf 64000 8150 13) (.leaf 64000 15753 1))) (.leaf 32000 15753 1)) (.fork 1 48 (.leaf 32000 14326 11) (.leaf 32000 15753 1)))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.leaf 32000 15757 1) (by decide +kernel)))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 64 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile717Jan2

namespace VegaHybridNineNineteenV2Tile1448Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨1024000,16,![369600,280800,215200],9207⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 1024000 7561 5) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.fork 2 10 (.leaf 1024000 8105 13) (.fork 1 1 (.leaf 1024000 596 14) (.fork 2 11 (.leaf 1024000 15787 2) (.leaf 1024000 596 14)))) (.leaf 1024000 7595 13)) (.fork 1 2 (.leaf 1024000 596 14) (.fork 2 14 (.fork 1 3 (.leaf 1024000 7158 10) (.fork 2 13 (.leaf 1024000 15755 5) (.leaf 1024000 7030 0))) (.leaf 1024000 596 14)))) (.fork 2 12 (.leaf 1024000 15755 5) (.fork 1 6 (.fork 2 14 (.leaf 1024000 15755 5) (.fork 1 5 (.leaf 1024000 7126 13) (.leaf 1024000 7595 13))) (.leaf 1024000 6539 2))))) (.leaf 1024000 6541 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile1448Jan2

namespace VegaHybridNineNineteenV2Tile11603Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨12800,512,![4560,4320,2260],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 256) (upper pg 0 256) := (VegaHybridChunkJan2.split 1 256 (by decide +kernel) (VegaHybridChunkJan2.split 2 256 (by decide +kernel) (VegaHybridChunkJan2.split 1 128 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 2 128 (.leaf 12800 13705 5) (.fork 1 64 (.fork 2 192 (.leaf 25600 13705 5) (.fork 1 32 (.fork 2 224 (.leaf 51200 7595 13) (.leaf 51200 596 14)) (.fork 2 224 (.leaf 51200 7593 13) (.fork 1 48 (.fork 2 240 (.leaf 102400 15785 1) (.leaf 102400 596 14)) (.fork 2 240 (.leaf 102400 15785 1) (.leaf 102400 16214 5)))))) (.fork 2 192 (.leaf 25600 13705 5) (.fork 1 96 (.fork 2 224 (.leaf 51200 7593 13) (.fork 1 80 (.fork 2 240 (.leaf 102400 15785 1) (.fork 1 72 (.leaf 102400 16214 3) (.leaf 102400 16214 5))) (.fork 2 240 (.leaf 102400 15785 1) (.fork 1 88 (.leaf 102400 16214 5) (.leaf 102400 16214 5))))) (.fork 2 224 (.leaf 51200 7593 13) (.fork 1 112 (.fork 2 240 (.leaf 102400 15785 1) (.fork 1 104 (.fork 2 248 (.leaf 204800 15785 1) (.leaf 204800 16214 5)) (.fork 2 248 (.leaf 204800 15785 1) (.fork 1 108 (.leaf 204800 16214 3) (.leaf 204800 16214 3))))) (.fork 2 240 (.leaf 102400 15785 1) (.fork 1 120 (.fork 2 248 (.leaf 204800 15785 1) (.fork 1 116 (.leaf 204800 16214 5) (.leaf 204800 16214 5))) (.fork 2 248 (.leaf 204800 15785 1) (.fork 1 124 (.fork 2 252 (.leaf 409600 15785 1) (.leaf 409600 16214 5)) (.fork 2 252 (.leaf 409600 15785 1) (.fork 1 126 (.leaf 409600 16214 3) (.leaf 409600 16214 3))))))))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 2 128 (.leaf 12800 13705 5) (.fork 1 192 (.fork 2 192 (.leaf 25600 13705 5) (.fork 1 160 (.fork 2 224 (.leaf 51200 7593 13) (.fork 1 144 (.fork 2 240 (.leaf 102400 15785 1) (.fork 1 136 (.fork 2 248 (.leaf 204800 15785 1) (.fork 1 132 (.fork 2 252 (.leaf 409600 15785 1) (.fork 1 130 (.leaf 409600 16214 3) (.leaf 409600 16214 5))) (.fork 2 252 (.leaf 409600 15785 1) (.fork 1 134 (.fork 2 254 (.fork 1 133 (.leaf 819200 16214 3) (.leaf 819200 16214 3)) (.leaf 819200 16214 3)) (.fork 2 254 (.fork 1 135 (.leaf 819200 16214 3) (.leaf 819200 15190 3)) (.leaf 819200 15190 3)))))) (.leaf 102400 15755 5))) (.leaf 51200 15755 2))) (.leaf 25600 6539 13))) (.leaf 12800 15753 1))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 1 128 (.fork 2 384 (.fork 1 64 (.fork 2 320 (.fork 1 32 (.leaf 25600 596 14) (.leaf 25600 16214 5)) (.leaf 25600 596 14)) (.fork 2 320 (.fork 1 96 (.fork 2 288 (.fork 1 80 (.leaf 51200 16214 5) (.leaf 51200 16214 5)) (.leaf 51200 16214 5)) (.fork 2 288 (.fork 1 112 (.fork 2 272 (.fork 1 104 (.leaf 102400 16214 3) (.leaf 102400 16214 3)) (.leaf 102400 16214 3)) (.fork 2 272 (.fork 1 120 (.leaf 102400 16214 5) (.fork 2 264 (.fork 1 124 (.leaf 204800 16214 3) (.leaf 204800 16214 3)) (.leaf 204800 16214 3))) (.fork 1 120 (.leaf 102400 13142 5) (.leaf 102400 16214 3)))) (.fork 1 112 (.leaf 51200 13142 5) (.leaf 51200 16214 3)))) (.fork 1 96 (.leaf 25600 596 14) (.leaf 25600 13142 5)))) (.leaf 12800 596 14)) (.fork 2 384 (.fork 1 192 (.fork 2 320 (.fork 1 160 (.fork 2 288 (.fork 1 144 (.fork 2 272 (.fork 1 136 (.fork 2 264 (.fork 1 132 (.leaf 204800 16214 5) (.fork 2 260 (.fork 1 134 (.leaf 409600 16214 3) (.leaf 409600 16214 3)) (.leaf 409600 16214 3))) (.fork 1 132 (.leaf 204800 16214 3) (.leaf 204800 16214 3))) (.leaf 102400 15755 5)) (.fork 1 136 (.leaf 102400 16214 3) (.leaf 102400 15755 5))) (.leaf 51200 15755 2)) (.fork 1 144 (.leaf 51200 16214 5) (.leaf 51200 15755 2))) (.leaf 25600 6539 13)) (.fork 1 160 (.fork 2 352 (.fork 1 144 (.leaf 51200 6998 5) (.leaf 51200 13142 5)) (.leaf 51200 13142 5)) (.leaf 25600 6539 13))) (.leaf 12800 15753 1)) (.fork 1 192 (.fork 2 448 (.fork 1 160 (.leaf 25600 886 12) (.leaf 25600 6539 13)) (.leaf 25600 7126 0)) (.leaf 12800 15753 1)))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.leaf 12800 15757 1) (by decide +kernel)))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 256 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile11603Jan2

namespace VegaHybridNineNineteenV2Tile11608Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨128000,512,![45600,38600,25000],1089⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 256) (upper pg 0 256) := (VegaHybridChunkJan2.split 1 256 (by decide +kernel) (VegaHybridChunkJan2.split 2 256 (by decide +kernel) (VegaHybridChunkJan2.packProof (.leaf 128000 7597 13) (by decide +kernel)) (VegaHybridChunkJan2.split 1 128 (by decide +kernel) (VegaHybridChunkJan2.split 2 384 (by decide +kernel) (VegaHybridChunkJan2.split 1 64 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 2 320 (.fork 1 32 (.fork 2 288 (.leaf 256000 15785 2) (.leaf 256000 596 14)) (.fork 2 288 (.leaf 256000 15755 5) (.fork 1 48 (.leaf 512000 596 14) (.leaf 512000 15190 5)))) (.leaf 128000 596 14)) (by decide +kernel)) (VegaHybridChunkJan2.split 2 320 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 96 (.fork 2 288 (.leaf 256000 15785 1) (.fork 1 80 (.fork 2 304 (.leaf 512000 15785 1) (.leaf 512000 16214 5)) (.fork 2 304 (.leaf 512000 15785 1) (.fork 1 88 (.leaf 1024000 16214 5) (.leaf 1024000 16214 5))))) (.fork 2 288 (.leaf 256000 15785 1) (.fork 1 112 (.fork 2 304 (.leaf 512000 15785 1) (.fork 1 104 (.fork 2 312 (.leaf 1024000 15785 1) (.leaf 1024000 16214 5)) (.fork 2 312 (.leaf 1024000 15785 1) (.fork 1 108 (.leaf 2048000 16214 5) (.leaf 2048000 16214 5))))) (.fork 2 304 (.leaf 512000 15785 1) (.fork 1 120 (.fork 2 312 (.leaf 1024000 15785 1) (.fork 1 116 (.fork 2 316 (.leaf 2048000 15785 1) (.leaf 2048000 16214 5)) (.fork 2 316 (.leaf 2048000 15785 1) (.fork 1 118 (.leaf 4096000 16214 5) (.leaf 4096000 16214 5))))) (.fork 2 312 (.leaf 1024000 15785 1) (.fork 1 124 (.fork 2 316 (.leaf 2048000 15785 1) (.fork 1 122 (.leaf 4096000 15190 5) (.fork 2 318 (.leaf 4096000 15785 1) (.leaf 4096000 15190 5)))) (.fork 2 316 (.leaf 2048000 15785 1) (.fork 1 126 (.fork 2 318 (.leaf 4096000 15785 1) (.fork 1 125 (.leaf 8192000 16214 5) (.leaf 8192000 15190 5))) (.leaf 4096000 15755 5)))))))))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 96 (.fork 2 352 (.fork 1 80 (.leaf 512000 13142 5) (.leaf 512000 16214 5)) (.leaf 256000 6998 5)) (.fork 2 352 (.fork 1 112 (.fork 2 336 (.fork 1 104 (.leaf 1024000 16214 5) (.leaf 1024000 16214 5)) (.leaf 512000 13142 5)) (.fork 2 336 (.fork 1 120 (.fork 2 328 (.fork 1 116 (.leaf 2048000 16214 5) (.leaf 2048000 16214 5)) (.leaf 1024000 16214 5)) (.fork 2 328 (.fork 1 124 (.leaf 2048000 15190 5) (.fork 2 324 (.fork 1 126 (.leaf 4096000 16214 5) (.leaf 4096000 15755 5)) (.leaf 2048000 16214 5))) (.leaf 1024000 15190 5))) (.leaf 512000 15190 5))) (.leaf 256000 15190 5))) (by decide +kernel)))) (VegaHybridChunkJan2.packProof (.fork 1 64 (.leaf 128000 596 14) (.fork 2 448 (.leaf 128000 14326 11) (.leaf 128000 596 14))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.fork 2 384 (.leaf 128000 15755 5) (.fork 1 192 (.fork 2 448 (.leaf 128000 15755 5) (.fork 1 160 (.leaf 256000 2038 12) (.leaf 256000 7030 13))) (.leaf 128000 15753 1))) (by decide +kernel)))) (VegaHybridChunkJan2.packProof (.leaf 128000 15757 1) (by decide +kernel)))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 256 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile11608Jan2

namespace VegaHybridNineNineteenV2Tile46440Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨2048000,8,![729600,673600,400000],17721⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 2 4 (.leaf 2048000 7597 13) (.fork 1 2 (.fork 2 6 (.fork 1 1 (.leaf 2048000 596 14) (.fork 2 5 (.leaf 2048000 15785 1) (.leaf 2048000 16214 5))) (.leaf 2048000 596 14)) (.fork 2 6 (.leaf 2048000 15755 5) (.fork 1 3 (.leaf 2048000 14326 11) (.leaf 2048000 7593 1))))) (.leaf 2048000 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile46440Jan2

namespace VegaHybridNineNineteenV2Tile46441Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨128000,128,![45600,43850,25000],891⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 64) (upper pg 0 64) := (VegaHybridChunkJan2.split 1 64 (by decide +kernel) (VegaHybridChunkJan2.split 2 64 (by decide +kernel) (VegaHybridChunkJan2.packProof (.fork 1 32 (.fork 2 32 (.leaf 256000 15757 5) (.fork 1 16 (.fork 2 48 (.leaf 512000 15755 5) (.fork 1 8 (.leaf 1024000 596 14) (.fork 2 56 (.leaf 1024000 15753 5) (.fork 1 12 (.leaf 2048000 596 14) (.leaf 2048000 13142 5))))) (.fork 2 48 (.leaf 512000 15753 5) (.fork 1 24 (.fork 2 56 (.leaf 1024000 15753 5) (.fork 1 20 (.leaf 2048000 16214 5) (.fork 2 60 (.leaf 2048000 15753 5) (.leaf 2048000 13142 5)))) (.fork 2 56 (.leaf 1024000 15753 5) (.fork 1 28 (.fork 2 60 (.leaf 2048000 15753 5) (.leaf 2048000 16214 5)) (.fork 2 60 (.leaf 2048000 15753 5) (.fork 1 30 (.leaf 4096000 16214 3) (.leaf 4096000 16214 3))))))))) (.fork 2 32 (.leaf 256000 15757 5) (.fork 1 48 (.fork 2 48 (.leaf 512000 15753 5) (.fork 1 40 (.fork 2 56 (.leaf 1024000 15753 5) (.fork 1 36 (.fork 2 60 (.leaf 2048000 15753 5) (.fork 1 34 (.leaf 4096000 16214 3) (.fork 2 62 (.fork 1 35 (.leaf 8192000 16214 3) (.leaf 8192000 16214 3)) (.leaf 4096000 16214 3)))) (.fork 2 60 (.leaf 2048000 15753 5) (.fork 1 38 (.fork 2 62 (.fork 1 37 (.leaf 8192000 16214 3) (.leaf 8192000 15190 3)) (.leaf 4096000 15190 3)) (.leaf 4096000 15755 4))))) (.leaf 1024000 15753 1))) (.leaf 512000 15753 1)))) (by decide +kernel)) (VegaHybridChunkJan2.packProof (.fork 1 32 (.fork 2 96 (.fork 1 16 (.leaf 512000 596 14) (.fork 2 80 (.fork 1 24 (.leaf 1024000 16214 5) (.fork 2 72 (.fork 1 28 (.leaf 2048000 13142 5) (.leaf 2048000 16214 3)) (.leaf 1024000 13142 5))) (.leaf 512000 13142 5))) (.leaf 256000 596 14)) (.fork 2 96 (.fork 1 48 (.fork 2 80 (.fork 1 40 (.fork 2 72 (.fork 1 36 (.leaf 2048000 15190 5) (.fork 2 68 (.fork 1 38 (.leaf 4096000 16214 3) (.leaf 4096000 15755 4)) (.leaf 2048000 16214 3))) (.fork 1 36 (.leaf 2048000 6998 3) (.leaf 2048000 13142 5))) (.leaf 1024000 15753 1)) (.fork 1 40 (.leaf 1024000 6998 5) (.leaf 1024000 15753 1))) (.leaf 512000 15753 1)) (.fork 1 48 (.leaf 512000 8182 13) (.leaf 512000 15753 1)))) (by decide +kernel))) (VegaHybridChunkJan2.packProof (.leaf 128000 15757 1) (by decide +kernel)))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 64 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile46441Jan2

namespace VegaHybridNineNineteenV2Tile23221Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨32000,16,![11875,10525,6250],198⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 64000 7597 4) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.fork 2 10 (.fork 1 1 (.leaf 512000 596 14) (.leaf 512000 15755 5)) (.leaf 256000 596 14)) (.fork 2 10 (.leaf 256000 15785 1) (.fork 1 3 (.leaf 512000 596 14) (.leaf 512000 16214 5)))) (.leaf 128000 596 14)) (.fork 2 12 (.leaf 128000 15755 5) (.fork 1 6 (.fork 2 14 (.leaf 256000 15755 5) (.leaf 256000 7126 3)) (.leaf 256000 7593 1))))) (.leaf 64000 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile23221Jan2

namespace VegaHybridNineNineteenV2Tile2903Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨16000,2,![6175,4825,3125],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 1) (upper pg 0 1) := (VegaHybridChunkJan2.packProof (.leaf 32000 6281 14) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 1 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile2903Jan2

namespace VegaHybridNineNineteenV2Tile2928Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨32000,16,![11550,11550,4100],297⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 1 4 (.fork 2 8 (.fork 1 2 (.fork 2 4 (.leaf 128000 3497 12) (.fork 1 1 (.fork 2 6 (.leaf 256000 8105 13) (.leaf 256000 596 14)) (.leaf 256000 7595 13))) (.leaf 128000 15759 5)) (.fork 1 2 (.fork 2 12 (.fork 1 1 (.leaf 256000 596 14) (.leaf 256000 16246 0)) (.leaf 128000 596 14)) (.fork 2 12 (.leaf 128000 15787 4) (.leaf 128000 16246 0)))) (.leaf 64000 7599 4)) (.leaf 32000 6541 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile2928Jan2

namespace VegaHybridNineNineteenV2Tile5858Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨512000,8,![182400,182400,80800],5049⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 4) (upper pg 0 4) := (VegaHybridChunkJan2.packProof (.fork 1 4 (.fork 1 2 (.fork 2 4 (.leaf 512000 8105 13) (.fork 1 1 (.leaf 512000 596 14) (.fork 2 6 (.leaf 512000 15787 2) (.leaf 512000 596 14)))) (.leaf 512000 7599 13)) (.leaf 512000 6541 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 4 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile5858Jan2

namespace VegaHybridNineNineteenV2Tile5859Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨32000,64,![11875,11400,4900],198⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 32) (upper pg 0 32) := (VegaHybridChunkJan2.packProof (.fork 1 32 (.fork 1 16 (.fork 2 32 (.fork 1 8 (.fork 2 16 (.leaf 64000 7561 5) (.fork 1 4 (.fork 2 24 (.leaf 64000 7595 2) (.leaf 64000 596 14)) (.leaf 64000 15755 5))) (.leaf 64000 15785 1)) (.fork 1 8 (.leaf 64000 596 14) (.fork 2 48 (.fork 1 12 (.fork 2 40 (.fork 1 10 (.leaf 128000 16214 5) (.fork 2 36 (.fork 1 11 (.leaf 256000 13142 5) (.leaf 256000 16214 3)) (.leaf 128000 6998 5))) (.leaf 64000 7030 0)) (.fork 2 40 (.fork 1 14 (.fork 2 36 (.fork 1 13 (.leaf 256000 16214 3) (.leaf 256000 15755 5)) (.leaf 128000 13142 5)) (.leaf 128000 15755 5)) (.leaf 64000 16214 5))) (.fork 1 12 (.leaf 64000 596 14) (.leaf 64000 3958 3))))) (.leaf 64000 15759 4)) (.leaf 64000 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 32 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile5859Jan2

namespace VegaHybridNineNineteenV2Tile1465Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨16000,2,![6175,5700,1900],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 1) (upper pg 0 1) := (VegaHybridChunkJan2.packProof (.leaf 32000 6281 14) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 1 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile1465Jan2

namespace VegaHybridNineNineteenV2Tile11728Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨1024000,16,![364800,364800,182400],8217⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 1 4 (.fork 2 8 (.fork 1 2 (.fork 2 4 (.leaf 1024000 13705 5) (.fork 1 1 (.fork 2 6 (.leaf 1024000 13705 5) (.leaf 1024000 596 14)) (.leaf 1024000 15785 1))) (.leaf 1024000 15785 1)) (.fork 1 2 (.leaf 1024000 596 14) (.fork 2 12 (.fork 1 3 (.leaf 1024000 6998 5) (.leaf 1024000 13142 5)) (.leaf 1024000 596 14)))) (.fork 2 8 (.leaf 1024000 15759 5) (.fork 1 6 (.fork 2 12 (.leaf 1024000 15755 5) (.leaf 1024000 4054 12)) (.leaf 1024000 15753 1)))) (.leaf 1024000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile11728Jan2

namespace VegaHybridNineNineteenV2Tile23458Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨1024000,16,![364800,364800,197600],8217⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 8) (upper pg 0 8) := (VegaHybridChunkJan2.packProof (.fork 1 8 (.fork 2 8 (.leaf 1024000 7597 13) (.fork 1 4 (.fork 2 12 (.fork 1 2 (.leaf 1024000 596 14) (.fork 2 10 (.fork 1 3 (.leaf 1024000 596 14) (.leaf 1024000 6998 3)) (.leaf 1024000 596 14))) (.leaf 1024000 596 14)) (.fork 2 12 (.leaf 1024000 15755 5) (.fork 1 6 (.leaf 1024000 2038 11) (.leaf 1024000 15753 1))))) (.leaf 1024000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 8 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile23458Jan2

namespace VegaHybridNineNineteenV2Tile23459Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨64000,32,![23275,22800,12350],396⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 16) (upper pg 0 16) := (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 2 16 (.fork 1 8 (.fork 2 8 (.leaf 128000 15757 5) (.fork 1 4 (.fork 2 12 (.leaf 256000 15755 5) (.fork 1 2 (.leaf 256000 596 14) (.leaf 256000 15785 1))) (.leaf 128000 15785 1))) (.leaf 128000 15785 1)) (.fork 1 8 (.fork 2 24 (.fork 1 4 (.leaf 128000 596 14) (.fork 2 20 (.fork 1 6 (.leaf 256000 6998 5) (.leaf 256000 16214 3)) (.leaf 256000 596 14))) (.leaf 128000 596 14)) (.fork 2 24 (.fork 1 12 (.fork 2 20 (.fork 1 10 (.fork 2 18 (.fork 1 9 (.leaf 512000 6998 3) (.leaf 512000 7563 13)) (.leaf 512000 13142 5)) (.leaf 256000 15753 1)) (.fork 1 10 (.leaf 256000 3926 3) (.leaf 256000 8150 13))) (.leaf 128000 15753 1)) (.fork 1 12 (.leaf 128000 7030 3) (.leaf 128000 15753 1))))) (.leaf 128000 15757 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 16 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile23459Jan2

namespace VegaHybridNineNineteenV2Tile5865Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨32000,32,![11875,11400,5700],198⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 16) (upper pg 0 16) := (VegaHybridChunkJan2.packProof (.fork 1 16 (.fork 1 8 (.fork 2 16 (.leaf 64000 14249 11) (.fork 1 4 (.leaf 64000 596 14) (.fork 2 24 (.fork 1 6 (.leaf 64000 16214 5) (.fork 2 20 (.fork 1 7 (.leaf 128000 6998 5) (.leaf 128000 13142 5)) (.leaf 64000 3926 5))) (.leaf 64000 596 14)))) (.leaf 64000 15759 4)) (.leaf 64000 7597 1)) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 16 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile5865Jan2

namespace VegaHybridNineNineteenV2Tile1467Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨16000,2,![6175,5700,2850],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 1) (upper pg 0 1) := (VegaHybridChunkJan2.packProof (.leaf 32000 6281 14) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 1 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile1467Jan2

namespace VegaHybridNineNineteenV2Tile3Jan2
open VegaChronGridJan2 VegaChronMaskJan2 VegaChronGridRootJan2 VegaHybridGridJan2 VegaHybridPlanJan2 VegaHybridChunkJan2
private def pg : P := ⟨16000,2,![7600,0,0],99⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private def checked : Certified pg (lower 0 1) (upper pg 0 1) := (VegaHybridChunkJan2.packProof (.leaf 16000 1161 14) (by decide +kernel))
private noncomputable def tile : Tile := ⟨pg, fun a b c t => VegaHybridGridJan2.block pg (by decide) (by decide) 0 1 (by decide) checked.tree checked.verifies a b c t⟩
end VegaHybridNineNineteenV2Tile3Jan2

namespace VegaHybridNineNineteenV2Exception10Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![1088,480,480],![1216,608,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (1088 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1216 at A0
  have A1 := box 1
  change (480 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 608 at A1
  have A2 := box 2
  change (480 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception10Jan2

namespace VegaHybridNineNineteenV2Exception88Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![848,848,608],![848,848,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (848 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 848 at A0
  have A1 := box 1
  change (848 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 848 at A1
  have A2 := box 2
  change (608 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception88Jan2

namespace VegaHybridNineNineteenV2Exception356Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![848,816,576],![880,848,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (848 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 880 at A0
  have A1 := box 1
  change (816 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 848 at A1
  have A2 := box 2
  change (576 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception356Jan2

namespace VegaHybridNineNineteenV2Exception357Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![880,784,544],![912,848,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (880 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 912 at A0
  have A1 := box 1
  change (784 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 848 at A1
  have A2 := box 2
  change (544 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception357Jan2

namespace VegaHybridNineNineteenV2Exception716Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![880,880,544],![880,880,544]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (880 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 880 at A0
  have A1 := box 1
  change (880 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 880 at A1
  have A2 := box 2
  change (544 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 544 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block13 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block16 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception716Jan2

namespace VegaHybridNineNineteenV2Exception359Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![848,848,544],![912,912,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (848 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 912 at A0
  have A1 := box 1
  change (848 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 912 at A1
  have A2 := box 2
  change (544 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception359Jan2

namespace VegaHybridNineNineteenV2Exception180Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![1000,696,176],![1216,912,392]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (1000 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1216 at A0
  have A1 := box 1
  change (696 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 912 at A1
  have A2 := box 2
  change (176 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 392 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception180Jan2

namespace VegaHybridNineNineteenV2Exception1449Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![994,632,468],![1064,772,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (994 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1064 at A0
  have A1 := box 1
  change (632 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 772 at A1
  have A2 := box 2
  change (468 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception1449Jan2

namespace VegaHybridNineNineteenV2Exception5800Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![940,816,452],![988,864,500]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (940 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 988 at A0
  have A1 := box 1
  change (816 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 864 at A1
  have A2 := box 2
  change (452 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 500 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception5800Jan2

namespace VegaHybridNineNineteenV2Exception11602Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![940,864,404],![988,912,452]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (940 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 988 at A0
  have A1 := box 1
  change (864 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 912 at A1
  have A2 := box 2
  change (404 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 452 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception11602Jan2

namespace VegaHybridNineNineteenV2Exception2901Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![988,772,392],![1064,912,500]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (988 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1064 at A0
  have A1 := box 1
  change (772 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 912 at A1
  have A2 := box 2
  change (392 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 500 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception2901Jan2

namespace VegaHybridNineNineteenV2Exception11609Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![912,772,554],![988,842,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (912 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 988 at A0
  have A1 := box 1
  change (772 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 842 at A1
  have A2 := box 2
  change (554 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception11609Jan2

namespace VegaHybridNineNineteenV2Exception11611Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![912,842,554],![988,912,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (912 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 988 at A0
  have A1 := box 1
  change (842 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 912 at A1
  have A2 := box 2
  change (554 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block13 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block16 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception11611Jan2

namespace VegaHybridNineNineteenV2Exception363Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![1064,608,392],![1216,912,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (1064 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1216 at A0
  have A1 := box 1
  change (608 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 912 at A1
  have A2 := box 2
  change (392 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception363Jan2

namespace VegaHybridNineNineteenV2Exception364Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![936,936,176],![1064,1064,304]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (936 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1064 at A0
  have A1 := box 1
  change (936 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 1064 at A1
  have A2 := box 2
  change (176 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 304 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception364Jan2

namespace VegaHybridNineNineteenV2Exception365Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![1064,912,0],![1216,1216,304]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (1064 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1216 at A0
  have A1 := box 1
  change (912 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 1216 at A1
  have A2 := box 2
  change ((0:ℕ):ℝ) ≤ 2560*c ∧ 2560*c ≤ 304 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception365Jan2

namespace VegaHybridNineNineteenV2Exception2933Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![912,912,532],![988,988,608]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (912 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 988 at A0
  have A1 := box 1
  change (912 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 988 at A1
  have A2 := box 2
  change (532 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 608 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block13 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block16 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception2933Jan2

namespace VegaHybridNineNineteenV2Exception367Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![1064,912,304],![1216,1064,456]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (1064 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1216 at A0
  have A1 := box 1
  change (912 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 1064 at A1
  have A2 := box 2
  change (304 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 456 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception367Jan2

namespace VegaHybridNineNineteenV2Exception93Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![760,608,608],![912,912,912]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (760 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 912 at A0
  have A1 := box 1
  change (608 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 912 at A1
  have A2 := box 2
  change (608 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 912 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block1 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block4 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block7 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block9 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception93Jan2

namespace VegaHybridNineNineteenV2Exception188Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![912,608,608],![1064,760,760]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (912 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1064 at A0
  have A1 := box 1
  change (608 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 760 at A1
  have A2 := box 2
  change (608 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 760 at A2
  refine Or.inr (Or.inr ⟨5,Or.inl rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block0 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block2 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block3 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block7 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block8 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block12 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception188Jan2

namespace VegaHybridNineNineteenV2Exception189Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![912,760,608],![1064,912,760]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (912 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1064 at A0
  have A1 := box 1
  change (760 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 912 at A1
  have A2 := box 2
  change (608 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 760 at A2
  refine Or.inr (Or.inr ⟨6,Or.inr rfl,?_⟩)
  intro h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 sz fc
  rcases fc with fc|fc|fc|fc|fc|fc
  · exact VegaHybridObstructionsJan2.block14 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block15 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block17 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block18 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block19 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])
  · exact VegaHybridObstructionsJan2.block20 a b c (100*t/99) h₀ h₁ h₂ a0 a1 b0 b1 c0 c1 (by convert sz using 1 <;> norm_num <;> ring) fc (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal])⟩
end VegaHybridNineNineteenV2Exception189Jan2

namespace VegaHybridNineNineteenV2Exception95Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2 VegaHybridShellJan2
private def cell : Rect := ⟨![1064,608,608],![1216,760,760]⟩
private noncomputable def cert : Exception 2560 := ⟨cell, by
  intro a b c t box bal
  have A0 := box 0
  change (1064 : ℝ) ≤ 2560*a ∧ 2560*a ≤ 1216 at A0
  have A1 := box 1
  change (608 : ℝ) ≤ 2560*b ∧ 2560*b ≤ 760 at A1
  have A2 := box 2
  change (608 : ℝ) ≤ 2560*c ∧ 2560*c ≤ 760 at A2
  exact Or.inr (Or.inl (by linarith only [A0.1,A0.2,A1.1,A1.2,A2.1,A2.2,bal]))⟩
end VegaHybridNineNineteenV2Exception95Jan2

namespace VegaHybridNineNineteenV2Jan2
open VegaChronOuterBoxJan2 VegaHybridPlanJan2
set_option maxRecDepth 10000 in
private noncomputable def tree : Plan 2560 := (.fork 0 1216 ⟨![0,0,0],![2432,2432,2432]⟩ (.fork 0 608 ⟨![0,0,0],![1216,1216,1216]⟩ .dead (.fork 1 608 ⟨![608,0,0],![1216,1216,1216]⟩ (.extra VegaHybridNineNineteenV2Exception10Jan2.cert) (.fork 2 608 ⟨![608,608,0],![1216,1216,1216]⟩ (.fork 0 912 ⟨![608,608,0],![1216,1216,608]⟩ (.fork 0 848 ⟨![784,784,480],![912,912,608]⟩ (.extra VegaHybridNineNineteenV2Exception88Jan2.cert) (.fork 1 848 ⟨![848,784,480],![912,912,608]⟩ (.fork 0 880 ⟨![848,784,544],![912,848,608]⟩ (.extra VegaHybridNineNineteenV2Exception356Jan2.cert) (.extra VegaHybridNineNineteenV2Exception357Jan2.cert)) (.fork 2 544 ⟨![848,848,480],![912,912,608]⟩ (.fork 0 880 ⟨![848,848,480],![912,912,544]⟩ (.extra VegaHybridNineNineteenV2Exception716Jan2.cert) (.atom VegaHybridNineNineteenV2Tile717Jan2.tile)) (.extra VegaHybridNineNineteenV2Exception359Jan2.cert)))) (.fork 1 912 ⟨![912,608,0],![1216,1216,608]⟩ (.fork 2 392 ⟨![912,608,176],![1216,912,608]⟩ (.extra VegaHybridNineNineteenV2Exception180Jan2.cert) (.fork 0 1064 ⟨![912,608,392],![1216,912,608]⟩ (.fork 1 772 ⟨![912,632,392],![1064,912,608]⟩ (.fork 0 994 ⟨![924,632,468],![1064,772,608]⟩ (.atom VegaHybridNineNineteenV2Tile1448Jan2.tile) (.extra VegaHybridNineNineteenV2Exception1449Jan2.cert)) (.fork 2 500 ⟨![912,772,392],![1064,912,608]⟩ (.fork 0 988 ⟨![912,772,392],![1064,912,500]⟩ (.fork 1 864 ⟨![912,816,404],![988,912,500]⟩ (.extra VegaHybridNineNineteenV2Exception5800Jan2.cert) (.fork 2 452 ⟨![912,864,404],![988,912,500]⟩ (.extra VegaHybridNineNineteenV2Exception11602Jan2.cert) (.atom VegaHybridNineNineteenV2Tile11603Jan2.tile))) (.extra VegaHybridNineNineteenV2Exception2901Jan2.cert)) (.fork 0 988 ⟨![912,772,500],![1064,912,608]⟩ (.fork 1 842 ⟨![912,772,500],![988,912,608]⟩ (.fork 2 554 ⟨![912,772,500],![988,842,608]⟩ (.atom VegaHybridNineNineteenV2Tile11608Jan2.tile) (.extra VegaHybridNineNineteenV2Exception11609Jan2.cert)) (.fork 2 554 ⟨![912,842,500],![988,912,608]⟩ (.fork 0 950 ⟨![912,842,500],![988,912,554]⟩ (.fork 1 877 ⟨![912,842,500],![950,912,554]⟩ (.atom VegaHybridNineNineteenV2Tile46440Jan2.tile) (.atom VegaHybridNineNineteenV2Tile46441Jan2.tile)) (.atom VegaHybridNineNineteenV2Tile23221Jan2.tile)) (.extra VegaHybridNineNineteenV2Exception11611Jan2.cert))) (.atom VegaHybridNineNineteenV2Tile2903Jan2.tile)))) (.extra VegaHybridNineNineteenV2Exception363Jan2.cert))) (.fork 2 304 ⟨![912,912,0],![1216,1216,608]⟩ (.fork 0 1064 ⟨![912,912,0],![1216,1216,304]⟩ (.extra VegaHybridNineNineteenV2Exception364Jan2.cert) (.extra VegaHybridNineNineteenV2Exception365Jan2.cert)) (.fork 0 1064 ⟨![912,912,304],![1216,1216,608]⟩ (.fork 2 456 ⟨![912,912,304],![1064,1064,608]⟩ (.fork 0 988 ⟨![912,912,304],![1064,1064,456]⟩ (.fork 2 392 ⟨![912,912,328],![988,988,456]⟩ (.atom VegaHybridNineNineteenV2Tile2928Jan2.tile) (.fork 0 950 ⟨![912,912,392],![988,988,456]⟩ (.atom VegaHybridNineNineteenV2Tile5858Jan2.tile) (.atom VegaHybridNineNineteenV2Tile5859Jan2.tile))) (.atom VegaHybridNineNineteenV2Tile1465Jan2.tile)) (.fork 0 988 ⟨![912,912,456],![1064,1064,608]⟩ (.fork 2 532 ⟨![912,912,456],![988,988,608]⟩ (.fork 0 950 ⟨![912,912,456],![988,988,532]⟩ (.fork 2 494 ⟨![912,912,456],![950,950,532]⟩ (.atom VegaHybridNineNineteenV2Tile11728Jan2.tile) (.fork 0 931 ⟨![912,912,494],![950,950,532]⟩ (.atom VegaHybridNineNineteenV2Tile23458Jan2.tile) (.atom VegaHybridNineNineteenV2Tile23459Jan2.tile))) (.atom VegaHybridNineNineteenV2Tile5865Jan2.tile)) (.extra VegaHybridNineNineteenV2Exception2933Jan2.cert)) (.atom VegaHybridNineNineteenV2Tile1467Jan2.tile))) (.extra VegaHybridNineNineteenV2Exception367Jan2.cert))))) (.fork 0 912 ⟨![608,608,608],![1216,1216,1216]⟩ (.fork 0 760 ⟨![608,608,608],![912,912,912]⟩ .dead (.extra VegaHybridNineNineteenV2Exception93Jan2.cert)) (.fork 0 1064 ⟨![912,608,608],![1216,912,912]⟩ (.fork 1 760 ⟨![912,608,608],![1064,912,912]⟩ (.extra VegaHybridNineNineteenV2Exception188Jan2.cert) (.extra VegaHybridNineNineteenV2Exception189Jan2.cert)) (.extra VegaHybridNineNineteenV2Exception95Jan2.cert)))))) (.atom VegaHybridNineNineteenV2Tile3Jan2.tile))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem complete : tree.ok 2560 2304 2432 99 100 (root 2432)=true := by decide +kernel
theorem all (a b c t:ℝ)(hba:b≤ a)(hcb:c≤ b)(hc:0≤ c)(bal:8*t+99/100*(a+b+c)=99/100)(lo:(9/10:ℝ)≤ a+b+c)(hi:a+b+c≤(19/20:ℝ)):route a b c t:=by
 apply finish 2560 2304 2432 99 100 (by decide) (by decide) (by decide) tree complete a b c t hba hcb hc
 · norm_num;linarith only[lo]
 · norm_num;linarith only[hi]
 · norm_num;linarith only[bal]
end VegaHybridNineNineteenV2Jan2

namespace VegaHybridCheckedBothJan2
open Finset VegaRankJan2 VegaChronGeomJan2 VegaChronTemplateJan2 VegaHybridShellJan2
open scoped Classical
/-- The guarded-window and chronological alternatives cover the entire high core band. -/
theorem weighted (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
    (cap:∀p:Fin 8,99*(∑q:Fin 8,w (.inr q))≤800*w (.inr p))
    (lo:4/5≤∑p:Core i,w (.inl p))(hu:(∑p:Core i,w (.inl p))≤19/20):Result (adjV i) w:=by
  apply VegaHybridModelJan2.weighted i hi w wn one cap lo
  intro a b c t ba cb pos bal tot
  rw[←tot] at lo hu
  by_cases mid:a+b+c≤9/10
  · exact VegaHybridEightNineV2Jan2.all a b c t ba cb pos bal lo mid
  · exact VegaHybridNineNineteenV2Jan2.all a b c t ba cb pos bal (le_of_not_ge mid) hu
end VegaHybridCheckedBothJan2

namespace ErdosRealGraphTemplate29
open Finset SimpleGraph
open scoped Classical
variable {V W:Type} [Fintype V] [Fintype W] [DecidableEq W]
private noncomputable def fibreMass(C:V→W)(f:V→ℝ)(i:W):ℝ:=∑v:V,if C v=i then f v else 0
lemma massSum(C:V→W)(f:V→ℝ):∑i:W,fibreMass C f i=∑v:V,f v:=by unfold fibreMass;rw[sum_comm];simp
lemma modelFubini(near:W→W→Bool)(C:V→W)(f:V→ℝ):
 (∑u:V,∑v:V,if near (C u) (C v)=true then f u*f v else 0)=∑i:W,∑j:W,if near i j=true then fibreMass C f i*fibreMass C f j else 0:=by
 have one(u:V):(∑v:V,if near (C u) (C v)=true then f u*f v else 0)=∑j:W,if near (C u) j=true then f u*fibreMass C f j else 0:=by
  have t(v:V):(if near (C u) (C v)=true then f u*f v else 0)=∑j:W,if C v=j then (if near (C u) j=true then f u*f v else 0) else 0:=by simp
  simp_rw[t];rw[sum_comm];apply sum_congr rfl;intro j _;unfold fibreMass
  by_cases e:near (C u) j=true
  · simp only[e,if_true,mul_sum];apply sum_congr rfl;intro v _;by_cases he:C v=j <;> simp[he]
  · simp[e]
 simp_rw[one];rw[sum_comm]
 have two(j:W):(∑u:V,if near (C u) j=true then f u*fibreMass C f j else 0)=∑i:W,if near i j=true then fibreMass C f i*fibreMass C f j else 0:=by
  have t(u:V):(if near (C u) j=true then f u*fibreMass C f j else 0)=∑i:W,if C u=i then (if near i j=true then f u*fibreMass C f j else 0) else 0:=by simp
  simp_rw[t];rw[sum_comm];apply sum_congr rfl;intro i _;unfold fibreMass
  by_cases e:near i j=true
  · simp only[e,if_true,sum_mul];apply sum_congr rfl;intro u _;by_cases he:C u=i <;> simp[he]
  · simp[e]
 simp_rw[two];rw[sum_comm]

private noncomputable def weights(C:V→W)(i:W):ℝ:=((univ.filter fun v=> C v=i).card:ℝ)
omit [Fintype W] in
lemma weightsEq(C:V→W)(i:W):weights C i=fibreMass C (fun _=>1) i:=by unfold weights fibreMass;rw[←sum_filter];simp
omit [Fintype W] in
lemma weightsNN(C:V→W)(i:W):0≤ weights C i:=Nat.cast_nonneg _
lemma weightsTotal(C:V→W):(∑i,weights C i)=Fintype.card V:=by simp_rw[weightsEq];rw[massSum];simp
omit [Fintype W] in
lemma weightsPos(C:V→W)(v:V):0< weights C (C v):=by
 unfold weights;exact_mod_cast (Finset.card_pos.mpr ⟨v,by simp⟩)

private def goal(G:SimpleGraph V):Prop:=∃S:Finset V,S.card=Fintype.card V/2∧50*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V)^2
set_option maxHeartbeats 3000000 in
theorem realize(G:SimpleGraph V)(C:V→W)(H:W→W→Bool)
 (map:∀u v,G.Adj u v→H (C u) (C v)=true)(x:W→ℝ)(box:∀i,0≤ x i∧x i≤ weights C i)
 (sz:∑i,x i=(∑i,weights C i)/2)
 (cost:25*(∑i,∑j,if H i j=true then x i*x j else 0)≤(∑i,weights C i)^2):goal G:=by
 classical
 let f:V→ℝ:=fun v=> x (C v)/weights C (C v)
 have fb(v:V):0≤ f v∧f v≤1:=⟨div_nonneg (box _).1 (weightsNN C _),(div_le_one₀ (weightsPos C v)).mpr (box _).2⟩
 have fm(i:W):fibreMass C f i=x i:=by
  unfold fibreMass f;have e(v:V):(if C v=i then x (C v)/weights C (C v) else 0)=(if C v=i then x i/weights C i else 0):=by split_ifs with h <;> simp[h]
  simp_rw[e];rw[←sum_filter,sum_const,nsmul_eq_mul];change weights C i*(x i/weights C i)=x i
  by_cases z:weights C i=0
  · have x0:x i=0:=le_antisymm (z ▸ (box i).2) (box i).1;simp[z,x0]
  · field_simp
 have mass:(∑v,f v)=(Fintype.card V:ℝ)/2:=by rw[←massSum C f];simp_rw[fm];rw[sz,weightsTotal]
 have cost' : (∑u:V,∑v:V,if G.Adj u v then f u*f v else 0)≤(Fintype.card V:ℝ)^2/25:=by
  have t(u v:V):(if G.Adj u v then f u*f v else 0)≤(if H (C u) (C v)=true then f u*f v else 0):=by
   by_cases e:G.Adj u v
   · rw[if_pos e,if_pos (map u v e)]
   · rw[if_neg e];split_ifs
     · exact mul_nonneg (fb u).1 (fb v).1
     · exact le_rfl
  have le:=sum_le_sum (fun u (_:u∈(univ:Finset V))=> sum_le_sum (fun v (_:v∈(univ:Finset V))=> t u v))
  rw[modelFubini H C f]at le;simp_rw[fm]at le;rw[weightsTotal]at cost;linarith only[le,cost]
 obtain ⟨S,hs,he⟩:=ErdosRealHalfRound29.round_to G f ((Fintype.card V:ℝ)^2/50) (by positivity) fb mass.ge (by linarith only[cost'])
 refine ⟨S,hs,?_⟩;have c:(50:ℝ)*(G.induce (S:Set V)).edgeSet.ncard≤(Fintype.card V:ℝ)^2:=by linarith only[he]
 exact_mod_cast c
end ErdosRealGraphTemplate29

namespace VegaHybridCheckedBothGraphJan2
open Finset SimpleGraph VegaChronGeomJan2 ErdosRealGraphTemplate29 VegaRankJan2
open scoped Classical
/-- Actual floor-half, allowing missing legal edges, every index, arbitrary individual core fibres and odd orders. -/
theorem graph {A:Type} [Fintype A] (G:SimpleGraph A)(i:ℕ)(hi:0 < i)
  (c:A → Core i ⊕ Fin 8)(hom:∀ v u,G.Adj v u→adjV i (c v) (c u))
  (cap:∀p:Fin 8,99*(∑j:Fin 8,weights c (.inr j))≤800*weights c (.inr p))
  (lo:4*(Fintype.card A:ℝ)≤5*∑p:Core i,weights c (.inl p))
  (hu:20*(∑p:Core i,weights c (.inl p))≤19*(Fintype.card A:ℝ)):
  ∃T:Finset A,T.card=Fintype.card A/2 ∧ 50*(G.induce (T:Set A)).edgeSet.ncard≤(Fintype.card A)^2:=by
  classical
  by_cases z:Fintype.card A=0
  · refine ⟨∅,by simp[z],?_⟩
    let _ : IsEmpty A:=Fintype.card_eq_zero_iff.mp z
    have e:G.induce ((∅:Finset A):Set A)=⊥:=Subsingleton.elim _ _
    rw[e,SimpleGraph.edgeSet_bot,Set.ncard_empty,mul_zero];exact Nat.zero_le _
  let n:ℝ:=Fintype.card A
  have hn:0< n:=by dsimp only[n];exact_mod_cast Nat.pos_of_ne_zero z
  let w:(Core i⊕Fin 8)→ℝ:=fun j=> weights c j/n
  have nn (j):0≤ w j:=div_nonneg (weightsNN _ _) hn.le
  have sz:(∑j,w j)=1:=by dsimp only[w];rw[←Finset.sum_div,weightsTotal];exact div_self hn.ne'
  have ctot:(∑j:Core i,w (.inl j))=(∑j:Core i,weights c (.inl j))/n:=by dsimp only[w];rw [Finset.sum_div]
  have lo':4/5≤∑p:Core i,w (.inl p):=by rw[ctot,le_div_iff₀ hn];dsimp only [n];linarith
  have hu':(∑p:Core i,w (.inl p))≤19/20:=by rw[ctot,div_le_iff₀ hn];dsimp only [n];linarith
  have caps (p:Fin 8): 99*(∑j:Fin 8,w (.inr j))≤800*w (.inr p):=by
    dsimp only[w];rw[←Finset.sum_div];calc 99*(_/n)= (99*(∑j:Fin 8,weights c (.inr j)))/n := by ring
      _ ≤ (800*weights c (.inr p))/n := div_le_div_of_nonneg_right (cap p) hn.le
      _ = 800*(weights c (.inr p)/n) := by ring
  obtain ⟨s,box,half,pay⟩:=VegaHybridCheckedBothJan2.weighted i hi w nn sz caps lo' hu'
  let t:=fun j=> n*s j
  have bx(j):0≤ t j ∧ t j≤ weights c j:=by
    refine ⟨mul_nonneg hn.le (box j).1,?_⟩
    have v:s j*n≤ weights c j:=(le_div_iff₀ hn).mp (box j).2
    simpa[t,mul_comm] using v
  have mass:(∑j,t j)=(∑j,weights c j)/2:=by dsimp only[t];rw[←mul_sum,half,weightsTotal];change n*(1/2)=n/2;ring
  let B:=fun u v=> decide (adjV i u v)
  have norm (u v): (if B u v then t u*t v else 0)=n^2*(if adjV i u v then s u*s v else 0):=by
    by_cases h:adjV i u v <;> simp [B,h,t] <;> ring
  have scaled:(∑u,∑v,if B u v then t u*t v else 0)=n^2*(∑u,∑v,if adjV i u v then s u*s v else 0):=by simp_rw[norm,←Finset.mul_sum]
  apply realize G c B (fun v u e=> decide_eq_true (hom v u e)) t bx mass
  rw[scaled,weightsTotal];change 25*(n^2*_)≤ n^2
  change 25*(∑u,∑v,if adjV i u v then s u*s v else 0)≤1 at pay
  nlinarith only[mul_le_mul_of_nonneg_left pay (sq_nonneg n)]
end VegaHybridCheckedBothGraphJan2

open Finset
private def residualRegion (outside : Bool) : Prop :=
  ∀ (i : ℕ), 4 ≤ i →
    let adj : Fin (3 * i - 1) ⊕ Fin 8 → Fin (3 * i - 1) ⊕ Fin 8 → Prop := fun x y =>
      match x, y with
      | Sum.inl p, Sum.inl q =>
          i ≤ (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ∧
          (q.val + (3 * i - 1) - p.val) % (3 * i - 1) ≤ 2 * i - 1
      | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
          ((t.val = 0 ∨ t.val = 3) ∧ p.val < i) ∨
          ((t.val = 4 ∨ t.val = 1) ∧ i ≤ p.val ∧ p.val < 2 * i) ∨
          ((t.val = 2 ∨ t.val = 5) ∧ 2 * i ≤ p.val)
      | Sum.inr t₁, Sum.inr t₂ =>
          (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
          (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
          (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
          (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
          (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
    ∀ w : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
      0 < w (Sum.inr 0) + w (Sum.inr 1) →
      0 < w (Sum.inr 3) + w (Sum.inr 4) →
      0 < w (Sum.inr 1) + w (Sum.inr 6) →
      0 < w (Sum.inr 4) + w (Sum.inr 7) →
      w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
        w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
      1 / 2 < (∑ p : Fin (3 * i - 1), w (Sum.inl p)) →
      (∀ p : Fin (3 * i - 1), (1 ≤ p.val ∧ p.val < i - 1) ∨ (i + 1 ≤ p.val ∧ p.val < 2 * i - 1) ∨
        2 * i ≤ p.val → 0 < w (Sum.inl p)) →
      4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
      (∀ I : Finset (Fin (3 * i - 1) ⊕ Fin 8),
        (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
      (if outside then ¬ (4/5 ≤ (∑ p : Fin (3*i-1), w (Sum.inl p)) ∧ (∑ p : Fin (3*i-1), w (Sum.inl p)) ≤19/20) else (4/5 ≤ (∑ p : Fin (3*i-1), w (Sum.inl p)) ∧ (∑ p : Fin (3*i-1), w (Sum.inl p)) ≤19/20) ∧ ¬ (∀ p : Fin 8, 99*(∑q:Fin 8,w (Sum.inr q)) ≤ 800*w (Sum.inr p))) →
      ∃ s : Fin (3 * i - 1) ⊕ Fin 8 → ℝ,
        (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
        25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H1 : Prop := residualRegion true
def H2 : Prop := residualRegion false

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H3 := by
  classical
  intro out exc i hi adj w wn one s01 s34 s16 s47 ab lower pos energy ind
  by_cases b : (4/5 ≤ (∑ p : Fin (3*i-1), w (Sum.inl p)) ∧ (∑ p : Fin (3*i-1), w (Sum.inl p)) ≤19/20)
  · by_cases caps : (∀ p : Fin 8, 99*(∑q:Fin 8,w (Sum.inr q)) ≤ 800*w (Sum.inr p))
    · exact VegaHybridCheckedBothJan2.weighted i (by omega) w wn one caps b.1 b.2
    · exact exc i hi w wn one s01 s34 s16 s47 ab lower pos energy ind (by simpa only [Bool.false_eq_true,if_false] using And.intro b caps)
  · exact out i hi w wn one s01 s34 s16 s47 ab lower pos energy ind (by simpa only [if_true] using b)
end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H3_R2
