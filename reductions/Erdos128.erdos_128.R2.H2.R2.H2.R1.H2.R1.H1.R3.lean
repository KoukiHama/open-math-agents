import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1
import Mathlib
/-
All FOUR standard Vega variants at every index i >= 3, incl deletion of
the end red core site, the second apex, either, or both. Every finite graph
mapping onto the retained host sites with minimum degree >= 333n/1000
has an actual sparse floor-half. Arbitrary unequal fibres, missing legal
edges and odd orders. Precisely, the normalized theorem needs a local
neighbourhood lower bound at neither deleted site, even when it has weight.
The CC BY 4.0 Vega construction, border and shore framework of Bispo,
Mendonca and Mota (arXiv:2612.17292) for minimum degree strictly ABOVE one
third is credited. Here surviving consecutive core triads give lower bounds
on all three borders; a three-way price choice and a quantified repair from
the two originally omitted spokes give the slightly subcritical threshold.
The two children are genuine remaining low-degree regions in index three.
Our previous below-one-third result was for the undeleted template at
indices >= 4; neither that branch nor any open PR is imported here.
Bedenknecht, Mota, Reiher and Schacht (arXiv:1609.05712), Razborov's
two-fifths lemma, the parent work of @sanchan and @sbeurms (#191470),
prior Vega reductions by @planet-poler-egion and @damred, rounding by
@bigdegenenergy and @damred. Not general minimum degree or all E128.
-/
-- Credit: @damred, @sanchan, @sbeurms, @bigdegenenergy, @planet-poler-egion
namespace OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R3
open scoped Classical
/- An arbitrary real half in a pair of overlapping complete bipartite components
with a common anticomplete border, refining the estimates of Bispo--Mendonça--Mota. -/
namespace VegaTwoPiecesJan2
/-- Actual unordered cost of the selected six complementary populations;
each apex-to-apex edge is counted only once. -/
private def bill (a b c d x y : ℝ) : ℝ := a*b+c*d+x*(b+d)+y*(a+c)+x*y
lemma pairs (a b c d : ℝ) : 8*(a*b+c*d) ≤ (a+b+c+d)^2+(a+b-c-d)^2 := by
 nlinarith only[sq_nonneg (a-b),sq_nonneg (c-d)]
lemma with_apices (a b c d x y : ℝ) (xn:0≤ x) (yn:0≤ y) :
 8*bill a b c d x y ≤ (a+b+c+d+2*(x+y))^2+(a+b-c-d)^2 := by
 have h:=pairs (a+x) (b+y) (c+x) (d+y)
 unfold bill; nlinarith only[h,mul_nonneg xn yn]
/-- In both regimes use the shorter of the number still needed and the total
component orders after doubling just the selected apex masses. -/
theorem fill (a b c d x y m K L : ℝ)
 (an:0≤ a)(bn:0≤ b)(cn:0≤ c)(dn:0≤ d)(xn:0≤ x)(yn:0≤ y)(mn:0≤ m)
 (supply:m≤ a+b+c+d+x+y)(mlo:m≤ L)(mhi:2*m-(a+b+c+d)≤ L)
 (dl : -K≤ a+b-c-d)(dh:a+b-c-d≤ K)(limit:L^2+K^2≤4/25):
 ∃ aa bb cc dd xx yy:ℝ,
 (0≤ aa ∧ aa≤ a) ∧ (0≤ bb ∧ bb≤ b) ∧ (0≤ cc ∧ cc≤ c) ∧ (0≤ dd ∧ dd≤ d) ∧
 (0≤ xx ∧ xx≤ x) ∧ (0≤ yy ∧ yy≤ y) ∧ aa+bb+cc+dd+xx+yy=m ∧ 50*bill aa bb cc dd xx yy≤1 :=by
 let z:=a+b+c+d
 have zn:0≤ z:=by dsimp only[z];linarith
 have dd2:(a+b-c-d)^2≤ K^2:=by nlinarith only[mul_nonneg (show 0≤ K-(a+b-c-d) by linarith only[dh]) (show 0≤ K+(a+b-c-d) by linarith only[dl])]
 have Lpos:0≤ L:=mn.trans mlo
 by_cases first:m≤ z
 · by_cases zero:z=0
   · have mz:m=0:=le_antisymm (first.trans_eq zero) mn
     exact ⟨0,0,0,0,0,0,⟨le_rfl,an⟩,⟨le_rfl,bn⟩,⟨le_rfl,cn⟩,⟨le_rfl,dn⟩,⟨le_rfl,xn⟩,⟨le_rfl,yn⟩,by simp[mz],by norm_num[bill]⟩
   have zp:0< z:=lt_of_le_of_ne zn (Ne.symm zero)
   let r:=m/z
   have rn:0≤ r:=div_nonneg mn zn
   have ru:r≤1:=(div_le_one zp).mpr first
   have id:r*z=m:=div_mul_cancel₀ _ zero
   have box (v:ℝ)(vn:0≤ v):0≤ r*v ∧ r*v≤ v:=⟨mul_nonneg rn vn,by simpa only[one_mul] using mul_le_mul_of_nonneg_right ru vn⟩
   refine ⟨r*a,r*b,r*c,r*d,0,0,box _ an,box _ bn,box _ cn,box _ dn,⟨le_rfl,xn⟩,⟨le_rfl,yn⟩,?_,?_⟩
   · dsimp only[z]at id;linarith only[id]
   · have pm:=pairs (r*a) (r*b) (r*c) (r*d)
     have sum:r*a+r*b+r*c+r*d=m:=by dsimp only[z]at id;linarith only[id]
     rw[sum]at pm
     have sqm:m^2≤ L^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr mlo) (add_nonneg Lpos mn)]
     have rr:r^2≤1:=by nlinarith only[mul_nonneg (sub_nonneg.mpr ru) (add_nonneg (show 0≤(1:ℝ) by norm_num) rn)]
     have cc':(r*a+r*b-r*c-r*d)^2 ≤ K^2:=calc
       _=r^2*(a+b-c-d)^2:=by ring
       _≤1*(a+b-c-d)^2:=mul_le_mul_of_nonneg_right rr (sq_nonneg _)
       _≤ K^2:=by simpa using dd2
     unfold bill; nlinarith only[pm,sqm,cc',limit]
 · let t:=m-z
   have tn:0≤ t:=sub_nonneg.mpr (le_of_not_ge first)
   have tu:t≤ x+y:=by dsimp only[t,z];linarith only[supply]
   let xx:=min x t; let yy:=t-xx
   have xxn:0≤ xx:=le_min xn tn
   have xxu:xx≤ x:=min_le_left _ _
   have yyn:0≤ yy:=sub_nonneg.mpr (min_le_right _ _)
   have yyu:yy≤ y:=by dsimp only[yy,xx];rcases le_total x t with lt|lt <;> simp only [min_eq_left lt,min_eq_right lt] <;> linarith only[tu,yn]
   have tot:xx+yy=t:=by dsimp only[yy];ring
   have used:a+b+c+d+2*(xx+yy) = 2*m-z:=by rw[tot];dsimp only[t,z];ring
   have pos:0≤2*m-z:=by rw[←used];linarith only[an,bn,cn,dn,xxn,yyn]
   have sqm:(2*m-z)^2≤ L^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr mhi) (add_nonneg Lpos pos)]
   have cap:=with_apices a b c d xx yy xxn yyn;rw[used]at cap
   refine ⟨a,b,c,d,xx,yy,⟨an,le_rfl⟩,⟨bn,le_rfl⟩,⟨cn,le_rfl⟩,⟨dn,le_rfl⟩,⟨xxn,xxu⟩,⟨yyn,yyu⟩,?_,?_⟩
   · dsimp only[t,z]at tot;linarith only[tot]
   · nlinarith only[cap,sqm,dd2,limit]
end VegaTwoPiecesJan2

/- Six local shell degree lower bounds and the two apex bounds at 13/40.
The core may be any three independent colours; no circular order is used.
The independence bound is exactly the one forced by Razborov's 2/5 lemma. -/
namespace VegaShell325NumericJan2
open Finset VegaTwoPiecesJan2
private abbrev J:=Fin 11
private def S (w:J→ℝ):=w 3+w 4+w 5+w 6
private def T (w:J→ℝ):=w 7+w 8+w 9+w 10
private def core (w:J→ℝ):=w 0+w 1+w 2
private def apex (w:J→ℝ):=w 6+w 10
private def x (i:Fin 3):J:=⟨3+i.val,by omega⟩
private def y (i:Fin 3):J:=⟨7+i.val,by omega⟩
private def z (i:Fin 3):J:=⟨i.val,by omega⟩
private def ShellDegree (w:J→ℝ):Prop := 13/40≤ S w ∧ 13/40≤ T w ∧
 (∀i,13/40≤ T w-w (y i)+w (z i)) ∧ ∀i,13/40≤ S w-w (x i)+w (z i)
private def Small (w:J→ℝ):Prop:=∀i j:Fin 3,i≠ j→ w (z j)+w (x i)+w (y i)≤2/5
private def score (w:J→ℝ):ℝ:=w 0*w 1+w 1*w 2+w 2*w 0+w 0*(w 3+w 7)+w 1*(w 4+w 8)+w 2*(w 5+w 9)+S w*T w-(w 3*w 7+w 4*w 8+w 5*w 9)
/-- One border plus the two disjoint complementary cycle bicliques, with the
two apex parts available if necessary (possibly counted in both pieces). -/
theorem scalar (A B C p r s u q j k v : ℝ)
 (na:0≤ A)(nb:0≤ B)(nc:0≤ C)(np:0≤ p)(nr:0≤ r)(ns:0≤ s)(nu:0≤ u)
 (nq:0≤ q)(nj:0≤ j)(nk:0≤ k)(nv:0≤ v)
 (total:A+B+C+(p+r+s+u)+(q+j+k+v)=1)
 (many:1/9≤ A)(tiny:u+v≤1/26)
 (sh1:13/40≤ p+r+s+u)(sh2:13/40≤ q+j+k+v)
 (d0:13/40≤ q+j+k+v-q+A)(d1:13/40≤ q+j+k+v-j+B)(d2:13/40≤ q+j+k+v-k+C)
 (e0:13/40≤ p+r+s+u-p+A)(e1:13/40≤ p+r+s+u-r+B)(e2:13/40≤ p+r+s+u-s+C)
 (i1:B+p+q≤2/5)(i2:C+p+q≤2/5):
 ∃ aa bb cc dd xx yy:ℝ,
 (0≤ aa ∧ aa≤ r) ∧ (0≤ bb ∧ bb≤ k) ∧ (0≤ cc ∧ cc≤ s) ∧ (0≤ dd ∧ dd≤ j) ∧
 (0≤ xx ∧ xx≤ u) ∧ (0≤ yy ∧ yy≤ v) ∧ aa+bb+cc+dd+xx+yy=1/2-A ∧ 50*bill aa bb cc dd xx yy≤1 :=by
 have coreCap:A+B+C≤7/20:=by linarith only[total,sh1,sh2]
 have enough:1/2-A≤ r+k+s+j+u+v:=by
   by_contra! h
   have hA:3/20< A:=by linarith only[h,d0,e0,total]
   have hB:1/10< B:=by linarith only[h,total,i2]
   have hC:1/10< C:=by linarith only[h,total,i1]
   linarith only[hA,hB,hC,coreCap]
 apply VegaTwoPiecesJan2.fill r k s j u v (1/2-A) (89/1000) (389/1000) nr nk ns nj nu nv
 · linarith only[coreCap,nb,nc]
 · exact enough
 · linarith only[many]
 · linarith only[d0,e0,total,tiny,sh1,sh2]
 · linarith only[d0,d1,e2,e0,total,tiny]
 · linarith only[d0,d2,e1,e0,total,tiny]
 · norm_num
end VegaShell325NumericJan2

namespace VegaShell325SelectJan2
open Finset VegaShell325NumericJan2 VegaTwoPiecesJan2
open scoped Classical
theorem solve (w:J→ℝ) (nn:∀j,0≤ w j) (mass:∑j,w j=1)
 (lo:1/3≤ core w)(small:Small w)(sh:ShellDegree w)(cap:apex w≤1/26) :
 ∃f:J→ℝ,(∀j,0≤ f j ∧ f j≤ w j) ∧ (∑j,f j)=1/2 ∧ 50*score f≤1:=by
 obtain ⟨le,ri,xa,ya⟩:=sh
 have m:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7+w 8+w 9+w 10=1:=by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at mass
  change w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+(w 9+(w 10))))))))))=1 at mass; linarith only[mass]
 have part: 1/9≤ w 0 ∨ 1/9≤ w 1 ∨ 1/9≤ w 2:=by
  by_contra! h;unfold core at lo; linarith only[h.1,h.2.1,h.2.2,lo]
 rcases part with b|b|b
 ·
  have pv0:=xa 0;have qv0:=ya 0
  have pv1:=xa 1;have qv1:=ya 1
  have pv2:=xa 2;have qv2:=ya 2
  obtain ⟨aa,bb,cc,dd,xx,yy,ba,bbd,bc,bd,bx,byy,sum,fee⟩:=scalar (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (nn 0) (nn 1) (nn 2) (nn 3) (nn 4) (nn 5) (nn 6) (nn 7) (nn 8) (nn 9) (nn 10) (by linarith only[m]) b cap (by simp only[S,T] at le ri;linarith only[le,ri]) (by simp only[S,T] at le ri;linarith only[le,ri])
   (by change 13/40≤ T w-w 7+w 0 at pv0;unfold T at pv0;linarith only[pv0]) (by change 13/40≤ T w-w 8+w 1 at pv1;unfold T at pv1;linarith only[pv1]) (by change 13/40≤ T w-w 9+w 2 at pv2;unfold T at pv2;linarith only[pv2]) (by change 13/40≤ S w-w 3+w 0 at qv0;unfold S at qv0;linarith only[qv0]) (by change 13/40≤ S w-w 4+w 1 at qv1;unfold S at qv1;linarith only[qv1]) (by change 13/40≤ S w-w 5+w 2 at qv2;unfold S at qv2;linarith only[qv2]) (small 0 1 (by decide)) (small 0 2 (by decide))
  refine ⟨![w 0,0,0,0,aa,cc,xx,0,dd,bb,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sum]
  · change 50*((w 0)*(0)+(0)*(0)+(0)*(w 0)+(w 0)*((0)+(0))+(0)*((aa)+(dd))+(0)*((cc)+(bb))+((0)+(aa)+(cc)+(xx))*((0)+(dd)+(bb)+(yy))-((0)*(0)+(aa)*(dd)+(cc)*(bb)))≤1;unfold bill at fee;nlinarith only[fee]
 ·
  have pv1:=xa 1;have qv1:=ya 1
  have pv2:=xa 2;have qv2:=ya 2
  have pv0:=xa 0;have qv0:=ya 0
  obtain ⟨aa,bb,cc,dd,xx,yy,ba,bbd,bc,bd,bx,byy,sum,fee⟩:=scalar (w 1) (w 2) (w 0) (w 4) (w 5) (w 3) (w 6) (w 8) (w 9) (w 7) (w 10) (nn 1) (nn 2) (nn 0) (nn 4) (nn 5) (nn 3) (nn 6) (nn 8) (nn 9) (nn 7) (nn 10) (by linarith only[m]) b cap (by simp only[S,T] at le ri;linarith only[le,ri]) (by simp only[S,T] at le ri;linarith only[le,ri])
   (by change 13/40≤ T w-w 8+w 1 at pv1;unfold T at pv1;linarith only[pv1]) (by change 13/40≤ T w-w 9+w 2 at pv2;unfold T at pv2;linarith only[pv2]) (by change 13/40≤ T w-w 7+w 0 at pv0;unfold T at pv0;linarith only[pv0]) (by change 13/40≤ S w-w 4+w 1 at qv1;unfold S at qv1;linarith only[qv1]) (by change 13/40≤ S w-w 5+w 2 at qv2;unfold S at qv2;linarith only[qv2]) (by change 13/40≤ S w-w 3+w 0 at qv0;unfold S at qv0;linarith only[qv0]) (small 1 2 (by decide)) (small 1 0 (by decide))
  refine ⟨![0,w 1,0,cc,0,aa,xx,bb,0,dd,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sum]
  · change 50*((0)*(w 1)+(w 1)*(0)+(0)*(0)+(0)*((cc)+(bb))+(w 1)*((0)+(0))+(0)*((aa)+(dd))+((cc)+(0)+(aa)+(xx))*((bb)+(0)+(dd)+(yy))-((cc)*(bb)+(0)*(0)+(aa)*(dd)))≤1;unfold bill at fee;nlinarith only[fee]
 ·
  have pv2:=xa 2;have qv2:=ya 2
  have pv0:=xa 0;have qv0:=ya 0
  have pv1:=xa 1;have qv1:=ya 1
  obtain ⟨aa,bb,cc,dd,xx,yy,ba,bbd,bc,bd,bx,byy,sum,fee⟩:=scalar (w 2) (w 0) (w 1) (w 5) (w 3) (w 4) (w 6) (w 9) (w 7) (w 8) (w 10) (nn 2) (nn 0) (nn 1) (nn 5) (nn 3) (nn 4) (nn 6) (nn 9) (nn 7) (nn 8) (nn 10) (by linarith only[m]) b cap (by simp only[S,T] at le ri;linarith only[le,ri]) (by simp only[S,T] at le ri;linarith only[le,ri])
   (by change 13/40≤ T w-w 9+w 2 at pv2;unfold T at pv2;linarith only[pv2]) (by change 13/40≤ T w-w 7+w 0 at pv0;unfold T at pv0;linarith only[pv0]) (by change 13/40≤ T w-w 8+w 1 at pv1;unfold T at pv1;linarith only[pv1]) (by change 13/40≤ S w-w 5+w 2 at qv2;unfold S at qv2;linarith only[qv2]) (by change 13/40≤ S w-w 3+w 0 at qv0;unfold S at qv0;linarith only[qv0]) (by change 13/40≤ S w-w 4+w 1 at qv1;unfold S at qv1;linarith only[qv1]) (small 2 0 (by decide)) (small 2 1 (by decide))
  refine ⟨![0,0,w 2,aa,cc,0,xx,dd,bb,0,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sum]
  · change 50*((0)*(0)+(0)*(w 2)+(w 2)*(0)+(0)*((aa)+(dd))+(0)*((cc)+(bb))+(w 2)*((0)+(0))+((aa)+(cc)+(0)+(xx))*((dd)+(bb)+(0)+(yy))-((aa)*(dd)+(cc)*(bb)+(0)*(0)))≤1;unfold bill at fee;nlinarith only[fee]
end VegaShell325SelectJan2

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

/- Genuine finite-graph transfer for arbitrary three-colour cores and all eight shell classes. -/
namespace VegaShell325TransferJan2
open Finset VegaShell325NumericJan2 ErdosRealGraphTemplate29
open scoped Classical
private def legal (a b:J):Bool:= decide ((a.val<3 ∧ b.val<3 ∧ a.val≠ b.val) ∨
 (a.val<3 ∧ (b.val=a.val+3 ∨ b.val=a.val+7)) ∨ (b.val<3 ∧ (a.val=b.val+3 ∨ a.val=b.val+7)) ∨
 (3≤ a.val ∧ a.val≤6 ∧ 7≤ b.val ∧ (a.val=6 ∨ b.val≠ a.val+4)) ∨
 (3≤ b.val ∧ b.val≤6 ∧ 7≤ a.val ∧ (b.val=6 ∨ a.val≠ b.val+4)))
lemma sum11 (f:J→ℝ) : (∑i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+(f 7+(f 8+(f 9+(f 10)))))))))):=by
 simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero];rfl
set_option maxHeartbeats 1500000 in
theorem sum_cost (s:J→ℝ) : (∑i,∑j,if legal i j=true then s i*s j else 0)=2*score s:=by
 simp only [sum11];norm_num [legal,score,S,T];ring
private def palette (i j:Fin 3):Finset J:={z j,x i,y i}
lemma paletteIndependent :∀(i j:Fin 3),i≠ j→∀a∈palette i j,∀b∈palette i j,legal a b=false:=by decide +kernel
lemma paletteMass (w:J→ℝ)(i j:Fin 3) : (∑k∈palette i j,w k)=w (z j)+w (x i)+w (y i):=by
 have d:∀a b:Fin 3,z b∉({x a,y a}:Finset J) ∧ x a∉({y a}:Finset J):=by decide +kernel
 unfold palette;rw[sum_insert (d i j).1,sum_insert (d i j).2,sum_singleton];ring
variable {V:Type} [Fintype V] (c:V→ J) (w:V→ℝ)
lemma fibre_set (I:Finset J) : (∑j∈I,fibreMass c w j)=∑v∈univ.filter (fun v=> c v∈I),w v:=by
 classical
 unfold fibreMass;rw[sum_comm,sum_filter]
 apply sum_congr rfl;intro v _
 by_cases h:c v∈I <;> simp [h]
lemma fibre_limits (wn:∀v,0≤ w v)(I:Finset J):0≤∑j∈I,fibreMass c w j:=by
 rw[fibre_set]; exact sum_nonneg (fun v _=> wn v)
theorem smallFrom (R:V→ V→ Prop) (hom:∀ v u,R v u→ legal (c v) (c u)=true)
 (ind:∀I:Finset V,(∀v∈I,∀u∈I,¬R v u)→(∑v∈I,w v)<2/5):Small (fibreMass c w):=by
 classical
 intro i j ij
 rw[←paletteMass,fibre_set]
 apply le_of_lt (ind _ ?_)
 intro v hv u hu e
 have err:=paletteIndependent i j ij _ (mem_filter.mp hv).2 _ (mem_filter.mp hu).2
 rw[hom _ _ e]at err;contradiction
theorem projection (R:V→ V→ Prop) [DecidableRel R] (wn:∀v,0≤ w v)(one:(∑v,w v)=1)
 (hom:∀v u,R v u→ legal (c v) (c u)=true)
 (solution:∃s:J→ℝ,(∀j,0≤ s j ∧ s j≤ fibreMass c w j) ∧ (∑j,s j)=1/2 ∧ 50*score s≤1):
 ∃f:V→ℝ,(∀v,0≤ f v ∧ f v≤ w v) ∧ (∑v,f v)=1/2 ∧ 25*(∑v,∑u,if R v u then f v*f u else 0)≤1:=by
 classical
 let m:=fibreMass c w
 have mn(i):0≤ m i:=by
  unfold m fibreMass;apply sum_nonneg;intro v _
  split_ifs <;> first | exact wn v | exact le_rfl
 have sum:(∑i,m i)=1:=(massSum c w).trans one
 obtain ⟨s,sb,half,pay⟩:=solution
 let r:=fun i=> s i/m i
 have rate(i):0≤ r i ∧ r i≤1 ∧ r i*m i=s i:=by
  refine ⟨div_nonneg (sb i).1 (mn i),?_⟩
  by_cases zero:m i=0
  · have eq:s i=0:=le_antisymm ((sb i).2.trans_eq zero) (sb i).1
    simp [r,zero,eq]
  · exact ⟨(div_le_one (lt_of_le_of_ne (mn i) (Ne.symm zero))).mpr (sb i).2,div_mul_cancel₀ _ zero⟩
 let f:=fun v=> r (c v)*w v
 have nf(v):0≤ f v:=mul_nonneg (rate _).1 (wn _)
 have sizes(i):fibreMass c f i=s i:=by
  calc
   _=r i*m i:=by
    simp only [m,fibreMass,mul_sum]
    apply sum_congr rfl;intro v _
    by_cases h:c v=i <;> simp [h,f]
   _=s i:=(rate i).2.2
 refine ⟨f,fun v=>⟨nf v,by simpa only[one_mul] using mul_le_mul_of_nonneg_right (rate (c v)).2.1 (wn v)⟩,?_,?_⟩
 · rw[←massSum c f];simp_rw[sizes];exact half
 · have dom(v u:V):(if R v u then f v*f u else 0)≤ if legal (c v) (c u)=true then f v*f u else 0:=by
    by_cases rel:R v u
    · simp [rel,hom _ _ rel]
    · simp only[rel,if_false];split_ifs <;> first | exact mul_nonneg (nf _) (nf _) | exact le_rfl
   have b:=sum_le_sum (s:=(univ:Finset V)) (fun v _=> sum_le_sum (s:=(univ:Finset V)) (fun u _=> dom v u))
   rw[modelFubini]at b;simp_rw[sizes]at b;rw[sum_cost]at b;linarith only[b,pay]
end VegaShell325TransferJan2

namespace VegaShellParamsJan2
open Finset VegaShell325NumericJan2 VegaTwoPiecesJan2
private def Degree (δ:ℝ)(w:J→ℝ):Prop:=δ≤ S w ∧ δ≤ T w ∧ (∀i,δ≤ T w-w (y i)+w (z i)) ∧ ∀i,δ≤ S w-w (x i)+w (z i)
theorem scalar (d0min umin hmax K L :ℝ) (base:13/40≤ d0min) (bl:1/2-umin≤ L)
 (sl:1-2*d0min+hmax≤ L)(sk:2+hmax-6*d0min≤ K)(el:L^2+K^2≤4/25) (A B C p r s u q j k v : ℝ)
 (na:0≤ A)(nb:0≤ B)(nc:0≤ C)(np:0≤ p)(nr:0≤ r)(ns:0≤ s)(nu:0≤ u)
 (nq:0≤ q)(nj:0≤ j)(nk:0≤ k)(nv:0≤ v)
 (total:A+B+C+(p+r+s+u)+(q+j+k+v)=1)
 (many:umin≤ A)(tiny:u+v≤ hmax)
 (sh1:d0min≤ p+r+s+u)(sh2:d0min≤ q+j+k+v)
 (d0:d0min≤ q+j+k+v-q+A)(d1:d0min≤ q+j+k+v-j+B)(d2:d0min≤ q+j+k+v-k+C)
 (e0:d0min≤ p+r+s+u-p+A)(e1:d0min≤ p+r+s+u-r+B)(e2:d0min≤ p+r+s+u-s+C)
 (i1:B+p+q≤2/5)(i2:C+p+q≤2/5):
 ∃ aa bb cc dd xx yy:ℝ,
 (0≤ aa ∧ aa≤ r) ∧ (0≤ bb ∧ bb≤ k) ∧ (0≤ cc ∧ cc≤ s) ∧ (0≤ dd ∧ dd≤ j) ∧
 (0≤ xx ∧ xx≤ u) ∧ (0≤ yy ∧ yy≤ v) ∧ aa+bb+cc+dd+xx+yy=1/2-A ∧ 50*bill aa bb cc dd xx yy≤1 :=by
 have coreCap:A+B+C≤7/20:=by linarith only[total,sh1,sh2,base]
 have enough:1/2-A≤ r+k+s+j+u+v:=by
   by_contra! h
   have hA:3/20< A:=by linarith only[h,d0,e0,total,base]
   have hB:1/10< B:=by linarith only[h,total,i2]
   have hC:1/10< C:=by linarith only[h,total,i1]
   linarith only[hA,hB,hC,coreCap]
 apply VegaTwoPiecesJan2.fill r k s j u v (1/2-A) K L nr nk ns nj nu nv
 · linarith only[coreCap,nb,nc]
 · exact enough
 · linarith only[many,bl]
 · linarith only[d0,e0,total,tiny,sl]
 · linarith only[d0,d1,e2,e0,total,tiny,sk]
 · linarith only[d0,d2,e1,e0,total,tiny,sk]
 · exact el
theorem select (η t h K L:ℝ) (base:13/40≤η) (bl:1/2-t≤ L)(sl:1-2*η+h≤ L)(sk:2+h-6*η≤ K)(el:L^2+K^2≤4/25)
 (w:J→ℝ) (nn:∀j,0≤ w j) (mass:∑j,w j=1)
 (large:t≤ w 0 ∨ t≤ w 1 ∨ t≤ w 2)(small:Small w)(sh:Degree η w)(cap:apex w≤ h) :
 ∃f:J→ℝ,(∀j,0≤ f j ∧ f j≤ w j) ∧ (∑j,f j)=1/2 ∧ 50*score f≤1:=by
 obtain ⟨le,ri,xa,ya⟩:=sh
 have m:w 0+w 1+w 2+w 3+w 4+w 5+w 6+w 7+w 8+w 9+w 10=1:=by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at mass
  change w 0+(w 1+(w 2+(w 3+(w 4+(w 5+(w 6+(w 7+(w 8+(w 9+(w 10))))))))))=1 at mass; linarith only[mass]
 rcases large with b|b|b
 ·
  have pv0:=xa 0;have qv0:=ya 0
  have pv1:=xa 1;have qv1:=ya 1
  have pv2:=xa 2;have qv2:=ya 2
  obtain ⟨aa,bb,cc,dd,xx,yy,ba,bbd,bc,bd,bx,byy,sum,fee⟩:=scalar η t h K L base bl sl sk el (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) (nn 0) (nn 1) (nn 2) (nn 3) (nn 4) (nn 5) (nn 6) (nn 7) (nn 8) (nn 9) (nn 10) (by linarith only[m]) b cap (by simp only[S,T] at le ri;linarith only[le,ri]) (by simp only[S,T] at le ri;linarith only[le,ri])
   (by change η≤ T w-w 7+w 0 at pv0;unfold T at pv0;linarith only[pv0]) (by change η≤ T w-w 8+w 1 at pv1;unfold T at pv1;linarith only[pv1]) (by change η≤ T w-w 9+w 2 at pv2;unfold T at pv2;linarith only[pv2]) (by change η≤ S w-w 3+w 0 at qv0;unfold S at qv0;linarith only[qv0]) (by change η≤ S w-w 4+w 1 at qv1;unfold S at qv1;linarith only[qv1]) (by change η≤ S w-w 5+w 2 at qv2;unfold S at qv2;linarith only[qv2]) (small 0 1 (by decide)) (small 0 2 (by decide))
  refine ⟨![w 0,0,0,0,aa,cc,xx,0,dd,bb,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sum]
  · change 50*((w 0)*(0)+(0)*(0)+(0)*(w 0)+(w 0)*((0)+(0))+(0)*((aa)+(dd))+(0)*((cc)+(bb))+((0)+(aa)+(cc)+(xx))*((0)+(dd)+(bb)+(yy))-((0)*(0)+(aa)*(dd)+(cc)*(bb)))≤1;unfold bill at fee;nlinarith only[fee]
 ·
  have pv1:=xa 1;have qv1:=ya 1
  have pv2:=xa 2;have qv2:=ya 2
  have pv0:=xa 0;have qv0:=ya 0
  obtain ⟨aa,bb,cc,dd,xx,yy,ba,bbd,bc,bd,bx,byy,sum,fee⟩:=scalar η t h K L base bl sl sk el (w 1) (w 2) (w 0) (w 4) (w 5) (w 3) (w 6) (w 8) (w 9) (w 7) (w 10) (nn 1) (nn 2) (nn 0) (nn 4) (nn 5) (nn 3) (nn 6) (nn 8) (nn 9) (nn 7) (nn 10) (by linarith only[m]) b cap (by simp only[S,T] at le ri;linarith only[le,ri]) (by simp only[S,T] at le ri;linarith only[le,ri])
   (by change η≤ T w-w 8+w 1 at pv1;unfold T at pv1;linarith only[pv1]) (by change η≤ T w-w 9+w 2 at pv2;unfold T at pv2;linarith only[pv2]) (by change η≤ T w-w 7+w 0 at pv0;unfold T at pv0;linarith only[pv0]) (by change η≤ S w-w 4+w 1 at qv1;unfold S at qv1;linarith only[qv1]) (by change η≤ S w-w 5+w 2 at qv2;unfold S at qv2;linarith only[qv2]) (by change η≤ S w-w 3+w 0 at qv0;unfold S at qv0;linarith only[qv0]) (small 1 2 (by decide)) (small 1 0 (by decide))
  refine ⟨![0,w 1,0,cc,0,aa,xx,bb,0,dd,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sum]
  · change 50*((0)*(w 1)+(w 1)*(0)+(0)*(0)+(0)*((cc)+(bb))+(w 1)*((0)+(0))+(0)*((aa)+(dd))+((cc)+(0)+(aa)+(xx))*((bb)+(0)+(dd)+(yy))-((cc)*(bb)+(0)*(0)+(aa)*(dd)))≤1;unfold bill at fee;nlinarith only[fee]
 ·
  have pv2:=xa 2;have qv2:=ya 2
  have pv0:=xa 0;have qv0:=ya 0
  have pv1:=xa 1;have qv1:=ya 1
  obtain ⟨aa,bb,cc,dd,xx,yy,ba,bbd,bc,bd,bx,byy,sum,fee⟩:=scalar η t h K L base bl sl sk el (w 2) (w 0) (w 1) (w 5) (w 3) (w 4) (w 6) (w 9) (w 7) (w 8) (w 10) (nn 2) (nn 0) (nn 1) (nn 5) (nn 3) (nn 4) (nn 6) (nn 9) (nn 7) (nn 8) (nn 10) (by linarith only[m]) b cap (by simp only[S,T] at le ri;linarith only[le,ri]) (by simp only[S,T] at le ri;linarith only[le,ri])
   (by change η≤ T w-w 9+w 2 at pv2;unfold T at pv2;linarith only[pv2]) (by change η≤ T w-w 7+w 0 at pv0;unfold T at pv0;linarith only[pv0]) (by change η≤ T w-w 8+w 1 at pv1;unfold T at pv1;linarith only[pv1]) (by change η≤ S w-w 5+w 2 at qv2;unfold S at qv2;linarith only[qv2]) (by change η≤ S w-w 3+w 0 at qv0;unfold S at qv0;linarith only[qv0]) (by change η≤ S w-w 4+w 1 at qv1;unfold S at qv1;linarith only[qv1]) (small 2 0 (by decide)) (small 2 1 (by decide))
  refine ⟨![0,0,w 2,aa,cc,0,xx,dd,bb,0,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sum]
  · change 50*((0)*(0)+(0)*(w 2)+(w 2)*(0)+(0)*((aa)+(dd))+(0)*((cc)+(bb))+(w 2)*((0)+(0))+((aa)+(cc)+(0)+(xx))*((dd)+(bb)+(0)+(yy))-((aa)*(dd)+(cc)*(bb)+(0)*(0)))≤1;unfold bill at fee;nlinarith only[fee]
end VegaShellParamsJan2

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

namespace VegaTailLiteBasisJan2
open Finset VegaRankJan2
private abbrev V (I:Type):=I ⊕ Fin 8
private abbrev Clock:=(Fin 3×ℕ) ⊕ Fin 8
private def same (i:Fin 3)(p:Fin 8):Bool:=decide (p.val<6 ∧ p.val%3=i.val)
private def tail(p q:Fin 8):Bool:=decide ((p.val<6 ∧ q.val<6 ∧ ((p.val+1)%6=q.val ∨ (q.val+1)%6=p.val)) ∨
 (p.val=6 ∧ (q.val=0∨q.val=4∨q.val=2∨q.val=7)) ∨ (q.val=6 ∧ (p.val=0∨p.val=4∨p.val=2∨p.val=7)) ∨
 (p.val=7 ∧ (q.val=3∨q.val=1∨q.val=5∨q.val=6)) ∨ (q.val=7 ∧ (p.val=3∨p.val=1∨p.val=5∨p.val=6)))
private def liftClk {I:Type}(c:I→Fin 3)(k:I→ℕ):V I→Clock:= Sum.elim (fun p=>.inl (c p,k p)) Sum.inr
private def edge : Clock→Clock→Prop
  | .inl a,.inl b => (b.1=a.1+1 ∧ a.2< b.2) ∨ (a.1=b.1+1 ∧ b.2< a.2)
  | .inl a,.inr q | .inr q,.inl a => same a.1 q=true
  | .inr p,.inr q => tail p q=true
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
  intro p q;fin_cases p <;> fin_cases q <;> simp +decide [adjV,tail]
theorem hom (i:ℕ)(hi:0 < i) (v u:V (Core i))(e:adjV i v u):
    edge (liftClk (shade i) (whenAt i) v) (liftClk (shade i) (whenAt i) u) := by
  rcases v with v|v <;> rcases u with u|u
  · exact (circ_iff i hi v u).mp e
  · exact mixed i v u e
  · exact mixed i u v e
  · exact shell v u e
end VegaTailLiteBasisJan2

namespace VegaShellMarksJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2
open scoped Classical
lemma circ_linear (i:ℕ)(hi:0< i)(p q:Core i):
 circ i p q ↔ (p.val+i≤ q.val ∧ q.val≤ p.val+2*i-1) ∨ (q.val+i≤ p.val ∧ p.val≤ q.val+2*i-1):=by
 have hp:=p.isLt;have hq:=q.isLt;unfold circ
 by_cases ord:p.val≤ q.val
 · rw[remF ord hq];omega
 · rw[remB (by omega) hp];omega
private def r (i:ℕ)(k:Fin (i-1)):Core i:=⟨k.val,by have hk:=k.isLt;omega⟩
private def rp (i:ℕ)(k:Fin (i-1)):Core i:=⟨k.val+1,by have hk:=k.isLt;omega⟩
private def b (i:ℕ)(k:Fin (i-1)):Core i:=⟨i+k.val,by have hk:=k.isLt;omega⟩
private def bp (i:ℕ)(k:Fin (i-1)):Core i:=⟨i+k.val+1,by have hk:=k.isLt;omega⟩
private def g (i:ℕ)(k:Fin (i-1)):Core i:=⟨2*i+k.val,by have hk:=k.isLt;omega⟩
private def tuple (i:ℕ)(a:Fin 3)(k:Fin (i-1)):Fin 3 → Core i:=
 ![![r i k,b i k,g i k],![b i k,g i k,rp i k],![g i k,rp i k,bp i k]] a
private noncomputable def deg (i:ℕ)(w:V (Core i)→ℝ)(p:V (Core i)):ℝ:=
 ∑v,if adjV i p v then w v else 0
theorem mark_inj (i:ℕ):Function.Injective (fun c:Fin 3×Fin (i-1)=> tuple i c.1 c.2 1):=by
 rintro ⟨a,k⟩ ⟨b0,l⟩ h
 have ii:=k.isLt;have jj:=l.isLt
 have z:=congrArg Fin.val h
 fin_cases a <;> fin_cases b0
 · change i+k.val=i+l.val at z
   have kl:k=l:=Fin.ext (by omega);subst l;rfl
 · change i+k.val=2*i+l.val at z
   exfalso;omega
 · change i+k.val=l.val+1 at z
   exfalso;omega
 · change 2*i+k.val=i+l.val at z
   exfalso;omega
 · change 2*i+k.val=2*i+l.val at z
   have kl:k=l:=Fin.ext (by omega);subst l;rfl
 · change 2*i+k.val=l.val+1 at z
   exfalso;omega
 · change k.val+1=i+l.val at z
   exfalso;omega
 · change k.val+1=2*i+l.val at z
   exfalso;omega
 · change k.val+1=l.val+1 at z
   have kl:k=l:=Fin.ext (by omega);subst l;rfl

theorem coreCount (i:ℕ)(hi:0< i)(k:Fin (i-1))(a:Fin 3)(v:Core i):
 (∑j:Fin 3,if adjV i (.inl (tuple i a k j)) (.inl v) then (1:ℕ) else 0)=
  1+(if v=tuple i a k 1 then 1 else 0):=by
 classical
 have kl:=k.isLt;have vl:=v.isLt
 have f (p:Core i): adjV i (.inl p) (.inl v) ↔
  (p.val+i≤ v.val ∧ v.val≤ p.val+2*i-1) ∨ (v.val+i≤ p.val ∧ p.val≤ v.val+2*i-1):=circ_linear i hi p v
 simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,f,Fin.ext_iff]
 fin_cases a
 · change (if (((k.val)+i≤ v.val ∧ v.val≤(k.val)+2*i-1) ∨ (v.val+i≤(k.val) ∧ (k.val)≤ v.val+2*i-1)) then 1 else 0)+((if (((i+k.val)+i≤ v.val ∧ v.val≤(i+k.val)+2*i-1) ∨ (v.val+i≤(i+k.val) ∧ (i+k.val)≤ v.val+2*i-1)) then 1 else 0)+(if (((2*i+k.val)+i≤ v.val ∧ v.val≤(2*i+k.val)+2*i-1) ∨ (v.val+i≤(2*i+k.val) ∧ (2*i+k.val)≤ v.val+2*i-1)) then 1 else 0))=1+(if v.val=i+k.val then 1 else 0)
   split_ifs <;> omega
 · change (if (((i+k.val)+i≤ v.val ∧ v.val≤(i+k.val)+2*i-1) ∨ (v.val+i≤(i+k.val) ∧ (i+k.val)≤ v.val+2*i-1)) then 1 else 0)+((if (((2*i+k.val)+i≤ v.val ∧ v.val≤(2*i+k.val)+2*i-1) ∨ (v.val+i≤(2*i+k.val) ∧ (2*i+k.val)≤ v.val+2*i-1)) then 1 else 0)+(if (((k.val+1)+i≤ v.val ∧ v.val≤(k.val+1)+2*i-1) ∨ (v.val+i≤(k.val+1) ∧ (k.val+1)≤ v.val+2*i-1)) then 1 else 0))=1+(if v.val=2*i+k.val then 1 else 0)
   split_ifs <;> omega
 · change (if (((2*i+k.val)+i≤ v.val ∧ v.val≤(2*i+k.val)+2*i-1) ∨ (v.val+i≤(2*i+k.val) ∧ (2*i+k.val)≤ v.val+2*i-1)) then 1 else 0)+((if (((k.val+1)+i≤ v.val ∧ v.val≤(k.val+1)+2*i-1) ∨ (v.val+i≤(k.val+1) ∧ (k.val+1)≤ v.val+2*i-1)) then 1 else 0)+(if (((i+k.val+1)+i≤ v.val ∧ v.val≤(i+k.val+1)+2*i-1) ∨ (v.val+i≤(i+k.val+1) ∧ (i+k.val+1)≤ v.val+2*i-1)) then 1 else 0))=1+(if v.val=k.val+1 then 1 else 0)
   split_ifs <;> omega

theorem shellCount (i:ℕ)(k:Fin (i-1))(a:Fin 3)(t:Fin 8):
 (∑j:Fin 3,if adjV i (.inl (tuple i a k j)) (.inr t) then (1:ℕ) else 0)=if t.val<6 then 1 else 0:=by
 classical
 have hk:=k.isLt
 have z (p:Core i):adjV i (.inl p) (.inr t) ↔
  (((t.val=0∨t.val=3)∧p.val< i)∨((t.val=4∨t.val=1)∧i≤ p.val∧p.val<2*i)∨((t.val=2∨t.val=5)∧2*i≤ p.val)):=Iff.rfl
 simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,z]
 fin_cases a
 · change (if (((t.val=0∨t.val=3)∧(k.val)< i)∨((t.val=4∨t.val=1)∧i≤(k.val)∧(k.val)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(k.val))) then 1 else 0)+((if (((t.val=0∨t.val=3)∧(i+k.val)< i)∨((t.val=4∨t.val=1)∧i≤(i+k.val)∧(i+k.val)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(i+k.val))) then 1 else 0)+(if (((t.val=0∨t.val=3)∧(2*i+k.val)< i)∨((t.val=4∨t.val=1)∧i≤(2*i+k.val)∧(2*i+k.val)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(2*i+k.val))) then 1 else 0))=if t.val<6 then 1 else 0
   have tt:=t.isLt;split_ifs <;> omega
 · change (if (((t.val=0∨t.val=3)∧(i+k.val)< i)∨((t.val=4∨t.val=1)∧i≤(i+k.val)∧(i+k.val)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(i+k.val))) then 1 else 0)+((if (((t.val=0∨t.val=3)∧(2*i+k.val)< i)∨((t.val=4∨t.val=1)∧i≤(2*i+k.val)∧(2*i+k.val)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(2*i+k.val))) then 1 else 0)+(if (((t.val=0∨t.val=3)∧(k.val+1)< i)∨((t.val=4∨t.val=1)∧i≤(k.val+1)∧(k.val+1)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(k.val+1))) then 1 else 0))=if t.val<6 then 1 else 0
   have tt:=t.isLt;split_ifs <;> omega
 · change (if (((t.val=0∨t.val=3)∧(2*i+k.val)< i)∨((t.val=4∨t.val=1)∧i≤(2*i+k.val)∧(2*i+k.val)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(2*i+k.val))) then 1 else 0)+((if (((t.val=0∨t.val=3)∧(k.val+1)< i)∨((t.val=4∨t.val=1)∧i≤(k.val+1)∧(k.val+1)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(k.val+1))) then 1 else 0)+(if (((t.val=0∨t.val=3)∧(i+k.val+1)< i)∨((t.val=4∨t.val=1)∧i≤(i+k.val+1)∧(i+k.val+1)<2*i)∨((t.val=2∨t.val=5)∧2*i≤(i+k.val+1))) then 1 else 0))=if t.val<6 then 1 else 0
   have tt:=t.isLt;split_ifs <;> omega
end VegaShellMarksJan2

namespace VegaShellApexJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShellMarksJan2
open scoped Classical
private noncomputable def C (i:ℕ)(w:V (Core i)→ℝ):ℝ:=∑p:Core i,w (.inl p)
private def H (i:ℕ)(w:V (Core i)→ℝ):ℝ:=w (.inr 6)+w (.inr 7)
/-- Three exact neighbourhoods miss just the two apices and count exactly their identified core mark twice. -/
theorem count (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(one:∑p,w p=1)(a:Fin 3)(k:Fin (i-1)):
 (∑j:Fin 3,deg i w (.inl (tuple i a k j)))=1-H i w+w (.inl (tuple i a k 1)):=by
 classical
 let mark:V (Core i):=.inl (tuple i a k 1)
 have p(v:V (Core i)):(∑j:Fin 3,if adjV i (.inl (tuple i a k j)) v then w v else 0)=
  w v-(if v=.inr 6 then w v else 0)-(if v=.inr 7 then w v else 0)+(if v=mark then w v else 0):=by
   have product : (∑j:Fin 3,if adjV i (.inl (tuple i a k j)) v then w v else 0)=
     (((∑j:Fin 3,if adjV i (.inl (tuple i a k j)) v then (1:ℕ) else 0):ℕ):ℝ)*w v:=by
    push_cast;rw[sum_mul];apply sum_congr rfl;intro j _;split_ifs <;> simp
   rw[product]
   cases v with
   | inl v =>
    rw[coreCount i hi];by_cases eq:v=tuple i a k 1 <;> simp [eq,mark] <;> ring
   | inr t =>
    rw[shellCount];fin_cases t <;> norm_num +decide [mark] <;> intro eos <;> cases eos
 unfold deg;rw[sum_comm];simp_rw[p];simp only[Finset.sum_add_distrib,Finset.sum_sub_distrib,one]
 simp [H,mark] <;> ring
/-- The factor 3(i-1) comes from genuinely distinct marks (all core sites except two).
The degree condition is needed at the three marked triads, not at every outside vertex. -/
theorem mass (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:∑p,w p=1)(δ:ℝ)
 (lower:∀p:Core i,δ≤ deg i w (.inl p)):
 (3*((i-1:ℕ):ℝ))*(H i w+3*δ-1)≤ C i w:=by
 classical
 let V0:=Fin 3×Fin (i-1)
 let f:V0↪Core i:=⟨fun v=> tuple i v.1 v.2 1,mark_inj i⟩
 have per(v:V0):H i w+3*δ-1≤ w (.inl (f v)):=by
   have a:=sum_le_sum (s:=(univ:Finset (Fin 3))) (fun j _=> lower (tuple i v.1 v.2 j))
   rw[count i hi w one]at a;simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]at a
   change H i w+3*δ-1≤ w (.inl (tuple i v.1 v.2 1));linarith only[a]
 have each:=sum_le_sum (s:=(univ:Finset V0)) (fun v _=> per v)
 have size:Fintype.card V0=3*(i-1):=by simp [V0]
 have cover:(∑v:V0,w (.inl (f v)))≤ C i w:=by
   unfold C
   calc
    _=∑v∈univ.map f,w (.inl v):=by rw[sum_map]
    _≤ _ :=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _=> wn _)
 simp only [sum_const,card_univ,size,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] at each
 exact each.trans cover
end VegaShellApexJan2

namespace VegaShellModelJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShell325NumericJan2
open VegaShell325TransferJan2 ErdosRealGraphTemplate29 VegaShellApexJan2
open scoped Classical
private def shell (t:Fin 8):J:=![7,4,9,3,8,5,6,10] t
private def label (i:ℕ):V (Core i)→ J:=Sum.elim (fun p=> z (shade i p)) shell
private lemma co:∀a b:Fin 3,a≠ b→ legal (z a) (z b)=true:=by decide +kernel
private lemma cd:∀a:Fin 3,a≠ a+1:=by decide
private lemma mixed:∀a:Fin 3,∀p:Fin 8,same a p=true→ legal (z a) (shell p)=true ∧ legal (shell p) (z a)=true:=by decide +kernel
private lemma ou:∀p q:Fin 8,tail p q=true→ legal (shell p) (shell q)=true:=by decide +kernel
theorem map (i:ℕ)(hi:0< i) (u v:V (Core i))(e:adjV i u v):legal (label i u) (label i v)=true:=by
 have h:=hom i hi u v e
 rcases u with u|u <;> rcases v with v|v
 · apply co;intro eq; rcases h with l|r
   · exact cd _ (eq▸l.1)
   · exact cd _ (eq▸r.1)
 · exact (mixed _ _ h).1
 · exact (mixed _ _ h).2
 · exact ou _ _ h
lemma shell_inj : Function.Injective shell:=by decide +kernel
lemma disj :∀j:Fin 3,∀t:Fin 8,z j≠ shell t:=by decide +kernel
lemma core_inj:Function.Injective z:=by decide +kernel
lemma shellMass (i:ℕ)(w:V (Core i)→ℝ)(t:Fin 8):fibreMass (label i) w (shell t)=w (.inr t):=by
 classical
 unfold fibreMass;rw[Fintype.sum_sum_type]
 have a(p:Core i):label i (.inl p)≠ shell t:=disj _ _
 have b(q:Fin 8):label i (.inr q)=shell t ↔ q=t:=shell_inj.eq_iff
 simp [a,b]
lemma coreMass (i:ℕ)(w:V (Core i)→ℝ):core (fibreMass (label i) w)=C i w:=by
 let m:=fibreMass (label i) w
 have sz: (∑j,m j)=∑j,w j:=massSum _ _
 rw[sum11, Fintype.sum_sum_type]at sz
 have out:(∑t:Fin 8,w (.inr t))=m 7+(m 4+(m 9+(m 3+(m 8+(m 5+(m 6+m 10)))))):=by
   change (∑t:Fin 8,w (.inr t))=fibreMass (label i) w (shell 0)+(fibreMass (label i) w (shell 1)+(fibreMass (label i) w (shell 2)+(fibreMass (label i) w (shell 3)+(fibreMass (label i) w (shell 4)+(fibreMass (label i) w (shell 5)+(fibreMass (label i) w (shell 6)+fibreMass (label i) w (shell 7)))))))
   simp_rw[shellMass];simp only[Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero];rfl
 rw[out]at sz;change m 0+m 1+m 2=∑p:Core i,w (.inl p);linarith only[sz]
lemma apMass (i:ℕ)(w:V (Core i)→ℝ):apex (fibreMass (label i) w)=H i w:=by
 change fibreMass (label i) w (shell 6)+fibreMass (label i) w (shell 7)=_;rw[shellMass,shellMass];rfl
private noncomputable def degQ (w:J→ℝ)(j:J):ℝ:=∑q,if legal j q=true then w q else 0
lemma row (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(v:V (Core i)):
 VegaShellMarksJan2.deg i w v≤ degQ (fibreMass (label i) w) (label i v):=by
 classical
 unfold VegaShellMarksJan2.deg degQ
 have f(j:J): (if legal (label i v) j=true then fibreMass (label i) w j else 0)=
  ∑u,if label i u=j then (if legal (label i v) (label i u)=true then w u else 0) else 0:=by
   by_cases rel:legal (label i v) j=true
   · simp only[rel,if_true,fibreMass];apply sum_congr rfl;intro u _
     by_cases eq:label i u=j <;> simp [eq,rel]
   · simp only[rel,if_false];symm;apply sum_eq_zero;intro u _
     by_cases eq:label i u=j <;> simp [eq,rel]
 simp_rw[f];rw[sum_comm];simp only[Finset.sum_ite_eq,mem_univ,if_true]
 apply sum_le_sum;intro u _
 by_cases rel:adjV i v u
 · simp [rel,map i hi _ _ rel]
 · simp only[rel,if_false];split_ifs <;> first | exact wn _ | exact le_rfl
set_option maxHeartbeats 1500000 in
lemma degreeForms (w:J→ℝ)(δ:ℝ)(low:∀t:Fin 8,δ≤ degQ w (shell t)):VegaShellParamsJan2.Degree δ w:=by
 have apexL:=low 7;have apexR:=low 6
 have Q1:=low 1;have Q2:=low 2;have Q3:=low 3;have Q4:=low 4;have Q5:=low 5;have Q0:=low 0
 change δ≤ degQ w 10 at apexL
 change δ≤ degQ w 6 at apexR
 change δ≤ degQ w 7 at Q0
 change δ≤ degQ w 4 at Q1
 change δ≤ degQ w 9 at Q2
 change δ≤ degQ w 3 at Q3
 change δ≤ degQ w 8 at Q4
 change δ≤ degQ w 5 at Q5
 unfold degQ at apexL apexR Q0 Q1 Q2 Q3 Q4 Q5;simp only[sum11] at apexL apexR Q0 Q1 Q2 Q3 Q4 Q5
 norm_num +decide [shell,legal] at apexL apexR Q0 Q1 Q2 Q3 Q4 Q5
 refine ⟨?_,?_,?_,?_⟩
 · unfold S;linarith only[apexR,apexL]
 · unfold T;linarith only[apexL,apexR]
 · intro j;fin_cases j <;> unfold T <;> first
   | change δ≤ w 7+w 8+w 9+w 10-w 7+w 0;linarith only[Q3,Q0]
   | change δ≤ w 7+w 8+w 9+w 10-w 8+w 1;linarith only[Q1,Q4]
   | change δ≤ w 7+w 8+w 9+w 10-w 9+w 2;linarith only[Q5,Q2]
 · intro j;fin_cases j <;> unfold S <;> first
   | change δ≤ w 3+w 4+w 5+w 6-w 3+w 0;linarith only[Q3,Q0]
   | change δ≤ w 3+w 4+w 5+w 6-w 4+w 1;linarith only[Q1,Q4]
   | change δ≤ w 3+w 4+w 5+w 6-w 5+w 2;linarith only[Q5,Q2]
theorem physicalDegree (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(δ:ℝ)
 (lower:∀p:Fin 8,δ≤ VegaShellMarksJan2.deg i w (.inr p)):
 VegaShellParamsJan2.Degree δ (fibreMass (label i) w):=
 degreeForms _ _ (fun t=>(lower t).trans (row i hi w wn (.inr t)))
end VegaShellModelJan2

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

namespace VegaShellShoreJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShell325NumericJan2
open VegaShell325TransferJan2 ErdosRealGraphTemplate29 VegaShellModelJan2
open scoped Classical
private def side (l:Bool)(q:Fin 8):Bool:=if l then decide ((VegaShellModelJan2.shell q).val≤6) else decide (7≤(VegaShellModelJan2.shell q).val)
private def spoke (l:Bool)(k:Fin 3):Fin 8:=if l then ![3,1,5] k else ![0,4,2] k
private def shore (l:Bool)(m:J→ℝ):ℝ:=if l then S m else T m
private def keep (w:Fin 8→ℝ)(l:Bool)(q:Fin 8):ℝ:=if side l q=true then w q else 0
private lemma oneSpoke:∀l:Bool,∀k:Fin 3,∀q:Fin 8,legal (z k) (VegaShellModelJan2.shell q)=true→side l q=true→q=spoke l k:=by decide +kernel
private lemma nilShore:∀l:Bool,∀p q:Fin 8,side l p=true→side l q=true→legal (VegaShellModelJan2.shell p) (VegaShellModelJan2.shell q)=false:=by decide +kernel
private lemma cSym:∀a b:J,legal a b=legal b a:=by decide +kernel
private lemma xlab:∀j:Fin 3,VegaShellModelJan2.shell (spoke true j)=x j:=by decide +kernel
private lemma ylab:∀j:Fin 3,VegaShellModelJan2.shell (spoke false j)=y j:=by decide +kernel
theorem mkeep (i:ℕ)(w:V (Core i)→ℝ)(l:Bool): (∑q,keep (fun t=> w (.inr t)) l q)=shore l (fibreMass (label i) w):=by
 let m:=fibreMass (label i) w
 have hb:∀q:Fin 8,m (VegaShellModelJan2.shell q)=w (.inr q):=shellMass _ _
 have h0:=hb 0;have h1:=hb 1;have h2:=hb 2;have h3:=hb 3;have h4:=hb 4;have h5:=hb 5;have h6:=hb 6;have h7:=hb 7
 change m 7=w (.inr 0) at h0;change m 4=w (.inr 1) at h1;change m 9=w (.inr 2) at h2;change m 3=w (.inr 3) at h3
 change m 8=w (.inr 4) at h4;change m 5=w (.inr 5) at h5;change m 6=w (.inr 6) at h6;change m 10=w (.inr 7) at h7
 change _=shore l m
 cases l <;> norm_num +decide [Fin.sum_univ_succ,keep,side,shore, T, S, VegaShellModelJan2.shell]
 · change w (.inr 0)+(w (.inr 2)+(w (.inr 4)+w (.inr 7)))=_;linarith only[h0,h2,h4,h7]
 · change w (.inr 1)+(w (.inr 3)+(w (.inr 5)+w (.inr 6)))=_;linarith only[h1,h3,h5,h6]
lemma one_mix (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)
 (l:Bool)(p:Core i)(s:ℝ)(sn:0≤ s):
 (∑q:Fin 8,if adjV i (.inl p) (.inr q) then s*keep (fun a=> w (.inr a)) l q else 0)
     ≤ s*w (.inr (spoke l (shade i p))):=by
 classical
 apply le_trans (sum_le_sum (g:=fun q:Fin 8=> if q=spoke l (shade i p) then s*w (.inr q) else 0) ?_) (by simp)
 intro q _
 by_cases adj:adjV i (.inl p) (.inr q)
 · rw[if_pos adj]
   by_cases yes:side l q=true
   · have h:=oneSpoke l (shade i p) q (VegaShellModelJan2.map i hi _ _ adj) yes
     rw[if_pos h];simp only[keep,if_pos yes,le_refl]
   · simp only[keep,if_neg yes,mul_zero];split_ifs <;> first | exact mul_nonneg sn (wn _) | exact le_rfl
 · rw[if_neg adj];split_ifs <;> first | exact mul_nonneg sn (wn _) | exact le_rfl
lemma no_shell (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(l:Bool)(p q:Fin 8):
   (if adjV i (.inr p) (.inr q) then keep (fun t=> w (.inr t)) l p*keep (fun t=> w (.inr t)) l q else 0)=0:=by
 by_cases hp:side l p=true <;> by_cases hq:side l q=true
 · have no:¬adjV i (.inr p) (.inr q):=by intro adj;have z:=VegaShellModelJan2.map _ hi _ _ adj;change legal (VegaShellModelJan2.shell p) (VegaShellModelJan2.shell q)=true at z;rw[nilShore l p q hp hq] at z;contradiction
   simp [no]
 all_goals simp [keep,hp,hq]
theorem joinedBill (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(g:Core i→ℝ)(gn:∀j,0≤ g j)
  (l:Bool)(M:ℝ)(cheap:∀j,w (.inr (spoke l j))≤ M):
  let f:V (Core i)→ℝ:=Sum.elim g (keep (fun q=> w (.inr q)) l)
  (∑u,∑v,if adjV i u v then f u*f v else 0)≤ TemplateRealLiftJan2.cost (circ i) g+2*(∑p,g p)*M:=by
  classical
  dsimp only
  let t:=keep (fun q=> w (.inr q)) l
  have one(p:Core i):(∑q:Fin 8,if adjV i (.inl p) (.inr q) then g p*t q else 0)≤ g p*M:=
    (one_mix i hi w wn l p (g p) (gn p)).trans (mul_le_mul_of_nonneg_left (cheap _) (gn _))
  have sym(p:Core i)(q:Fin 8):(if adjV i (.inr q) (.inl p) then t q*g p else 0)=
    (if adjV i (.inl p) (.inr q) then g p*t q else 0):=by rw[mul_comm];rfl
  have sz (p q:Fin 8):(if adjV i (.inr p) (.inr q) then t p*t q else 0)=0:=no_shell _ hi w l _ _
  have bound:=sum_le_sum (s:=(univ:Finset (Core i))) (fun p _=> one p)
  rw[←sum_mul]at bound
  have rev:(∑q:Fin 8,∑p:Core i,if adjV i (.inr q) (.inl p) then t q*g p else 0)=
    ∑p:Core i,∑q:Fin 8,if adjV i (.inl p) (.inr q) then g p*t q else 0:=by
    rw[sum_comm];apply sum_congr rfl;intro p _;apply sum_congr rfl;intro q _;exact sym p q
  have ss:(∑q:Fin 8,∑p:Fin 8,if adjV i (.inr q) (.inr p) then t q*t p else 0)=0:=by simp_rw[sz];simp
  rw[Fintype.sum_sum_type];simp_rw[Fintype.sum_sum_type,sum_add_distrib]
  change TemplateRealLiftJan2.cost (circ i) g+(∑p:Core i,∑q:Fin 8,if adjV i (.inl p) (.inr q) then g p*t q else 0)+
    ((∑q:Fin 8,∑p:Core i,if adjV i (.inr q) (.inl p) then t q*g p else 0)+(∑q:Fin 8,∑p:Fin 8,if adjV i (.inr q) (.inr p) then t q*t p else 0))≤_
  rw[rev,ss];linarith only[bound]
end VegaShellShoreJan2

namespace VegaShellShoreSolveJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShell325NumericJan2
open VegaShell325TransferJan2 ErdosRealGraphTemplate29 VegaShellModelJan2 VegaShellShoreJan2
open scoped Classical
lemma together (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)
 (ind:∀I:Finset (V (Core i)),(∀v∈I,∀u∈I,¬adjV i v u)→(∑v∈I,w v)<2/5)(l:Bool):
 shore l (fibreMass (label i) w)<2/5:=by
 classical
 let ok:V (Core i)→Bool:=Sum.elim (fun _=> false) (side l)
 let I:=univ.filter (fun v=> ok v=true)
 have ir:∀v∈I,∀u∈I,¬adjV i v u:=by
  intro v hv u hu e
  have vside:= (mem_filter.mp hv).2
  have uside:= (mem_filter.mp hu).2
  cases v with
  | inl v => contradiction
  | inr p =>
   cases u with
   | inl u => contradiction
   | inr q =>
    have le:=VegaShellModelJan2.map i hi _ _ e
    change legal (VegaShellModelJan2.shell p) (VegaShellModelJan2.shell q)=true at le
    have tab:∀l:Bool,∀p q:Fin 8, side l p=true→side l q=true→legal (VegaShellModelJan2.shell p) (VegaShellModelJan2.shell q)=false:=by decide +kernel
    rw[tab l p q vside uside] at le; contradiction
 have small:=ind I ir
 change (∑v∈univ.filter (fun u=> ok u=true),w v)<2/5 at small
 rw[Finset.sum_filter,Fintype.sum_sum_type]at small
 have z(p:Core i):(if ok (.inl p)=true then w (.inl p) else 0)=0:=by rfl
 simp_rw[z]at small
 simp only [sum_const_zero,zero_add]at small
 rw[←mkeep];exact small
theorem diluted (i:ℕ)(hi:0< i)(w:Core i→ℝ)(wn:∀j,0≤ w j)(m:ℝ)(mn:0≤ m)(cap:2*m≤∑p,w p):
 ∃g:Core i→ℝ,(∀p,0≤ g p ∧ g p≤ w p) ∧ (∑j,g j)=m ∧ 25*TemplateRealLiftJan2.cost (circ i) g≤4*m^2:=by
 classical
 let C:=∑p,w p
 by_cases zero:C=0
 · have mz:m=0:=by change 2*m≤ C at cap;linarith
   refine ⟨0,fun j=>⟨by simp,wn _⟩,?_,?_⟩
   · simp [mz]
   · simp [mz,TemplateRealLiftJan2.cost]
 have nz:0< C:=lt_of_le_of_ne (sum_nonneg (fun p _=> wn p)) (Ne.symm zero)
 let r:=2*m/C
 have rn:0≤ r:= div_nonneg (by linarith only[mn]) nz.le
 have ru:r≤1:=(div_le_one nz).mpr cap
 have prod:r*C=2*m:=div_mul_cancel₀ _ zero
 obtain ⟨x,box,half,pay⟩:=TemplateRealGammaJan2.weighted i hi w wn
 change (∑j,x j)=C/2 at half;change 25*TemplateRealLiftJan2.cost (circ i) x≤ C^2 at pay
 refine ⟨fun j=> r*x j,fun p=>⟨mul_nonneg rn (box p).1,?_⟩,?_,?_⟩
 · exact (mul_le_of_le_one_left (box p).1 ru).trans (box p).2
 · rw[←mul_sum,half];linarith only[prod]
 · rw[TemplateRealLiftJan2.scaling]
   have pp:=congrArg (fun z:ℝ=> z^2) prod
   nlinarith only[mul_le_mul_of_nonneg_left pay (sq_nonneg r),pp]
lemma peak (m:ℝ):(217/800-m)*m+2*m^2/25≤1/50:=by nlinarith only[sq_nonneg (m-217/1472)]
theorem run (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
 (ind:∀I:Finset (V (Core i)),(∀v∈I,∀u∈I,¬adjV i v u)→(∑v∈I,w v)<2/5)
 (η t:ℝ)(price:1/2+t-η≤217/800)(bounded:∀j:Fin 3,fibreMass (label i) w (z j)≤ t)
 (degree:VegaShellParamsJan2.Degree η (fibreMass (label i) w)):
 ∃f:V (Core i)→ℝ,(∀j,0≤ f j ∧ f j≤ w j) ∧ (∑j,f j)=1/2 ∧
 25*(∑u,∑v,if adjV i u v then f u*f v else 0)≤1:=by
 classical
 let a:=fibreMass (label i) w
 let l:Bool:=decide (T a≤ S a)
 let m:=1/2-shore l a
 have sums:(∑j,a j)=1:=(massSum _ _).trans one
 have tot : core a+S a+T a=1:=by rw[sum11] at sums;unfold core S T;linarith only[sums]
 have less:shore l a<2/5:=together i hi w ind l
 have mn:0≤ m:=by dsimp only[m];linarith only[less]
 have cap:2*m≤ core a:=by
  dsimp only[m,l,shore];by_cases e:T a≤ S a <;> simp only[e,decide_true,decide_false,Bool.false_eq_true,if_false,if_true] <;> linarith only[e,tot]
 change 2*m≤ core (fibreMass (label i) w) at cap;rw[coreMass]at cap
 obtain ⟨g,gb,mg,pg⟩:=diluted i hi (fun p=> w (.inl p)) (fun p=> wn _) m mn cap
 have qbound(j:Fin 3):w (.inr (spoke l j))≤217/800-m:=by
   have E:=shellMass i w (spoke l j);change a (VegaShellModelJan2.shell (spoke l j))=_ at E
   have px:∀j:Fin 3,VegaShellModelJan2.shell (spoke true j)=x j:=by decide +kernel
   have py:∀j:Fin 3,VegaShellModelJan2.shell (spoke false j)=y j:=by decide +kernel
   have d1:=degree.2.2.1 j;have d2:=degree.2.2.2 j
   change η≤ T a-a (y j)+a (z j) at d1;change η≤ S a-a (x j)+a (z j) at d2
   have A:a (z j)≤ t:=bounded j
   by_cases e:T a≤ S a
   · have eq:l=true:=decide_eq_true e
     rw[eq,px] at E
     have fm:m=1/2-S a:=by simp [m,eq,shore]
     rw[eq];linarith only[E,A,d2,fm,price]
   · have eq:l=false:=decide_eq_false e
     rw[eq,py] at E
     have fm:m=1/2-T a:=by simp [m,eq,shore]
     rw[eq];linarith only[E,A,d1,fm,price]
 let k:=keep (fun t=> w (.inr t)) l
 let f:=Sum.elim g k
 have kb(p:Fin 8):0≤ k p ∧ k p≤ w (.inr p):=by
   dsimp only[k,keep];split_ifs <;> first | exact ⟨wn _,le_rfl⟩ | exact ⟨le_rfl,wn _⟩
 refine ⟨f,?_,?_,?_⟩
 · intro j;cases j with | inl p=> exact gb p | inr p=> exact kb p
 · rw[Fintype.sum_sum_type];change (∑p,g p)+(∑q,k q)=1/2
   change (∑p,g p)+(∑q,keep (fun t=> w (.inr t)) l q)=1/2;rw[mg,mkeep];change m+shore l a=1/2;dsimp only[m];ring
 · have b:=joinedBill i hi w wn g (fun p=>(gb p).1) l (217/800-m) qbound
   dsimp only at b;rw[mg]at b
   change (∑u,∑v,if adjV i u v then f u*f v else 0)≤ TemplateRealLiftJan2.cost (circ i) g+2*m*(217/800-m) at b
   nlinarith only[b,pg,peak m]
end VegaShellShoreSolveJan2

namespace VegaShellLiteIndJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2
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
theorem symm (i:ℕ)(hi:0< i) (a b:V (Core i))(e:adjV i a b):adjV i b a:=by
  cases a with
  | inl a=> cases b with
    | inl b=> exact (circ_iff i hi b a).mpr (Or.symm ((circ_iff i hi a b).mp e))
    | inr b=> exact e
  | inr a=> cases b with
    | inl b=> exact e
    | inr b=>
      have tab : ∀p q:Fin 8,tail p q=tail q p:=by decide +kernel
      have sh:∀p q:Fin 8,adjV 1 (.inr p) (.inr q)↔tail p q=true:=by intro p q;simp only[adjV,tail,decide_eq_true_eq]
      apply (sh b a).mpr;rw[tab b a];exact (sh a b).mp e
end VegaShellLiteIndJan2

namespace VegaShellMainJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShell325NumericJan2
open VegaShell325TransferJan2 ErdosRealGraphTemplate29 VegaShellModelJan2 VegaShellApexJan2
open scoped Classical
private def Sol (i:ℕ)(w:V (Core i)→ℝ):Prop:=∃f:V (Core i)→ℝ,(∀j,0≤ f j ∧ f j≤ w j) ∧ (∑j,f j)=1/2 ∧
 25*(∑u,∑v,if adjV i u v then f u*f v else 0)≤1
lemma capacity (i:ℕ)(w:V (Core i)→ℝ)(one:∑j,w j=1)(η:ℝ)(degree:VegaShellParamsJan2.Degree η (fibreMass (label i) w)):
 C i w≤1-2*η:=by
 let m:=fibreMass (label i) w
 have sz:(∑j,m j)=1:=(massSum _ _).trans one
 have tot:core m+S m+T m=1:=by rw[sum11] at sz;unfold core S T;linarith only[sz]
 have a:η≤ S m:=degree.1;have b:η≤ T m:=degree.2.1
 rw[←coreMass];change core m≤_;linarith only[tot,a,b]
theorem bound (i:ℕ)(hi:0< i) (w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
 (η h N:ℝ)(np:0< N)(ni:N≤3*((i-1:ℕ):ℝ))(tiny:0≤ h+3*η-1)(arith:1-2*η≤ N*(h+3*η-1))
 (lower:∀v,η≤ VegaShellMarksJan2.deg i w v):apex (fibreMass (label i) w)≤ h:=by
 rw[apMass]
 have deg:=physicalDegree i hi w wn η (fun p=> lower (.inr p))
 have cap:=capacity i w one η deg
 have marks:=mass i hi w wn one η (fun p=> lower (.inl p))
 by_contra! e
 have yes:0≤ H i w+3*η-1:=by linarith only[e,tiny]
 have inner:=mul_le_mul_of_nonneg_right ni yes
 have diff:=mul_pos np (sub_pos.mpr e)
 nlinarith only[diff,inner,marks,cap,arith]
theorem split (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
 (η t h K L:ℝ) (base:13/40≤η) (bl:1/2-t≤ L)(sl:1-2*η+h≤ L)(sk:2+h-6*η≤ K)(el:L^2+K^2≤4/25)
 (price:1/2+t-η≤217/800)(lower:∀p:Fin 8,η≤ VegaShellMarksJan2.deg i w (.inr p))
 (cap:apex (fibreMass (label i) w)≤ h):Sol i w:=by
 classical
 by_contra! bad
 have ind(I:Finset (V (Core i)))(ok:∀v∈I,∀u∈I,¬adjV i v u):(∑v∈I,w v)<2/5:=by
  by_contra! yes
  exact bad (R27HighAlphaJan2.continuous_razborov_two_fifths (adjV i) (VegaShellLiteIndJan2.symm i hi) (VegaShellLiteIndJan2.tf i hi) w wn one I ok yes)
 let c:=label i
 let m:=fibreMass c w
 have mn(j:J):0≤ m j:=by
  unfold m fibreMass;apply sum_nonneg;intro v _;split_ifs <;> first | exact wn v | exact le_rfl
 have sum:(∑j,m j)=1:=(massSum c w).trans one
 have sh:=physicalDegree i hi w wn η lower
 have sm:=smallFrom c w _ (VegaShellModelJan2.map i hi) ind
 by_cases bigger:t≤ m 0 ∨ t≤ m 1 ∨ t≤ m 2
 · have choice:=VegaShellParamsJan2.select η t h K L base bl sl sk el m mn sum bigger sm sh cap
   exact bad (projection c w _ wn one (VegaShellModelJan2.map i hi) choice)
 · push_neg at bigger
   have slim(j:Fin 3):m (z j)≤ t:=by
    fin_cases j <;> first | exact bigger.1.le | exact bigger.2.1.le | exact bigger.2.2.le
   exact bad (VegaShellShoreSolveJan2.run i hi w wn one ind η t price slim sh)
theorem allFour (i:ℕ)(hi:4≤ i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
 (lower:∀v,83/250≤ VegaShellMarksJan2.deg i w v):Sol i w:=by
 have marks:(9:ℝ)≤3*((i-1:ℕ):ℝ):=by exact_mod_cast (show 9≤3*(i-1) by omega)
 have h:=bound i (by omega) w wn one (83/250) (31/750) 9 (by norm_num) marks (by norm_num) (by norm_num) lower
 exact split i (by omega) w wn one (83/250) (413/4000) (31/750) (37/750) (1587/4000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun p=> lower _) h
theorem allSeven (i:ℕ)(hi:7≤ i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
 (lower:∀v,331/1000≤ VegaShellMarksJan2.deg i w v):Sol i w:=by
 have marks:(18:ℝ)≤3*((i-1:ℕ):ℝ):=by exact_mod_cast (show 18≤3*(i-1) by omega)
 have h:=bound i (by omega) w wn one (331/1000) (9/320) 18 (by norm_num) marks (by norm_num) (by norm_num) lower
 exact split i (by omega) w wn one (331/1000) (409/4000) (9/320) (337/8000) (1591/4000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun p=> lower _) h
theorem allSeventySeven (i:ℕ)(hi:77≤ i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
 (lower:∀v,33/100≤ VegaShellMarksJan2.deg i w v):Sol i w:=by
 have marks:(228:ℝ)≤3*((i-1:ℕ):ℝ):=by exact_mod_cast (show 228≤3*(i-1) by omega)
 have h:=bound i (by omega) w wn one (33/100) (23/2000) 228 (by norm_num) marks (by norm_num) (by norm_num) lower
 exact split i (by omega) w wn one (33/100) (81/800) (23/2000) (63/2000) (319/800) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun p=> lower _) h
end VegaShellMainJan2

namespace VegaShellGraphJan2
open Finset SimpleGraph VegaRankJan2 VegaTailLiteBasisJan2 ErdosRealGraphTemplate29
open scoped Classical
/-- Turning a normalized host theorem into an actual finite floor-half without parity or complete-edge assumptions. -/
theorem transfer {A:Type} [Fintype A] (G:SimpleGraph A)(i:ℕ)(c:A → V (Core i))(hom:∀ v u,G.Adj v u→adjV i (c v) (c u))
 (η:ℝ)(solve:∀w:V (Core i)→ℝ,(∀j,0≤ w j)→(∑j,w j)=1→(∀v,η≤ VegaShellMarksJan2.deg i w v)→VegaShellMainJan2.Sol i w)
 (bounds:∀v,η*(Fintype.card A:ℝ)≤ VegaShellMarksJan2.deg i (weights c) v):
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
  have low(p:V (Core i)):η≤ VegaShellMarksJan2.deg i w p:=by
   have div:VegaShellMarksJan2.deg i w p=VegaShellMarksJan2.deg i (weights c) p/n:=by
    unfold VegaShellMarksJan2.deg;rw[Finset.sum_div];apply sum_congr rfl;intro q _
    by_cases h:adjV i p q <;> simp [h,w]
   rw[div,le_div_iff₀ hn];exact bounds p
  obtain ⟨s,box,half,pay⟩:=solve w nn sz low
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
  nlinarith only[mul_le_mul_of_nonneg_left pay (sq_nonneg n)]
/-- A graph homomorphism bounds each actual degree by the filled host-neighbourhood weight. -/
theorem degree_le {A:Type} [Fintype A](G:SimpleGraph A)[DecidableRel G.Adj](i:ℕ)(c:A→V (Core i))
 (hom:∀v u,G.Adj v u→adjV i (c v) (c u))(v:A):(G.degree v:ℝ)≤ VegaShellMarksJan2.deg i (weights c) (c v):=by
 classical
 let P:V (Core i)→Prop:=fun q=> adjV i (c v) q
 have e:(∑u:A,if G.Adj v u then (1:ℝ) else 0)=G.degree v:=by
  rw[←sum_filter];simp only[Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw[←G.card_neighborFinset_eq_degree,SimpleGraph.neighborFinset_eq_filter]
 have form:VegaShellMarksJan2.deg i (weights c) (c v)=∑u:A,if P (c u) then 1 else 0:=by
  unfold VegaShellMarksJan2.deg;simp_rw[weightsEq]
  let I:Finset (V (Core i)):=univ.filter P
  have t:(∑j∈I,fibreMass c (fun _=>1) j)=∑u∈univ.filter (fun v=> c v∈I),(1:ℝ):=by
   unfold fibreMass;rw[sum_comm,sum_filter]
   apply sum_congr rfl;intro v _;by_cases e:c v∈I <;> simp [e]
  dsimp only[I] at t;rw[sum_filter]at t
  change (∑j,if P j then fibreMass c (fun _=>1) j else 0)=_;rw[t];rw[sum_filter]
  apply sum_congr rfl;intro u _;simp [P]
 rw[←e,form];apply sum_le_sum;intro u _
 by_cases yes:G.Adj v u
 · simp [yes,P,hom _ _ yes]
 · simp only[yes,if_false];split_ifs <;> norm_num
/-- Actual minimum-degree theorem for arbitrary incomplete, not necessarily equal blow-ups. -/
theorem allFour {A:Type} [Fintype A](G:SimpleGraph A)[DecidableRel G.Adj](i:ℕ)(hi:4≤ i)(c:A→V (Core i))
 (sur:Function.Surjective c)(hom:∀v u,G.Adj v u→adjV i (c v) (c u))
 (mindeg:∀v,83*Fintype.card A≤250*G.degree v):
 ∃T:Finset A,T.card=Fintype.card A/2 ∧ 50*(G.induce (T:Set A)).edgeSet.ncard≤(Fintype.card A)^2:=by
 apply transfer G i c hom (83/250) (VegaShellMainJan2.allFour i hi)
 intro p;obtain ⟨v,rfl⟩:=sur p
 have d:(83:ℝ)*Fintype.card A≤250*G.degree v:=by exact_mod_cast mindeg v
 linarith only[d,degree_le G i c hom v]
end VegaShellGraphJan2

namespace VegaVariantCoreJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShell325NumericJan2
open VegaShell325TransferJan2 ErdosRealGraphTemplate29 VegaShellModelJan2 VegaShellMarksJan2 VegaShellApexJan2
open scoped Classical
private noncomputable def colour (i:ℕ)(w:V (Core i)→ℝ)(j:Fin 3):ℝ:=∑p:Core i,if shade i p=j then w (.inl p) else 0
theorem colour_fibre (i:ℕ)(w:V (Core i)→ℝ)(j:Fin 3):fibreMass (label i) w (z j)=colour i w j:=by
 classical
 unfold fibreMass colour;rw[Fintype.sum_sum_type]
 have m(p:Core i):label i (.inl p)=z j ↔ shade i p=j:=core_inj.eq_iff
 have ex(q:Fin 8):label i (.inr q)≠ z j:=Ne.symm (disj j q)
 simp [m,ex]
private lemma safe (i:ℕ)(hi:2≤ i)(k:Fin (i-1))(j:Fin 3):0<(tuple i 1 k j).val ∧ 0<(tuple i 2 k j).val:=by
 fin_cases j
 · change 0< i+k.val ∧ 0<2*i+k.val;omega
 · change 0<2*i+k.val ∧ 0< k.val+1;omega
 · change 0< k.val+1 ∧ 0< i+k.val+1;omega
private lemma mark1(i:ℕ)(k:Fin (i-1)):shade i (tuple i 1 k 1)=2:=by
 change (if 2*i+k.val< i then (0:Fin 3) else if 2*i+k.val<2*i then 1 else 2)=2
 split_ifs <;> first | omega | rfl
private lemma mark2(i:ℕ)(k:Fin (i-1)):shade i (tuple i 2 k 1)=0:=by
 have hk:=k.isLt
 change (if k.val+1< i then (0:Fin 3) else if k.val+1<2*i then 1 else 2)=0
 rw[if_pos (by omega)]
theorem marked (i:ℕ)(hi:2≤ i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)(δ:ℝ)
 (lower:∀p:Core i,0< p.val→δ≤ deg i w (.inl p)):
 ((i-1:ℕ):ℝ)*(H i w+3*δ-1)≤ colour i w 0 ∧ ((i-1:ℕ):ℝ)*(H i w+3*δ-1)≤ colour i w 2:=by
 classical
 have mk (a b:Fin 3)(live:∀k:Fin (i-1),∀j:Fin 3,0<(tuple i a k j).val)(classify:∀k:Fin (i-1),shade i (tuple i a k 1)=b):
    ((i-1:ℕ):ℝ)*(H i w+3*δ-1)≤ colour i w b:=by
  let f:Fin (i-1)↪Core i:=⟨fun k=> tuple i a k 1,fun k k' e=> congrArg Prod.snd ((mark_inj i) (show (fun t:Fin 3×Fin (i-1)=> tuple i t.1 t.2 1) (a,k)=(fun t:Fin 3×Fin (i-1)=> tuple i t.1 t.2 1) (a,k') from e))⟩
  have oneMark(k:Fin (i-1)):H i w+3*δ-1≤ w (.inl (f k)):=by
   have e:=sum_le_sum (s:=(univ:Finset (Fin 3))) (fun j _=> lower (tuple i a k j) (live k j))
   rw[count i (by omega) w one]at e;simp only[sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]at e
   change H i w+3*δ-1≤ w (.inl (tuple i a k 1));linarith only[e]
  have low:=sum_le_sum (s:=(univ:Finset (Fin (i-1)))) (fun k _=> oneMark k)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]at low
  apply low.trans
  calc
   (∑k:Fin (i-1),w (.inl (f k)))=∑v∈univ.map f,w (.inl v):=by rw[sum_map]
   _≤∑v∈univ.filter (fun v:Core i=> shade i v=b),w (.inl v):=by
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _=> wn _)
    intro k h; obtain ⟨j,_,rfl⟩:=mem_map.mp h;apply mem_filter.mpr;exact ⟨mem_univ _,classify j⟩
   _=colour i w b:=by unfold colour;rw[sum_filter]
 exact ⟨mk 2 0 (fun k j=>(safe i hi k j).2) (mark2 i),mk 1 2 (fun k j=>(safe i hi k j).1) (mark1 i)⟩
private def lastB(i:ℕ)(hi:2≤ i):Core i:=⟨2*i-1,by omega⟩
private lemma nb (i:ℕ)(hi:2≤ i)(p:Core i):circ i (lastB i hi) p ↔ shade i p=0:=by
 have hp:=p.isLt
 unfold circ shade lastB;dsimp only
 by_cases O:2*i-1≤ p.val
 · rw[remF O hp];split_ifs <;> norm_num <;> omega
 · rw[remB (by omega) (by omega)];split_ifs <;> norm_num <;> omega
private lemma so (i:ℕ)(hi:2≤ i)(j:Fin 8):adjV i (.inl (lastB i hi)) (.inr j) ↔ j=1∨j=4:=by
 fin_cases j <;> simp +decide [adjV,lastB] <;> omega
theorem blueDegree (i:ℕ)(hi:2≤ i)(w:V (Core i)→ℝ):
 deg i w (.inl (lastB i hi))=colour i w 0+fibreMass (label i) w (x 1)+fibreMass (label i) w (y 1):=by
 unfold deg colour;rw[Fintype.sum_sum_type]
 have cor(p:Core i):adjV i (.inl (lastB i hi)) (.inl p) ↔ shade i p=0:=nb i hi p
 simp_rw [cor,so]
 change _=(_ : ℝ)+fibreMass (label i) w (VegaShellModelJan2.shell 1)+fibreMass (label i) w (VegaShellModelJan2.shell 4)
 rw[shellMass,shellMass]
 have sv(f:Fin 8→ℝ):(∑j:Fin 8,if j=(1:Fin 8)∨j=4 then f j else 0)=f 1+f 4:=by
  have jj:∀j:Fin 8,(if j=1∨ j=4 then f j else 0)=(if j=1 then f j else 0)+(if j=4 then f j else 0):=by
   intro j;by_cases a:j=1 <;> by_cases b:j=4 <;> simp [a,b] <;> omega
  simp_rw[jj];simp [sum_add_distrib]
 rw[sv];ring
end VegaVariantCoreJan2

namespace VegaVariantRowsJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShell325NumericJan2
open VegaShell325TransferJan2 ErdosRealGraphTemplate29 VegaShellModelJan2 VegaShellMarksJan2 VegaShellApexJan2 VegaVariantCoreJan2
open scoped Classical
private noncomputable abbrev δ:ℝ:=333/1000
private def Six (η:ℝ)(m:J→ℝ):Prop:=(∀j:Fin 3,η≤ T m-m (y j)+m (z j)) ∧ ∀j:Fin 3,η≤ S m-m (x j)+m (z j)
private def pair (η:ℝ)(m:J→ℝ)(j:Fin 3):ℝ:=T m-m (y j)+m (z j)+(S m-m (x j)+m (z j))-2*η
private def room (m:J→ℝ)(j:Fin 3):ℝ:=S m+T m-m (x j)-m (y j)
private def simple (m:J→ℝ)(j:Fin 3):Prop:=1/2-m (z j)≤ room m j
lemma pairn {η:ℝ}{m:J→ℝ}(six:Six η m)(j:Fin 3):0≤ pair η m j:=by
 unfold pair;linarith only[six.1 j,six.2 j]
lemma pairSum {m:J→ℝ}(η:ℝ)(one:∑j,m j=1):pair η m 0+pair η m 1+pair η m 2=2+apex m-6*η:=by
 rw[sum11]at one;unfold pair S T apex
 change _+_+_=2+(m 6+m 10)-6*η
 change (m 7+m 8+m 9+m 10-m 7+m 0+(m 3+m 4+m 5+m 6-m 3+m 0)-2*η)+
  (m 7+m 8+m 9+m 10-m 8+m 1+(m 3+m 4+m 5+m 6-m 4+m 1)-2*η)+
  (m 7+m 8+m 9+m 10-m 9+m 2+(m 3+m 4+m 5+m 6-m 5+m 2)-2*η)=_
 linarith only[one]
lemma pairRoom {m:J→ℝ}(η:ℝ)(j:Fin 3):room m j=2*η-2*m (z j)+pair η m j:=by unfold room pair;ring
lemma pairOther {m:J→ℝ}(η:ℝ)(one:∑j,m j=1):∀j:Fin 3,
  pair η m (j+1)+pair η m (j+2)=2+apex m-6*η-pair η m j:=by
 intro j;have sz:=pairSum η one
 fin_cases j
 · change pair η m 1+pair η m 2=2+apex m-6*η-pair η m 0;linarith only[sz]
 · change pair η m 2+pair η m 0=2+apex m-6*η-pair η m 1;linarith only[sz]
 · change pair η m 0+pair η m 1=2+apex m-6*η-pair η m 2;linarith only[sz]
lemma forms (m:J→ℝ)(η:ℝ)(low:∀q:Fin 8,q.val<7→η≤ degQ m (VegaShellModelJan2.shell q)):η≤ T m ∧ Six η m:=by
 let m0:=low 0 (by decide);let m1:=low 1 (by decide);let m2:=low 2 (by decide);let m3:=low 3 (by decide)
 let m4:=low 4 (by decide);let m5:=low 5 (by decide);let m6:=low 6 (by decide)
 change η≤ degQ m 7 at m0;change η≤ degQ m 4 at m1;change η≤ degQ m 9 at m2
 change η≤ degQ m 3 at m3;change η≤ degQ m 8 at m4;change η≤ degQ m 5 at m5;change η≤ degQ m 6 at m6
 unfold degQ at m0 m1 m2 m3 m4 m5 m6;simp only[sum11]at m0 m1 m2 m3 m4 m5 m6
 norm_num [legal]at m0 m1 m2 m3 m4 m5 m6
 refine ⟨?_,?_,?_⟩
 · unfold T;linarith only[m6]
 · intro j;fin_cases j <;> unfold T <;> first
   | change η≤ m 7+m 8+m 9+m 10-m 7+m 0;linarith only[m3]
   | change η≤ m 7+m 8+m 9+m 10-m 8+m 1;linarith only[m1]
   | change η≤ m 7+m 8+m 9+m 10-m 9+m 2;linarith only[m5]
 · intro j;fin_cases j <;> unfold S <;> first
   | change η≤ m 3+m 4+m 5+m 6-m 3+m 0;linarith only[m0]
   | change η≤ m 3+m 4+m 5+m 6-m 4+m 1;linarith only[m4]
   | change η≤ m 3+m 4+m 5+m 6-m 5+m 2;linarith only[m2]
lemma totals (m:J→ℝ)(one:∑j,m j=1):core m+S m+T m=1:=by rw[sum11]at one;unfold core S T;linarith only[one]
lemma core_cap {m:J→ℝ}(nn:∀j,0≤ m j)(one:∑j,m j=1)(η:ℝ)(Tbig:η≤ T m)(cycle:Six η m):
 core m≤2-5*η+apex m:=by
 have a:=cycle.2 0;have b:=cycle.2 1;have c:=cycle.2 2
 change η≤ S m-m 3+m 0 at a;change η≤ S m-m 4+m 1 at b;change η≤ S m-m 5+m 2 at c
 have sz:=totals m one
 unfold S T core apex at *
 linarith only[sz,Tbig,a,b,c,nn 10]
lemma unequal (i:ℕ)(hi:3≤ i)(w:V (Core i)→ℝ)(nn:∀j,0≤ w j)(one:∑j,w j=1)
 (site:∀p:Core i,0< p.val→δ≤ deg i w (.inl p))
 (shellLow:∀q:Fin 8,q.val<7→δ≤ deg i w (.inr q)):
 let m:=fibreMass (label i) w
 Six δ m ∧ core m≤335/1000+apex m ∧ apex m≤171/2500 ∧ ∀j:Fin 3,2*apex m-3/1000≤ m (z j):=by
 classical
 let m:=fibreMass (label i) w
 have no(j:J):0≤ m j:=by unfold m fibreMass;apply sum_nonneg;intro q _;split_ifs <;> first | exact nn _ | exact le_rfl
 have sum:(∑j,m j)=1:=(massSum _ _).trans one
 have rows:=forms m δ (fun q h=>(shellLow q h).trans (row i (by omega) w nn (.inr q)))
 have cap:=core_cap no sum δ rows.1 rows.2
 have av:=marked i (by omega) w nn one δ site
 have red:2*apex m-2/1000≤ m 0:=by
  change 2*apex (fibreMass (label i) w)-2/1000≤ fibreMass (label i) w (z 0);rw[colour_fibre,apMass]
  have N:(2:ℝ)≤((i-1:ℕ):ℝ):=by exact_mod_cast (show 2≤ i-1 by omega)
  by_cases g:0≤ H i w+3*δ-1
  · have e:=mul_le_mul_of_nonneg_right N g;unfold δ at *;linarith only[e,av.1]
  · have n:0≤ colour i w 0:=(colour_fibre i w 0).symm ▸ no _;unfold δ at *;linarith only[n,g]
 have green:2*apex m-2/1000≤ m 2:=by
  change 2*apex (fibreMass (label i) w)-2/1000≤ fibreMass (label i) w (z 2);rw[colour_fibre,apMass]
  have N:(2:ℝ)≤((i-1:ℕ):ℝ):=by exact_mod_cast (show 2≤ i-1 by omega)
  by_cases g:0≤ H i w+3*δ-1
  · have e:=mul_le_mul_of_nonneg_right N g;unfold δ at *;linarith only[e,av.2]
  · have n:0≤ colour i w 2:=(colour_fibre i w 2).symm ▸ no _;unfold δ at *;linarith only[n,g]
 have db:=site (lastB i (by omega)) (by change 0<2*i-1;omega)
 rw[blueDegree]at db;rw[←colour_fibre i w 0]at db;change δ≤ m 0+m (x 1)+m (y 1) at db
 have b1:=rows.2.1 1;have b2:=rows.2.2 1;change δ≤ T m-m (y 1)+m 1 at b1;change δ≤ S m-m (x 1)+m 1 at b2
 have total:=totals m sum
 have blue:2*apex m-3/1000≤ m 1:=by
  unfold core at total;unfold δ at db b1 b2
  linarith only[db,b1,b2,total,green]
 have hiH:apex m≤171/2500:=by unfold core δ at cap;linarith only[cap,red,green,blue]
 refine ⟨rows.2,by unfold δ at cap;linarith only[cap],hiH,?_⟩
 intro j;fin_cases j <;> first | change _≤ m 0;linarith only[red] | exact blue | change _≤ m 2;linarith only[green]
end VegaVariantRowsJan2

namespace VegaVariantChooseJan2
open Finset VegaShell325NumericJan2 VegaVariantRowsJan2
private def Ready (h a b room:ℝ):Prop:=
 (1/2-a≤ room ∧ 417/4000≤ a ∧ h≤55/1000) ∨
 (1/2-a≤ room ∧ 107/1000≤ a ∧ (h+2/1000)/3≤ b ∧ h≤171/2500) ∨
 (room≤1/2-a ∧ (1/2-a)-room≤17/4000 ∧ h≤55/1000)
lemma coreOther (w:J→ℝ)(j:Fin 3):core w=w (z j)+w (z (j+1))+w (z (j+2)):=by
 fin_cases j <;> first | change _=w 0+w 1+w 2;rfl | change _=w 1+w 2+w 0;unfold core;ring | change _=w 2+w 0+w 1;unfold core;ring
theorem choose (w:J→ℝ)(one:∑j,w j=1)(six:Six δ w)(ind:Small w)
 (cap:core w≤335/1000+apex w)(hb:apex w≤171/2500)(lower:∀j:Fin 3,2*apex w-3/1000≤ w (z j))
 (large:∃j:Fin 3,417/4000≤ w (z j)):
 ∃j:Fin 3,Ready (apex w) (w (z j)) (pair δ w j) (room w j):=by
 have total:=totals w one
 have pr (j:Fin 3):room w j=666/1000-2*w (z j)+pair δ w j:=by rw[pairRoom δ j];unfold δ;ring
 have sz:=pairSum δ one;unfold δ at sz
 by_cases apexBig:55/1000< apex w
 · have somePair:∃j:Fin 3,(apex w+2/1000)/3≤ pair δ w j:=by
    by_contra! all;linarith only[sz,all 0,all 1,all 2]
   obtain ⟨j,price⟩:=somePair
   have enough:1/2-w (z j)≤ room w j:=by
    have order:=coreOther w j
    apply le_of_not_gt;intro bad
    linarith only[bad,pr j,order,lower (j+1),lower (j+2),cap,price,apexBig]
   exact ⟨j,Or.inr (Or.inl ⟨enough,by linarith only[lower j,apexBig],price,hb⟩)⟩
 · obtain ⟨j,a⟩:=large
   have ah:=le_of_not_gt apexBig
   by_cases e:1/2-w (z j)≤ room w j
   · exact ⟨j,Or.inl ⟨e,a,ah⟩⟩
   by_cases tiny:(1/2-w (z j))-room w j≤17/4000
   · exact ⟨j,Or.inr (Or.inr ⟨(lt_of_not_ge e).le,tiny,ah⟩)⟩
   have dj:∀j:Fin 3,j≠ j+1 ∧ j≠ j+2:=by decide +kernel
   have order:=coreOther w j
   have f:room w j=1-core w-w (x j)-w (y j):=by unfold room;linarith only[total]
   have b1:=ind j (j+1) (dj j).1;have b2:=ind j (j+2) (dj j).2
   have m1:417/4000≤ w (z (j+1)):=by linarith only[tiny,b2,order,f]
   have m2:417/4000≤ w (z (j+2)):=by linarith only[tiny,b1,order,f]
   have little:w (z (j+1))≤166/1000:=by
    linarith only[e,pr j,pairn six j,order,cap,ah,m2]
   have enough:1/2-w (z (j+1))≤ room w (j+1):=by
    linarith only[little,pr (j+1),pairn six (j+1)]
   exact ⟨j+1,Or.inl ⟨enough,m1,ah⟩⟩
end VegaVariantChooseJan2

namespace VegaVariantScalarJan2
open VegaVariantRowsJan2 VegaVariantChooseJan2 VegaTwoPiecesJan2
/-- Keep one complete border; its two ordinarily omitted spokes may be used, in a controlled amount, to repair a shortage. -/
private def Choice (A p r k s j u v q:ℝ):Prop:=∃P Q aa bb cc dd xx yy:ℝ,
 (0≤ P ∧ P≤ p) ∧ (0≤ Q ∧ Q≤ q) ∧ (0≤ aa ∧ aa≤ r) ∧ (0≤ bb ∧ bb≤ k) ∧
 (0≤ cc ∧ cc≤ s) ∧ (0≤ dd ∧ dd≤ j) ∧ (0≤ xx ∧ xx≤ u) ∧ (0≤ yy ∧ yy≤ v) ∧
 P+Q+aa+bb+cc+dd+xx+yy=1/2-A ∧ 50*(bill aa bb cc dd xx yy+P*(A+bb+dd+yy)+Q*(A+aa+cc+xx))≤1
lemma irr (t b:ℝ)(small:0≤ t)(tu:t≤17/4000)(bn:0≤ b)(bu:b≤57/1000):
 (389/1000-b-2*t)^2+(57/1000-b)^2+8*t*(333/1000+b)≤4/25:=by
 have x:0≤892/1000-2*b-12*t:=by linarith only[tu,bu]
 have z:0≤(17/4000-t)*(4*(17/4000+t)+1108/1000):=mul_nonneg (sub_nonneg.mpr tu) (by linarith only[small])
 nlinarith only[mul_nonneg bn x,z]
theorem scalar (A B C p r s u q j k v b:ℝ)
 (na:0≤ A)(nb:0≤ B)(nc:0≤ C)(np:0≤ p)(nr:0≤ r)(ns:0≤ s)(nu:0≤ u)
 (nq:0≤ q)(nj:0≤ j)(nk:0≤ k)(nv:0≤ v)
 (total:A+B+C+(p+r+s+u)+(q+j+k+v)=1)(cap:A+B+C≤335/1000+(u+v))
 (d0:333/1000≤ j+k+v+A)(d1:333/1000≤ q+k+v+B)(d2:333/1000≤ q+j+v+C)
 (e0:333/1000≤ r+s+u+A)(e1:333/1000≤ p+s+u+B)(e2:333/1000≤ p+r+u+C)
 (br:b=(j+k+v+A)+(r+s+u+A)-666/1000)
 (how:Ready (u+v) A b (r+k+s+j+u+v)):Choice A p r k s j u v q:=by
 let h:=u+v;let c:=r+k+s+j;let D:=r+k-s-j;let m:=1/2-A
 have bn:0≤ b:=by linarith only[d0,e0,br]
 have diffl:-(h+2/1000-b)≤ D:=by dsimp only[h,D];linarith only[br,total,d1,e2]
 have diffh:D≤ h+2/1000-b:=by dsimp only[h,D];linarith only[br,total,d2,e1]
 have bu:b≤ h+2/1000:=by linarith only[diffl,diffh]
 have mhi:2*m-c=334/1000+h-b:=by dsimp only[m,c,h];linarith only[br]
 have enough (K L:ℝ)(av:m≤ c+h)(x:m≤ L)(y:2*m-c≤ L)(dl:-K≤ D)(dh:D≤ K)(el:L^2+K^2≤4/25)(hn:h≤171/2500):Choice A p r k s j u v q:=by
  obtain ⟨aa,bb,cc,dd,xx,yy,ba,bbd,bc,bd,bx,byy,sz,fee⟩:=fill r k s j u v m K L nr nk ns nj nu nv
   (by dsimp only[m];dsimp only[h] at hn;linarith only[cap,nb,nc,hn])
   (by dsimp only[c,h] at av;linarith only[av]) x y dl dh el
  exact ⟨0,0,aa,bb,cc,dd,xx,yy,⟨le_rfl,np⟩,⟨le_rfl,nq⟩,ba,bbd,bc,bd,bx,byy,by simpa only[zero_add] using sz,by simpa only[zero_mul,add_zero] using fee⟩
 rcases how with h1|h2|h3
 · obtain ⟨av,lo,hi⟩:=h1;change h≤55/1000 at hi
   refine enough (57/1000) (1583/4000) ?_ ?_ ?_ ?_ ?_ ?_ ?_
   · dsimp only[m,c,h];linarith only[av]
   · dsimp only[m];linarith only[lo]
   · linarith only[mhi,bn,hi]
   · linarith only[diffl,bn,hi]
   · linarith only[diffh,bn,hi]
   · norm_num
   · linarith only[hi]
 · obtain ⟨av,lo,price,hi⟩:=h2;change (h+2/1000)/3≤ b at price;change h≤171/2500 at hi
   refine enough (47/1000) (393/1000) ?_ ?_ ?_ ?_ ?_ ?_ ?_
   · dsimp only[m,c,h];linarith only[av]
   · dsimp only[m];linarith only[lo]
   · linarith only[mhi,price,hi]
   · linarith only[diffl,price,hi]
   · linarith only[diffh,price,hi]
   · norm_num
   · exact hi
 · obtain ⟨av,sh,hi⟩:=h3;change h≤55/1000 at hi
   let t:=m-c-h
   have tn:0≤ t:=by dsimp only[t,m,c,h];linarith only[av]
   have tu:t≤17/4000:=by dsimp only[t,m,c,h];linarith only[sh]
   have spare:t≤ p+q:=by dsimp only[t,m,c,h];dsimp only[h]at hi;linarith only[total,cap,na,hi]
   let P:=min t p;let Q:=t-P
   have pn:0≤ P:=le_min tn np;have pu:P≤ p:=min_le_right _ _
   have qn:0≤ Q:=sub_nonneg.mpr (min_le_left _ _)
   have qu:Q≤ q:=by dsimp only[Q,P];rcases le_total t p with E|E <;> simp only[min_eq_left E,min_eq_right E] <;> linarith only[nq,spare]
   have pq:P+Q=t:=by dsimp only[Q];ring
   have corecost:=with_apices r k s j u v nu nv
   change 8*bill r k s j u v≤(c+2*h)^2+D^2 at corecost
   have cpos:0≤ c+2*h:=by dsimp only[c,h];linarith only[nr,nk,ns,nj,nu,nv]
   have cle:c+2*h≤389/1000-b-2*t:=by dsimp only[t];linarith only[mhi,hi]
   have square:(c+2*h)^2≤(389/1000-b-2*t)^2:=by
    nlinarith only[mul_nonneg (sub_nonneg.mpr cle) (add_nonneg (cpos.trans cle) cpos)]
   have dl:-(57/1000-b)≤ D:=by linarith only[diffl,hi]
   have dh:D≤57/1000-b:=by linarith only[diffh,hi]
   have dSquare:D^2≤(57/1000-b)^2:=by nlinarith only[mul_nonneg (sub_nonneg.mpr dh) (show 0≤57/1000-b+D by linarith only[dl])]
   have pa:P*(A+k+j+v)≤ P*(333/1000+b):=mul_le_mul_of_nonneg_left (by linarith only[br,e0]) pn
   have qa:Q*(A+r+s+u)≤ Q*(333/1000+b):=mul_le_mul_of_nonneg_left (by linarith only[br,d0]) qn
   have add:P*(333/1000+b)+Q*(333/1000+b)=t*(333/1000+b):=by rw[←add_mul,pq]
   have endgame:=irr t b tn tu bn (by linarith only[bu,hi])
   refine ⟨P,Q,r,k,s,j,u,v,⟨pn,pu⟩,⟨qn,qu⟩,⟨nr,le_rfl⟩,⟨nk,le_rfl⟩,⟨ns,le_rfl⟩,⟨nj,le_rfl⟩,⟨nu,le_rfl⟩,⟨nv,le_rfl⟩,?_,?_⟩
   · dsimp only[t,m,c,h]at pq;linarith only[pq]
   · nlinarith only[pa,qa,add,endgame,corecost,square,dSquare]
end VegaVariantScalarJan2

namespace VegaVariantSelectJan2
open Finset VegaShell325NumericJan2 VegaShell325TransferJan2 VegaVariantRowsJan2 VegaVariantChooseJan2 VegaVariantScalarJan2 VegaTwoPiecesJan2
theorem run (w:J→ℝ)(nn:∀j,0≤ w j)(one:∑j,w j=1)(six:Six δ w)(ind:Small w)
 (cap:core w≤335/1000+apex w)(hb:apex w≤171/2500)(lower:∀j:Fin 3,2*apex w-3/1000≤ w (z j))
 (large:∃j:Fin 3,417/4000≤ w (z j)):
 ∃f:J→ℝ,(∀j,0≤ f j ∧ f j≤ w j) ∧ (∑j,f j)=1/2 ∧ 50*score f≤1:=by
 obtain ⟨rot,ready⟩:=VegaVariantChooseJan2.choose w one six ind cap hb lower large
 have total:=totals w one
 dsimp only[core,S,T]at total;dsimp only[core,apex]at cap
 fin_cases rot
 ·
  let b:=pair δ w 0
  have d0:=six.1 0;have e0:=six.2 0
  change 333/1000≤ T w-w 7+w 0 at d0;change 333/1000≤ S w-w 3+w 0 at e0;unfold T at d0;unfold S at e0
  have d1:=six.1 1;have e1:=six.2 1
  change 333/1000≤ T w-w 8+w 1 at d1;change 333/1000≤ S w-w 4+w 1 at e1;unfold T at d1;unfold S at e1
  have d2:=six.1 2;have e2:=six.2 2
  change 333/1000≤ T w-w 9+w 2 at d2;change 333/1000≤ S w-w 5+w 2 at e2;unfold T at d2;unfold S at e2
  have be:b=(w 8)+(w 9)+(w 10)+(w 0)+((w 4)+(w 5)+(w 6)+(w 0))-666/1000:=by dsimp [b,pair,δ,T,S];change (w 7+w 8+w 9+w 10 -w 7+w 0+(w 3+w 4+w 5+w 6-w 3+w 0)-2*(333/1000))=_;ring
  have rm:room w 0=(w 4)+(w 9)+(w 5)+(w 8)+(w 6)+(w 10):=by change (w 3+w 4+w 5+w 6 + (w 7+w 8+w 9+w 10)-w 3-w 7)=_;ring
  change Ready (w 6+w 10) (w 0) b (room w 0) at ready;rw[rm]at ready
  obtain ⟨P,Q,aa,bb,cc,dd,xx,yy,bp,bq,ba,bbd,bc,bd,bx,byy,sz,fee⟩:=VegaVariantScalarJan2.scalar (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8) (w 9) (w 10) b (nn 0) (nn 1) (nn 2) (nn 3) (nn 4) (nn 5) (nn 6) (nn 7) (nn 8) (nn 9) (nn 10) (by linarith only[total]) (by linarith only[cap]) (by linarith only[d0]) (by linarith only[d1]) (by linarith only[d2]) (by linarith only[e0]) (by linarith only[e1]) (by linarith only[e2]) be ready
  refine ⟨![w 0,0,0,P,aa,cc,xx,Q,dd,bb,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact bp | exact bq | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sz]
  · change 50*((w 0)*(0)+(0)*(0)+(0)*(w 0)+(w 0)*((P)+(Q))+(0)*((aa)+(dd))+(0)*((cc)+(bb))+((P)+(aa)+(cc)+(xx))*((Q)+(dd)+(bb)+(yy))-((P)*(Q)+(aa)*(dd)+(cc)*(bb)))≤1;unfold bill at fee;nlinarith only[fee]
 ·
  let b:=pair δ w 1
  have d1:=six.1 1;have e1:=six.2 1
  change 333/1000≤ T w-w 8+w 1 at d1;change 333/1000≤ S w-w 4+w 1 at e1;unfold T at d1;unfold S at e1
  have d2:=six.1 2;have e2:=six.2 2
  change 333/1000≤ T w-w 9+w 2 at d2;change 333/1000≤ S w-w 5+w 2 at e2;unfold T at d2;unfold S at e2
  have d0:=six.1 0;have e0:=six.2 0
  change 333/1000≤ T w-w 7+w 0 at d0;change 333/1000≤ S w-w 3+w 0 at e0;unfold T at d0;unfold S at e0
  have be:b=(w 9)+(w 7)+(w 10)+(w 1)+((w 5)+(w 3)+(w 6)+(w 1))-666/1000:=by dsimp [b,pair,δ,T,S];change (w 7+w 8+w 9+w 10 -w 8+w 1+(w 3+w 4+w 5+w 6-w 4+w 1)-2*(333/1000))=_;ring
  have rm:room w 1=(w 5)+(w 7)+(w 3)+(w 9)+(w 6)+(w 10):=by change (w 3+w 4+w 5+w 6 + (w 7+w 8+w 9+w 10)-w 4-w 8)=_;ring
  change Ready (w 6+w 10) (w 1) b (room w 1) at ready;rw[rm]at ready
  obtain ⟨P,Q,aa,bb,cc,dd,xx,yy,bp,bq,ba,bbd,bc,bd,bx,byy,sz,fee⟩:=VegaVariantScalarJan2.scalar (w 1) (w 2) (w 0) (w 4) (w 5) (w 3) (w 6) (w 8) (w 9) (w 7) (w 10) b (nn 1) (nn 2) (nn 0) (nn 4) (nn 5) (nn 3) (nn 6) (nn 8) (nn 9) (nn 7) (nn 10) (by linarith only[total]) (by linarith only[cap]) (by linarith only[d1]) (by linarith only[d2]) (by linarith only[d0]) (by linarith only[e1]) (by linarith only[e2]) (by linarith only[e0]) be ready
  refine ⟨![0,w 1,0,cc,P,aa,xx,bb,Q,dd,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact bp | exact bq | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sz]
  · change 50*((0)*(w 1)+(w 1)*(0)+(0)*(0)+(0)*((cc)+(bb))+(w 1)*((P)+(Q))+(0)*((aa)+(dd))+((cc)+(P)+(aa)+(xx))*((bb)+(Q)+(dd)+(yy))-((cc)*(bb)+(P)*(Q)+(aa)*(dd)))≤1;unfold bill at fee;nlinarith only[fee]
 ·
  let b:=pair δ w 2
  have d2:=six.1 2;have e2:=six.2 2
  change 333/1000≤ T w-w 9+w 2 at d2;change 333/1000≤ S w-w 5+w 2 at e2;unfold T at d2;unfold S at e2
  have d0:=six.1 0;have e0:=six.2 0
  change 333/1000≤ T w-w 7+w 0 at d0;change 333/1000≤ S w-w 3+w 0 at e0;unfold T at d0;unfold S at e0
  have d1:=six.1 1;have e1:=six.2 1
  change 333/1000≤ T w-w 8+w 1 at d1;change 333/1000≤ S w-w 4+w 1 at e1;unfold T at d1;unfold S at e1
  have be:b=(w 7)+(w 8)+(w 10)+(w 2)+((w 3)+(w 4)+(w 6)+(w 2))-666/1000:=by dsimp [b,pair,δ,T,S];change (w 7+w 8+w 9+w 10 -w 9+w 2+(w 3+w 4+w 5+w 6-w 5+w 2)-2*(333/1000))=_;ring
  have rm:room w 2=(w 3)+(w 8)+(w 4)+(w 7)+(w 6)+(w 10):=by change (w 3+w 4+w 5+w 6 + (w 7+w 8+w 9+w 10)-w 5-w 9)=_;ring
  change Ready (w 6+w 10) (w 2) b (room w 2) at ready;rw[rm]at ready
  obtain ⟨P,Q,aa,bb,cc,dd,xx,yy,bp,bq,ba,bbd,bc,bd,bx,byy,sz,fee⟩:=VegaVariantScalarJan2.scalar (w 2) (w 0) (w 1) (w 5) (w 3) (w 4) (w 6) (w 9) (w 7) (w 8) (w 10) b (nn 2) (nn 0) (nn 1) (nn 5) (nn 3) (nn 4) (nn 6) (nn 9) (nn 7) (nn 8) (nn 10) (by linarith only[total]) (by linarith only[cap]) (by linarith only[d2]) (by linarith only[d0]) (by linarith only[d1]) (by linarith only[e2]) (by linarith only[e0]) (by linarith only[e1]) be ready
  refine ⟨![0,0,w 2,aa,cc,P,xx,dd,bb,Q,yy],?_,?_,?_⟩
  · intro j;fin_cases j <;> first | exact bp | exact bq | exact ba | exact bbd | exact bc | exact bd | exact bx | exact byy | exact ⟨le_rfl,nn _⟩ | exact ⟨nn _,le_rfl⟩
  · norm_num [Fin.sum_univ_succ];linarith only[sz]
  · change 50*((0)*(0)+(0)*(w 2)+(w 2)*(0)+(0)*((aa)+(dd))+(0)*((cc)+(bb))+(w 2)*((P)+(Q))+((aa)+(cc)+(P)+(xx))*((dd)+(bb)+(Q)+(yy))-((aa)*(dd)+(cc)*(bb)+(P)*(Q)))≤1;unfold bill at fee;nlinarith only[fee]
end VegaVariantSelectJan2

namespace VegaVariantShoreJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShell325NumericJan2
open VegaShell325TransferJan2 ErdosRealGraphTemplate29 VegaShellModelJan2 VegaShellShoreJan2
open scoped Classical
open VegaShellShoreSolveJan2
theorem run (i:ℕ)(hi:0< i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
 (ind:∀I:Finset (V (Core i)),(∀v∈I,∀u∈I,¬adjV i v u)→(∑v∈I,w v)<2/5)
 (η t:ℝ)(price:1/2+t-η≤217/800)(bounded:∀j:Fin 3,fibreMass (label i) w (z j)≤ t)
 (degree:VegaVariantRowsJan2.Six η (fibreMass (label i) w)):
 ∃f:V (Core i)→ℝ,(∀j,0≤ f j ∧ f j≤ w j) ∧ (∑j,f j)=1/2 ∧
 25*(∑u,∑v,if adjV i u v then f u*f v else 0)≤1:=by
 classical
 let a:=fibreMass (label i) w
 let l:Bool:=decide (T a≤ S a)
 let m:=1/2-shore l a
 have sums:(∑j,a j)=1:=(massSum _ _).trans one
 have tot : core a+S a+T a=1:=by rw[sum11] at sums;unfold core S T;linarith only[sums]
 have less:shore l a<2/5:=together i hi w ind l
 have mn:0≤ m:=by dsimp only[m];linarith only[less]
 have cap:2*m≤ core a:=by
  dsimp only[m,l,shore];by_cases e:T a≤ S a <;> simp only[e,decide_true,decide_false,Bool.false_eq_true,if_false,if_true] <;> linarith only[e,tot]
 change 2*m≤ core (fibreMass (label i) w) at cap;rw[coreMass]at cap
 obtain ⟨g,gb,mg,pg⟩:=diluted i hi (fun p=> w (.inl p)) (fun p=> wn _) m mn cap
 have qbound(j:Fin 3):w (.inr (spoke l j))≤217/800-m:=by
   have E:=shellMass i w (spoke l j);change a (VegaShellModelJan2.shell (spoke l j))=_ at E
   have px:∀j:Fin 3,VegaShellModelJan2.shell (spoke true j)=x j:=by decide +kernel
   have py:∀j:Fin 3,VegaShellModelJan2.shell (spoke false j)=y j:=by decide +kernel
   have d1:=degree.1 j;have d2:=degree.2 j
   change η≤ T a-a (y j)+a (z j) at d1;change η≤ S a-a (x j)+a (z j) at d2
   have A:a (z j)≤ t:=bounded j
   by_cases e:T a≤ S a
   · have eq:l=true:=decide_eq_true e
     rw[eq,px] at E
     have fm:m=1/2-S a:=by simp [m,eq,shore]
     rw[eq];linarith only[E,A,d2,fm,price]
   · have eq:l=false:=decide_eq_false e
     rw[eq,py] at E
     have fm:m=1/2-T a:=by simp [m,eq,shore]
     rw[eq];linarith only[E,A,d1,fm,price]
 let k:=keep (fun t=> w (.inr t)) l
 let f:=Sum.elim g k
 have kb(p:Fin 8):0≤ k p ∧ k p≤ w (.inr p):=by
   dsimp only[k,keep];split_ifs <;> first | exact ⟨wn _,le_rfl⟩ | exact ⟨le_rfl,wn _⟩
 refine ⟨f,?_,?_,?_⟩
 · intro j;cases j with | inl p=> exact gb p | inr p=> exact kb p
 · rw[Fintype.sum_sum_type];change (∑p,g p)+(∑q,k q)=1/2
   change (∑p,g p)+(∑q,keep (fun t=> w (.inr t)) l q)=1/2;rw[mg,mkeep];change m+shore l a=1/2;dsimp only[m];ring
 · have b:=joinedBill i hi w wn g (fun p=>(gb p).1) l (217/800-m) qbound
   dsimp only at b;rw[mg]at b
   change (∑u,∑v,if adjV i u v then f u*f v else 0)≤ TemplateRealLiftJan2.cost (circ i) g+2*m*(217/800-m) at b
   nlinarith only[b,pg,peak m]
end VegaVariantShoreJan2

namespace VegaVariantMainJan2
open Finset VegaRankJan2 VegaTailLiteBasisJan2 VegaShell325NumericJan2
open VegaShell325TransferJan2 ErdosRealGraphTemplate29 VegaShellModelJan2 VegaVariantRowsJan2
open scoped Classical
private def required {i:ℕ} (p:V (Core i)):Prop:=match p with
 | .inl r=>0< r.val
 | .inr q=> q.val<7
/-- Simultaneously omitting both canonical exceptional degree hypotheses
includes the full, one-deletion (in either direction), and double-deletion variants. -/
theorem weighted (i:ℕ)(hi:3≤ i)(w:V (Core i)→ℝ)(wn:∀j,0≤ w j)(one:(∑j,w j)=1)
 (lower:∀v,required v→333/1000≤ VegaShellMarksJan2.deg i w v):VegaShellMainJan2.Sol i w:=by
 classical
 by_contra! bad
 have ind(I:Finset (V (Core i)))(ok:∀v∈I,∀u∈I,¬adjV i v u):(∑v∈I,w v)<2/5:=by
  by_contra! yes
  exact bad (R27HighAlphaJan2.continuous_razborov_two_fifths (adjV i) (VegaShellLiteIndJan2.symm i (by omega)) (VegaShellLiteIndJan2.tf i (by omega)) w wn one I ok yes)
 let c:=label i
 let m:=fibreMass c w
 have mn(j:J):0≤ m j:=by
  unfold m fibreMass;apply sum_nonneg;intro v _;split_ifs <;> first | exact wn v | exact le_rfl
 have sum:(∑j,m j)=1:=(massSum c w).trans one
 obtain ⟨six,cap,hb,mark⟩:=unequal i hi w wn one (fun p h=> lower (.inl p) h) (fun q h=> lower (.inr q) h)
 have sm:=smallFrom c w _ (VegaShellModelJan2.map i (by omega)) ind
 by_cases bigger:∃j:Fin 3,417/4000≤ m (z j)
 · have choice:=VegaVariantSelectJan2.run m mn sum six sm cap hb mark bigger
   exact bad (projection c w _ wn one (VegaShellModelJan2.map i (by omega)) choice)
 · push Not at bigger
   exact bad (VegaVariantShoreJan2.run i (by omega) w wn one ind (333/1000) (417/4000) (by norm_num) (fun j=>(bigger j).le) six)
end VegaVariantMainJan2

namespace VegaVariantGraphJan2
open Finset SimpleGraph VegaRankJan2 VegaTailLiteBasisJan2 ErdosRealGraphTemplate29
open scoped Classical
/-- Turning a normalized host theorem into an actual finite floor-half without parity or complete-edge assumptions. -/
theorem transfer {A:Type} [Fintype A] (G:SimpleGraph A)(i:ℕ)(c:A → V (Core i))(hom:∀ v u,G.Adj v u→adjV i (c v) (c u))
 (η:ℝ)(solve:∀w:V (Core i)→ℝ,(∀j,0≤ w j)→(∑j,w j)=1→(∀v,VegaVariantMainJan2.required v→η≤ VegaShellMarksJan2.deg i w v)→VegaShellMainJan2.Sol i w)
 (bounds:∀v,VegaVariantMainJan2.required v→η*(Fintype.card A:ℝ)≤ VegaShellMarksJan2.deg i (weights c) v):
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
  have low(p:V (Core i))(use:VegaVariantMainJan2.required p):η≤ VegaShellMarksJan2.deg i w p:=by
   have div:VegaShellMarksJan2.deg i w p=VegaShellMarksJan2.deg i (weights c) p/n:=by
    unfold VegaShellMarksJan2.deg;rw[Finset.sum_div];apply sum_congr rfl;intro q _
    by_cases h:adjV i p q <;> simp [h,w]
   rw[div,le_div_iff₀ hn];exact bounds p use
  obtain ⟨s,box,half,pay⟩:=solve w nn sz low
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
  nlinarith only[mul_le_mul_of_nonneg_left pay (sq_nonneg n)]

/-- For all four standard higher Vega graphs, no assumptions about equal
sizes, positive exceptional fibres, edge completeness, parity, or a gap
above one third. This is a minimum-degree theorem for this host class. -/
theorem actual {A:Type} [Fintype A](G:SimpleGraph A)[DecidableRel G.Adj](i:ℕ)(hi:3≤ i)(c:A→V (Core i))
 (present:∀p,VegaVariantMainJan2.required p→∃v,c v=p)(hom:∀v u,G.Adj v u→adjV i (c v) (c u))
 (mindeg:∀v,333*Fintype.card A≤1000*G.degree v):
 ∃T:Finset A,T.card=Fintype.card A/2 ∧ 50*(G.induce (T:Set A)).edgeSet.ncard≤(Fintype.card A)^2:=by
 apply transfer G i c hom (333/1000) (VegaVariantMainJan2.weighted i hi)
 intro p presentp;obtain ⟨v,rfl⟩:=present p presentp
 have d:(333:ℝ)*Fintype.card A≤1000*G.degree v:=by exact_mod_cast mindeg v
 linarith only[d,VegaShellGraphJan2.degree_le G i c hom v]
end VegaVariantGraphJan2

open Finset
private def residualVariant (outer : Bool) : Prop :=
  let adj : Fin 8 ⊕ Fin 8 → Fin 8 ⊕ Fin 8 → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
        3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
        ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
        ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
        ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
        (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
        (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
        (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
        (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
        (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  ∀ w : Fin 8 ⊕ Fin 8 → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * (∑ x, ∑ y, if adj x y then w x * w y else 0) →
    (∀ I : Finset (Fin 8 ⊕ Fin 8), (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (if outer then (∀ p : Fin 8, 0 < p.val → (333/1000:ℝ) ≤ VegaShellMarksJan2.deg 3 w (.inl p)) ∧ (∃ q : Fin 8, q.val < 7 ∧ VegaShellMarksJan2.deg 3 w (.inr q) < (333/1000:ℝ)) else (∃ p : Fin 8, 0 < p.val ∧ VegaShellMarksJan2.deg 3 w (.inl p) < (333/1000:ℝ))) →
    ∃ s : Fin 8 ⊕ Fin 8 → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if adj x y then s x * s y else 0) ≤ 1

def H1 : Prop := residualVariant false
def H2 : Prop := residualVariant true

theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro inn out w wn one s01 s34 s16 s47 ab energy ind
  by_cases a : (∀ p : Fin 8, 0 < p.val → (333/1000:ℝ) ≤ VegaShellMarksJan2.deg 3 w (.inl p))
  · by_cases b : (∃ q : Fin 8, q.val < 7 ∧ VegaShellMarksJan2.deg 3 w (.inr q) < (333/1000:ℝ))
    · exact out w wn one s01 s34 s16 s47 ab energy ind (by simpa only [if_true] using And.intro a b)
    · push Not at b
      have all (v:Fin 8 ⊕ Fin 8) (use:VegaVariantMainJan2.required (i:=3) v) : (333/1000:ℝ) ≤ VegaShellMarksJan2.deg 3 w v := by
        cases v with | inl p=>exact a p use | inr q=>exact b q use
      exact VegaVariantMainJan2.weighted 3 (by decide) w wn one all
  · push Not at a
    exact inn w wn one s01 s34 s16 s47 ab energy ind (by simpa only [Bool.false_eq_true,if_false] using a)
end OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R3
