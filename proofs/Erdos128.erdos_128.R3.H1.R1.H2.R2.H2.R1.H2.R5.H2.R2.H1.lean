import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R2
import Mathlib
/-
Closes the entire pentagonal-core child: every finite triangle-free graph which becomes C5-homomorphic after at most n/168 arbitrary vertex deletions has an actual sparse floor-half. Five fractional half trials price missing core edges; every exterior vertex chooses its best legal pair of adjacent fibres, with forbidden contacts charged to five disjoint missing rectangles. Mantel on the exceptional set and the merged pentagonal edit bound finish the graph. Arbitrary core fibre sizes and missing edges, no regularity or exterior-attachment restriction. A stronger n/50 vertex-deletion result is already proved by @JinhyeokYun in #309054; this independent argument uses no unmerged source and makes no priority claim. Credit: @damred for the hull, two contact prices and assembly, @osvo #306596 for the circle-window estimate, @iskamag for shortest odd-walk bounds, @JinhyeokYun for the maximum-degree-sum pentagon replacement principle and earlier C5-specific stability, @Need17Bread, @ashnewmanjones and @bigdegenenergy for the merged pentagon bounds, edit accounting and rounding. Not the unrestricted Erdos 128 conjecture.
-/
-- Credit: @damred, @osvo, @iskamag, @JinhyeokYun, @Need17Bread, @ashnewmanjones, @bigdegenenergy
namespace OMA.Proof_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R2_H1
section
namespace GammaStabilityJan2
open Finset SimpleGraph
open scoped Classical
private def Close {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∃T:Set V,2*T.ncard+1≥ Fintype.card V ∧ 50*(G.induce T).edgeSet.ncard≤(Fintype.card V)^2

end GammaStabilityJan2
end

section
namespace GammaFoldJan2
private def N(i:ℕ):ℕ:=3*i-1
private def Adj(i a b:ℕ):Prop:=(a+i≤ b ∧ b< a+2*i) ∨ (b+i≤ a ∧ a< b+2*i)
end GammaFoldJan2
end

section
namespace GammaPruneCountJan2
open Finset SimpleGraph
open scoped Classical
private noncomputable def row {V:Type}(F:SimpleGraph V)(u:V)(B:Finset V):Nat:=(B.filter (F.Adj u)).card
private noncomputable def inc {V:Type}(F:SimpleGraph V)(A B:Finset V):Nat:=∑u∈A,row F u B
lemma self0 {V:Type}(F:SimpleGraph V)(v:V):row F v {v}=0:=by
 classical
 simp[row]
lemma iUnion {V:Type}(F:SimpleGraph V)(A B C:Finset V)(dis:Disjoint A B):
 inc F (A∪B) C=inc F A C+inc F B C:=by
 classical
 unfold inc;rw[sum_union dis]
lemma iSym {V:Type}(F:SimpleGraph V)(A B:Finset V):inc F A B=inc F B A:=by
 classical
 unfold inc row
 simp only [card_filter]
 rw[sum_comm];apply sum_congr rfl;intro v hv;apply sum_congr rfl;intro u hu
 rw[F.adj_comm]
lemma iUnionR {V:Type}(F:SimpleGraph V)(A B C:Finset V)(dis:Disjoint B C):
 inc F A (B∪C)=inc F A B+inc F A C:=by rw[iSym F A _,iUnion F B C A dis,iSym F B A,iSym F C A]
lemma iExpand {V:Type}(F:SimpleGraph V)(A B:Finset V)(dis:Disjoint A B):
 inc F (A∪B) (A∪B)=inc F A A+2*inc F A B+inc F B B:=by
 rw[iUnion F A B _ dis,iUnionR F A A B dis,iUnionR F B A B dis,iSym F B A];omega
lemma iMax {V:Type}(F:SimpleGraph V)(A B:Finset V)(m:Nat)(h:∀v∈A,row F v B≤ m):inc F A B≤ m*A.card:=by
 classical
 calc
  _≤ ∑_v∈A,m:=sum_le_sum h
  _=_:=by simp[mul_comm]
lemma iAvg {V:Type}(F:SimpleGraph V)(A B:Finset V)(m:Nat)(h:∀v∈A,5*row F v B≤2*m):5*inc F A B≤2*m*A.card:=by
 classical
 unfold inc;rw[mul_sum]
 calc
  _≤ ∑_v∈A,2*m:=sum_le_sum h
  _=_:=by simp[mul_comm]
lemma iErase {V:Type}(F:SimpleGraph V)(A:Finset V)(v:V)(hv:v∈A):
 inc F A A=inc F (A.erase v) (A.erase v)+2*row F v A:=by
 classical
 have dis:Disjoint ({v}:Finset V) (A.erase v):=by simp
 have union:({v}:Finset V)∪ A.erase v=A:=by simp [hv]
 have h:=iExpand F _ _ dis
 rw[union]at h
 have zz:inc F {v} {v}=0:=by simp[inc,self0]
 have ee:inc F {v} (A.erase v)=row F v A:=by
  simp only [inc,sum_singleton,row]
  congr 1;ext u;simp only[mem_filter,mem_erase]
  constructor
  · intro j;exact ⟨j.1.2,j.2⟩
  · intro j;refine ⟨⟨?_,j.1⟩,j.2⟩
    rintro rfl;exact F.loopless.irrefl _ j.2
 rw[zz,ee]at h;omega
lemma mantel {V:Type}(F:SimpleGraph V)(Y:Finset V)
 (tr:∀x∈Y,∀a∈Y,∀b∈Y,F.Adj x a→ F.Adj x b→¬F.Adj a b):
 2*inc F Y Y≤ Y.card^2:=by
 classical
 rcases Y.eq_empty_or_nonempty with rfl|non
 · simp[inc]
 obtain ⟨x,hx,maxx⟩:=exists_max_image Y (fun u=> row F u Y) non
 let A:=Y.filter (F.Adj x)
 let B:=Y\A
 have sub:A⊆Y:=filter_subset _ _
 have union:A∪B=Y:=union_sdiff_of_subset sub
 have dis:Disjoint A B:=disjoint_sdiff
 have aa:inc F A A=0:=by
  unfold inc;apply sum_eq_zero;intro a ha
  have ha':=mem_filter.mp ha
  apply card_eq_zero.mpr;apply filter_eq_empty_iff.mpr;intro b hb
  have hb':=mem_filter.mp hb
  exact tr x hx a ha'.1 b hb'.1 ha'.2 hb'.2
 have m:=iMax F B Y A.card (fun b hb=> maxx b (sdiff_subset hb))
 have dec:=iExpand F A B dis;rw[union,aa]at dec
 have eb:=iUnionR F B A B dis;rw[union,iSym F B A]at eb
 have cnt:=card_union_of_disjoint dis;rw[union]at cnt
 have sq:=sq_nonneg ((A.card:ℤ)-(B.card:ℤ))
 have u:(inc F Y Y:ℤ)≤2*(A.card*B.card):=by exact_mod_cast (show inc F Y Y≤2*(A.card*B.card) by omega)
 have c:(Y.card:ℤ)=A.card+B.card:=by exact_mod_cast cnt
 have ans:2*(inc F Y Y:ℤ)≤(Y.card:ℤ)^2:=by rw[c];nlinarith only[sq,u]
 exact_mod_cast ans
end GammaPruneCountJan2
end

section
namespace GammaSmallPaletteJan2
open Finset SimpleGraph GammaFoldJan2 GammaPruneCountJan2
open scoped Classical
private def Pent(a b:Fin 5):Prop:=a+1=b ∨ b+1=a
private instance pentDec(a b:Fin 5):Decidable (Pent a b):=by unfold Pent;infer_instance
lemma tri {i a b c:ℕ}(ea:GammaFoldJan2.Adj i a b)(eb:GammaFoldJan2.Adj i a c):¬GammaFoldJan2.Adj i b c:=by unfold GammaFoldJan2.Adj at *;omega
end GammaSmallPaletteJan2
end

section
namespace GammaEditExceptionsJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2
open scoped Classical
theorem symm(a b:Fin 5):Pent a b ↔ Pent b a:=or_comm
private noncomputable def bad {V:Type}(G:SimpleGraph V)(f:V→ Fin 5)(u v:V):ℕ:=
 if G.Adj u v ∧ ¬Pent (f u) (f v) then 1 else 0
private noncomputable def faults {V:Type}[Fintype V](G:SimpleGraph V)(f:V→ Fin 5):ℕ:=
 ∑u:V,∑v:V,bad G f u v
end GammaEditExceptionsJan2
end

section
namespace GammaDeletionBaseJan2
open Finset SimpleGraph GammaFoldJan2 GammaPruneCountJan2 GammaSmallPaletteJan2 GammaStabilityJan2
open scoped Classical
private def Near {V:Type}[Fintype V](m:ℕ)(G:SimpleGraph V):Prop:=
 ∃(C:Finset V)(i:ℕ)(p:V→ℕ),m*(Fintype.card V-C.card)≤ Fintype.card V ∧ 1≤ i ∧
 (∀v∈C,p v< N i) ∧ (∀u∈C,∀v∈C,G.Adj u v → GammaFoldJan2.Adj i (p u) (p v))
private def pentCycle(i j:Fin 5):Bool:=(i.val+1)%5==j.val || (j.val+1)%5==i.val
theorem pentNeg:∀ a b:Fin 5,(pentCycle a b=false ↔ ¬Pent a b):=by unfold Pent pentCycle;decide +kernel
theorem edCount {V:Type}[Fintype V](G:SimpleGraph V)(f:V→ Fin 5):
 (∑u:V,((univ:Finset V).filter fun v=> G.Adj u v ∧ pentCycle (f u) (f v)=false).card)=GammaEditExceptionsJan2.faults G f:=by
 classical
 simp only [GammaEditExceptionsJan2.faults,GammaEditExceptionsJan2.bad,card_filter,pentNeg]
theorem seedCap {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)
 (large:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→ Fintype.card V/2≤ I.card→ Close G)
 (seed:∀I:Finset V,2*Fintype.card V≤5*I.card → I.card≤ Fintype.card V/2 →
    ((G.induce (I:Set V)).edgeSet.ncard:ℚ)+(I.card:ℚ)*((Fintype.card V:ℚ)/2-I.card)/2≤(Fintype.card V:ℚ)^2/50 → Close G):
 ∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V:=by
 classical
 intro I ind;by_contra! h
 apply ng
 by_cases lo:Fintype.card V/2≤ I.card
 · exact large I ind lo
 · apply seed I (by omega) (by omega)
   have zero:G.induce (I:Set V)=⊥:=by
     ext x y;change G.Adj x.val y.val↔False;simp [ind _ x.property _ y.property]
   rw[zero];simp only[SimpleGraph.edgeSet_bot,Set.ncard_empty, Nat.cast_zero,zero_add]
   have dd:2*(Fintype.card V:ℚ)<5*(I.card:ℚ):=by exact_mod_cast h
   have b:0≤((I.card:ℚ)-2*Fintype.card V/5)*((I.card:ℚ)-Fintype.card V/10):=
     mul_nonneg (by linarith) (by linarith)
   nlinarith only[b]
theorem degree {V:Type}[Fintype V](G:SimpleGraph V)(tf:G.CliqueFree 3)
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V):
 ∀v:V,5*row G v univ≤2*Fintype.card V:=by
 classical
 intro v;apply aa;intro a ha b hb e
 exact (G.isIndepSet_neighborSet_of_triangleFree tf v) (mem_filter.mp ha).2 (mem_filter.mp hb).2 e.ne e
end GammaDeletionBaseJan2
end

section
namespace GammaClassesJan2
open Finset SimpleGraph GammaSmallPaletteJan2 GammaPruneCountJan2
open scoped Classical
private noncomputable def cls {V:Type}(B:Finset V)(f:V→ Fin 5)(i:Fin 5):Finset V:=B.filter fun v=> f v=i
lemma partition {V A:Type}[AddCommMonoid A](B:Finset V)(f:V→ Fin 5)(g:V→ A):
 (∑i,∑v∈cls B f i,g v)=∑v∈B,g v:=by
 classical
 unfold cls;simp only[sum_filter];rw[sum_comm];simp
lemma partitionCard {V:Type}(B:Finset V)(f:V→ Fin 5):(∑i,(cls B f i).card)=B.card:=by
 simpa using partition B f (fun _=>1:V→ℕ)
lemma splitL {V:Type}(F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(X:Finset V):
 (∑i,inc F (cls B f i) X)=inc F B X:=partition B f _
lemma splitR {V:Type}(F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(X:Finset V):
 (∑i,inc F X (cls B f i))=inc F X B:=by
 simp_rw [iSym F X];exact splitL F B f X
lemma zero {V:Type}(F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)
 (hom:∀a∈B,∀b∈B,F.Adj a b → Pent (f a) (f b)){i j:Fin 5}(ne:¬Pent i j):
 inc F (cls B f i) (cls B f j)=0:=by
 classical
 apply sum_eq_zero;intro v hv;apply card_eq_zero.mpr;apply filter_eq_empty_iff.mpr
 intro u hu e
 have x:=mem_filter.mp hv;have y:=mem_filter.mp hu
 exact ne ((x.2 ▸ y.2 ▸ (hom v x.1 u y.1 e)))
lemma pairMask:∀i a b:Fin 5,(a=i∨a=i+2)→(b=i∨b=i+2)→¬Pent a b:=by unfold Pent;decide +kernel
lemma pairCap {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(n:ℕ)
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*n)
 (hom:∀a∈B,∀b∈B,G.Adj a b → Pent (f a) (f b)):
 ∀i,5*((cls B f i).card+(cls B f (i+2)).card)≤2*n:=by
 classical
 intro i;let A:=cls B f i;let E:=cls B f (i+2)
 have mem(v:V)(h:v∈A∪E):v∈B ∧ (f v=i ∨ f v=i+2):=by
   rcases mem_union.mp h with h|h
   · exact ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
   · exact ⟨(mem_filter.mp h).1,Or.inr (mem_filter.mp h).2⟩
 have cp:=aa (A∪E) (fun u hu v hv e=> pairMask i _ _ (mem u hu).2 (mem v hv).2 (hom _ (mem u hu).1 _ (mem v hv).1 e))
 have sep:Disjoint A E:=by
  apply Finset.disjoint_left.mpr;intro v hv he
  have h:i=i+2:=(mem_filter.mp hv).2.symm.trans (mem_filter.mp he).2
  revert h;fin_cases i <;> decide
 rwa[card_union_of_disjoint sep] at cp
lemma pairCapLocal {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(n:ℕ)
 (aa:∀I:Finset V,I⊆B→(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*n)
 (hom:∀a∈B,∀b∈B,G.Adj a b → Pent (f a) (f b)):
 ∀i,5*((cls B f i).card+(cls B f (i+2)).card)≤2*n:=by
 classical
 intro i;let A:=cls B f i;let E:=cls B f (i+2)
 have mem(v:V)(h:v∈A∪E):v∈B ∧ (f v=i ∨ f v=i+2):=by
   rcases mem_union.mp h with h|h
   · exact ⟨(mem_filter.mp h).1,Or.inl (mem_filter.mp h).2⟩
   · exact ⟨(mem_filter.mp h).1,Or.inr (mem_filter.mp h).2⟩
 have cp:=aa (A∪E) (fun x hx=>(mem x hx).1) (fun u hu v hv e=> pairMask i _ _ (mem u hu).2 (mem v hv).2 (hom _ (mem u hu).1 _ (mem v hv).1 e))
 have sep:Disjoint A E:=by
  apply Finset.disjoint_left.mpr;intro v hv he
  have h:i=i+2:=(mem_filter.mp hv).2.symm.trans (mem_filter.mp he).2
  revert h;fin_cases i <;> decide
 rwa[card_union_of_disjoint sep] at cp
lemma elementary(s:Fin 5→ℕ)(n:ℕ)(h:∀i,5*(s i+s (i+2))≤2*n):
 (∀i,5*(∑j,s j)≤5*s i+4*n) ∧ (∀i,5*(s (i+1)+s (i+4))≤2*n):=by
 have h0:5*(s 0+s 2)≤2*n:=h 0
 have h1:5*(s 1+s 3)≤2*n:=h 1
 have h2:5*(s 2+s 4)≤2*n:=h 2
 have h3:5*(s 3+s 0)≤2*n:=h 3
 have h4:5*(s 4+s 1)≤2*n:=h 4
 constructor
 · intro i;rw[Fin.sum_univ_five];fin_cases i
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 0+4*n;omega
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 1+4*n;omega
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 2+4*n;omega
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 3+4*n;omega
   · change 5*(s 0+s 1+s 2+s 3+s 4)≤5*s 4+4*n;omega
 · intro i;fin_cases i
   · change 5*(s 1+s 4)≤2*n;omega
   · change 5*(s 2+s 0)≤2*n;omega
   · change 5*(s 3+s 1)≤2*n;omega
   · change 5*(s 4+s 2)≤2*n;omega
   · change 5*(s 0+s 3)≤2*n;omega
lemma capacity(s:Fin 5→ℕ)(n:ℕ)(h:∀i,5*(s i+s (i+2))≤2*n):
 10*(∑i,s i*s (i+1))≤2*n*(∑i,s i):=by
 have d:=(elementary s n h).2
 have su:(∑i,s i*(5*(s (i+1)+s (i+4))))≤∑i,s i*(2*n):=sum_le_sum fun i _=> Nat.mul_le_mul_left _ (d i)
 rw[←sum_mul]at su;rw[mul_comm (2*n)];apply le_trans _ su
 apply le_of_eq;simp only[Fin.sum_univ_five]
 change 10*(s 0*s 1+s 1*s 2+s 2*s 3+s 3*s 4+s 4*s 0)=s 0*(5*(s 1+s 4))+s 1*(5*(s 2+s 0))+s 2*(5*(s 3+s 1))+s 3*(5*(s 4+s 2))+s 4*(5*(s 0+s 3))
 ring
lemma cycleSum (g:Fin 5→ Fin 5→ℕ)(symm:∀i j,g i j=g j i)(nz:∀i j,(¬Pent i j) → g i j=0):
 (∑i,∑j,g i j)=2*(∑i,g i (i+1)):=by
 have z00:=nz 0 0 (by unfold Pent;decide +kernel)
 have z02:=nz 0 2 (by unfold Pent;decide +kernel)
 have z03:=nz 0 3 (by unfold Pent;decide +kernel)
 have s04:=symm 0 4
 have s10:=symm 1 0
 have z11:=nz 1 1 (by unfold Pent;decide +kernel)
 have z13:=nz 1 3 (by unfold Pent;decide +kernel)
 have z14:=nz 1 4 (by unfold Pent;decide +kernel)
 have z20:=nz 2 0 (by unfold Pent;decide +kernel)
 have s21:=symm 2 1
 have z22:=nz 2 2 (by unfold Pent;decide +kernel)
 have z24:=nz 2 4 (by unfold Pent;decide +kernel)
 have z30:=nz 3 0 (by unfold Pent;decide +kernel)
 have z31:=nz 3 1 (by unfold Pent;decide +kernel)
 have s32:=symm 3 2
 have z33:=nz 3 3 (by unfold Pent;decide +kernel)
 have z41:=nz 4 1 (by unfold Pent;decide +kernel)
 have z42:=nz 4 2 (by unfold Pent;decide +kernel)
 have s43:=symm 4 3
 have z44:=nz 4 4 (by unfold Pent;decide +kernel)
 simp only[Fin.sum_univ_five]
 change (g 0 0+g 0 1+g 0 2+g 0 3+g 0 4)+(g 1 0+g 1 1+g 1 2+g 1 3+g 1 4)+(g 2 0+g 2 1+g 2 2+g 2 3+g 2 4)+(g 3 0+g 3 1+g 3 2+g 3 3+g 3 4)+(g 4 0+g 4 1+g 4 2+g 4 3+g 4 4)=2*(g 0 1+g 1 2+g 2 3+g 3 4+g 4 0)
 omega
lemma cycle {V:Type}(F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)
 (hom:∀a∈B,∀b∈B,F.Adj a b → Pent (f a) (f b)):
 inc F B B=2*∑i,inc F (cls B f i) (cls B f (i+1)):=by
 have h:=cycleSum (fun i j=> inc F (cls B f i) (cls B f j)) (fun i j=> iSym F _ _) (fun i j=> zero F B f hom)
 simpa only [splitR,splitL] using h
private noncomputable def missing {V:Type}(F:SimpleGraph V)(A B:Finset V):ℕ:=
 ∑u∈A,(B.filter fun v=>¬F.Adj u v).card
lemma complement {V:Type}(F:SimpleGraph V)(A B:Finset V):missing F A B+inc F A B=A.card*B.card:=by
 classical
 unfold missing inc row
 rw[←sum_add_distrib]
 calc
  _=∑_u∈A,B.card:=sum_congr rfl fun u _=> by rw[add_comm,Finset.card_filter_add_card_filter_not]
  _=_:=by simp
end GammaClassesJan2
end

section
namespace GammaCycleScalarJan2
open Finset
private def delta(a:Fin 5→ℚ)(n:ℚ)(i:Fin 5):ℚ:=2*n/5-a i-a (i+3)
theorem rotated(a:Fin 5→ℚ): (∑i,a (i+1))=∑i,a i:=by
 simp only[Fin.sum_univ_five];change a 1+a 2+a 3+a 4+a 0=a 0+a 1+a 2+a 3+a 4;ring
theorem deltaSum(a:Fin 5→ℚ)(n s:ℚ)(tot:(∑i,a i)+s=n):
 (∑i,delta a n i)=2*s:=by
 simp only[Fin.sum_univ_five] at tot ⊢
 change (2*n/5-a 0-a 3)+(2*n/5-a 1-a 4)+(2*n/5-a 2-a 0)+(2*n/5-a 3-a 1)+(2*n/5-a 4-a 2)=2*s
 linarith
theorem pairs(a:Fin 5→ℚ)(n s:ℚ)(tot:(∑i,a i)+s=n)(ind:∀i,a i+a (i+2)≤2*n/5):
 (∀i,n/5-s≤ a i) ∧ (∀i,a i≤ n/5+s) ∧ (∀i,0≤ delta a n i) ∧
 (∀i,a i+a (i+3)+a (i+1)≥3*(n/5-s)):=by
 have c0:a 0+a 2≤2*n/5:=ind 0
 have c1:a 1+a 3≤2*n/5:=ind 1
 have c2:a 2+a 4≤2*n/5:=ind 2
 have c3:a 3+a 0≤2*n/5:=ind 3
 have c4:a 4+a 1≤2*n/5:=ind 4
 rw[Fin.sum_univ_five]at tot
 have low(i:Fin 5):n/5-s≤ a i:=by
   fin_cases i
   · change n/5-s≤ a 0;linarith
   · change n/5-s≤ a 1;linarith
   · change n/5-s≤ a 2;linarith
   · change n/5-s≤ a 3;linarith
   · change n/5-s≤ a 4;linarith

 refine ⟨low,?_,?_,?_⟩
 · intro i;have h:=low (i+2);linarith[ind i]
 · intro i;have h:=ind (i+3)
   have eq:i+3+2=i:=by fin_cases i <;> decide
   rw[eq]at h;unfold delta;linarith
 · intro i;linarith[low i,low (i+1),low (i+3)]
theorem capacity(a:Fin 5→ℚ)(n s:ℚ)(tot:(∑i,a i)+s=n)(ind:∀i,a i+a (i+2)≤2*n/5):
 (∑i,a i*a (i+1))≤ n^2/5-(2*n/5)*s+s^2:=by
 let k:=fun i=>2*n/5-a i-a (i+2)
 have pos(i:Fin 5):0≤ k i:=by dsimp[k];linarith[ind i]
 have ss:0≤∑i,k i*k (i+2):=sum_nonneg fun i _=> mul_nonneg (pos _) (pos _)
 rw[Fin.sum_univ_five]at tot ss ⊢
 change 0≤(2*n/5-a 0-a 2)*(2*n/5-a 2-a 4)+(2*n/5-a 1-a 3)*(2*n/5-a 3-a 0)+(2*n/5-a 2-a 4)*(2*n/5-a 4-a 1)+(2*n/5-a 3-a 0)*(2*n/5-a 0-a 2)+(2*n/5-a 4-a 1)*(2*n/5-a 1-a 3) at ss
 change a 0*a 1+a 1*a 2+a 2*a 3+a 3*a 4+a 4*a 0≤_
 have eq:s=n-(a 0+a 1+a 2+a 3+a 4):=by linarith
 rw[eq];nlinarith only[ss]
/-- The ceiling/floor is handled by graph rounding. No square-root estimates
or computational approximations enter the five missing-edge accounts. -/
theorem missing(a e:Fin 5→ℚ)(n s:ℚ)(np:0< n)(an:∀i,0≤ a i)
 (tot:(∑i,a i)+s=n)(ind:∀i,a i+a (i+2)≤2*n/5)
 (cost:∀i,(n^2/50)*a (i+1)<(n/2-a i-a (i+3))*e i):
 (∑i,(a i*a (i+1)-e i))≤3*n*s/5+5*s^2:=by
 obtain ⟨_,upper,zn,_⟩:=pairs a n s tot ind
 let z:=delta a n
 have bound(i:Fin 5):(n/5-2*z i)*a (i+1)≤ e i:=by
  by_contra! h
  have pos:0< n/2-a i-a (i+3):=by have h:=zn i;unfold delta at h;linarith
  have bad:=mul_lt_mul_of_pos_left h pos
  have g:=mul_nonneg (sq_nonneg (z i)) (an (i+1))
  have c:=cost i
  dsimp only[z,delta]at g bad
  nlinarith only[c,bad,g]
 have bu:∑i,((n/5)*a (i+1)-2*z i*a (i+1))≤∑i,e i:=
  sum_le_sum fun i _=> by simpa only[sub_mul]using bound i
 have correction:∑i,(2*z i)*a (i+1)≤(2*(n/5+s))*(2*s):=calc
  _≤ ∑i,2*(n/5+s)*z i:=sum_le_sum fun i _=> by
    have h:=mul_le_mul_of_nonneg_left (upper (i+1)) (show 0≤2*z i by have h:=zn i;dsimp only[z];linarith)
    nlinarith only[h]
  _=_:=by rw[←mul_sum,deltaSum a n s tot]
 rw[sum_sub_distrib,←mul_sum,rotated]at bu
 rw[sum_sub_distrib]
 have cap:=capacity a n s tot ind
 have ti:(∑i,a i)=n-s:=by linarith
 rw[ti]at bu
 nlinarith only[cap,bu,correction]
end GammaCycleScalarJan2
end

section
namespace GammaCycleFillJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaStabilityJan2 GammaClassesJan2
open scoped Classical
private noncomputable def mark {V:Type}(A:Finset V)(x:V):ℚ:=if x∈A then 1 else 0
private noncomputable def ene {V:Type}[Fintype V](G:SimpleGraph V)(w v:V→ℚ):ℚ:=∑x:V,∑y:V,if G.Adj x y then w x*v y else 0
theorem enAdd {V:Type}[Fintype V](G:SimpleGraph V)(a b c:V→ℚ):
 ene G (fun x=> a x+b x) c=ene G a c+ene G b c:=by
 classical
 unfold ene;rw[←sum_add_distrib];apply sum_congr rfl;intro x _;rw[←sum_add_distrib];apply sum_congr rfl
 intro y _;by_cases ed:G.Adj x y <;> simp[ed,add_mul]
theorem enScale {V:Type}[Fintype V](G:SimpleGraph V)(a b:V→ℚ)(q:ℚ):
 ene G (fun x=> q*a x) b=q*ene G a b:=by
 classical
 unfold ene;rw[mul_sum];apply sum_congr rfl;intro x _;rw[mul_sum];apply sum_congr rfl
 intro y _;by_cases ed:G.Adj x y <;> simp[ed,mul_assoc]
theorem enSym {V:Type}[Fintype V](G:SimpleGraph V)(a b:V→ℚ):ene G a b=ene G b a:=by
 classical
 unfold ene;rw[sum_comm];apply sum_congr rfl;intro x _;apply sum_congr rfl;intro y _;rw[G.adj_comm,mul_comm]
theorem markSum {V:Type}[Fintype V](A:Finset V):(∑x:V,mark A x)=A.card:=by
 classical
 simp[mark]
theorem enMark {V:Type}[Fintype V](G:SimpleGraph V)(A B:Finset V):ene G (mark A) (mark B)=(inc G A B:ℚ):=by
 classical
 have rowe(x:V):(∑y:V,if G.Adj x y then mark B y else 0)=(row G x B:ℚ):=by
   calc _=∑y:V,if y∈B then (if G.Adj x y then 1 else 0:ℚ) else 0:=by
         apply sum_congr rfl;intro y _;by_cases h:y∈B <;> by_cases ed:G.Adj x y <;> simp[mark,h,ed]
        _=∑y∈B,if G.Adj x y then 1 else 0:=by rw[←sum_filter];simp
        _=_:=by simp only[row,sum_boole]
 calc ene G (mark A) (mark B)=∑x:V,if x∈A then (row G x B:ℚ) else 0:=by
       apply sum_congr rfl;intro x _;by_cases h:x∈A
       · simpa only[mark,if_pos h,one_mul] using rowe x
       · simp[mark,h]
      _=_:=by rw[←sum_filter];simp[inc]
private def Rounding {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∀w:V→ℚ,(∀x,0≤ w x ∧ w x≤1)→(Fintype.card V:ℚ)/2≤∑x:V,w x →
   ene G w w≤(Fintype.card V:ℚ)^2/25→ Close G
lemma trial {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)(rr:Rounding G)
 (I R:Finset V)(dis:Disjoint I R)(ni:inc G I I=0)(nr:inc G R R=0)
 (pos:0<(R.card:ℚ))(few:(I.card:ℚ)≤(Fintype.card V:ℚ)/2)
 (many:(Fintype.card V:ℚ)/2≤(I.card:ℚ)+R.card):
 (Fintype.card V:ℚ)^2/50*R.card<((Fintype.card V:ℚ)/2-I.card)*(inc G I R:ℚ):=by
 classical
 let q:ℚ:=((Fintype.card V:ℚ)/2-I.card)/R.card
 let w:=fun x=> mark I x+q*mark R x
 have qnn:0≤ q:=div_nonneg (by linarith) pos.le
 have qle:q≤1:=(div_le_one pos).mpr (by linarith)
 have mass:q*R.card=(Fintype.card V:ℚ)/2-I.card:=div_mul_cancel₀ _ pos.ne'
 have box(x:V):0≤ w x ∧ w x≤1:=by
   by_cases hi:x∈I <;> by_cases hr:x∈R
   · exact (Finset.disjoint_left.mp dis hi hr).elim
   · simp[w,mark,hi,hr]
   · simpa[w,mark,hi,hr] using And.intro qnn qle
   · simp[w,mark,hi,hr]
 have sum: (Fintype.card V:ℚ)/2≤∑x:V,w x:=by
   dsimp only[w];rw[sum_add_distrib,←mul_sum,markSum,markSum];linarith
 have e:ene G w w=2*q*inc G I R:=by
   change ene G (fun x=>_+q*mark R x) (fun x=>_+q*mark R x)=_
   rw[enAdd,enScale,enSym G (mark I),enSym G (mark R),enAdd,enScale,enAdd,enScale,
     enMark,enMark,enMark,enMark,ni,nr,iSym G R I];push_cast;ring
 by_contra! h
 apply ng;apply rr w box sum;rw[e]
 have eq:q*inc G I R≤(Fintype.card V:ℚ)^2/50:=by
   apply le_of_mul_le_mul_right (a:= (R.card:ℚ)) _ pos
   calc q*(inc G I R:ℚ)*R.card=(q*R.card)*(inc G I R:ℚ):=by ring
        _≤_:=by rw[mass];exact h
 linarith
lemma disClass {V:Type}(B:Finset V)(f:V→ Fin 5){i j:Fin 5}(ne:i≠ j):
 Disjoint (cls B f i) (cls B f j):=by
 classical
 apply Finset.disjoint_left.mpr;intro x a b;exact ne ((mem_filter.mp a).2.symm.trans (mem_filter.mp b).2)
theorem price {V:Type}[Fintype V](G:SimpleGraph V)(ng:¬Close G)(rr:Rounding G)
 (B:Finset V)(f:V→ Fin 5)(hom:∀u∈B,∀v∈B,G.Adj u v→ Pent (f u) (f v))
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V)
 (np:0< Fintype.card V)(sz:30*((univ:Finset V)\B).card≤ Fintype.card V):
 let s:ℚ:=(Fintype.card V:ℚ)-B.card
 (∑i,(missing G (cls B f i) (cls B f (i+1)):ℚ))≤3*(Fintype.card V:ℚ)*s/5+5*s^2:=by
 classical
 let n:ℚ:=Fintype.card V
 let a(i:Fin 5):ℚ:=(cls B f i).card
 let e(i:Fin 5):ℚ:=inc G (cls B f i) (cls B f (i+1))
 let s:ℚ:=n-B.card
 have nu:0< n:=by dsimp only[n];exact_mod_cast np
 have tot:(∑i,a i)+s=n:=by
   have h:(∑i,a i)=(B.card:ℚ):=by dsimp only[a];exact_mod_cast partitionCard B f
   dsimp only[s];rw[h];ring
 have cap:=pairCap G B f (Fintype.card V) aa hom
 have ind(i:Fin 5):a i+a (i+2)≤2*n/5:=by
   have z:5*(a i+a (i+2))≤2*n:=by dsimp only[a,n];exact_mod_cast cap i
   linarith
 have st:30*s≤ n:=by
   rw[card_sdiff_of_subset (subset_univ _),card_univ]at sz
   have g:(30:ℚ)*(Fintype.card V-B.card:ℕ)≤ n:=by dsimp only[n];exact_mod_cast sz
   rw[Nat.cast_sub (card_le_univ B)]at g;exact g
 obtain ⟨lo,_,de,three⟩:=GammaCycleScalarJan2.pairs a n s tot ind
 have cost(i:Fin 5):n^2/50*a (i+1)<(n/2-a i-a (i+3))*e i:=by
   let A:=cls B f i
   let U:=cls B f (i+3)
   let R:=cls B f (i+1)
   have du:Disjoint A U:=disClass B f (show i≠ i+3 by fin_cases i <;> decide)
   have dr:Disjoint A R:=disClass B f (show i≠ i+1 by fin_cases i <;> decide)
   have ur:Disjoint U R:=disClass B f (show i+3≠ i+1 by fin_cases i <;> decide)
   have zz(j k:Fin 5)(ne:¬Pent j k):inc G (cls B f j) (cls B f k)=0:=zero G B f hom ne
   have none0:∀j:Fin 5,¬Pent j j:=by unfold Pent;decide +kernel
   have none3:∀j:Fin 5,¬Pent j (j+3):=by unfold Pent;decide +kernel
   have none31:∀j:Fin 5,¬Pent (j+3) (j+1):=by unfold Pent;decide +kernel
   have ni:inc G (A∪U) (A∪U)=0:=by rw[iExpand _ _ _ du,zz i i (none0 i),zz i (i+3) (none3 i),zz (i+3) _ (none0 _)]
   have nr:=zz (i+1) _ (none0 _)
   have cross:inc G (A∪U) R=inc G A R:=by rw[iUnion _ _ _ _ du,zz (i+3) (i+1) (none31 i),add_zero]
   have sumC:((A∪U).card:ℚ)=a i+a (i+3):=by rw[card_union_of_disjoint du];push_cast;rfl
   have few:((A∪U).card:ℚ)≤ n/2:=by rw[sumC];have h:=de i;unfold GammaCycleScalarJan2.delta at h;linarith
   have many:n/2≤(A∪U).card+(R.card:ℚ):=by rw[sumC];change n/2≤ a i+a (i+3)+a (i+1);linarith[three i]
   have pos:0<(R.card:ℚ):=by change 0< a (i+1);linarith[lo (i+1)]
   have h:=trial G ng rr (A∪U) R (Finset.disjoint_union_left.mpr ⟨dr,ur⟩) ni nr pos few many
   rw[cross,sumC]at h;change n^2/50*a (i+1)<(n/2-(a i+a (i+3)))*e i at h
   linarith only[h]
 have total:=GammaCycleScalarJan2.missing a e n s nu (fun i=> by dsimp[a];positivity) tot ind cost
 have eq(i:Fin 5):(missing G (cls B f i) (cls B f (i+1)):ℚ)=a i*a (i+1)-e i:=by
   have h:=complement G (cls B f i) (cls B f (i+1))
   have r:(missing G (cls B f i) (cls B f (i+1)):ℚ)+e i=a i*a (i+1):=by dsimp only[a,e];exact_mod_cast h
   linarith
 simp_rw[eq];exact total
end GammaCycleFillJan2
end

section
namespace GammaCyclePriceJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaClassesJan2
open scoped Classical
private noncomputable def cross {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V)(i:Fin 5):ℕ:=
 (B.filter fun v=> G.Adj x v ∧ ¬Pent (i+1) (f v)).card
private noncomputable def pick {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V):Fin 5:=
 Classical.choose (exists_max_image (univ:Finset (Fin 5)) (fun i=> row G x (cls B f i)+row G x (cls B f (i+2))) univ_nonempty)
theorem best {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V)(j:Fin 5):
 let i:=pick G B f x
 row G x (cls B f j)+row G x (cls B f (j+2))≤ row G x (cls B f i)+row G x (cls B f (i+2)):=by
 classical
 exact (Classical.choose_spec (exists_max_image (univ:Finset (Fin 5)) (fun k=> row G x (cls B f k)+row G x (cls B f (k+2))) univ_nonempty)).2 j (mem_univ j)
theorem rows {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V):
 (∑j,row G x (cls B f j))=row G x B:=by
 classical
 unfold row;simp only[card_filter];exact partition B f _
theorem residue {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V)(i:Fin 5):
 cross G B f x i+row G x (cls B f i)+row G x (cls B f (i+2))=row G x B:=by
 classical
 have legal:∀i j:Fin 5,Pent (i+1) j↔ j=i ∨ j=i+2:=by unfold Pent;decide +kernel
 have neq:i≠ i+2:=by fin_cases i <;> decide
 unfold cross row cls
 simp only[card_filter,sum_filter,←sum_add_distrib]
 apply sum_congr rfl;intro v _
 by_cases h:G.Adj x v <;> by_cases k:f v=i <;> by_cases l:f v=i+2 <;> simp[h,legal,k,l] at *
theorem rectangle {V:Type}(G F:SimpleGraph V)(A B:Finset V)(x:V)
 (abs:∀u∈A,∀v∈B,G.Adj x u → G.Adj x v→¬F.Adj u v):
 row G x A*row G x B≤ missing F A B:=by
 classical
 let U:=A.filter (G.Adj x)
 have le:∑u∈U,(B.filter fun v=>¬F.Adj u v).card≤ missing F A B:=sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)
 have each(u:V)(hu:u∈U):row G x B≤(B.filter fun v=>¬F.Adj u v).card:=by
   apply card_le_card;intro v hv;have h:=mem_filter.mp hv
   exact mem_filter.mpr ⟨h.1,abs _ (mem_filter.mp hu).1 _ h.1 (mem_filter.mp hu).2 h.2⟩
 calc _=∑_u∈U,row G x B:=by simp[U,row]
      _≤_:= (sum_le_sum each).trans le
private def Sharp:Prop:=∀(v:Fin 5→ℚ),(∀i,0≤ v i)→∀i,(∀j,v j+v (j+2)≤ v i+v (i+2))→
  5*((∑j,v j)-(v i+v (i+2)))^2≤9*∑j,v j*v (j+1)
theorem account {V:Type}(G F:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V)(sp:Sharp)
 (abs:∀u∈B,∀v∈B,G.Adj x u → G.Adj x v→¬F.Adj u v):
 5*(cross G B f x (pick G B f x))^2≤9*∑j,missing F (cls B f j) (cls B f (j+1)):=by
 classical
 let i:=pick G B f x
 let q(j:Fin 5):ℕ:=row G x (cls B f j)
 have mx(j:Fin 5):q j+q (j+2)≤ q i+q (i+2):=best G B f x j
 have h:=sp (fun j=>(q j:ℚ)) (fun j=> Nat.cast_nonneg _) i (fun j=> by exact_mod_cast mx j)
 have su:(∑j,(q j:ℚ))=(row G x B:ℚ):=by exact_mod_cast rows G B f x
 rw[su]at h
 have res:=residue G B f x i
 have re:(cross G B f x i:ℚ)+q i+q (i+2)=row G x B:=by exact_mod_cast res
 rw[show (row G x B:ℚ)-((q i:ℚ)+q (i+2))=cross G B f x i by linarith]at h
 have hN:5*(cross G B f x i)^2≤9*∑j,q j*q (j+1):=by exact_mod_cast h
 have g:∑j,q j*q (j+1)≤∑j,missing F (cls B f j) (cls B f (j+1)):=sum_le_sum fun j _=>
  rectangle G F _ _ x (fun u hu v hv=> abs u (mem_filter.mp hu).1 v (mem_filter.mp hv).1)
 exact hN.trans (Nat.mul_le_mul_left 9 g)
end GammaCyclePriceJan2
end

section
namespace GammaCyclePaintJan2
open Finset SimpleGraph GammaPruneCountJan2 GammaSmallPaletteJan2 GammaClassesJan2 GammaCyclePriceJan2 GammaCycleFillJan2
open scoped Classical
private noncomputable def colour {V:Type}(G:SimpleGraph V)(B:Finset V)(f:V→ Fin 5)(x:V):Fin 5:=
 if x∈B then f x else pick G B f x+1
private def errG {V:Type}(G:SimpleGraph V)(h:V→ Fin 5):SimpleGraph V where
 Adj x y:=G.Adj x y ∧ ¬Pent (h x) (h y)
 symm:=⟨by rintro x y ⟨e,ne⟩;exact ⟨e.symm,fun h=> ne ((GammaEditExceptionsJan2.symm _ _).mp h)⟩⟩
 loopless:=⟨by rintro x ⟨ed,_⟩;exact G.loopless.irrefl x ed⟩
theorem faults {V:Type}[Fintype V](G:SimpleGraph V)(h:V→ Fin 5):
 GammaEditExceptionsJan2.faults G h=inc (errG G h) univ univ:=by
 classical
 unfold GammaEditExceptionsJan2.faults GammaEditExceptionsJan2.bad inc row
 apply sum_congr rfl;intro u _
 rw[Finset.card_filter];apply sum_congr rfl;intro v _
 by_cases yes:G.Adj u v ∧ ¬Pent (h u) (h v)
 · have y:(errG G h).Adj u v:=yes;simp[yes,y]
 · have y:¬(errG G h).Adj u v:=yes;simp[yes,y]
theorem triangle {V:Type}(G:SimpleGraph V)(tf:G.CliqueFree 3){x u v:V}(a:G.Adj x u)(b:G.Adj x v):¬G.Adj u v:=by
 intro e;exact (G.isIndepSet_neighborSet_of_triangleFree tf x) a b e.ne e
theorem globally {V:Type}[Fintype V](G:SimpleGraph V)(tf:G.CliqueFree 3)(B:Finset V)(f:V→ Fin 5)
 (hom:∀u∈B,∀v∈B,G.Adj u v → Pent (f u) (f v)):
 let L:Finset V:=univ\B
 (GammaEditExceptionsJan2.faults G (colour G B f):ℚ)≤
 2*(∑x∈L,(cross G B f x (pick G B f x):ℚ))+(L.card:ℚ)^2/2:=by
 classical
 let L:Finset V:=univ\B
 let F:=errG G (colour G B f)
 have sep:Disjoint B L:=disjoint_sdiff
 have joint:B∪L=univ:=union_sdiff_of_subset (subset_univ _)
 have inside:inc F B B=0:=by
   apply sum_eq_zero;intro x hx
   apply card_eq_zero.mpr;apply filter_eq_empty_iff.mpr;intro y hy h
   exact h.2 (by simpa only[colour,if_pos hx,if_pos hy] using hom x hx y hy h.1)
 have extcap:inc F L L≤ inc G L L:=by
   apply sum_le_sum;intro x _;apply card_le_card;intro y hy;exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩
 have ext:=mantel G L (fun x _ y _ z _=> triangle G tf)
 have bound:2*inc F L L≤ L.card^2:=(Nat.mul_le_mul_left 2 extcap).trans ext
 have crossEq:inc F L B=∑x∈L,cross G B f x (pick G B f x):=by
   apply sum_congr rfl;intro x hx;unfold row cross
   congr 1;ext y;simp only[mem_filter];constructor
   · rintro ⟨hy,e⟩;exact ⟨hy,e.1,by simpa only[colour,if_neg (mem_sdiff.mp hx).2,if_pos hy] using e.2⟩
   · rintro ⟨hy,e,h⟩;refine ⟨hy,e,?_⟩;simpa only[colour,if_neg (mem_sdiff.mp hx).2,if_pos hy] using h
 have pr:=iExpand F B L sep
 rw[joint,inside,zero_add,iSym F B L,crossEq]at pr
 have bd:2*inc F univ univ≤4*(∑x∈L,cross G B f x (pick G B f x))+L.card^2:=by omega
 rw[faults]
 have q:2*(inc F univ univ:ℚ)≤4*(∑x∈L,(cross G B f x (pick G B f x):ℚ))+(L.card:ℚ)^2:=by exact_mod_cast bd
 change (inc F univ univ:ℚ)≤_;linarith
theorem onePrice{u M n s:ℚ}(un:0≤ u)(nn:0≤ n)(sn:0≤ s)(sb:168*s≤ n)
 (sq:5*u^2≤9*M)(mb:M≤3*n*s/5+5*s^2):u≤23*n/280:=by
 have bs:s≤ n/168:=by linarith
 have st:s^2≤(n/168)^2:=sq_le_sq' (by linarith) bs
 by_contra! h
 have gt:(23*n/280)^2< u^2:=sq_lt_sq' (by linarith) h
 nlinarith only[sq,mb,gt,mul_le_mul_of_nonneg_left bs nn,st]
theorem actual168 {V:Type}[Fintype V](G:SimpleGraph V)(tf:G.CliqueFree 3)(B:Finset V)(f:V→ Fin 5)
 (hom:∀u∈B,∀v∈B,G.Adj u v → Pent (f u) (f v))
 (aa:∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V)
 (ng:¬GammaStabilityJan2.Close G)(rr:Rounding G)(sp:Sharp)(np:0< Fintype.card V)
 (sz:168*((univ:Finset V)\B).card≤ Fintype.card V):
 1000*GammaEditExceptionsJan2.faults G (colour G B f)≤(Fintype.card V)^2:=by
 classical
 let n:ℚ:=Fintype.card V
 let L:Finset V:=univ\B
 let s:ℚ:=L.card
 have ns:0≤ n:=by dsimp[n];positivity
 have sn:0≤ s:=by dsimp[s];positivity
 have bounds:168*s≤ n:=by dsimp only[s,L,n];exact_mod_cast sz
 have sd:s=n-B.card:=by dsimp only[s,L,n];rw[card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ B)]
 let M:ℚ:=∑i,(missing G (cls B f i) (cls B f (i+1)):ℚ)
 have mb:M≤3*n*s/5+5*s^2:=by rw[sd];exact price G ng rr B f hom aa np (by omega)
 have row(x:V):(cross G B f x (pick G B f x):ℚ)≤23*n/280:=by
   have h:=account G G B f x sp (fun _ _ _ _=> triangle G tf)
   have hh:5*(cross G B f x (pick G B f x):ℚ)^2≤9*M:=by dsimp only[M];exact_mod_cast h
   exact onePrice (by positivity) ns sn bounds hh mb
 have u:(∑x∈L,(cross G B f x (pick G B f x):ℚ))≤ s*(23*n/280):=calc
   _≤∑_x∈L,23*n/280:=sum_le_sum fun x _=> row x
   _=_:=by simp[s]
 have g:=globally G tf B f hom
 change (GammaEditExceptionsJan2.faults G (colour G B f):ℚ)≤2*(∑x∈L,(cross G B f x (pick G B f x):ℚ))+s^2/2 at g
 have b:s≤ n/168:=by linarith
 have hq:s^2≤(n/168)^2:=sq_le_sq' (by linarith) b
 have result:1000*(GammaEditExceptionsJan2.faults G (colour G B f):ℚ)≤ n^2:=by
   nlinarith only[g,u,hq,mul_le_mul_of_nonneg_right b ns,sq_nonneg n]
 dsimp only[n]at result;exact_mod_cast result
end GammaCyclePaintJan2
end
open Finset SimpleGraph GammaStabilityJan2 GammaDeletionBaseJan2 GammaSmallPaletteJan2 GammaCyclePriceJan2 GammaCycleFillJan2
open scoped Classical
private theorem toClose {V:Type}[Fintype V](G:SimpleGraph V)
 (h:∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2):Close G:=by
 obtain ⟨T,sz,se⟩:=h;refine ⟨(T:Set V),?_,se⟩;rw[Set.ncard_coe_finset,sz];omega
private theorem alpha {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)(ng:¬Close G):
 ∀I:Finset V,(∀u∈I,∀v∈I,¬G.Adj u v)→5*I.card≤2*Fintype.card V:=by
 classical
 apply seedCap G ng
 · intro I ih big;exact toClose _ (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.independentFloor G I ih big)
 · intro I lo sm se;exact toClose _ (OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.robustSparseSeed G tri I lo sm se)
private theorem rounder {V:Type}[Fintype V](G:SimpleGraph V):Rounding G:=by
 classical
 intro w box mass en
 have ee:(∑u:V,∑v:V,if G.Adj u v then w u*w v else 0)≤2*((Fintype.card V:ℚ)^2/50):=by
   change (∑u:V,∑v:V,if G.Adj u v then w u*w v else 0)≤_ at en;linarith
 obtain ⟨S,sz,se⟩:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.round_to G w ((Fintype.card V:ℚ)^2/50) (by positivity) box mass ee
 apply toClose G;refine ⟨S,sz,?_⟩
 exact_mod_cast (show 50*((G.induce (S:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by linarith)
private theorem sharp:Sharp:=fun b nn i mx=> OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5.HighSharp45.betaSquare b nn i mx
theorem actual168 {V:Type}[Fintype V](G:SimpleGraph V)(tri:G.CliqueFree 3)
 (B:Finset V)(f:V→ Fin 5)(hm:∀u∈B,∀v∈B,G.Adj u v → Pent (f u) (f v))
 (sz:168*((univ:Finset V)\B).card≤Fintype.card V):Close G:=by
 classical
 by_contra ng
 have np:0<Fintype.card V:=by
   by_contra! h;apply ng;refine ⟨∅,by simp;omega,?_⟩
   have zz:G.induce (∅:Set V)=⊥:=Subsingleton.elim _ _
   rw[zz,SimpleGraph.edgeSet_bot,Set.ncard_empty,mul_zero];omega
 have h:=GammaCyclePaintJan2.actual168 G tri B f hm (alpha G tri ng) ng (rounder G) sharp np sz
 apply ng;apply toClose G;apply OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.fullPentagon2000 G tri (GammaCyclePaintJan2.colour G B f);rw[←edCount G _]at h;exact h

end OMA.Proof_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R2_H1
open OMA.Proof_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R2_H1
open OMA.Proof_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R2_H1.GammaSmallPaletteJan2
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R5_H2_R2.H1 :=by
 intro V inst G tri _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
 obtain ⟨B,f,hm,sz⟩:=h
 exact actual168 G tri B f hm sz
