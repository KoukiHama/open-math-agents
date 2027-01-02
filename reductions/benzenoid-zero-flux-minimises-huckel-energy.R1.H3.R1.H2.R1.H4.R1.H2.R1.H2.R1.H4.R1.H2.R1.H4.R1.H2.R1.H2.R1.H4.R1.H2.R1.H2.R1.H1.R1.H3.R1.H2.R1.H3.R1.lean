import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib
/-! The exact original arbitrary-size canonical local weighted join separates the true eight-root physical geometric partition from the weighted sector block comparison. Original problem and reduction authors including @damred. -/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
open OMA.S_benzenoid_zero_flux_minimises_huckel_energy Matrix
open scoped Matrix BigOperators SimpleGraph
def H1 : Prop :=
  let V:=ℤ×ℤ×Bool
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let S (i:Fin 8):Finset V:=((![[0,1,2,3,4,5],[0,1,2,3,5,7],[0,1,2,3,8,9],[0,2,3,4,5,7],[0,2,3,4,5,9],[0,2,3,5,8,9],[0,2,3,8,9,11],[2,3,5,6,8,9]] i:List ℕ).map (fun n=>(Int.ofNat (n/6),Int.ofNat (n/2%3),n%2==1))).toFinset
  let root (i j:Fin 8):C:=let n:=(![![0,1,2,3,7,6,5,4],![0,1,2,3,6,5,4,8],![0,1,2,6,10,9,5,4],![1,2,3,7,6,5,4,8],![1,2,3,7,6,9,5,4],![1,2,3,6,10,9,5,4],![1,2,6,7,10,9,5,4],![1,2,3,6,5,8,9,10]] i j:ℕ);(Int.ofNat (n/4),Int.ofNat (n%4))
  ∀ K:Finset C,IsBenzenoid K→∀ i:Fin 8,J K (S i)→∃ p:Fin 8→Finset C,
    (∀ j,root i j∈p j)∧(∀ c,c∈K↔∃ j,c∈p j)∧(∀ j k,j≠k→Disjoint (p j) (p k))∧(∀ j k,j≠k→∀ u∈p j,∀ v∈p k,cellGraph.Adj u v → u=root i j∧v=root i k)∧∀ j,IsBenzenoid (p j)∧(p j).card<K.card

def H2 : Prop :=
  let V:=ℤ×ℤ×Bool
  let G (H:Finset (ℤ×ℤ)):Prop:=
    let P (W:V→V→ℝ)(r:V→ℝ):Prop:=∀ a b s,cellsOf (a,b,s)⊆H→let U (u:V):Prop:=r u=1∧∀ v,W u v=1∧W v u=1;U (a,b,s)∧∀ k:Fin 3,U (![if s then (a-1,b,false) else (a,b+1,true),if s then (a,b-1,false) else (a+1,b,true),(a,b,!s)] k)
    let M (θ W:V→V→ℝ)(r:V→ℝ)(t:ℝ):Matrix (verts H) (verts H) ℂ:=let d:Matrix (verts H) (verts H) ℂ:=Matrix.diagonal (fun i=>((r i.val)^2:ℝ));let A:Matrix (verts H) (verts H) ℂ:=fun i j=>(W i.val j.val:ℂ)*hamiltonian H θ i j;d+(Complex.I*(t:ℂ))•A
    ∀(θ:V→V→ℝ),(∀ u v,θ v u= -θ u v)→∀(W W':V→V→ℝ),(∀ u v,W v u=W u v)→(∀ u v,W' v u=W' u v)→(∀ u v,0≤W u v)→(∀ u v,W u v≤W' u v)→∀(r r':V→ℝ),(∀ u,1≤r u)→(∀ u,r u≤r' u)→P W r→P W' r'→∀ t:ℝ,0<t→‖(M θ W r t).det‖≤‖(M 0 W' r' t).det‖
  let C:=ℤ×ℤ
  let f (H:Finset C)(u:V):Prop:=cellsOf u⊆H
  let L (u v:V):Prop:=u≠v∧(cellsOf u∩cellsOf v).card=2
  let J (H:Finset C)(A:Finset V):Prop:=(∀ u∈A,f H u)∧∀ u∈A,∀ z:V,f H z→z∉A→(cellsOf u∩cellsOf z).card≤1
  let E (H:Finset C):Prop:=∀ g:Fin 6→V,Function.Injective g→(∀ i,f H (g i))→(∀ j:Fin 6,0<j.val→∃ i:Fin 6,i.val<j.val∧g i≠g j∧2≤(cellsOf (g i)∩cellsOf (g j)).card)→J H (Finset.univ.image g)
  let S (i:Fin 8):Finset V:=((![[0,1,2,3,4,5],[0,1,2,3,5,7],[0,1,2,3,8,9],[0,2,3,4,5,7],[0,2,3,4,5,9],[0,2,3,5,8,9],[0,2,3,8,9,11],[2,3,5,6,8,9]] i:List ℕ).map (fun n=>(Int.ofNat (n/6),Int.ofNat (n/2%3),n%2==1))).toFinset
  let root (i j:Fin 8):C:=let n:=(![![0,1,2,3,7,6,5,4],![0,1,2,3,6,5,4,8],![0,1,2,6,10,9,5,4],![1,2,3,7,6,5,4,8],![1,2,3,7,6,9,5,4],![1,2,3,6,10,9,5,4],![1,2,6,7,10,9,5,4],![1,2,3,6,5,8,9,10]] i j:ℕ);(Int.ofNat (n/4),Int.ofNat (n%4))
  ∀ K:Finset C,IsBenzenoid K→E K→∀ i:Fin 8,J K (S i)→∀ p:Fin 8→Finset C,(∀ j,root i j∈p j)→(∀ c,c∈K↔∃ j,c∈p j)→(∀ j k,j≠k→Disjoint (p j) (p k))→(∀ j k,j≠k→∀ u∈p j,∀ v∈p k,cellGraph.Adj u v → u=root i j∧v=root i k)→(∀ j,IsBenzenoid (p j))→(∀ j,G (p j))→G K

theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2
  dsimp only [OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H3]
  intro K hb hE i hc hs
  obtain ⟨p,hroot,hcover,hdisj,hcross,hvalid⟩:=h1 K hb i hc
  apply h2 K hb hE i hc p hroot hcover hdisj hcross (fun j=>(hvalid j).1)
  intro j
  exact hs (p j) (fun c h=>(hcover c).mpr ⟨j,h⟩) (hvalid j).2 (hvalid j).1
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H3_R1
