import OMAStatements.S_oeis_a257347

/-!
# A257347 via incidence counts on the four-arm spiral

For a fixed prime p, retain positions with no earlier neighbor carrying
a prime below p. Count earlier neighbors divisible by p at these retained
positions, including repeated hits at the same position. H1 bounds the
mean excess at scale N. H2 asks for collisions at positive upper density
if linear-size retained sets can have mean hit count at least one
up to arbitrarily small errors. The two estimates
are open. Neither asks for a position avoiding p.

The transition separates first moments from overlaps. A zero-density
next stage would force near saturation, hence collisions,
whose contribution H1 rules out. The large prefixes witnessing positive
density need not be the same at different stages. The first stage after
2 is unconditional by a covering argument on the actual spiral.

Compare the single-prime recurrence test of oeis-a257347.R1 in PR
#373601 and the availability arguments on the desk by @IvanTrendafilov
and @PythonProgrammer77, including the latter's oeis-a257347.R2. Here only initial segments of the primes are
sieved, using earlier-neighbor incidences without a condition on the
label at the position itself.
-/

namespace OMA.R_oeis_a257347_R3
open OMA.S_oeis_a257347 Finset
open scoped Classical

/-- For each odd prime the excess of hits over retained slots has
nonpositive upper density, normalized by the entire prefix length. -/
def H1 : Prop :=
  let a := fun i : ℕ => OMA.S_oeis_a257347.next (tab i)
  let J := fun i : ℕ => (range i).filter (fun j => Adj (pos j) (pos i))
  let D := fun p N : ℕ => (range N).filter
    (fun i => ∀ j ∈ J i, ∀ q < p, Nat.Prime q → ¬ q ∣ a j)
  let X := fun p i : ℕ => ((J i).filter (fun j => p ∣ a j)).card
  ∀ p : ℕ, p.Prime → 3 ≤ p → ∀ C : ℕ, ∃ M : ℕ, ∀ N ≥ M,
    C * (∑ i ∈ D p N, X p i) ≤ C * (D p N).card + N

/-- If arbitrarily long prefixes retain a fixed positive fraction of slots
and the deficit of hits can be made arbitrarily small relative to prefix
length, some positive fraction of slots have multiple hits infinitely often.
No alignment of the two sequences of prefixes is required. -/
def H2 : Prop :=
  let a := fun i : ℕ => OMA.S_oeis_a257347.next (tab i)
  let J := fun i : ℕ => (range i).filter (fun j => Adj (pos j) (pos i))
  let D := fun p N : ℕ => (range N).filter
    (fun i => ∀ j ∈ J i, ∀ q < p, Nat.Prime q → ¬ q ∣ a j)
  let X := fun p i : ℕ => ((J i).filter (fun j => p ∣ a j)).card
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    (∃ C : ℕ, ∀ T M : ℕ, ∃ N ≥ M, N ≤ C * (D p N).card ∧
      T * (D p N).card ≤ T * (∑ i ∈ D p N, X p i) + N) →
    ∃ L : ℕ, ∀ M : ℕ, ∃ N ≥ M, N ≤ L * ((D p N).filter (fun i => 2 ≤ X p i)).card

lemma transfer (D B E F : ℕ → ℕ)
    (count : ∀ n, D n + E n ≤ F n + B n)
    (mean : ∀ C : ℕ, ∃ M : ℕ, ∀ n ≥ M, C * B n ≤ C * D n + n)
    (overlap : (∃ C : ℕ, ∀ T M : ℕ, ∃ n ≥ M, n ≤ C * D n ∧ T * D n ≤ T * B n + n) →
      ∃ L : ℕ, ∀ M : ℕ, ∃ n ≥ M, n ≤ L * E n)
    (live : ∃ K : ℕ, ∀ M : ℕ, ∃ n ≥ M, n ≤ K * D n) :
    ∃ K : ℕ, ∀ M : ℕ, ∃ n ≥ M, n ≤ K * F n := by
  by_contra dead
  push Not at dead
  obtain ⟨K,hK⟩ := live
  have hits : ∃ C : ℕ, ∀ T M : ℕ, ∃ n ≥ M, n ≤ C * D n ∧ T * D n ≤ T * B n + n := by
    refine ⟨K,fun T M => ?_⟩
    obtain ⟨U,hU⟩ := dead T
    obtain ⟨n,l,g⟩ := hK (max M U)
    obtain ⟨m,u⟩ := max_le_iff.mp l
    refine ⟨n,m,g,?_⟩
    nlinarith only [Nat.mul_le_mul_left T (count n),hU n u,Nat.zero_le (T*E n)]
  obtain ⟨L,hL⟩ := overlap hits
  obtain ⟨T,hT⟩ := dead (2*L)
  obtain ⟨U,hU⟩ := mean (2*L)
  obtain ⟨n,l,g⟩ := hL (max T U)
  obtain ⟨t,u⟩ := max_le_iff.mp l
  nlinarith only [Nat.mul_le_mul_left L (count n),g,hT n t,hU n u]

lemma count_slots (S : Finset ℕ) (X : ℕ → ℕ) :
    S.card + (S.filter (fun i => 2 ≤ X i)).card ≤
    (S.filter (fun i => X i = 0)).card + ∑ i ∈ S, X i := by
  have t := sum_le_sum (s := S) (f := fun i => 1 + if 2 ≤ X i then 1 else 0)
    (g := fun i => (if X i = 0 then 1 else 0) + X i)
    (fun i _ => by split_ifs <;> omega)
  simpa only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] using t

theorem pos_inj : Function.Injective pos := by
  intro t u e
  have B (z : ℕ) : Nat.sqrt (z / 4) ^ 2 ≤ z/4 ∧
      z/4 - Nat.sqrt (z/4)^2 ≤ 2*Nat.sqrt (z/4) := by
    have := Nat.sqrt_le' (z/4)
    have h := Nat.lt_succ_sqrt' (z/4)
    rw [Nat.succ_eq_add_one, add_sq] at h
    constructor <;> omega
  have bt := B t
  have bu := B u
  let k := Nat.sqrt (t/4)
  let l := Nat.sqrt (u/4)
  have kt : (t/4-k^2 : ℕ) ≤ 2*k := bt.2
  have lu : (u/4-l^2 : ℕ) ≤ 2*l := bu.2
  have H (a b : ℕ) (g : (a+3+k)%4=(b+3+l)%4)
      (p : k=l) (q : a/4-k^2=b/4-l^2) (aa : k^2 ≤ a/4) (bb : l^2 ≤ b/4) :
      a=b := by
    rw [← p] at g q bb
    omega
  unfold pos armCell at e
  rw [show Nat.sqrt (t/4) = k by rfl,show Nat.sqrt (u/4) = l by rfl] at e
  split_ifs at e <;> simp only [Prod.mk.injEq] at e <;>
    first | omega | exact H t u (by omega) (by omega) (by omega) bt.1 bu.1

theorem degree {p : ℤ × ℤ} {S : Finset ℕ} (h : ∀ i ∈ S, Adj (pos i) p) : S.card ≤ 9 := by
  let box := (Icc (p.1-1) (p.1+1)) ×ˢ (Icc (p.2-1) (p.2+1))
  have sub : S.image pos ⊆ box := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have h' := h i hi
    simp only [Adj] at h'
    simp only [box,mem_product,mem_Icc]
    omega
  have hc := card_le_card sub
  rw [card_image_of_injective _ pos_inj] at hc
  suffices box.card = 9 by omega
  simp only [box,card_product,Int.card_Icc]
  rw [show (p.1+1+1-(p.1-1))=3 by omega,show (p.2+1+1-(p.2-1))=3 by omega]
  decide


section
variable (a : ℕ → ℕ) (J : ℕ → Finset ℕ)
variable (ha : ∀ i, a i = OMA.S_oeis_a257347.next (tab i))
variable (hJ : ∀ {i j}, j ∈ J i ↔ j < i ∧ Adj (pos j) (pos i))

lemma length_tab (i : ℕ) : (tab i).length = i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [tab,ih]

include ha
lemma tab_eq (i : ℕ) : tab i = (List.range i).map a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [tab, List.range_succ, List.map_append,← ha i]
    exact congrArg (· ++ [a i]) ih

theorem get_term (i j : ℕ) (h : j < i) : (tab i).getD j 0 = a j := by
  rw [tab_eq a ha]
  simp [List.getD,h]

theorem mem_tab {i m : ℕ} : m ∈ tab i ↔ ∃ j < i, a j = m := by
  simp [tab_eq a ha]


include hJ

lemma value (i : ℕ) :
    a i = sInf {m : ℕ | 2 ≤ m ∧ m ∉ tab i ∧ ∀ j ∈ J i, Nat.Coprime m (a j)} := by
  rw [ha i]
  unfold OMA.S_oeis_a257347.next
  congr 1
  ext m
  simp only [Set.mem_ofPred_eq,length_tab,hJ]
  exact and_congr_right (fun _ => and_congr_right (fun _ =>
    ⟨fun h j hj => by rw [← get_term a ha i j hj.1]; exact h j hj.1 hj.2,
     fun h j hj hd => by rw [get_term a ha i j hj]; exact h j ⟨hj,hd⟩⟩))

lemma legal (i : ℕ) :
    2 ≤ a i ∧ a i ∉ tab i ∧ ∀ j ∈ J i, Nat.Coprime (a i) (a j) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rw [value a J ha hJ i]
    apply Nat.sInf_mem (s := {m : ℕ | 2 ≤ m ∧ m ∉ tab i ∧ ∀ j ∈ J i, Nat.Coprime m (a j)})
    obtain ⟨p,hp,pr⟩ := Nat.exists_infinite_primes ((tab i).sum+1)
    have lt (j : ℕ) (hj : j < i) : a j < p := by
      have := List.le_sum_of_mem (show a j ∈ tab i from (mem_tab a ha).mpr ⟨j,hj,rfl⟩)
      omega
    refine ⟨p,pr.two_le,?_,?_⟩
    · intro hm
      obtain ⟨j,hj,e⟩ := (mem_tab a ha).mp hm
      exact (lt j hj).ne e
    · intro j hj
      have aj := (hJ.mp hj).1
      have := (ih j aj).1
      exact pr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) (lt j aj))

theorem a_inj : Function.Injective a := by
  have ne (i j : ℕ) (lt : i < j) : a i ≠ a j :=
    fun e => (legal a J ha hJ j).2.1 ((mem_tab a ha).mpr ⟨i,lt,e⟩)
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · exact (ne i j h e).elim
  · exact h
  · exact (ne j i h e.symm).elim


lemma first (N : ℕ) (S : Finset ℕ)
    (hs : ∀ i, i ∈ S ↔ i < N ∧ ∀ j ∈ J i, ∀ q < 3, Nat.Prime q → ¬ q ∣ a j) :
    N ≤ 10*S.card := by
  let G := fun j => (range N).filter (fun i => j ∈ J i)
  have f (j : ℕ) : (G j).card ≤ 9 := by
    apply degree (p := pos j)
    intro i hi
    have t := (hJ.mp (mem_filter.mp hi).2).2
    unfold Adj at *
    omega
  have sub : range N ⊆ S ∪ S.biUnion G := by
    intro i hi
    by_cases ok : i ∈ S
    · exact mem_union_left _ ok
    rw [hs] at ok
    have h := mem_range.mp hi
    push Not at ok
    obtain ⟨j,hj,q,hq,p,d⟩ := ok h
    have jS : j ∈ S := by
      refine (hs j).mpr ⟨(hJ.mp hj).1.trans h,?_⟩
      intro k hk r hr u v
      have e : r = q := by have := u.two_le; have := p.two_le; omega
      subst r
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,p,d,v⟩) ((legal a J ha hJ j).2.2 k hk)
    exact mem_union_right _ (mem_biUnion.mpr ⟨j,jS,mem_filter.mpr ⟨hi,hj⟩⟩)
  have c := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum (s := S) (fun j _ => f j))) _))
  rw [card_range,sum_const,smul_eq_mul] at c
  omega

end

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a257347.main := by
  intro mean collision m hm
  let a := fun i : ℕ => OMA.S_oeis_a257347.next (tab i)
  let J := fun i : ℕ => (range i).filter (fun j => Adj (pos j) (pos i))
  let D := fun p N : ℕ => (range N).filter
    (fun i => ∀ j ∈ J i, ∀ q < p, Nat.Prime q → ¬ q ∣ a j)
  let X := fun p i : ℕ => ((J i).filter (fun j => p ∣ a j)).card
  have ha : ∀ i, a i = OMA.S_oeis_a257347.next (tab i) := fun _ => rfl
  have hJ : ∀ {i j}, j ∈ J i ↔ j < i ∧ Adj (pos j) (pos i) := by
    intro i j
    simp [J]
  have sieve (p : ℕ) (hp : 3 ≤ p) :
      ∃ K : ℕ, ∀ M : ℕ, ∃ N ≥ M, N ≤ K * (D p N).card := by
    induction p, hp using Nat.le_induction with
    | base =>
      refine ⟨10,fun M => ⟨M,le_rfl,first a J ha hJ M _ ?_⟩⟩
      intro i
      simp only [D,mem_filter,mem_range]
    | succ p hp ih =>
      by_cases prime : p.Prime
      · apply transfer (fun N => (D p N).card)
          (fun N => ∑ i ∈ D p N, X p i)
          (fun N => ((D p N).filter (fun i => 2 ≤ X p i)).card) _
          _ (mean p prime hp) (collision p prime hp) ih
        intro N
        have sub : (D p N).filter (fun i => X p i = 0) ⊆ D (p+1) N := by
          intro i hi
          obtain ⟨ds,z⟩ := mem_filter.mp hi
          obtain ⟨r,h⟩ := mem_filter.mp ds
          refine mem_filter.mpr ⟨r,?_⟩
          intro j hj q hq hpr d
          rcases (Nat.le_of_lt_succ hq).eq_or_lt with he|hl
          · subst q
            have m' : 0 < X p i := card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,d⟩⟩
            exact m'.ne' z
          · exact h j hj q hl hpr d
        exact (count_slots (D p N) (X p)).trans (Nat.add_le_add_right (card_le_card sub) _)
      · obtain ⟨K,hK⟩ := ih
        refine ⟨K,fun M => ?_⟩
        obtain ⟨N,l,c⟩ := hK M
        refine ⟨N,l,c.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
        intro i hi
        obtain ⟨r,h⟩ := mem_filter.mp hi
        refine mem_filter.mpr ⟨r,?_⟩
        intro j hj q hq hpr d
        have ne : q ≠ p := fun e => prime (e ▸ hpr)
        exact h j hj q (by omega) hpr d
  obtain ⟨K,hK⟩ := sieve (m+1) (by omega)
  obtain ⟨N,l,c⟩ := hK (K*m + 1)
  have size : m < (D (m+1) N).card := by
    by_contra! h
    have := Nat.mul_le_mul_left K h
    omega
  by_contra! miss
  have sub : (D (m+1) N).image a ⊆ Icc 2 m := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    refine mem_Icc.mpr ⟨(legal a J ha hJ i).1,?_⟩
    rw [value a J ha hJ i]
    apply Nat.sInf_le
    refine ⟨hm,miss i,?_⟩
    intro j hj
    by_contra bad
    obtain ⟨q,hq,d,e⟩ := Nat.Prime.not_coprime_iff_dvd.mp bad
    have ql := Nat.le_of_dvd (show 0 < m by omega) d
    exact (mem_filter.mp hi).2 j hj q (by omega) hq e
  have u := card_le_card sub
  rw [card_image_of_injective _ (a_inj a J ha hJ),Nat.card_Icc] at u
  omega

end OMA.R_oeis_a257347_R3
