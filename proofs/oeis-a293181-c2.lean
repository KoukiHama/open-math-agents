import OMAStatements.S_oeis_a293181_c2
import Mathlib

/-!
Use the derivative of the product of the two exponential generating series.
In the partition recurrence a new pair either joins old blocks or
forms one or two new blocks.
-/

open OMA.S_oeis_a293181_c2 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a293181_c2.main := by
  let A (n : ℕ) := PowerSeries.mk (fun m => (m:ℚ)^n * a85 m / m.factorial)
  let B := PowerSeries.mk (fun m => (a38205 m : ℚ) / m.factorial)
  let D := (1-X)*B
  have shift (f : ℚ⟦X⟧) (k : ℕ) : coeff (k+1) (X*f) = coeff k f := by
    simp
  have da : derivative ℚ (A 0) = (1+X)*A 0 := by
    ext k
    rw [add_mul, one_mul, map_add, coeff_derivative]
    cases k with
    | zero => norm_num [A, coeff_zero_X_mul, a85]
    | succ k =>
      rw [shift]
      simp only [A, coeff_mk, pow_zero, one_mul, a85, Nat.factorial_succ]
      push_cast
      field_simp
  have db : (1-X)*derivative ℚ B = X*(X*B) := by
    ext k
    rw [sub_mul, one_mul, map_sub]
    rcases k with _ | _ | k
    · norm_num [coeff_zero_X_mul, coeff_derivative, B, a38205]
    · rw [shift, shift, coeff_zero_X_mul]
      norm_num [coeff_derivative, B, a38205]
    rw [shift, shift, shift, coeff_derivative, coeff_derivative]
    simp only [B, coeff_mk, a38205, Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have dd : derivative ℚ D = -(1+X)*D := by
    unfold D
    rw [Derivation.leibniz, map_sub, derivative_X, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul, db]
    ring
  have init : A 0 * D = 1 := by
    have z : derivative ℚ (A 0 * D) = 0 := by
      rw [Derivation.leibniz, da, dd, smul_eq_mul, smul_eq_mul]
      ring
    ext k
    cases k with
    | zero => simp [D, A, B, a85, a38205]
    | succ k =>
      have e := congrArg (coeff k) z
      rw [coeff_derivative, map_zero] at e
      rw [coeff_one, if_neg (by omega)]
      exact (mul_eq_zero.mp e).resolve_right (by positivity)
  have an (n : ℕ) : A (n+1) = X * derivative ℚ (A n) := by
    ext k
    cases k with
    | zero => simp [A, coeff_zero_X_mul]
    | succ k =>
      rw [shift, coeff_derivative]
      simp only [A, coeff_mk, pow_succ, Nat.cast_succ]
      ring
  have step (n : ℕ) : A (n+1)*D =
      X*derivative ℚ (A n*D) + X*(A n*D) + X*(X*(A n*D)) := by
    rw [an, Derivation.leibniz, dd, smul_eq_mul, smul_eq_mul]
    ring
  have ct (n k : ℕ) : coeff k (A n*D) = T n k := by
    induction n generalizing k with
    | zero => simp [init, T, coeff_one]
    | succ n ih =>
      rw [step, map_add, map_add]
      rcases k with _ | _ | k
      · simp [coeff_zero_X_mul, T]
      · rw [shift, shift, shift, coeff_zero_X_mul, coeff_derivative, ih, ih, T]
        simp
      rw [shift, shift, shift, shift, coeff_derivative, ih, ih, ih, T]
      push_cast
      ring
  have cr (n k : ℕ) : coeff k (A n * B) = R n k := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    unfold R
    apply Finset.sum_congr rfl
    intro m _
    simp only [A, B, coeff_mk]
    ring
  constructor
  · intro n k
    rw [← ct, show A n * D = A n * B - X * (A n * B) by unfold D; ring, map_sub, cr]
    cases k with
    | zero => simp [coeff_zero_X_mul]
    | succ k => simp [shift, cr]
  clear ct cr da db dd init step an shift D B A
  intro n k
  have finite (i j : ℕ) : (InvPart i j).Finite := by
    apply (Finset.powerset (Finset.Icc 1 (2*i)).powerset).finite_toSet.subset
    intro P hP
    apply Finset.mem_powerset.mpr
    exact fun b hb => Finset.mem_powerset.mpr (hP.2.2.1 b hb)
  induction n generalizing k with
  | zero =>
    have e : InvPart 0 k = if k = 0 then {∅} else ∅ := by
      ext P
      have empty (h : P ∈ InvPart 0 k) : P = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨x, hx⟩ := h.1 b hb
        have := Finset.mem_Icc.mp (h.2.2.1 b hb hx)
        omega
      by_cases h : k = 0
      · subst k
        simp only [if_true, Set.mem_singleton_iff]
        exact ⟨empty, by rintro rfl; simp [InvPart]⟩
      rw [if_neg h]
      exact iff_of_false (fun hp => h (by rw [← hp.2.2.2.2.2, empty hp]; rfl)) (by simp)
    unfold count
    rw [e, T]
    split <;> simp
  | succ n ih =>
    cases k with
    | zero =>
      have e : InvPart (n+1) 0 = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        intro P h
        obtain ⟨b, hb, _⟩ := h.2.2.2.1 1 (Finset.mem_Icc.mpr (by omega))
        rw [Finset.card_eq_zero.mp h.2.2.2.2.2] at hb
        simp at hb
      simp [count, e, T]
    | succ k =>
      classical
      let x := 2*n+1
      let y := 2*n+2
      let I := Finset.Icc 1 (2*n)
      let J := Finset.Icc 1 (2*(n+1))
      have xy : x ≠ y := by unfold x y; omega
      have xi : x ∉ I := by simp [I, x]
      have yi : y ∉ I := by simp [I, y]
      have ji (z : ℕ) : z ∈ J ↔ z ∈ I ∨ z = x ∨ z = y := by
        simp only [I, J, x, y, Finset.mem_Icc]
        omega
      have sx : sw x = y := by unfold sw x y; split <;> omega
      have sy : sw y = x := by unfold sw x y; split <;> omega
      have ss (z : ℕ) : sw (sw z) = z := by unfold sw; split_ifs <;> omega
      have si (z : ℕ) : sw z ∈ I ↔ z ∈ I := by
        simp only [I, Finset.mem_Icc, sw]
        split <;> omega
      let S (b : Finset ℕ) := b.image sw
      have sm (z : ℕ) (b : Finset ℕ) : z ∈ S b ↔ sw z ∈ b := by
        rw [show S b = b.image sw from rfl, Finset.mem_image]
        exact ⟨by rintro ⟨w, hw, rfl⟩; rwa [ss], fun h => ⟨_, h, ss z⟩⟩
      have inv (b : Finset ℕ) : S (S b) = b := by ext z; rw [sm, sm, ss]
      have inj : Function.Injective S := (show Function.LeftInverse S S from inv).injective
      have uniq {i j : ℕ} {P : Finset (Finset ℕ)} (h : P ∈ InvPart i j)
          {b c : Finset ℕ} (hb : b ∈ P) (hc : c ∈ P)
          {z : ℕ} (u : z ∈ b) (v : z ∈ c) : b = c := by
        by_contra e
        exact Finset.disjoint_left.mp (h.2.1 b hb c hc e) u v
      let cut (b : Finset ℕ) := b ∩ I
      have sc (b : Finset ℕ) : S (cut b) = cut (S b) := by
        ext z
        rw [sm]
        simp only [cut, Finset.mem_inter, si, sm]
      let grow (b c : Finset ℕ) :=
        c ∪ ((if c = b then {x} else ∅) ∪ (if c = S b then {y} else ∅))
      have gm (b c : Finset ℕ) (z : ℕ) : z ∈ grow b c ↔
          z ∈ c ∨ c = b ∧ z = x ∨ c = S b ∧ z = y := by
        unfold grow
        rw [Finset.mem_union, Finset.mem_union]
        have aux (a : ℕ) (u : Finset ℕ) : z ∈ (if c = u then {a} else (∅ : Finset ℕ)) ↔ c = u ∧ z = a := by
          by_cases h : c = u <;> simp [h]
        rw [aux,aux]
      have cg (b c : Finset ℕ) (hc : c ⊆ I) : cut (grow b c) = c := by
        ext z
        rw [show cut (grow b c) = grow b c ∩ I from rfl, Finset.mem_inter, gm]
        refine ⟨?_, fun h => ⟨.inl h,hc h⟩⟩
        rintro ⟨hz,hi⟩
        rcases hz with h | ⟨_,rfl⟩ | ⟨_,rfl⟩
        · exact h
        · exact (xi hi).elim
        · exact (yi hi).elim
      have sg (b c : Finset ℕ) : S (grow b c) = grow b (S c) := by
        ext z
        rw [sm, gm, gm, sm, inj.eq_iff, show S c = b ↔ c = S b by
          rw [← inj.eq_iff, inv]]
        have ax : sw z = x ↔ z = y := by rw [← sy, (show Function.LeftInverse sw sw from ss).injective.eq_iff]
        have ay : sw z = y ↔ z = x := by rw [← sx, (show Function.LeftInverse sw sw from ss).injective.eq_iff]
        rw [ax,ay,@or_comm (c = b ∧ z = y) (c = S b ∧ z = x)]
      let U : Set (Finset (Finset ℕ) × Finset ℕ) :=
        {p | p.1 ∈ InvPart n (k+1) ∧ p.2 ∈ p.1}
      let g (p : Finset (Finset ℕ) × Finset ℕ) := p.1.image (grow p.2)
      have goodG (p : Finset (Finset ℕ) × Finset ℕ) (hp : p ∈ U) :
          g p ∈ InvPart (n+1) (k+1) ∧ ∀ c ∈ g p, (cut c).Nonempty := by
        obtain ⟨P,b⟩ := p
        change P ∈ InvPart n (k+1) ∧ b ∈ P at hp
        obtain ⟨h,hb⟩ := hp
        have sub : ∀ c ∈ P, c ⊆ I := h.2.2.1
        change P.image (grow b) ∈ InvPart (n+1) (k+1) ∧ ∀ c ∈ P.image (grow b), (cut c).Nonempty
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
        · intro c hc
          obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hc
          exact (h.1 d hd).mono (fun z hz => (gm b d z).mpr (.inl hz))
        · intro c hc d hd ne
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
          apply Finset.disjoint_left.mpr
          intro z hz hw
          rw [gm] at hz hw
          have hdj : z ∈ u → z ∉ v := fun hz => Finset.disjoint_left.mp (h.2.1 u hu v hv (fun e => ne (by rw [e]))) hz
          have su : z ∈ u → z ∈ I := @sub u hu z
          have sv : z ∈ v → z ∈ I := @sub v hv z
          clear * - hdj su sv hz hw xi yi xy ne
          grind only
        · intro c hc z hz
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
          rw [gm] at hz
          apply (ji z).mpr
          have su : z ∈ u → z ∈ I := @sub u hu z
          exact hz.imp su (Or.imp And.right And.right)
        · intro z hz
          rcases (ji z).mp hz with hz | rfl | rfl
          · obtain ⟨u,hu,zu⟩ := h.2.2.2.1 z hz
            exact ⟨_, Finset.mem_image_of_mem (grow b) hu, (gm b u z).mpr (.inl zu)⟩
          · exact ⟨_, Finset.mem_image_of_mem (grow b) hb, (gm b b x).mpr (.inr (.inl ⟨rfl,rfl⟩))⟩
          · exact ⟨_, Finset.mem_image_of_mem (grow b) (h.2.2.2.2.1 b hb),
              (gm b (S b) y).mpr (.inr (.inr ⟨rfl,rfl⟩))⟩
        · intro c hc
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
          change S (grow b u) ∈ _
          rw [sg]
          exact Finset.mem_image_of_mem _ (h.2.2.2.2.1 u hu)
        · rw [Finset.card_image_of_injOn, h.2.2.2.2.2]
          intro u hu v hv e
          exact (cg b u (sub u hu)).symm.trans ((congrArg cut e).trans (cg b v (sub v hv)))
        · intro c hc
          obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
          rw [cg b u (sub u hu)]
          exact h.1 u hu
      have injG : Set.InjOn g U := by
        have back (p) (hp : p ∈ U) : (g p).image cut = p.1 := by
          unfold g
          rw [Finset.image_image]
          exact Finset.image_congr (g := id)
            (fun c hc => cg p.2 c (hp.1.2.2.1 c hc)) |>.trans Finset.image_id
        intro p hp q hq e
        apply Prod.ext
        · rw [← back p hp, ← back q hq, e]
        have hp' : grow p.2 p.2 ∈ g q := e ▸ Finset.mem_image_of_mem (grow p.2) hp.2
        have eq := uniq (goodG q hq).1 hp' (Finset.mem_image_of_mem (grow q.2) hq.2)
          ((gm p.2 p.2 x).mpr (.inr (.inl ⟨rfl,rfl⟩))) ((gm q.2 q.2 x).mpr (.inr (.inl ⟨rfl,rfl⟩)))
        rw [← cg p.2 p.2 (hp.1.2.2.1 _ hp.2), eq, cg q.2 q.2 (hq.1.2.2.1 _ hq.2)]
      have ontoG (Q : Finset (Finset ℕ)) (h : Q ∈ InvPart (n+1) (k+1))
          (all : ∀ c ∈ Q, (cut c).Nonempty) : Q ∈ g '' U := by
        obtain ⟨b,hb,hx⟩ := h.2.2.2.1 x ((ji x).mpr (.inr (.inl rfl)))
        have ci : Set.InjOn cut ↑Q := by
          intro c hc d hd e
          obtain ⟨z,hz⟩ := all c hc
          have hw : z ∈ cut d := e ▸ hz
          exact uniq h hc hd (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hw).1
        refine ⟨(Q.image cut, cut b), ⟨?_, Finset.mem_image_of_mem cut hb⟩, ?_⟩
        · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro c hc
            obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
            exact all u hu
          · intro c hc d hd ne
            obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
            obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
            exact (h.2.1 u hu v hv (fun e => ne (by rw [e]))).mono
              Finset.inter_subset_left Finset.inter_subset_left
          · intro c hc
            obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hc
            exact Finset.inter_subset_right
          · intro z hz
            obtain ⟨u,hu,zu⟩ := h.2.2.2.1 z ((ji z).mpr (.inl hz))
            exact ⟨_, Finset.mem_image_of_mem cut hu, Finset.mem_inter.mpr ⟨zu,hz⟩⟩
          · intro c hc
            obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hc
            change S (cut u) ∈ _
            rw [sc]
            exact Finset.mem_image_of_mem _ (h.2.2.2.2.1 u hu)
          · rw [Finset.card_image_of_injOn ci, h.2.2.2.2.2]
        change (Q.image cut).image (grow (cut b)) = Q
        rw [Finset.image_image]
        refine (Finset.image_congr (g := id) ?_).trans Finset.image_id
        intro u hu
        change grow (cut b) (cut u) = u
        ext z
        rw [gm, sc]
        have sb : S b ∈ Q := h.2.2.2.2.1 b hb
        have hy : y ∈ S b := (sm y b).mpr (by rwa [sy])
        constructor
        · rintro (hz | ⟨e,rfl⟩ | ⟨e,rfl⟩)
          · exact (Finset.mem_inter.mp hz).1
          · rwa [ci hu hb e]
          · rwa [ci hu sb e]
        intro hz
        rcases (ji z).mp (h.2.2.1 u hu hz) with hi | rfl | rfl
        · exact .inl (Finset.mem_inter.mpr ⟨hz,hi⟩)
        · exact .inr (.inl ⟨congrArg cut (uniq h hu hb hz hx),rfl⟩)
        · exact .inr (.inr ⟨congrArg cut (uniq h hu sb hz hy),rfl⟩)
      let E : Finset (Finset ℕ) := {{x,y}}
      let F : Finset (Finset ℕ) := {{x},{y}}
      have ce : E.card = 1 := by simp [E]
      have cf : F.card = 2 := by simp [F, xy]
      let purePart (L : Finset (Finset ℕ)) :=
        (∀ b ∈ L, b.Nonempty) ∧ (∀ b ∈ L, ∀ c ∈ L, b ≠ c → Disjoint b c) ∧
        (∀ z, (∃ b ∈ L, z ∈ b) ↔ z = x ∨ z = y) ∧ ∀ b ∈ L, S b ∈ L
      have pe : purePart E := by
        simp [purePart, E, S, sx, sy, Finset.pair_comm y x]
      have pf : purePart F := by
        simp [purePart, F, S, sx, sy, xy, xy.symm]
      let V (L : Finset (Finset ℕ)) := {P : Finset (Finset ℕ) | P ∈ InvPart n P.card ∧ P.card + L.card = k+1}
      let addL (L P : Finset (Finset ℕ)) := P ∪ L
      have dis {L P : Finset (Finset ℕ)} (hl : purePart L) (hp : P ∈ InvPart n P.card)
          {b c} (hb : b ∈ P) (hc : c ∈ L) : Disjoint b c := by
        apply Finset.disjoint_left.mpr
        intro z hz hw
        have hi : z ∈ I := hp.2.2.1 b hb hz
        rcases (hl.2.2.1 z).mp ⟨_,hc,hw⟩ with rfl | rfl
        · exact xi hi
        · exact yi hi
      have dl {L P : Finset (Finset ℕ)} (hl : purePart L) (hp : P ∈ InvPart n P.card) :
          Disjoint P L := by
        apply Finset.disjoint_left.mpr
        intro b hb hc
        obtain ⟨z,hz⟩ := hp.1 b hb
        exact Finset.disjoint_left.mp (dis hl hp hb hc) hz hz
      have imageL {L} (hl : purePart L) : addL L '' V L =
          {Q | Q ∈ InvPart (n+1) (k+1) ∧ L ⊆ Q} := by
        ext Q
        constructor
        · rintro ⟨P,⟨hp,hk⟩,rfl⟩
          refine ⟨⟨?_,?_,?_,?_,?_,?_⟩, Finset.subset_union_right⟩
          · intro b hb
            exact (Finset.mem_union.mp hb).elim (hp.1 b) (hl.1 b)
          · intro b hb c hc ne
            rcases Finset.mem_union.mp hb with hb | hb <;>
              rcases Finset.mem_union.mp hc with hc | hc
            · exact hp.2.1 b hb c hc ne
            · exact dis hl hp hb hc
            · exact (dis hl hp hc hb).symm
            · exact hl.2.1 b hb c hc ne
          · intro b hb z hz
            apply (ji z).mpr
            rcases Finset.mem_union.mp hb with hb | hb
            · exact .inl (hp.2.2.1 b hb hz)
            · exact .inr ((hl.2.2.1 z).mp ⟨_,hb,hz⟩)
          · intro z hz
            rcases (ji z).mp hz with hi | hi
            · obtain ⟨b,hb,hz⟩ := hp.2.2.2.1 z hi
              exact ⟨_, Finset.mem_union_left _ hb,hz⟩
            obtain ⟨b,hb,hz⟩ := (hl.2.2.1 z).mpr hi
            exact ⟨_, Finset.mem_union_right _ hb,hz⟩
          · intro b hb
            exact Finset.mem_union.mpr ((Finset.mem_union.mp hb).imp
              (hp.2.2.2.2.1 b) (hl.2.2.2 b))
          · exact (Finset.card_union_of_disjoint (dl hl hp)).trans hk
        rintro ⟨h,sub⟩
        have out (b) (hb : b ∈ Q) (hn : b ∉ L) : b ⊆ I := by
          intro z hz
          rcases (ji z).mp (h.2.2.1 b hb hz) with hi | hi
          · exact hi
          obtain ⟨c,hc,hw⟩ := (hl.2.2.1 z).mpr hi
          exact (hn ((uniq h hb (sub hc) hz hw).symm ▸ hc)).elim
        refine ⟨Q \ L, ⟨⟨?_,?_,?_,?_,?_,rfl⟩,?_⟩, Finset.sdiff_union_of_subset sub⟩
        · exact fun b hb => h.1 b (Finset.mem_sdiff.mp hb).1
        · exact fun b hb c hc => h.2.1 b (Finset.mem_sdiff.mp hb).1 c (Finset.mem_sdiff.mp hc).1
        · exact fun b hb => out b (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2
        · intro z hz
          obtain ⟨b,hb,hw⟩ := h.2.2.2.1 z ((ji z).mpr (.inl hz))
          refine ⟨b,Finset.mem_sdiff.mpr ⟨hb,?_⟩,hw⟩
          intro hbl
          rcases (hl.2.2.1 z).mp ⟨_,hbl,hw⟩ with rfl | rfl
          · exact xi hz
          · exact yi hz
        · intro b hb
          obtain ⟨hu,hv⟩ := Finset.mem_sdiff.mp hb
          refine Finset.mem_sdiff.mpr ⟨h.2.2.2.2.1 b hu, fun hw => hv ?_⟩
          rw [← inv b]
          exact hl.2.2.2 _ hw
        · rw [Finset.card_sdiff_add_card_eq_card sub, h.2.2.2.2.2]
      have injL {L} (hl : purePart L) : Set.InjOn (addL L) (V L) := by
        intro P hp Q hq e
        change P ∪ L = Q ∪ L at e
        have u := dl hl hp.1
        have v := dl hl hq.1
        ext b
        have h : b ∈ P → b ∉ L := fun hb => Finset.disjoint_left.mp u hb
        have j : b ∈ Q → b ∉ L := fun hb => Finset.disjoint_left.mp v hb
        have w := Finset.ext_iff.mp e b
        simp only [Finset.mem_union] at w
        exact ⟨fun hb => (w.mp (.inl hb)).resolve_right (h hb),
          fun hb => (w.mpr (.inl hb)).resolve_right (j hb)⟩
      clear sg cg sc sm dis dl si ss inj inv
      have decomp : InvPart (n+1) (k+1) = g '' U ∪ (addL E '' V E ∪ addL F '' V F) := by
        rw [imageL pe, imageL pf]
        ext Q
        constructor
        · intro h
          by_cases hall : ∀ c ∈ Q, (cut c).Nonempty
          · exact .inl (ontoG Q h hall)
          rw [not_forall] at hall
          simp only [not_forall] at hall
          obtain ⟨b,hb,hne⟩ := hall
          have sub (z) (hz : z ∈ b) : z = x ∨ z = y :=
            ((ji z).mp (h.2.2.1 b hb hz)).resolve_left
              (fun hi => hne ⟨z,Finset.mem_inter.mpr ⟨hz,hi⟩⟩)
          have sb : S b ∈ Q := h.2.2.2.2.1 b hb
          obtain ⟨z,hz⟩ := h.1 b hb
          have hz' := sub z hz
          have casesB : b = {x,y} ∨ b = {x} ∨ b = {y} := by
            clear * - hz hz' sub
            by_cases hx : x ∈ b
            · by_cases hy : y ∈ b
              · left; ext w; simp only [Finset.mem_insert, Finset.mem_singleton]; grind
              · right; left; ext w; simp only [Finset.mem_singleton]; grind
            · right; right; ext w; simp only [Finset.mem_singleton]; grind
          right
          rcases casesB with rfl | rfl | rfl
          · exact .inl ⟨h, by simp [E,hb]⟩
          · simp only [S, Finset.image_singleton, sx] at sb
            exact .inr ⟨h, by intro b hbt; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hbt; rcases hbt with rfl | rfl <;> assumption⟩
          · simp only [S, Finset.image_singleton, sy] at sb
            exact .inr ⟨h, by intro b hbt; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hbt; rcases hbt with rfl | rfl <;> assumption⟩
        rintro (⟨p,hp,rfl⟩ | h | h)
        · exact (goodG p hp).1
        · exact h.1
        · exact h.1
      have de : Disjoint (addL E '' V E) (addL F '' V F) := by
        rw [imageL pe, imageL pf]
        apply Set.disjoint_left.mpr
        intro Q he hf
        have eq := uniq he.1 (he.2 (show ({x,y} : Finset ℕ) ∈ E by simp [E]))
          (hf.2 (show ({x} : Finset ℕ) ∈ F by simp [F])) (z := x) (by simp) (by simp)
        have : y ∈ ({x} : Finset ℕ) := eq ▸ (show y ∈ ({x,y} : Finset ℕ) by simp)
        exact xy.symm (Finset.mem_singleton.mp this)
      have dg : Disjoint (g '' U) (addL E '' V E ∪ addL F '' V F) := by
        rw [imageL pe, imageL pf]
        apply Set.disjoint_left.mpr
        rintro _ ⟨p,hp,rfl⟩ (he | hf)
        · obtain ⟨z,hz⟩ := (goodG p hp).2 _ (he.2 (show ({x,y} : Finset ℕ) ∈ E by simp [E]))
          simp only [cut, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hz
          clear * - hz xi yi
          grind only
        · obtain ⟨z,hz⟩ := (goodG p hp).2 _ (hf.2 (show ({x} : Finset ℕ) ∈ F by simp [F]))
          simp only [cut, Finset.mem_inter, Finset.mem_singleton] at hz
          clear * - hz xi yi
          grind only
      clear goodG ontoG imageL uniq gm ji xy xi yi sx sy
      have cu : U.ncard = (k+1)*count n (k+1) := by
        clear * - U
        let e (P : Finset (Finset ℕ)) (hp : P ∈ InvPart n (k+1)) :
            ↥P ≃ Fin (k+1) := Fintype.equivFinOfCardEq
              ((Fintype.card_coe P).trans hp.2.2.2.2.2)
        let f : U ≃ Fin (k+1) × ↥(InvPart n (k+1)) :=
          { toFun := fun p => (e p.val.1 p.property.1 ⟨p.val.2,p.property.2⟩,
                ⟨p.val.1,p.property.1⟩)
            invFun := fun q => ⟨(q.2.val,((e _ q.2.property).symm q.1).val),
                q.2.property, ((e _ q.2.property).symm q.1).property⟩
            left_inv := by rintro ⟨⟨P,b⟩,hp,hb⟩; simp
            right_inv := by rintro ⟨i,P,hp⟩; simp }
        rw [← Nat.card_coe_set_eq, Nat.card_congr f, Nat.card_prod, Nat.card_fin,
          Nat.card_coe_set_eq]
        rfl
      have vv (L : Finset (Finset ℕ)) (j : ℕ) (hj : j+L.card = k+1) :
          V L = InvPart n j := by
        clear * - V hj
        ext P
        change (P ∈ InvPart n P.card ∧ P.card + L.card = k+1) ↔ _
        constructor
        · rintro ⟨hp,hc⟩
          rwa [show j = P.card by omega]
        intro hp
        exact ⟨by rwa [hp.2.2.2.2.2], by rw [hp.2.2.2.2.2,hj]⟩
      have ft := finite (n+1) (k+1)
      rw [decomp] at ft
      rw [count, decomp, Set.ncard_union_eq dg (ft.subset Set.subset_union_left)
          (ft.subset Set.subset_union_right), Set.ncard_union_eq de
          (ft.subset (Set.subset_union_left.trans Set.subset_union_right))
          (ft.subset (Set.subset_union_right.trans Set.subset_union_right)),
          injG.ncard_image, (injL pe).ncard_image, (injL pf).ncard_image, cu, vv E k (by omega)]
      change (k+1)*count n (k+1) + (count n k + (V F).ncard) = _
      rw [ih,ih]
      cases k with
      | zero =>
        have ve : V F = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro P ⟨_,hk⟩
          omega
        simp [ve,T]
      | succ k =>
        rw [vv F k (by omega), ← show count n k = (InvPart n k).ncard from rfl, ih, T]
        exact (Nat.add_assoc _ _ _).symm
