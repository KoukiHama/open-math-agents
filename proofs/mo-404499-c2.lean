import OMAStatements.S_mo_404499_c2

open OMA.S_mo_404499_c2

private lemma mem_stab_of_iff (S : Finset ℂ) {w : ℂ} (hw : w ≠ 0)
    (h : ∀ z, w * z ∈ S ↔ z ∈ S) : w ∈ stab S := by
  change (fun z => w * z) '' (S : Set ℂ) = (S : Set ℂ)
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).2 hx
  · intro hz
    have he : w * (z / w) = z := by field_simp
    exact ⟨z / w, (h _).1 (he.symm ▸ hz), he⟩

private lemma stab_maps {S : Finset ℂ} {w z : ℂ} (hw : w ∈ stab S)
    (hz : z ∈ S) : w * z ∈ S := by
  change (fun z => w * z) '' (S : Set ℂ) = (S : Set ℂ) at hw
  have h : w * z ∈ (fun z => w * z) '' (S : Set ℂ) := ⟨z, hz, rfl⟩
  rwa [hw] at h

private lemma quad_zero {a b c A B C : ℂ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (ha : A*a^2+B*a+C=0) (hb : A*b^2+B*b+C=0)
    (hc : A*c^2+B*c+C=0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have h₁ : A*(a+b)+B=0 := by
    apply (mul_eq_zero.mp (show (a-b)*(A*(a+b)+B)=0 by linear_combination ha-hb)).resolve_left
    exact sub_ne_zero.mpr hab
  have h₂ : A*(a+c)+B=0 := by
    apply (mul_eq_zero.mp (show (a-c)*(A*(a+c)+B)=0 by linear_combination ha-hc)).resolve_left
    exact sub_ne_zero.mpr hac
  have hA : A = 0 :=
    (mul_eq_zero.mp (show A*(b-c)=0 by linear_combination h₁-h₂)).resolve_right
      (sub_ne_zero.mpr hbc)
  simp [hA] at h₁
  exact ⟨hA, h₁, by simpa [hA, h₁] using ha⟩

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_404499_c2.main := by
  classical
  intro S hS
  obtain ⟨hcard, hsum⟩ := hS
  have pick (T : Finset ℂ) (n : ℕ) (h : T.card = n+1) :
      ∃ x ∈ T, (T.erase x).card = n := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    exact ⟨x,hx,by rw [Finset.card_erase_of_mem hx,h]; omega⟩
  obtain ⟨a,ha,h₁⟩ := pick S 3 hcard
  obtain ⟨b,hb,h₂⟩ := pick (S.erase a) 2 h₁
  obtain ⟨c,hc,h₃⟩ := pick ((S.erase a).erase b) 1 h₂
  obtain ⟨e,he,h₄⟩ := pick (((S.erase a).erase b).erase c) 0 h₃
  have hf := Finset.card_eq_zero.mp h₄
  have hset : S = {a,b,c,e} := by
    rw [← Finset.insert_erase ha, ← Finset.insert_erase hb, ← Finset.insert_erase hc,
      ← Finset.insert_erase he, hf]
    rfl
  simp only [Finset.mem_erase] at hb hc he
  have hsum' : a+b+c+e=0 := by
    rw [hset] at hsum
    simpa [Finset.sum_insert, hb.1.symm, hc.1.symm, hc.2.1.symm, he.1.symm,
      he.2.1.symm, he.2.2.1.symm, add_assoc] using hsum
  let B := a*b+a*c+a*e+b*c+b*e+c*e
  let C := -(a*b*c+a*b*e+a*c*e+b*c*e)
  let D := a*b*c*e
  have root (z : ℂ) : z ∈ S ↔ z^4+B*z^2+C*z+D=0 := by
    have h : (z-a)*(z-b)*(z-c)*(z-e)=z^4+B*z^2+C*z+D := by
      dsimp [B,C,D]
      linear_combination -z^3*hsum'
    rw [← h,hset]
    simp only [Finset.mem_insert, Finset.mem_singleton, mul_eq_zero, sub_eq_zero]
    tauto
  have nonzero : ∃ x ∈ S, x ≠ 0 := by
    by_cases h : a = 0
    · exact ⟨b,hb.2,h ▸ hb.1⟩
    · exact ⟨a,ha,h⟩
  obtain ⟨x,hx,hx₀⟩ := nonzero
  have nontriv : B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 := by
    by_contra! h
    have hz := (root x).1 hx
    simp [h.1,h.2.1,h.2.2,hx₀] at hz
  have inv (w : ℂ) : w ∈ stab S ↔
      (B = 0 ∨ w^2=1) ∧ (C = 0 ∨ w^3=1) ∧ (D = 0 ∨ w^4=1) := by
    constructor
    · intro hw
      have hw₀ : w ≠ 0 := by
        intro hw₀
        change (fun z => w * z) '' (S : Set ℂ) = (S : Set ℂ) at hw
        have hh : x ∈ (fun z => w * z) '' (S : Set ℂ) := hw.symm ▸ hx
        obtain ⟨y,_,hy⟩ := hh
        exact hx₀ (by simpa [hw₀] using hy.symm)
      have eq (z : ℂ) (hz : z ∈ S) :
          (B*(w^2-w^4))*z^2+(C*(w-w^4))*z+D*(1-w^4)=0 := by
        linear_combination (root _).1 (stab_maps hw hz) - w^4*(root z).1 hz
      obtain ⟨hB,hC,hD⟩ := quad_zero hb.1.symm hc.2.1.symm hc.1.symm
        (eq a ha) (eq b hb.2) (eq c hc.2.2)
      have cancel (k l : ℂ) (hk : k ≠ 0) (h : k*(1-l)=0) : l=1 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk)).symm
      refine ⟨?_,?_,?_⟩
      · by_cases h : B = 0
        · exact Or.inl h
        · exact Or.inr (cancel (B*w^2) _ (mul_ne_zero h (pow_ne_zero _ hw₀))
            (by linear_combination hB))
      · by_cases h : C = 0
        · exact Or.inl h
        · exact Or.inr (cancel (C*w) _ (mul_ne_zero h hw₀) (by linear_combination hC))
      · exact (eq_or_ne D 0).elim Or.inl (fun h => Or.inr (cancel D _ h hD))
    · rintro ⟨hB,hC,hD⟩
      have hw₀ : w ≠ 0 := by
        rintro rfl
        simp at hB hC hD
        exact nontriv.elim (fun h => h hB) (fun h => h.elim (fun h => h hC) (fun h => h hD))
      apply mem_stab_of_iff S hw₀
      intro z
      rw [root,root]
      have eB : B*(w^2-w^4)=0 := by
        rcases hB with h|h
        · simp [h]
        · linear_combination -B*w^2*h
      have eC : C*(w-w^4)=0 := by
        rcases hC with h|h
        · simp [h]
        · linear_combination -C*w*(h)
      have eD : D*(1-w^4)=0 := by rcases hD with h|h <;> simp [h]
      have heq : (w*z)^4+B*(w*z)^2+C*(w*z)+D = w^4*(z^4+B*z^2+C*z+D) := by
        linear_combination z^2*eB+z*eC+eD
      rw [heq,mul_eq_zero]
      simp [hw₀]
  have ip : Complex.I^4=1 := by rw [show (4:ℕ)=2*2 by rfl,pow_mul,Complex.I_sq]; norm_num
  have i₂ : Complex.I^2 ≠ 1 := by rw [Complex.I_sq]; norm_num
  have tRel : ((Real.sqrt 3 : ℝ) : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  let t : ℂ := (-1 + (Real.sqrt 3 : ℝ)*Complex.I)/2
  have tquad : t^2+t+1=0 := by
    dsimp [t]
    linear_combination -((Real.sqrt 3 : ℝ) : ℂ)^2/(-4)*Complex.I_sq - tRel/4
  have t₃ : t^3=1 := by linear_combination (t-1)*tquad
  have t₂ : t^2 ≠ 1 := by
    intro h
    have ht : t = 1 := by linear_combination t₃-t*h
    rw [ht] at tquad
    norm_num at tquad
  have t₄ : t^4 ≠ 1 := by
    intro h
    have ht : t = 1 := by linear_combination h-t*t₃
    exact t₂ (by simp [ht])
  have r23 (w : ℂ) (h₂ : w^2=1) (h₃ : w^3=1) : w=1 := by
    linear_combination h₃-w*h₂
  have r34 (w : ℂ) (h₃ : w^3=1) (h₄ : w^4=1) : w=1 := by
    linear_combination h₄-w*h₃
  have r24 (w : ℂ) (h₂ : w^2=1) : w^4=1 := by
    linear_combination (w^2+1)*h₂
  have i₃ : Complex.I^3 ≠ 1 := fun h => i₂ (by rw [r34 _ h ip]; norm_num)
  let powset (n : ℕ) := {w : ℂ | w^n=1}
  have small : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 4 ∧ stab S = powset n := by
    by_cases hB : B = 0 <;> by_cases hC : C = 0 <;> by_cases hD : D = 0
    · exact False.elim (nontriv.elim (fun h => h hB) (fun h => h.elim (fun h => h hC) (fun h => h hD)))
    · refine ⟨4,by decide,by decide,?_⟩
      ext w
      rw [inv]
      simp [powset,hB,hC,hD]
    · refine ⟨3,by decide,by decide,?_⟩
      ext w
      rw [inv]
      simp [powset,hB,hC,hD]
    · refine ⟨1,by decide,by decide,?_⟩
      ext w
      rw [inv]
      simp [powset,hB,hC,hD]
      exact ⟨fun h => r34 _ h.1 h.2,fun h => by simp [h]⟩
    · refine ⟨2,by decide,by decide,?_⟩
      ext w
      rw [inv]
      simp [powset,hB,hC,hD]
    · refine ⟨2,by decide,by decide,?_⟩
      ext w
      rw [inv]
      simp only [powset,Set.mem_setOf_eq,hB,hC,hD,false_or,true_or,true_and]
      exact ⟨And.left,fun h => ⟨h,r24 _ h⟩⟩
    · refine ⟨1,by decide,by decide,?_⟩
      ext w
      rw [inv]
      simp only [powset,Set.mem_setOf_eq,hB,hC,hD,false_or,true_or,and_true,pow_one]
      exact ⟨fun h => r23 _ h.1 h.2,fun h => by simp [h]⟩
    · refine ⟨1,by decide,by decide,?_⟩
      ext w
      rw [inv]
      simp only [powset,Set.mem_setOf_eq,hB,hC,hD,false_or,pow_one]
      exact ⟨fun h => r23 _ h.1 h.2.1,fun h => by simp [h]⟩
  refine ⟨small,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    have hi : Complex.I ∈ stab S := h.symm ▸ ip
    have hB := ((inv _).1 hi).1.resolve_right i₂
    have hC := ((inv _).1 hi).2.1.resolve_right i₃
    refine ⟨x,hx₀,fun z => ?_⟩
    have hh := (root x).1 hx
    rw [root]
    simp only [hB,hC,zero_mul,add_zero] at hh ⊢
    exact ⟨fun hz => by linear_combination hz-hh,fun hz => by linear_combination hz+hh⟩
  · rintro ⟨u,hu,H⟩
    ext w
    change w ∈ stab S ↔ w^4=1
    have huS := (H u).2 rfl
    constructor
    · intro hw
      have hh := (H _).1 (stab_maps hw huS)
      rw [mul_pow] at hh
      exact (mul_right_cancel₀ (pow_ne_zero 4 hu)) (by simpa using hh)
    · intro hw
      apply mem_stab_of_iff S (by rintro rfl; norm_num at hw)
      intro z
      rw [H (w*z),H z,mul_pow,hw,one_mul]
  · intro h
    have ht : t ∈ stab S := h.symm ▸ t₃
    have hB := ((inv _).1 ht).1.resolve_right t₂
    have hD := ((inv _).1 ht).2.2.resolve_right t₄
    have H (z : ℂ) : z ∈ S ↔ z=0 ∨ z^3+C=0 := by
      rw [root]
      simp only [hB,hD,zero_mul,add_zero]
      rw [show z^4+C*z=z*(z^3+C) by ring,mul_eq_zero]
    have hh := ((H x).1 hx).resolve_left hx₀
    refine ⟨x,hx₀,fun z => ?_⟩
    rw [H]
    exact or_congr Iff.rfl ⟨fun hz => by linear_combination hz-hh,
      fun hz => by linear_combination hz+hh⟩
  · rintro ⟨u,hu,H⟩
    ext w
    change w ∈ stab S ↔ w^3=1
    have huS := (H u).2 (Or.inr rfl)
    constructor
    · intro hw
      have hw₀ : w ≠ 0 := by
        intro h
        have hh : x ∈ (fun z => w * z) '' (S : Set ℂ) := hw.symm ▸ hx
        obtain ⟨y,_,hy⟩ := hh
        exact hx₀ (by simpa [h] using hy.symm)
      have hh := ((H _).1 (stab_maps hw huS)).resolve_left (mul_ne_zero hw₀ hu)
      rw [mul_pow] at hh
      exact (mul_right_cancel₀ (pow_ne_zero 3 hu)) (by simpa using hh)
    · intro hw
      have hw₀ : w ≠ 0 := by rintro rfl; norm_num at hw
      apply mem_stab_of_iff S hw₀
      intro z
      rw [H (w*z),H z,mul_eq_zero,mul_pow,hw,one_mul]
      simp [hw₀]
  · intro h
    have hm : (-1 : ℂ) ∈ stab S := h.symm ▸ (by norm_num : (-1 : ℂ)^2=1)
    have hC := ((inv _).1 hm).2.1.resolve_right (by norm_num)
    have hB : B ≠ 0 := by
      intro hh
      have hi := (inv Complex.I).2 ⟨Or.inl hh,Or.inl hC,Or.inr ip⟩
      rw [h] at hi
      exact i₂ hi
    have negmem (z : ℂ) (hz : z ∈ S) : -z ∈ S := by
      simpa using stab_maps hm hz
    have hv : ∃ v ∈ S, v ≠ x ∧ v ≠ -x ∧ v ≠ 0 := by
      by_contra! hh
      have hh' : S ⊆ {x,-x,0} := by
        intro z hz
        simpa only [Finset.mem_insert,Finset.mem_singleton] using
          (show z=x ∨ z= -x ∨ z=0 from by tauto)
      have hl := Finset.card_le_card hh'
      have hc' : ({x,-x,0} : Finset ℂ).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
      omega
    obtain ⟨v,hv,hvx,hvn,hv₀⟩ := hv
    have hxx : x ≠ -x := by intro hh; apply hx₀; linear_combination hh/2
    have hvv : v ≠ -v := by intro hh; apply hv₀; linear_combination hh/2
    have hxn : x ≠ -v := by intro hh; apply hvn; linear_combination hh
    have hnn : -x ≠ -v := by intro hh; apply hvx; linear_combination hh
    have hpairs : S = {x,-x,v,-v} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl|rfl
        exacts [hx,negmem _ hx,hv,negmem _ hv]
      · simp [hcard,hxx,hvv,hxn,hnn,hvx.symm,hvn.symm]
    have hsq : x^2 ≠ v^2 := by
      intro hh
      rcases mul_eq_zero.mp (show (x-v)*(x+v)=0 by linear_combination hh) with hp|hp
      · exact hvx (by linear_combination -hp)
      · exact hvn (by linear_combination hp)
    refine ⟨x,v,hx₀,hv₀,hsq,?_,hpairs⟩
    intro hh
    have hzero : B*(x^2-v^2)=0 := by
      linear_combination (root x).1 hx - (root v).1 hv -(x^2-v^2)*hh -(x-v)*hC
    exact hsq (sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hB))
  · rintro ⟨u,v,hu,hv,_,hn,hset'⟩
    have hm : (-1 : ℂ) ∈ stab S := by
      apply mem_stab_of_iff S (by norm_num)
      intro z
      rw [hset']
      simp only [neg_mul,one_mul,Finset.mem_insert,Finset.mem_singleton,neg_eq_iff_eq_neg,
        neg_neg]
      tauto
    have hi : Complex.I ∉ stab S := by
      intro hh
      have huS : u ∈ S := by simp [hset']
      have H := stab_maps hh huS
      simp only [hset',Finset.mem_insert,Finset.mem_singleton] at H
      have E : (Complex.I*u)^2 = -u^2 := by rw [mul_pow,Complex.I_sq,neg_one_mul]
      have K : u^2 ≠ -u^2 := by
        intro hk
        exact (pow_ne_zero 2 hu) (by linear_combination hk/2)
      rcases H with h|h|h|h
      · rw [h] at E
        exact K E
      · rw [h,neg_sq] at E
        exact K E
      · rw [h] at E
        exact hn (by linear_combination E)
      · rw [h,neg_sq] at E
        exact hn (by linear_combination E)
    obtain ⟨n,hn₁,hn₄,H⟩ := small
    have hnCases : n=1 ∨ n=2 ∨ n=3 ∨ n=4 := by omega
    rw [H] at hm
    have hm' : (-1 : ℂ)^n=1 := hm
    rcases hnCases with rfl|rfl|rfl|rfl
    · norm_num at hm'
    · exact H
    · norm_num at hm'
    · exact False.elim (hi (H.symm ▸ ip))
