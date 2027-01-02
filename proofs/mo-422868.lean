import OMAStatements.S_mo_422868

namespace OMA.P_mo_422868

open OMA.S_mo_422868

theorem wt_rec (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  cases n <;> simp [wt]

theorem wt_odd (x : ℕ) : wt (2 * x + 1) = wt x + 1 := by
  rw [wt_rec, show (2 * x + 1) / 2 = x by omega]
  omega

theorem wt_two_pow_add : ∀ L r, r < 2 ^ L → wt (2 ^ L + r) = wt r + 1
  | 0, r, hr => by simp [show r = 0 by omega, wt]
  | L + 1, r, hr => by
    rw [pow_succ'] at hr ⊢
    rw [wt_rec, wt_rec r, Nat.mul_add_mod, Nat.mul_add_div two_pos,
      wt_two_pow_add L _ (by omega), add_assoc]

theorem wt_le_of_lt (L r : ℕ) (hr : r < 2 ^ L) : wt r ≤ L :=
  (List.sum_le_card_nsmul _ 1 fun _ h => Nat.le_of_lt_succ (Nat.digits_lt_base one_lt_two h)).trans
    (by simpa using (Nat.digits_length_le_iff one_lt_two r).2 hr)

theorem wt_pos (x : ℕ) (hx : x ≠ 0) : 0 < wt x :=
  List.sum_pos_iff_exists_pos_nat.2
    ⟨_, List.getLast_mem _, Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hx)⟩

/-- g(r) = size(r) + wt(r). -/
def g (r : ℕ) : ℕ := Nat.size r + wt r

theorem g_bit (b : Bool) (x : ℕ) (h : Nat.bit b x ≠ 0) : g (Nat.bit b x) = g x + 1 + b.toNat := by
  rw [g, g, Nat.size_bit h, wt_rec, Nat.bit_mod_two, Nat.bit_div_two]
  omega

theorem g_even (x : ℕ) (hx : x ≠ 0) : g (2 * x) = g x + 1 :=
  g_bit false x (by simpa using hx)

theorem g_odd (x : ℕ) : g (2 * x + 1) = g x + 2 :=
  g_bit true x (Nat.succ_ne_zero _)

theorem g_pos (x : ℕ) (hx : x ≠ 0) : 2 ≤ g x :=
  Nat.add_le_add (Nat.size_pos.2 (Nat.pos_of_ne_zero hx)) (wt_pos x hx)

theorem lt_two_pow_g (s : ℕ) : 2 * s < 2 ^ g s := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact Nat.two_pow_pos _
  · have := Nat.pow_le_pow_right two_pos (Nat.add_le_add_left (wt_pos s hs) s.size)
    rw [pow_succ] at this
    have := s.lt_size_self
    unfold g
    omega

theorem g_succ_le (s : ℕ) (hs : s ≠ 0) : g (s + 1) ≤ g s + 1 := by
  obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' s
  · rw [g_odd, g_even x (by omega)]
  · rw [show 2 * x + 1 + 1 = 2 * (x + 1) from rfl, g_even (x + 1) (by omega), g_odd]
    rcases eq_or_ne x 0 with rfl | hx
    · simp [g, wt]
    · have := g_succ_le x hx
      omega
termination_by s

theorem key (L r : ℕ) (hr : r < 2 ^ L) :
    (0 < c (2 ^ L + r) ↔ L < g r) ∧ (c (2 ^ L + r) = 0 ↔ g r ≤ L) := by
  have hw := wt_le_of_lt L r hr
  have hl : ell (2 * (2 ^ L + r) + 1) = L + 1 :=
    Nat.log_eq_of_pow_le_of_lt_pow (by rw [pow_succ]; omega) (by simp only [pow_succ]; omega)
  set S := {m : ℕ | 1 ≤ m ∧ (2 ^ L + r).testBit (L + m - 1 - wt r)}
  have hS : b (2 ^ L + r) = sInf S := by
    unfold b a
    rw [hl, wt_odd, wt_two_pow_add L r hr]
    congr 1
    ext m
    refine and_congr_right fun _ => ?_
    rw [show L + 1 + m + 1 - (wt r + 1 + 1) = L + m - 1 - wt r + 1 by omega]
    simp [T, Nat.testBit_eq_decide_div_mod_eq, pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_add_div]
  have hm : wt r + 1 ∈ S := by
    refine ⟨by omega, ?_⟩
    rw [show L + (wt r + 1) - 1 - wt r = L by omega]
    simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]
  have hle := Nat.sInf_le hm
  have : sInf S ≤ wt r ↔ L < g r := by
    unfold g
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Nat.sInf_mem ⟨_, hm⟩
      rw [Nat.testBit_two_pow_add_gt (show L + sInf S - 1 - wt r < L by omega)] at h2
      have := Nat.lt_size.2 (Nat.ge_two_pow_of_testBit h2)
      omega
    · intro h
      obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow
        (Nat.lt_size.1 (show L - wt r < r.size by omega))
      have := (Nat.pow_lt_pow_iff_right one_lt_two).1 ((Nat.ge_two_pow_of_testBit hb).trans_lt hr)
      have := Nat.sInf_le (show i + 1 + wt r - L ∈ S from ⟨by omega, by
        rwa [show L + (i + 1 + wt r - L) - 1 - wt r = i by omega, Nat.testBit_two_pow_add_gt this]⟩)
      omega
  unfold c
  rw [hS, wt_two_pow_add L r hr]
  omega

/-- The terms of d: 3 and the numbers 2^(g s + 3) + 4 s + 3 with s ≠ 0. -/
def P (s : ℕ) : ℕ := if s = 0 then 3 else 2 ^ (g s + 3) + 4 * s + 3

theorem isD_char (k : ℕ) : IsD k ↔ ∃ s, k = P s := by
  constructor
  · rintro ⟨hk, h1, h2, h3⟩
    have h0 := Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
    have h4 := Nat.lt_pow_succ_log_self one_lt_two k
    generalize Nat.log 2 k = L at h0 h4
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h0
    rw [pow_succ] at h4
    have hr : r < 2 ^ L := by omega
    have ha := (key L r hr).1.1 h1
    obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' r
    · have hx : x ≠ 0 := by rintro rfl; simp [g, wt] at ha
      obtain _ | n := L
      · omega
      rw [pow_succ] at hr
      have := (key (n + 1) (2 * x + 1) (by rw [pow_succ]; omega)).2.1 h3
      rw [g_odd] at this
      rw [g_even x hx] at ha
      omega
    · rw [g_odd] at ha
      rcases eq_or_ne x 0 with rfl | hx
      · have : L ≠ 0 := by rintro rfl; omega
        simp [g, wt] at ha
        obtain rfl : L = 1 := by omega
        exact ⟨0, rfl⟩
      have hb := (key L (2 * x) (by omega)).2.1 h2
      rw [g_even x hx] at hb
      obtain rfl : L = g x + 1 := by omega
      have := lt_two_pow_g x
      rw [pow_succ] at hr
      have hc := (key (g x + 1) (2 * (x + 1)) (by rw [pow_succ]; omega)).2.1 h3
      rw [g_even (x + 1) (by omega)] at hc
      obtain ⟨y, rfl | rfl⟩ := Nat.even_or_odd' x
      · rw [g_odd, g_even y (by omega)] at hc
        omega
      · rw [show 2 * y + 1 + 1 = 2 * (y + 1) from rfl, g_even (y + 1) (by omega), g_odd] at hc
        have : y ≠ 0 := by rintro rfl; simp [g, wt] at hc
        exact ⟨y, by rw [P, if_neg this, g_odd]; ring⟩
  · rintro ⟨s, rfl⟩
    rcases eq_or_ne s 0 with rfl | hs
    · exact ⟨by decide, (key 1 1 (by omega)).1.2 (by simp [g, wt]),
        (key 1 0 (by omega)).2.2 (by simp [g, wt]), (key 2 0 (by omega)).2.2 (by simp [g, wt])⟩
    have := lt_two_pow_g s
    have := g_succ_le s hs
    have h : 4 * s + 4 < 2 ^ (g s + 3) := by rw [pow_add]; omega
    rw [P, if_neg hs, add_assoc]
    refine ⟨by omega, (key (g s + 3) (4 * s + 3) (by omega)).1.2 ?_,
      (key (g s + 3) (4 * s + 2) (by omega)).2.2 ?_, (key (g s + 3) (4 * s + 4) h).2.2 ?_⟩
    · rw [show 4 * s + 3 = 2 * (2 * s + 1) + 1 by ring, g_odd, g_odd]
      omega
    · rw [show 4 * s + 2 = 2 * (2 * s + 1) by ring, g_even _ (by omega), g_odd]
    · rw [show 4 * s + 4 = 2 * (2 * (s + 1)) by ring, g_even _ (by omega), g_even (s + 1) (by omega)]
      omega

theorem nth_zero_eq : Nat.nth IsD 0 = 3 := by
  rw [Nat.nth_zero]
  refine IsLeast.csInf_eq ⟨(isD_char 3).2 ⟨0, rfl⟩, fun k hk => ?_⟩
  obtain ⟨s, rfl⟩ := (isD_char k).1 hk
  unfold P
  split_ifs <;> simp

theorem isD_inf : (Set.ofPred IsD).Infinite :=
  Set.infinite_of_forall_exists_gt fun a =>
    ⟨P (a + 1), (isD_char _).2 ⟨_, rfl⟩, by
      rw [P, if_neg a.succ_ne_zero, add_assoc]; exact Nat.lt_add_left _ (by omega)⟩

theorem d_mem (n : ℕ) : ∃ s, d n = P s :=
  (isD_char _).1 (Nat.nth_mem_of_infinite isD_inf _)

theorem log_P (s : ℕ) (hs : s ≠ 0) : Nat.log 2 (P s) = g s + 3 := by
  have := lt_two_pow_g s
  rw [P, if_neg hs]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by simp only [pow_add]; omega)

theorem f_P (n s : ℕ) (hn : 1 ≤ n) (h : d n = P s) :
    f n = s + 1 ∧ (2 ≤ n → 4 ∣ d n - 2 ^ e n + 1) := by
  rcases eq_or_ne s 0 with rfl | hs
  · have : n - 1 = 0 := Nat.nth_injective isD_inf (h.trans nth_zero_eq.symm)
    obtain rfl : n = 1 := by omega
    exact ⟨rfl, fun _ => by omega⟩
  · have h2 : d n - 2 ^ e n + 1 = 4 * (s + 1) := by
      rw [e, ell, h, log_P s hs, P, if_neg hs]
      omega
    refine ⟨?_, fun _ => ⟨_, h2⟩⟩
    rw [f, if_neg, h2]
    · omega
    rintro rfl
    simp [d, nth_zero_eq, P, hs] at h

theorem ex_n (s : ℕ) : ∃ n, 1 ≤ n ∧ f n = s + 1 ∧ e n = Nat.log 2 (P s) := by
  obtain ⟨i, hi⟩ := (Nat.range_nth_of_infinite isD_inf).ge ((isD_char _).2 ⟨s, rfl⟩)
  exact ⟨i + 1, i.succ_pos, (f_P _ s i.succ_pos hi).1, congrArg (Nat.log 2) hi⟩

theorem part2 : Set.BijOn f {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  refine ⟨fun n (hn : 1 ≤ n) => ?_, fun n (hn : 1 ≤ n) m (hm : 1 ≤ m) h => ?_,
    fun t (ht : 1 ≤ t) => ?_⟩
  · obtain ⟨s, hs⟩ := d_mem n
    exact s.succ_pos.trans_eq (f_P n s hn hs).1.symm
  · obtain ⟨s, hs⟩ := d_mem n
    obtain ⟨t, ht⟩ := d_mem m
    rw [(f_P n s hn hs).1, (f_P m t hm ht).1] at h
    obtain rfl : s = t := by omega
    have : n - 1 = m - 1 := Nat.nth_injective isD_inf (hs.trans ht.symm)
    omega
  · obtain ⟨n, hn, h, -⟩ := ex_n (t - 1)
    exact ⟨n, hn, by omega⟩

theorem S_rec (M : ℕ) : {s | g s = M + 2}.encard = {s | g s = M + 1}.encard + {s | g s = M}.encard := by
  have h : {s | g s = M + 2} =
      (2 * ·) '' {s | g s = M + 1} ∪ (2 * · + 1) '' {s | g s = M} := by
    ext s
    obtain ⟨x, rfl | rfl⟩ := Nat.even_or_odd' s
    · have : g (2 * x) = M + 2 ↔ g x = M + 1 := by
        rcases eq_or_ne x 0 with rfl | hx
        · simp [g, wt]
        · rw [g_even x hx]; omega
      simp [this, show ∀ a b : ℕ, 2 * a + 1 ≠ 2 * b by omega]
    · simp [g_odd, show ∀ a b : ℕ, 2 * a ≠ 2 * b + 1 by omega]
  rw [h, Set.encard_union_eq, (mul_right_injective₀ two_ne_zero).encard_image,
    (show Function.Injective fun x : ℕ => 2 * x + 1 from fun _ _ h => by simpa using h).encard_image]
  exact Set.disjoint_image_image fun _ _ _ _ => by omega

theorem cnt : ∀ N : ℕ, {s | g s = N + 1}.encard = (Nat.fib N : ℕ∞)
  | 0 => Set.encard_eq_zero.2 <| Set.eq_empty_of_forall_notMem fun s (h : g s = 1) => by
    rcases eq_or_ne s 0 with rfl | hs
    · simp [g, wt] at h
    · have := g_pos s hs
      omega
  | 1 => by
    rw [S_rec, cnt 0, show {s | g s = 0} = {0} from Set.eq_singleton_iff_unique_mem.2
      ⟨by simp [g, wt], fun s (h : g s = 0) => by_contra fun hs => by have := g_pos s hs; omega⟩]
    simp
  | N + 2 => by
    rw [S_rec (N + 1), cnt (N + 1), cnt N]
    simp [Nat.fib_add_two, add_comm]

theorem part1 (L : ℕ) : {n : ℕ | 1 ≤ n ∧ e n = L}.encard =
    ((if L = 1 then 1 else Nat.fib (L - 4) : ℕ) : ℕ∞) := by
  have h : f '' {n | 1 ≤ n ∧ e n = L} = Nat.succ '' {s | Nat.log 2 (P s) = L} := by
    ext t
    constructor
    · rintro ⟨n, ⟨hn, he⟩, rfl⟩
      obtain ⟨s, hs⟩ := d_mem n
      exact ⟨s, (congrArg (Nat.log 2) hs).symm.trans he, (f_P n s hn hs).1.symm⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨n, hn, h1, h2⟩ := ex_n s
      exact ⟨n, ⟨hn, h2.trans hs⟩, h1⟩
  have hg : ∀ s, Nat.log 2 (P s) = L ↔ if L = 1 then s = 0 else g s = L - 4 + 1 := by
    intro s
    rcases eq_or_ne s 0 with rfl | hs
    · rw [show Nat.log 2 (P 0) = 1 from rfl]
      split_ifs <;> simp [g, wt] <;> omega
    · have := g_pos s hs
      rw [log_P s hs]
      split_ifs <;> omega
  rw [← (part2.injOn.mono fun n h => h.1).encard_image, h, Nat.succ_injective.encard_image]
  simp only [hg]
  split_ifs <;> simp [cnt]

end OMA.P_mo_422868

theorem OMA.solution : type_of% @OMA.S_mo_422868.main := by
  refine ⟨OMA.P_mo_422868.part1, fun n hn => ?_, OMA.P_mo_422868.part2⟩
  obtain ⟨s, h⟩ := OMA.P_mo_422868.d_mem n
  exact (OMA.P_mo_422868.f_P n s (by omega) h).2 hn
