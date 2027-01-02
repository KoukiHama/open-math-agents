import OMAStatements.S_mo_451072_c2

open OMA.S_mo_451072_c2

namespace OMA.P_mo_451072_c2

inductive Tr : Type
  | zero : Tr
  | one : Tr
  | compl : Tr → Tr
  | inter : Tr → Tr → Tr
  | bin : Bool → Bool → Tr → Tr → Tr

def opT (b : Bool) (s t : Tm) : Tm := match b with
  | true => .mul s t
  | false => .add s t

def opM (M : Str) (b : Bool) (s t : M.Dom) : M.Dom := match b with
  | true => M.mul s t
  | false => M.add s t

def andF (φ ψ : Fml) : Fml := Fml.neg (.imp φ (Fml.neg ψ))

def atomF (b d : Bool) (v N : ℕ) : Fml := match d with
  | false => .eq (.var v) (opT b (.var N) (.var (N+1)))
  | true => .eq (opT b (.var v) (.var (N+1))) (.var N)

def atomM (M : Str) (b d : Bool) (x y z : M.Dom) : Prop := match d with
  | false => x = opM M b y z
  | true => opM M b x z = y

def Tr.size : Tr → ℕ
  | .zero => 0
  | .one => 0
  | .compl A => A.size
  | .inter A B => A.size + B.size
  | .bin _ _ A B => A.size + B.size + 2

def Tr.fml : Tr → ℕ → ℕ → Fml
  | .zero, v, _ => .eq (.var v) .zero
  | .one, v, _ => .eq (.var v) (.succ .zero)
  | .compl A, v, N => Fml.neg (A.fml v N)
  | .inter A B, v, N => andF (A.fml v N) (B.fml v (N + A.size))
  | .bin b d A B, v, N => Fml.ex N (Fml.ex (N+1) (andF (atomF b d v N)
      (andF (A.fml N (N+2)) (B.fml (N+1) (N+2+A.size)))))

def Tr.sem (M : Str) : Tr → M.Dom → Prop
  | .zero, x => x = M.zero
  | .one, x => x = M.succ M.zero
  | .compl A, x => ¬ A.sem M x
  | .inter A B, x => A.sem M x ∧ B.sem M x
  | .bin b d A B, x => ∃ y z, atomM M b d x y z ∧ A.sem M y ∧ B.sem M z

theorem sat_neg (M : Str) (φ : Fml) (ρ) : (Fml.neg φ).Sat M ρ ↔ ¬ φ.Sat M ρ := Iff.rfl
theorem sat_and (M : Str) (φ ψ : Fml) (ρ) : (andF φ ψ).Sat M ρ ↔ φ.Sat M ρ ∧ ψ.Sat M ρ := by
  simp only [andF, Fml.neg, Fml.Sat]; tauto
theorem sat_ex (M : Str) (v : ℕ) (φ : Fml) (ρ) :
    (Fml.ex v φ).Sat M ρ ↔ ∃ d, φ.Sat M (Function.update ρ v d) := by
  simp only [Fml.ex, Fml.neg, Fml.Sat]
  constructor
  · intro h; by_contra h'; push Not at h'; exact h h'
  · rintro ⟨d, hd⟩ h; exact h d hd

theorem sat_atom (M : Str) (b d : Bool) (v N : ℕ) (ρ) :
    (atomF b d v N).Sat M ρ ↔ atomM M b d (ρ v) (ρ N) (ρ (N+1)) := by
  cases b <;> cases d <;> rfl

theorem sat_fml (M : Str) (A : Tr) : ∀ (v N : ℕ) (ρ : ℕ → M.Dom), v < N →
    ((A.fml v N).Sat M ρ ↔ A.sem M (ρ v)) := by
  induction A with
  | zero => intro v N ρ h; rfl
  | one => intro v N ρ h; rfl
  | compl A ih => intro v N ρ h; simp only [Tr.fml, Tr.sem, sat_neg, ih v N ρ h]
  | inter A B iA iB =>
    intro v N ρ h
    simp only [Tr.fml, Tr.sem, sat_and, iA v N ρ h, iB v (N + A.size) ρ (by omega)]
  | bin b d A B iA iB =>
    intro v N ρ h
    simp only [Tr.fml, Tr.sem, sat_ex, sat_and, sat_atom]
    refine exists_congr fun y => exists_congr fun z => ?_
    rw [iA N (N+2) _ (by omega), iB (N+1) (N+2+A.size) _ (by omega)]
    have h1 : v ≠ N + 1 := by omega
    have h2 : v ≠ N := by omega
    simp [Function.update_of_ne, h1, h2]

theorem atom_flat (b d v N) : (atomF b d v N).IsFlat := by
  cases b <;> cases d <;> simp [atomF, opT, Fml.IsFlat, Tm.IsFlat, Tm.IsSimple]
theorem atom_bound (b d v N) : (atomF b d v N).bound = [] := by
  cases b <;> cases d <;> rfl
theorem atom_free (b d v N) : (atomF b d v N).free ⊆ {v, N, N+1} := by
  cases b <;> cases d <;> intro x <;> simp [atomF, opT, Fml.free, Tm.vars] <;> tauto

theorem bound_ex (v φ) : (Fml.ex v φ).bound = v :: φ.bound := by simp [Fml.ex, Fml.neg, Fml.bound]
theorem bound_and (φ ψ) : (andF φ ψ).bound = φ.bound ++ ψ.bound := by simp [andF, Fml.neg, Fml.bound]
theorem bound_neg (φ) : (Fml.neg φ).bound = φ.bound := by simp [Fml.neg, Fml.bound]
theorem edges_ex (v φ) : (Fml.ex v φ).edges = φ.edges := by simp [Fml.ex, Fml.neg, Fml.edges]
theorem edges_and (φ ψ) : (andF φ ψ).edges = φ.edges ++ ψ.edges := by simp [andF, Fml.neg, Fml.edges]
theorem edges_neg (φ) : (Fml.neg φ).edges = φ.edges := by simp [Fml.neg, Fml.edges]
theorem free_ex (v φ) : (Fml.ex v φ).free = φ.free \ {v} := by simp [Fml.ex, Fml.neg, Fml.free]
theorem free_and (φ ψ) : (andF φ ψ).free = φ.free ∪ ψ.free := by simp [andF, Fml.neg, Fml.free]
theorem free_neg (φ) : (Fml.neg φ).free = φ.free := by simp [Fml.neg, Fml.free]

theorem fml_flat (A : Tr) : ∀ v N, (A.fml v N).IsFlat := by
  induction A with
  | zero => intro v N; simp [Tr.fml, Fml.IsFlat, Tm.IsFlat, Tm.IsSimple]
  | one => intro v N; simp [Tr.fml, Fml.IsFlat, Tm.IsFlat, Tm.IsSimple]
  | compl A ih => intro v N; exact ⟨ih v N, trivial⟩
  | inter A B iA iB => intro v N; exact ⟨⟨iA _ _, iB _ _, trivial⟩, trivial⟩
  | bin b d A B iA iB =>
    intro v N
    have h1 := atom_flat b d v N
    have h2 := iA N (N+2)
    have h3 := iB (N+1) (N+2+A.size)
    simp only [Tr.fml, Fml.ex, andF, Fml.neg, Fml.IsFlat, h1, h2, h3, and_self]

theorem fml_bound (A : Tr) : ∀ v N, (A.fml v N).bound.Nodup ∧
    ∀ w ∈ (A.fml v N).bound, N ≤ w ∧ w < N + A.size := by
  induction A with
  | zero => intro v N; simp [Tr.fml, Fml.bound]
  | one => intro v N; simp [Tr.fml, Fml.bound]
  | compl A ih => intro v N; simpa only [Tr.fml, bound_neg, Tr.size] using ih v N
  | inter A B iA iB =>
    intro v N
    obtain ⟨a1, a2⟩ := iA v N
    obtain ⟨b1, b2⟩ := iB v (N + A.size)
    simp only [Tr.fml, bound_and, Tr.size]
    refine ⟨List.nodup_append'.2 ⟨a1, b1, fun x hx hy => ?_⟩, fun w hw => ?_⟩
    · have := a2 x hx; have := b2 x hy; omega
    · rcases List.mem_append.1 hw with h | h
      · have := a2 w h; omega
      · have := b2 w h; omega
  | bin b d A B iA iB =>
    intro v N
    obtain ⟨a1, a2⟩ := iA N (N+2)
    obtain ⟨b1, b2⟩ := iB (N+1) (N + 2 + A.size)
    simp only [Tr.fml, bound_and, bound_ex, atom_bound, List.nil_append, Tr.size]
    refine ⟨?_, fun w hw => ?_⟩
    · refine List.nodup_cons.2 ⟨fun h => ?_, List.nodup_cons.2 ⟨fun h => ?_, List.nodup_append'.2 ⟨a1, b1, fun x hx hy => ?_⟩⟩⟩
      · rcases List.mem_cons.1 h with h | h
        · omega
        rcases List.mem_append.1 h with h | h
        · have := a2 _ h; omega
        · have := b2 _ h; omega
      · rcases List.mem_append.1 h with h | h
        · have := a2 _ h; omega
        · have := b2 _ h; omega
      · have := a2 x hx; have := b2 x hy; omega
    · rcases List.mem_cons.1 hw with h | h
      · omega
      rcases List.mem_cons.1 h with h | h
      · omega
      rcases List.mem_append.1 h with h | h
      · have := a2 _ h; omega
      · have := b2 _ h; omega

theorem fml_free (A : Tr) : ∀ v N, (A.fml v N).free ⊆ {v} := by
  induction A with
  | zero => intro v N x; simp [Tr.fml, Fml.free, Tm.vars]
  | one => intro v N x; simp [Tr.fml, Fml.free, Tm.vars]
  | compl A ih => intro v N; simpa only [Tr.fml, free_neg] using ih v N
  | inter A B iA iB =>
    intro v N
    simp only [Tr.fml, free_and]
    exact Set.union_subset (iA _ _) (iB _ _)
  | bin b d A B iA iB =>
    intro v N x
    simp only [Tr.fml, free_and, free_ex]
    rintro ⟨⟨h | h | h, h1⟩, h2⟩
    · have := atom_free b d v N h
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at *
      tauto
    · exact absurd (iA _ _ h) h2
    · exact absurd (iB _ _ h) h1

def emax (φ : Fml) : List ℕ := φ.edges.map fun e => max e.1 e.2

theorem atom_edges (b d : Bool) (v N : ℕ) (h : v < N) : emax (atomF b d v N) = [N, N+1] ∧
    ∀ e ∈ (atomF b d v N).edges, e.1 ≠ e.2 := by
  cases b <;> cases d <;>
  · simp [emax, atomF, opT, Fml.edges, Tm.vars, List.product, SProd.sprod]
    omega

theorem emax_and (φ ψ) : emax (andF φ ψ) = emax φ ++ emax ψ := by simp [emax, edges_and]
theorem emax_ex (v φ) : emax (Fml.ex v φ) = emax φ := by simp [emax, edges_ex]
theorem emax_neg (φ) : emax (Fml.neg φ) = emax φ := by simp [emax, edges_neg]

theorem fml_edges (A : Tr) : ∀ v N, v < N → (∀ e ∈ (A.fml v N).edges, e.1 ≠ e.2) ∧
    emax (A.fml v N) = (A.fml v N).bound := by
  induction A with
  | zero => intro v N h; simp [Tr.fml, Fml.edges, emax, Fml.bound, Tm.vars]
  | one => intro v N h; simp [Tr.fml, Fml.edges, emax, Fml.bound, Tm.vars]
  | compl A ih => intro v N h; simpa only [Tr.fml, emax_neg, edges_neg, bound_neg] using ih v N h
  | inter A B iA iB =>
    intro v N h
    obtain ⟨a1, a2⟩ := iA v N h
    obtain ⟨b1, b2⟩ := iB v (N + A.size) (by omega)
    simp only [Tr.fml, emax_and, edges_and, bound_and, a2, b2, List.mem_append]
    exact ⟨fun e he => he.elim (a1 e) (b1 e), trivial⟩
  | bin b d A B iA iB =>
    intro v N h
    obtain ⟨a1, a2⟩ := iA N (N+2) (by omega)
    obtain ⟨b1, b2⟩ := iB (N+1) (N + 2 + A.size) (by omega)
    obtain ⟨c1, c2⟩ := atom_edges b d v N h
    simp only [Tr.fml, emax_and, emax_ex, edges_and, edges_ex, bound_and, bound_ex, atom_bound, a2, b2, c1,
      List.mem_append]
    exact ⟨fun e he => he.elim (c2 e) (fun he => he.elim (a1 e) (b1 e)), rfl⟩

theorem acyc (φ : Fml) (h1 : ∀ e ∈ φ.edges, e.1 ≠ e.2) (h2 : (emax φ).Nodup) : φ.IsAcyclic := by
  have key : ∀ e ∈ φ.edges, ∀ e' ∈ φ.edges, max e.1 e.2 = max e'.1 e'.2 → e = e' := by
    intro e he e' he' h
    exact List.inj_on_of_nodup_map h2 he he' h
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    simpa using h1 p hp
  · have h3 : φ.edges.Nodup := List.Nodup.of_map _ h2
    refine (List.nodup_map_iff_inj_on h3).2 ?_
    intro e he e' he' h
    apply key e he e' he'
    rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, max_comm]
  · intro u p hp
    obtain ⟨w, hw, hm⟩ := p.support.toFinset.exists_max_image id ⟨u, by simp⟩
    have hw' : w ∈ p.support := by simpa using hw
    have hq := hp.rotate hw'
    have hs : ∀ x ∈ (p.rotate w hw').support, x ≤ w := by
      intro x hx
      exact hm x (by simpa using (SimpleGraph.Walk.mem_support_rotate_iff _ _ _).1 hx)
    generalize p.rotate w hw' = q at hq hs
    have n1 := q.adj_snd hq.not_nil
    have n2 := (q.adj_penultimate hq.not_nil).symm
    have l1 := hs _ (q.getVert_mem_support 1)
    have l2 := hs _ (q.getVert_mem_support (q.length - 1))
    apply hq.snd_ne_penultimate
    have aux : ∀ x, x ≤ w → (SimpleGraph.fromEdgeSet {e | e ∈ φ.undirected}).Adj w x →
        ∃ e ∈ φ.edges, s(e.1, e.2) = s(w, x) ∧ max e.1 e.2 = w := by
      intro x hx ha
      obtain ⟨ha, _⟩ := (SimpleGraph.fromEdgeSet_adj _).1 ha
      obtain ⟨e, he, h⟩ := List.mem_map.1 ha
      refine ⟨e, he, h, ?_⟩
      rcases Sym2.eq_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp [hx]
    obtain ⟨e, he, h, hh⟩ := aux _ l1 n1
    obtain ⟨e', he', h', hh'⟩ := aux _ l2 n2
    have := key e he e' he' (hh.trans hh'.symm)
    subst this
    exact Sym2.congr_right.1 (h.symm.trans h')

def TS (S : ℕ → Prop) : Prop := ∃ A : Tr, ∀ x : ℕ, A.sem natStr x ↔ S x

theorem TS.congr {S T : ℕ → Prop} (h : TS S) (e : ∀ x, S x ↔ T x) : TS T :=
  h.imp fun _ hA x => (hA x).trans (e x)
theorem TS.not {S : ℕ → Prop} (h : TS S) : TS fun x => ¬ S x := by
  obtain ⟨A, hA⟩ := h; exact ⟨.compl A, fun x => not_congr (hA x)⟩
theorem TS.and {S T : ℕ → Prop} (h : TS S) (h' : TS T) : TS fun x => S x ∧ T x := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'; exact ⟨.inter A B, fun x => and_congr (hA x) (hB x)⟩
theorem TS.add {S T : ℕ → Prop} (h : TS S) (h' : TS T) : TS fun x => ∃ y z, x = y + z ∧ S y ∧ T z := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  exact ⟨.bin false false A B, fun x => exists_congr fun y => exists_congr fun z =>
    and_congr Iff.rfl (and_congr (hA y) (hB z))⟩
theorem TS.mul {S T : ℕ → Prop} (h : TS S) (h' : TS T) : TS fun x => ∃ y z, x = y * z ∧ S y ∧ T z := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  exact ⟨.bin true false A B, fun x => exists_congr fun y => exists_congr fun z =>
    and_congr Iff.rfl (and_congr (hA y) (hB z))⟩
theorem TS.dif {S T : ℕ → Prop} (h : TS S) (h' : TS T) : TS fun x => ∃ y z, x + z = y ∧ S y ∧ T z := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  exact ⟨.bin false true A B, fun x => exists_congr fun y => exists_congr fun z =>
    and_congr Iff.rfl (and_congr (hA y) (hB z))⟩
theorem TS.quo {S T : ℕ → Prop} (h : TS S) (h' : TS T) : TS fun x => ∃ y z, x * z = y ∧ S y ∧ T z := by
  obtain ⟨A, hA⟩ := h; obtain ⟨B, hB⟩ := h'
  exact ⟨.bin true true A B, fun x => exists_congr fun y => exists_congr fun z =>
    and_congr Iff.rfl (and_congr (hA y) (hB z))⟩
theorem TS.single (n : ℕ) : TS fun x => x = n := by
  induction n with
  | zero => exact ⟨.zero, fun x => Iff.rfl⟩
  | succ n ih =>
    have h1 : TS fun x => x = 1 := ⟨.one, fun x => Iff.rfl⟩
    refine (ih.add h1).congr fun x => ?_
    constructor
    · rintro ⟨y, z, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨n, 1, rfl, rfl, rfl⟩
theorem TS.univ : TS fun _ => True :=
  ((TS.single 0).and (TS.single 0).not).not.congr fun x => by simp
theorem TS.smul {S : ℕ → Prop} (h : TS S) (c : ℕ) : TS fun x => ∃ y, x = c * y ∧ S y :=
  ((TS.single c).mul h).congr fun x => by
    constructor
    · rintro ⟨y, z, h, rfl, hz⟩; exact ⟨z, h, hz⟩
    · rintro ⟨z, h, hz⟩; exact ⟨c, z, h, rfl, hz⟩
theorem TS.shift {S : ℕ → Prop} (h : TS S) (c : ℕ) : TS fun x => ∃ y, x = c + y ∧ S y :=
  ((TS.single c).add h).congr fun x => by
    constructor
    · rintro ⟨y, z, h, rfl, hz⟩; exact ⟨z, h, hz⟩
    · rintro ⟨z, h, hz⟩; exact ⟨c, z, h, rfl, hz⟩
theorem TS.pre {S : ℕ → Prop} (h : TS S) (c : ℕ) : TS fun x => S (x + c) :=
  (h.dif (TS.single c)).congr fun x => by
    constructor
    · rintro ⟨y, z, rfl, h, rfl⟩; exact h
    · intro h; exact ⟨_, c, rfl, h, rfl⟩
theorem TS.preMul {S : ℕ → Prop} (h : TS S) (c : ℕ) : TS fun x => S (x * c) :=
  (h.quo (TS.single c)).congr fun x => by
    constructor
    · rintro ⟨y, z, rfl, h, rfl⟩; exact h
    · intro h; exact ⟨_, c, rfl, h, rfl⟩

theorem TS.odd : TS fun x => x % 2 = 1 :=
  (TS.univ.smul 2).not.congr fun x => by
    constructor
    · intro h
      by_contra h'
      exact h ⟨x / 2, by omega, trivial⟩
    · rintro h ⟨y, rfl, _⟩; omega

theorem TS.pow2 : TS fun x => ∃ a, x = 2 ^ a :=
  ((TS.single 0).not.and ((TS.odd.and (TS.single 1).not).mul TS.univ).not).congr fun x => by
    constructor
    · rintro ⟨h0, h⟩
      obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h0
      by_cases h1 : m = 1
      · exact ⟨k, by simp [h1]⟩
      · exact absurd ⟨m, 2 ^ k, mul_comm _ _, ⟨Nat.odd_iff.1 hm, h1⟩, trivial⟩ h
    · rintro ⟨a, rfl⟩
      refine ⟨by positivity, ?_⟩
      rintro ⟨y, z, h, ⟨h1, h2⟩, _⟩
      obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (Dvd.intro _ h.symm)
      rcases j with _ | j
      · exact h2 (by simpa using hj)
      · rw [hj, pow_succ] at h1; omega

theorem TS.cls (k : ℕ) (hk : 1 ≤ k) : TS fun x => ∃ a, x = 2 ^ (k * a) :=
  (TS.pow2.and ((TS.univ.smul (2 ^ k - 1)).shift 1)).congr fun x => by
    constructor
    · rintro ⟨⟨n, rfl⟩, y, h, z, rfl, _⟩
      have hd : 2 ^ k - 1 ∣ 2 ^ n - 1 := ⟨z, by omega⟩
      have hg := Nat.pow_sub_one_gcd_pow_sub_one 2 k n
      rw [Nat.gcd_eq_left hd] at hg
      have p1 : 0 < 2 ^ k := by positivity
      have p2 : 0 < 2 ^ (k.gcd n) := by positivity
      have h3 : 2 ^ k = 2 ^ (k.gcd n) := by omega
      have h4 := Nat.pow_right_injective le_rfl h3
      obtain ⟨a, ha⟩ : k ∣ n := by rw [h4]; exact Nat.gcd_dvd_right _ _
      exact ⟨a, by rw [ha]⟩
    · rintro ⟨a, rfl⟩
      refine ⟨⟨_, rfl⟩, 2 ^ (k * a) - 1, ?_, ?_⟩
      · have : 0 < 2 ^ (k * a) := by positivity
        omega
      · obtain ⟨z, hz⟩ : 2 ^ k - 1 ∣ 2 ^ (k * a) - 1 := by
          rw [pow_mul]; simpa using Nat.sub_dvd_pow_sub_pow (2 ^ k) 1 a
        exact ⟨z, hz, trivial⟩

theorem TS.clsi (k i : ℕ) (hk : 1 ≤ k) : TS fun x => ∃ a, x = 2 ^ (k * a + i) :=
  ((TS.cls k hk).smul (2 ^ i)).congr fun x => by
    constructor
    · rintro ⟨y, rfl, a, rfl⟩; exact ⟨a, by ring⟩
    · rintro ⟨a, rfl⟩; exact ⟨_, by ring, a, rfl⟩

def G (Y n : ℕ) : ℕ := ∑ i ∈ Finset.range n, Y ^ i
theorem G_succ (Y n : ℕ) : G Y (n+1) = 1 + Y * G Y n := by
  unfold G; rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]; simp [pow_succ, mul_comm]
theorem G_spec (Z n : ℕ) : (Z + 1) ^ n = 1 + Z * G (Z+1) n := by
  induction n with
  | zero => simp [G]
  | succ n ih => rw [G_succ, pow_succ, ih]; ring

theorem odd_part {a b o o' : ℕ} (h : 2 ^ a * o = 2 ^ b * o') (ho : o % 2 = 1) (ho' : o' % 2 = 1) : a = b := by
  wlog hab : a ≤ b generalizing a b o o'
  · exact (this h.symm ho' ho (by omega)).symm
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, mul_assoc] at h
  have h := Nat.eq_of_mul_eq_mul_left (by positivity) h
  rcases c with _ | c
  · rfl
  · rw [pow_succ, mul_assoc, mul_left_comm] at h; omega

def DvC (k x : ℕ) : Prop := ∃ m t, x = 3 + m * (3 + t) ∧ (∃ s, 0 < s ∧ m + 1 = 2 ^ (k * s)) ∧
  ∃ c o, 0 < c ∧ o % 2 = 1 ∧ t = 2 * (2 ^ (k * c) * o)

theorem TS.posCls (k : ℕ) (hk : 1 ≤ k) : TS fun x => ∃ a, 0 < a ∧ x = 2 ^ (k * a) :=
  ((TS.cls k hk).and (TS.single 1).not).congr fun x => by
    constructor
    · rintro ⟨⟨a, rfl⟩, h⟩
      exact ⟨a, Nat.pos_of_ne_zero (by rintro rfl; simp at h), rfl⟩
    · rintro ⟨a, ha, rfl⟩
      refine ⟨⟨a, rfl⟩, ?_⟩
      have : 0 < k * a := by positivity
      exact (Nat.one_lt_two_pow this.ne').ne'

theorem TS.dvC (k : ℕ) (hk : 1 ≤ k) : TS (DvC k) :=
  ((((TS.posCls k hk).pre 1).mul ((((TS.posCls k hk).mul TS.odd).smul 2).shift 3)).shift 3).congr fun x => by
    constructor
    · rintro ⟨_, rfl, m, _, rfl, hm, _, rfl, t, rfl, _, o, rfl, ⟨c, hc, rfl⟩, ho⟩
      exact ⟨m, _, rfl, hm, c, o, hc, ho, rfl⟩
    · rintro ⟨m, _, rfl, hm, c, o, hc, ho, rfl⟩
      exact ⟨_, rfl, m, _, rfl, hm, _, rfl, _, rfl, _, o, rfl, ⟨c, hc, rfl⟩, ho⟩

theorem dvC_spec (k : ℕ) (hk : 3 ≤ k) (a b : ℕ) :
    DvC k (2 ^ (k * a) + 2 * 2 ^ (k * b)) ↔ (0 < a ∧ a < b ∧ a ∣ b) := by
  have pos8 : ∀ s, 0 < s → ∃ u, 2 ^ (k * s) = 8 * u ∧ 0 < u := by
    intro s hs
    have : 3 ≤ k * s := by nlinarith
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le this
    exact ⟨2 ^ d, by rw [hd, pow_add]; norm_num, by positivity⟩
  constructor
  · rintro ⟨m, t, h, ⟨s, hs, hm⟩, c, o, hc, ho, rfl⟩
    obtain ⟨u, hu, hu0⟩ := pos8 s hs
    have small : ∀ r, r < s → 8 * 2 ^ (k * r) ≤ m + 1 := by
      intro r hr
      rw [hm, show (8:ℕ) = 2 ^ 3 by norm_num, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have red : ∀ a, 2 ^ (k * a) ≡ 2 ^ (k * (a % s)) [MOD m] := by
      intro a
      have e : 2 ^ (k * a) = (m + 1) ^ (a / s) * 2 ^ (k * (a % s)) := by
        rw [hm, ← pow_mul, ← pow_add]; congr 1
        conv_lhs => rw [← Nat.div_add_mod a s]
        ring
      rw [e, G_spec]
      have : (1 + m * G (m+1) (a/s)) ≡ 1 [MOD m] := by simp [Nat.ModEq]
      simpa using this.mul_right (2 ^ (k * (a % s)))
    have h1 : 2 ^ (k * (a % s)) + 2 * 2 ^ (k * (b % s)) ≡ 3 [MOD m] := by
      have e1 := ((red a).add ((red b).mul_left 2)).symm
      rw [h] at e1
      exact e1.trans (by simp [Nat.ModEq])
    have s1 := small _ (Nat.mod_lt a hs)
    have s2 := small _ (Nat.mod_lt b hs)
    have h2 := Nat.ModEq.eq_of_lt_of_lt h1 (by omega) (by omega)
    have p1 : 0 < 2 ^ (k * (a % s)) := by positivity
    have p2 : 0 < 2 ^ (k * (b % s)) := by positivity
    have z : ∀ r, 2 ^ (k * r) = 1 → r = 0 := by
      intro r hr
      by_contra hr0
      obtain ⟨u, hu, _⟩ := pos8 r (Nat.pos_of_ne_zero hr0)
      omega
    have ra := z _ (by omega : 2 ^ (k * (a % s)) = 1)
    have rb := z _ (by omega : 2 ^ (k * (b % s)) = 1)
    obtain ⟨p, rfl⟩ := Nat.dvd_of_mod_eq_zero ra
    obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero rb
    have ep : ∀ p, 2 ^ (k * (s * p)) = 1 + m * G (m+1) p := by
      intro p; rw [← G_spec, hm, ← pow_mul]; congr 1; ring
    rw [ep, ep] at h
    have hm0 : 0 < m := by omega
    have h3 : G (m+1) p + 2 * G (m+1) q = 3 + 2 * (2 ^ (k * c) * o) := by
      apply Nat.eq_of_mul_eq_mul_left hm0
      nlinarith
    obtain ⟨w, hw, hw0⟩ := pos8 c hc
    have hmu : m + 1 = 8 * u := by omega
    rcases p with _ | p
    · have : G (m+1) 0 = 0 := by simp [G]
      omega
    rcases q with _ | q
    · have h0 : G (m+1) 0 = 0 := by simp [G]
      rw [h0, G_succ, hmu, hw, mul_assoc, mul_assoc] at h3
      omega
    rw [G_succ, G_succ] at h3
    have h4 : (m+1) * (G (m+1) p + 2 * G (m+1) q) = 2 * (2 ^ (k * c) * o) := by nlinarith
    rcases p with _ | p
    · rcases q with _ | q
      · have h0 : G (m+1) 0 = 0 := by simp [G]
        rw [h0] at h4
        have : 0 < 2 ^ (k * c) * o := by
          have : 0 < o := by omega
          positivity
        omega
      · refine ⟨by positivity, by nlinarith, by simp⟩
    · exfalso
      have hodd : (G (m+1) (p+1) + 2 * G (m+1) q) % 2 = 1 := by
        rw [G_succ, hmu, mul_assoc]; omega
      have h4 : 2 ^ (k * s) * (G (m+1) (p+1) + 2 * G (m+1) q) = 2 ^ (k * c + 1) * o := by
        rw [← hm, h4]; ring
      have := odd_part h4 hodd ho
      have h5 : k ∣ k * c + 1 := ⟨s, by omega⟩
      have := (Nat.dvd_add_right (Dvd.intro c rfl)).1 h5
      have := Nat.le_of_dvd one_pos this
      omega
  · rintro ⟨ha, hab, n, rfl⟩
    obtain ⟨u, hu, hu0⟩ := pos8 a ha
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by
      rcases n with _ | _ | n
      · omega
      · omega
      · omega⟩
    have hm : 2 ^ (k * a) - 1 + 1 = 2 ^ (k * a) := by omega
    generalize 2 ^ (k * a) - 1 = m at hm
    have e : 2 ^ (k * (a * (n + 2))) = 1 + m * G (m+1) (n+2) := by
      rw [← G_spec, hm, ← pow_mul]; congr 1; ring
    refine ⟨m, 2 * (2 ^ (k * a) * G (m+1) (n+1)), ?_, ⟨a, ha, hm⟩, a, _, ha, ?_, rfl⟩
    · rw [e, G_succ _ (n+1), ← hm]; ring
    · rw [G_succ, hm, hu, mul_assoc]; omega

def cod (k n : ℕ) (ρ : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, 2 ^ (k * ρ i + i)

theorem cod_inj {k n : ℕ} (hk : n ≤ k) {ρ σ : ℕ → ℕ} (h : cod k n ρ = cod k n σ) : ∀ i < n, ρ i = σ i := by
  have aux : ∀ ρ σ : ℕ → ℕ, ∀ i < n, ∀ j < n, k * ρ i + i = k * σ j + j → i = j ∧ ρ i = σ j := by
    intro ρ σ i hi j hj e
    have e1 : (k * ρ i + i) % k = (k * σ j + j) % k := by rw [e]
    rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e1
    subst e1
    exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel e)⟩
  have im : ∀ ρ : ℕ → ℕ, cod k n ρ = ∑ j ∈ (Finset.range n).image (fun i => k * ρ i + i), 2 ^ j := by
    intro ρ
    rw [Finset.sum_image]
    · rfl
    · intro i hi j hj e
      exact (aux ρ ρ i (by simpa using hi) j (by simpa using hj) e).1
  rw [im, im] at h
  have h := Finset.geomSum_injective le_rfl h
  intro i hi
  have h1 : k * ρ i + i ∈ (Finset.range n).image (fun i => k * σ i + i) := by
    rw [← h]; exact Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩
  obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h1
  obtain ⟨rfl, e⟩ := aux ρ σ i hi j (Finset.mem_range.1 hj) e.symm
  exact e

def part (k : ℕ) (J : Finset ℕ) (n : ℕ) (ρ : ℕ → ℕ) : ℕ :=
  ∑ i ∈ (Finset.range n).filter (fun i => ¬ i ∈ J), 2 ^ (k * ρ i + i)

theorem TS.rest (k : ℕ) (hk : 1 ≤ k) (J : Finset ℕ) (n : ℕ) : TS fun x => ∃ σ, x = part k J n σ := by
  induction n with
  | zero => exact (TS.single 0).congr fun x => by simp [part]
  | succ n ih =>
    by_cases hn : n ∈ J
    · refine ih.congr fun x => ?_
      simp [part, Finset.range_add_one, Finset.filter_insert, hn]
    · have e : ∀ σ, part k J (n+1) σ = part k J n σ + 2 ^ (k * σ n + n) := by
        intro σ
        simp [part, Finset.range_add_one, Finset.filter_insert, hn, add_comm]
      refine (ih.add (TS.clsi k n hk)).congr fun x => ?_
      constructor
      · rintro ⟨_, _, rfl, ⟨σ, rfl⟩, a, rfl⟩
        refine ⟨Function.update σ n a, ?_⟩
        rw [e]
        simp only [Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        have : i ≠ n := by
          have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1; omega
        rw [Function.update_of_ne this]
      · rintro ⟨σ, rfl⟩
        exact ⟨_, _, e σ, ⟨σ, rfl⟩, _, rfl⟩

theorem TS.atom {k n : ℕ} (hk : n ≤ k) (hk1 : 1 ≤ k) (J : Finset ℕ) (hJ : J ⊆ Finset.range n)
    (P : (ℕ → ℕ) → Prop) (hP : ∀ ρ σ : ℕ → ℕ, (∀ i ∈ J, ρ i = σ i) → P ρ → P σ) (B : ℕ → Prop) (hB : TS B)
    (hBP : ∀ b, B b ↔ ∃ τ : ℕ → ℕ, P τ ∧ b = ∑ i ∈ J, 2 ^ (k * τ i + i)) :
    ∃ S, TS S ∧ ∀ ρ, S (cod k n ρ) ↔ P ρ := by
  have sp : ∀ ρ, cod k n ρ = (∑ i ∈ J, 2 ^ (k * ρ i + i)) + part k J n ρ := by
    intro ρ
    have := Finset.sum_filter_add_sum_filter_not (Finset.range n) (fun i => i ∈ J) (fun i => 2 ^ (k * ρ i + i))
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hJ] at this
    exact this.symm
  refine ⟨_, hB.add (TS.rest k hk1 J n), fun ρ => ?_⟩
  constructor
  · rintro ⟨b, _, h, hb, σ, rfl⟩
    obtain ⟨τ, hτ, rfl⟩ := (hBP b).1 hb
    have e : cod k n ρ = cod k n (fun i => if i ∈ J then τ i else σ i) := by
      rw [h, sp]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by simp [hi]
      · exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.1 hi).2]
    refine hP τ ρ (fun i hi => ?_) hτ
    have := cod_inj hk e i (Finset.mem_range.1 (hJ hi))
    simpa [hi] using this.symm
  · intro h
    exact ⟨_, _, sp ρ, (hBP _).2 ⟨ρ, h, rfl⟩, ρ, rfl⟩

def cons (d : ℕ) (ρ : ℕ → ℕ) : ℕ → ℕ
  | 0 => d
  | i+1 => ρ i

inductive DefP : ((ℕ → ℕ) → Prop) → Prop
  | eq (i j : ℕ) : DefP fun ρ => ρ i = ρ j
  | add : DefP fun ρ => ρ 1 + ρ 2 = ρ 3
  | dvd : DefP fun ρ => 0 < ρ 0 ∧ ρ 0 < ρ 1 ∧ ρ 0 ∣ ρ 1
  | not {P} : DefP P → DefP fun ρ => ¬ P ρ
  | and {P Q} : DefP P → DefP Q → DefP fun ρ => P ρ ∧ Q ρ
  | ex {P} : DefP P → DefP fun ρ => ∃ d, P (cons d ρ)

theorem cod_cons (k n d : ℕ) (ρ : ℕ → ℕ) : cod k (n+1) (cons d ρ) = cod k n ρ * 2 + 2 ^ (k * d) := by
  unfold cod
  rw [Finset.sum_range_succ', Finset.sum_mul]
  simp only [cons, add_zero]
  congr 1

theorem DefP.tr {P : (ℕ → ℕ) → Prop} (h : DefP P) : ∃ n0, ∀ n ≥ n0, ∃ k0, ∀ k ≥ k0,
    ∃ S, TS S ∧ ∀ ρ, S (cod k n ρ) ↔ P ρ := by
  induction h with
  | eq i j =>
    by_cases hij : i = j
    · subst hij
      exact ⟨0, fun n _ => ⟨0, fun k _ => ⟨_, TS.univ, fun ρ => by simp⟩⟩⟩
    refine ⟨i + j + 1, fun n hn => ⟨n + 3, fun k hk => ?_⟩⟩
    refine TS.atom (by omega) (by omega) {i, j} ?_ _ ?_ _ ((TS.cls k (by omega)).smul (2^i+2^j)) ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp; omega
    · intro ρ σ h h'; rw [← h i (by simp), ← h j (by simp)]; exact h'
    · intro b
      constructor
      · rintro ⟨_, rfl, a, rfl⟩
        exact ⟨fun _ => a, rfl, by rw [Finset.sum_pair hij]; ring⟩
      · rintro ⟨τ, h, rfl⟩
        refine ⟨_, ?_, τ j, rfl⟩
        rw [Finset.sum_pair hij]
        simp only [h]; ring
  | add =>
    refine ⟨4, fun n hn => ⟨n + 3, fun k hk => ?_⟩⟩
    have hk1 : 1 ≤ k := by omega
    refine TS.atom (by omega) hk1 {1, 2, 3} ?_ _ ?_ _
      ((((TS.clsi k 1 hk1).shift 1).mul ((TS.clsi k 2 hk1).shift 1)).pre 1) ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp; omega
    · intro ρ σ h h'; rw [← h 1 (by simp), ← h 2 (by simp), ← h 3 (by simp)]; exact h'
    · intro b
      have su : ∀ τ : ℕ → ℕ, ∑ i ∈ ({1, 2, 3} : Finset ℕ), 2 ^ (k * τ i + i) =
          2 ^ (k * τ 1 + 1) + (2 ^ (k * τ 2 + 2) + 2 ^ (k * τ 3 + 3)) := by
        intro τ; rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      constructor
      · rintro ⟨_, _, h, ⟨_, rfl, a, rfl⟩, _, rfl, c, rfl⟩
        refine ⟨fun i => if i = 1 then a else if i = 2 then c else a + c, by simp, ?_⟩
        rw [su]
        simp only [if_true]
        norm_num
        apply Nat.add_right_cancel (m := 1)
        rw [h]; ring
      · rintro ⟨τ, h, rfl⟩
        refine ⟨_, _, ?_, ⟨_, rfl, τ 1, rfl⟩, _, rfl, τ 2, rfl⟩
        rw [su, ← h]; ring
  | dvd =>
    refine ⟨2, fun n hn => ⟨n + 3, fun k hk => ?_⟩⟩
    have hk1 : 1 ≤ k := by omega
    refine TS.atom (by omega) hk1 {0, 1} ?_ _ ?_ _
      (((TS.clsi k 0 hk1).add (TS.clsi k 1 hk1)).and (TS.dvC k hk1)) ?_
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; simp; omega
    · intro ρ σ h h'; rw [← h 0 (by simp), ← h 1 (by simp)]; exact h'
    · intro b
      have e : ∀ a c, 2 ^ (k * a + 0) + 2 ^ (k * c + 1) = 2 ^ (k * a) + 2 * 2 ^ (k * c) := by
        intro a c; ring
      constructor
      · rintro ⟨⟨_, _, rfl, ⟨a, rfl⟩, c, rfl⟩, h⟩
        rw [e, dvC_spec k (by omega)] at h
        refine ⟨fun i => if i = 0 then a else c, by simpa using h, ?_⟩
        rw [Finset.sum_pair (by simp)]; simp
      · rintro ⟨τ, h, rfl⟩
        rw [Finset.sum_pair (by simp)]
        refine ⟨⟨_, _, rfl, ⟨_, rfl⟩, _, rfl⟩, ?_⟩
        rw [e, dvC_spec k (by omega)]; exact h
  | not _ ih =>
    obtain ⟨n0, h⟩ := ih
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨k0, h⟩ := h n hn
    refine ⟨k0, fun k hk => ?_⟩
    obtain ⟨S, hS, h⟩ := h k hk
    exact ⟨_, hS.not, fun ρ => not_congr (h ρ)⟩
  | and _ _ ih1 ih2 =>
    obtain ⟨n1, h1⟩ := ih1
    obtain ⟨n2, h2⟩ := ih2
    refine ⟨n1 + n2, fun n hn => ?_⟩
    obtain ⟨k1, h1⟩ := h1 n (by omega)
    obtain ⟨k2, h2⟩ := h2 n (by omega)
    refine ⟨k1 + k2, fun k hk => ?_⟩
    obtain ⟨S1, hS1, h1⟩ := h1 k (by omega)
    obtain ⟨S2, hS2, h2⟩ := h2 k (by omega)
    exact ⟨_, hS1.and hS2, fun ρ => and_congr (h1 ρ) (h2 ρ)⟩
  | ex _ ih =>
    obtain ⟨n0, h⟩ := ih
    refine ⟨n0, fun n hn => ?_⟩
    obtain ⟨k0, h⟩ := h (n+1) (by omega)
    refine ⟨k0 + 1, fun k hk => ?_⟩
    obtain ⟨S, hS, h⟩ := h k (by omega)
    refine ⟨_, (hS.dif (TS.cls k (by omega))).preMul 2, fun ρ => ?_⟩
    constructor
    · rintro ⟨_, _, rfl, hs, d, rfl⟩
      exact ⟨d, (h _).1 (by rw [cod_cons]; exact hs)⟩
    · rintro ⟨d, hd⟩
      exact ⟨_, _, rfl, by rw [← cod_cons]; exact (h _).2 hd, d, rfl⟩

theorem DefP.congr {P Q : (ℕ → ℕ) → Prop} (h : DefP P) (e : ∀ ρ, P ρ ↔ Q ρ) : DefP Q := by
  have : P = Q := funext fun ρ => propext (e ρ)
  exact this ▸ h

def Dp (P : (ℕ → ℕ) → Prop) : Prop := ∀ g : ℕ → ℕ, DefP fun ρ => P fun i => ρ (g i)
def Df (f : (ℕ → ℕ) → ℕ) : Prop := ∀ (g : ℕ → ℕ) (i : ℕ), DefP fun ρ => ρ i = f fun j => ρ (g j)

theorem Dp.congr {P Q : (ℕ → ℕ) → Prop} (h : Dp P) (e : ∀ ρ, P ρ ↔ Q ρ) : Dp Q :=
  fun g => (h g).congr fun _ => e _
theorem Dp.not {P : (ℕ → ℕ) → Prop} (h : Dp P) : Dp fun ρ => ¬ P ρ := fun g => (h g).not
theorem Dp.and {P Q : (ℕ → ℕ) → Prop} (h : Dp P) (h' : Dp Q) : Dp fun ρ => P ρ ∧ Q ρ :=
  fun g => (h g).and (h' g)
theorem Dp.or {P Q : (ℕ → ℕ) → Prop} (h : Dp P) (h' : Dp Q) : Dp fun ρ => P ρ ∨ Q ρ :=
  (h.not.and h'.not).not.congr fun ρ => by tauto
theorem Dp.imp {P Q : (ℕ → ℕ) → Prop} (h : Dp P) (h' : Dp Q) : Dp fun ρ => P ρ → Q ρ :=
  (h.and h'.not).not.congr fun ρ => by tauto
theorem Dp.iff {P Q : (ℕ → ℕ) → Prop} (h : Dp P) (h' : Dp Q) : Dp fun ρ => (P ρ ↔ Q ρ) :=
  ((h.imp h').and (h'.imp h)).congr fun ρ => by tauto

def lift (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => g i + 1
def cs' (a : ℕ) (g : ℕ → ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => g i

theorem Dp.ex {Q : (ℕ → ℕ) → ℕ → Prop} (h : Dp fun ρ => Q (fun i => ρ (i+1)) (ρ 0)) :
    Dp fun ρ => ∃ x, Q ρ x := fun g => (h (lift g)).ex
theorem Dp.all {Q : (ℕ → ℕ) → ℕ → Prop} (h : Dp fun ρ => Q (fun i => ρ (i+1)) (ρ 0)) :
    Dp fun ρ => ∀ x, Q ρ x :=
  (Dp.ex (Q := fun ρ x => ¬ Q ρ x) h.not).not.congr fun ρ => by push Not; rfl

theorem Df.var (i : ℕ) : Df fun ρ => ρ i := fun g j => DefP.eq j (g i)
theorem Df.comp {f : (ℕ → ℕ) → ℕ} (h : Df f) (r : ℕ → ℕ) : Df fun ρ => f fun i => ρ (r i) :=
  fun g i => h (fun j => g (r j)) i
theorem Df.of {f : (ℕ → ℕ) → ℕ} (h : Dp fun ρ => ρ 0 = f fun i => ρ (i+1)) : Df f :=
  fun g i => h (cs' i g)
theorem Dp.app {Q : (ℕ → ℕ) → ℕ → Prop} {f : (ℕ → ℕ) → ℕ} (hf : Df f)
    (h : Dp fun ρ => Q (fun i => ρ (i+1)) (ρ 0)) : Dp fun ρ => Q ρ (f ρ) := by
  have h1 : Dp fun ρ => ρ 0 = f fun i => ρ (i+1) := fun g => hf (fun j => g (j+1)) (g 0)
  exact (Dp.ex (Q := fun ρ x => x = f ρ ∧ Q ρ x) (h1.and h)).congr fun ρ => by simp

theorem Dp.app2 {R : ℕ → ℕ → Prop} (h : ∀ i j, Dp fun ρ => R (ρ i) (ρ j)) {f g : (ℕ → ℕ) → ℕ}
    (hf : Df f) (hg : Df g) : Dp fun ρ => R (f ρ) (g ρ) :=
  Dp.app (Q := fun ρ x => R x (g ρ)) hf
    (Dp.app (Q := fun ρ y => R (ρ 0) y) (hg.comp (fun i => i+1)) (h 1 0))

theorem Dp.app3 {R : ℕ → ℕ → ℕ → Prop} (h : ∀ i j l, Dp fun ρ => R (ρ i) (ρ j) (ρ l))
    {f g e : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) (he : Df e) : Dp fun ρ => R (f ρ) (g ρ) (e ρ) :=
  Dp.app (Q := fun ρ x => R x (g ρ) (e ρ)) hf
    (Dp.app (Q := fun ρ y => R (ρ 0) y (e fun i => ρ (i+1))) (hg.comp (fun i => i+1))
      (Dp.app (Q := fun ρ z => R (ρ 1) (ρ 0) z) ((he.comp (fun i => i+1)).comp (fun i => i+1)) (h 2 1 0)))

theorem Df.op {F : ℕ → ℕ → ℕ} (h : ∀ i j l, Dp fun ρ => ρ l = F (ρ i) (ρ j)) {f g : (ℕ → ℕ) → ℕ}
    (hf : Df f) (hg : Df g) : Df fun ρ => F (f ρ) (g ρ) :=
  Df.of (Dp.app3 (R := fun a b c => c = F a b) h (hf.comp (fun i => i+1)) (hg.comp (fun i => i+1)) (Df.var 0))

theorem Dp.eq {f g : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) : Dp fun ρ => f ρ = g ρ :=
  Dp.app2 (R := fun a b => a = b) (fun i j g => DefP.eq (g i) (g j)) hf hg

theorem Df.add {f g : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) : Df fun ρ => f ρ + g ρ := by
  refine Df.op (F := fun a b => a + b) (fun i j l g => ?_) hf hg
  refine ((((DefP.eq 1 (g i + 4)).and (DefP.eq 2 (g j + 4))).and
    ((DefP.eq 3 (g l + 4)).and DefP.add)).ex.ex.ex.ex).congr fun ρ => ?_
  constructor
  · rintro ⟨d, c, b, a, ⟨h1, h2⟩, h3, h4⟩
    simp only [cons] at h1 h2 h3 h4
    change ρ (g l) = ρ (g i) + ρ (g j)
    rw [← h1, ← h2, ← h3, h4]
  · intro h
    exact ⟨ρ (g l), ρ (g j), ρ (g i), 0, ⟨rfl, rfl⟩, rfl, h.symm⟩

theorem Dp.zero {f : (ℕ → ℕ) → ℕ} (hf : Df f) : Dp fun ρ => f ρ = 0 :=
  (Dp.eq (hf.add hf) hf).congr fun ρ => by omega

theorem Df.zero : Df fun _ => 0 := Df.of (Dp.zero (Df.var 0))
theorem Df.one : Df fun _ => 1 := by
  refine Df.of (((Dp.zero (Df.var 0)).not.and (Dp.all (Q := fun ρ y => ∀ z, ρ 0 = y + z → y = 0 ∨ z = 0)
    (Dp.all (Q := fun ρ z => ρ 1 = ρ 0 + z → ρ 0 = 0 ∨ z = 0)
      ((Dp.eq (Df.var 2) ((Df.var 1).add (Df.var 0))).imp
        ((Dp.zero (Df.var 1)).or (Dp.zero (Df.var 0))))))).congr fun ρ => ?_)
  constructor
  · rintro ⟨h1, h2⟩
    have := h2 1 (ρ 0 - 1) (by omega)
    omega
  · intro h
    exact ⟨by omega, fun y z h => by omega⟩
theorem Df.const (n : ℕ) : Df fun _ => n := by
  induction n with
  | zero => exact Df.zero
  | succ n ih => exact ih.add Df.one

theorem Dp.lt {f g : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) : Dp fun ρ => f ρ < g ρ := by
  refine (Dp.ex (Q := fun ρ d => g ρ = f ρ + (d + 1)) (Dp.eq (hg.comp (fun i => i+1))
    ((hf.comp (fun i => i+1)).add ((Df.var 0).add Df.one)))).congr fun ρ => ?_
  constructor
  · rintro ⟨d, h⟩; omega
  · intro h; exact ⟨g ρ - f ρ - 1, by omega⟩

theorem Dp.dvd {f g : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) : Dp fun ρ => f ρ ∣ g ρ := by
  have h0 : Dp fun ρ => 0 < f ρ ∧ f ρ < g ρ ∧ f ρ ∣ g ρ := by
    refine Dp.app2 (R := fun a b => 0 < a ∧ a < b ∧ a ∣ b) (fun i j g => ?_) hf hg
    refine ((((DefP.eq 0 (g i + 2)).and (DefP.eq 1 (g j + 2))).and DefP.dvd).ex.ex).congr fun ρ => ?_
    constructor
    · rintro ⟨b, a, ⟨h1, h2⟩, h3⟩
      simp only [cons] at h1 h2 h3
      change 0 < ρ (g i) ∧ ρ (g i) < ρ (g j) ∧ ρ (g i) ∣ ρ (g j)
      rw [← h1, ← h2]; exact h3
    · intro h
      exact ⟨ρ (g j), ρ (g i), ⟨rfl, rfl⟩, h⟩
  refine ((Dp.zero hg).or ((Dp.eq hf hg).or h0)).congr fun ρ => ?_
  constructor
  · rintro (h | h | h)
    · rw [h]; exact dvd_zero _
    · rw [h]
    · exact h.2.2
  · intro h
    by_cases h1 : g ρ = 0
    · exact Or.inl h1
    · have h2 := Nat.le_of_dvd (by omega) h
      have h3 := Nat.pos_of_dvd_of_pos h (by omega)
      by_cases h4 : f ρ = g ρ
      · exact Or.inr (Or.inl h4)
      · exact Or.inr (Or.inr ⟨h3, by omega, h⟩)

theorem Df.tri {f : (ℕ → ℕ) → ℕ} (hf : Df f) : Df fun ρ => f ρ * (f ρ + 1) := by
  refine Df.op (F := fun a _ => a * (a + 1)) (fun i j l => ?_) hf hf
  have hi := Df.var i
  have hl := Df.var l
  refine (((Dp.zero hi).and (Dp.zero hl)).or ((Dp.zero hi).not.and ((Dp.zero hl).not.and
    ((Dp.dvd hi hl).and ((Dp.dvd (hi.add Df.one) hl).and
      (Dp.all (Q := fun ρ s => ¬ s = 0 → ρ i ∣ s → ρ i + 1 ∣ s → ¬ s < ρ l)
        ((Dp.zero (Df.var 0)).not.imp ((Dp.dvd (Df.var (i+1)) (Df.var 0)).imp
          ((Dp.dvd ((Df.var (i+1)).add Df.one) (Df.var 0)).imp
            (Dp.lt (Df.var 0) (Df.var (l+1))).not))))))))).congr fun ρ => ?_
  have cop : Nat.Coprime (ρ i) (ρ i + 1) := by simp
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩)
    · rw [h1, h2]
    · have a := Nat.le_of_dvd (Nat.pos_of_ne_zero h2) (cop.mul_dvd_of_dvd_of_dvd h3 h4)
      have b := h5 (ρ i * (ρ i + 1)) (by positivity) (Dvd.intro _ rfl) (Dvd.intro_left _ rfl)
      omega
  · intro h
    by_cases h1 : ρ i = 0
    · exact Or.inl ⟨h1, by rw [h, h1]⟩
    · refine Or.inr ⟨h1, by rw [h]; positivity, by rw [h]; exact Dvd.intro _ rfl,
        by rw [h]; exact Dvd.intro_left _ rfl, fun s hs a b => ?_⟩
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hs) (cop.mul_dvd_of_dvd_of_dvd a b)
      rw [h]; omega

theorem Df.mul {f g : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) : Df fun ρ => f ρ * g ρ := by
  refine Df.op (F := fun a b => a * b) (fun i j l => ?_) hf hg
  refine (Dp.eq ((Df.var i).add (Df.var j)).tri
    (((Df.var i).tri.add (Df.var j).tri).add ((Df.var l).add (Df.var l)))).congr fun ρ => ?_
  constructor
  · intro h; nlinarith
  · intro h; rw [h]; ring

theorem Df.pair {f g : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) : Df fun ρ => Nat.pair (f ρ) (g ρ) := by
  refine Df.op (F := Nat.pair) (fun i j l => ?_) hf hg
  have hi := Df.var i
  have hj := Df.var j
  have hl := Df.var l
  refine (((Dp.lt hi hj).and (Dp.eq hl ((hj.mul hj).add hi))).or
    ((Dp.lt hi hj).not.and (Dp.eq hl (((hi.mul hi).add hi).add hj)))).congr fun ρ => ?_
  unfold Nat.pair
  split_ifs with h <;> simp [h]

def ap (i a b : ℕ) : ℕ := Nat.pair i (Nat.pair a b) + 1
def nS (a : ℕ) := ap 0 a 0
def nadd (a b : ℕ) := ap 1 a b
def nmul (a b : ℕ) := ap 2 a b
def nAp (a b : ℕ) := ap 3 a b
def ncs (a b : ℕ) := ap 4 a b
def nwit (a b : ℕ) := ap 5 a b
def njw (a b : ℕ) := ap 6 a b
def nE (a : ℕ) := ap 7 a 0
def nK (a : ℕ) := ap 8 a 0
def nHD := ap 9 0 0
def nsh (a : ℕ) := ap 10 a 0
def nfS (a : ℕ) := ap 11 a 0
def nfadd (a b : ℕ) := ap 12 a b
def nfmul (a b : ℕ) := ap 13 a b
def neq (a b : ℕ) := ap 14 a b
def nimp (a b : ℕ) := ap 15 a b
def nall (a : ℕ) := ap 16 a 0
def nfls := ap 17 0 0

def EZ (Z : ℕ → Prop) (a b : ℕ) : Prop := Z (2 * Nat.pair a b)
def TZ (Z : ℕ → Prop) (a b : ℕ) : Prop := Z (2 * Nat.pair a b + 1)

def Th (Z : ℕ → Prop) (x y z : ℕ) : Prop :=
  EZ Z x x ∧ (EZ Z x y → EZ Z y x) ∧ (EZ Z x y → EZ Z y z → EZ Z x z) ∧
  (EZ Z x y → EZ Z (nS x) (nS y)) ∧
  (EZ Z x y → EZ Z (nadd x z) (nadd y z)) ∧ (EZ Z x y → EZ Z (nadd z x) (nadd z y)) ∧
  (EZ Z x y → EZ Z (nmul x z) (nmul y z)) ∧ (EZ Z x y → EZ Z (nmul z x) (nmul z y)) ∧
  (¬ EZ Z (nS x) 0) ∧ (EZ Z (nS x) (nS y) → EZ Z x y) ∧
  EZ Z (nadd x 0) x ∧ EZ Z (nadd x (nS y)) (nS (nadd x y)) ∧
  EZ Z (nmul x 0) 0 ∧ EZ Z (nmul x (nS y)) (nadd (nmul x y) x) ∧
  EZ Z (nAp (nK x) y) x ∧ EZ Z (nAp nHD (ncs x y)) x ∧ EZ Z (nAp (nsh x) (ncs y z)) (nAp x z) ∧
  EZ Z (nAp (nfS x) y) (nS (nAp x y)) ∧
  EZ Z (nAp (nfadd x y) z) (nadd (nAp x z) (nAp y z)) ∧
  EZ Z (nAp (nfmul x y) z) (nmul (nAp x z) (nAp y z)) ∧
  (TZ Z (neq x y) z ↔ EZ Z (nAp x z) (nAp y z)) ∧
  (TZ Z (nimp x y) z ↔ (TZ Z x z → TZ Z y z)) ∧
  (¬ TZ Z nfls x) ∧
  (TZ Z (nall x) y → TZ Z x (ncs z y)) ∧
  (TZ Z x (ncs (nwit x y) y) → TZ Z (nall x) y) ∧
  (TZ Z x (ncs 0 y) → (TZ Z x (ncs (njw x y) y) → TZ Z x (ncs (nS (njw x y)) y)) → TZ Z x (ncs z y)) ∧
  EZ Z (nE 0) (nS 0) ∧ EZ Z (nE (x+1)) (nadd (nE x) (nE x))

def Loc (P : (ℕ → Prop) → Prop) : Prop := ∃ B, ∀ Z Z' : ℕ → Prop, (∀ i < B, (Z i ↔ Z' i)) → (P Z ↔ P Z')
def Ul (P : (ℕ → Prop) → Prop) : Prop := ∀ (U : Ultrafilter ℕ) (Zs : ℕ → ℕ → Prop),
  P (fun i => ∀ᶠ n in U, Zs n i) ↔ ∀ᶠ n in U, P (Zs n)
def Nice (P : (ℕ → Prop) → Prop) : Prop := Loc P ∧ Ul P

theorem Nice.atom (i : ℕ) : Nice fun Z => Z i :=
  ⟨⟨i+1, fun Z Z' h => h i (by omega)⟩, fun U Zs => Iff.rfl⟩
theorem Nice.E (a b : ℕ) : Nice fun Z => EZ Z a b := Nice.atom _
theorem Nice.T (a b : ℕ) : Nice fun Z => TZ Z a b := Nice.atom _
theorem Nice.not {P : (ℕ → Prop) → Prop} (h : Nice P) : Nice fun Z => ¬ P Z := by
  obtain ⟨⟨B, h⟩, h'⟩ := h
  exact ⟨⟨B, fun Z Z' e => not_congr (h Z Z' e)⟩, fun U Zs => by
    rw [Ultrafilter.eventually_not]; exact not_congr (h' U Zs)⟩
theorem Nice.and {P Q : (ℕ → Prop) → Prop} (h : Nice P) (k : Nice Q) : Nice fun Z => P Z ∧ Q Z := by
  obtain ⟨⟨B, h⟩, h'⟩ := h
  obtain ⟨⟨C, k⟩, k'⟩ := k
  exact ⟨⟨B + C, fun Z Z' e => and_congr (h Z Z' fun i hi => e i (by omega)) (k Z Z' fun i hi => e i (by omega))⟩,
    fun U Zs => by rw [Filter.eventually_and]; exact and_congr (h' U Zs) (k' U Zs)⟩
theorem Nice.imp {P Q : (ℕ → Prop) → Prop} (h : Nice P) (k : Nice Q) : Nice fun Z => P Z → Q Z := by
  have := (h.and k.not).not
  have e : (fun Z => ¬ (P Z ∧ ¬ Q Z)) = fun Z => P Z → Q Z := by
    funext Z; exact propext (by tauto)
  rwa [e] at this
theorem Nice.iff {P Q : (ℕ → Prop) → Prop} (h : Nice P) (k : Nice Q) : Nice fun Z => (P Z ↔ Q Z) := by
  have := (h.imp k).and (k.imp h)
  have e : (fun Z => ((P Z → Q Z) ∧ (Q Z → P Z))) = fun Z => (P Z ↔ Q Z) := by
    funext Z; exact propext (by tauto)
  rwa [e] at this

theorem nice_Th (x y z : ℕ) : Nice fun Z => Th Z x y z := by
  unfold Th
  repeat' first
    | exact Nice.E _ _
    | exact Nice.T _ _
    | apply Nice.and
    | apply Nice.iff
    | apply Nice.not
    | apply Nice.imp

def Zb (p q i : ℕ) : Prop := ((i + 1) * q + 1) ∣ p

theorem approx (Z : ℕ → Prop) (B : ℕ) : ∃ p q, ∀ i < B, (Zb p q i ↔ Z i) := by
  classical
  let l : List ℕ := (List.range B).map fun i => if Z i then 0 else 1
  have hl : l.length = B := by simp [l]
  refine ⟨(Nat.unbeta l).unpair.1, (Nat.unbeta l).unpair.2, fun i hi => ?_⟩
  have h := Nat.beta_unbeta_coe l ⟨i, by rw [hl]; exact hi⟩
  have h2 : (l[(⟨i, by rw [hl]; exact hi⟩ : Fin l.length)] : ℕ) = if Z i then 0 else 1 := by simp [l]
  rw [h2] at h
  unfold Nat.beta at h
  unfold Zb
  rw [Nat.dvd_iff_mod_eq_zero, h]
  split_ifs with hz <;> simp [hz]

theorem compact (c a : ℕ) : (∃ Z, (∀ x y z, Th Z x y z) ∧ ¬ TZ Z c a) ↔
    ∀ N, ∃ p q, (∀ x, x < N → ∀ y, y < N → ∀ z, z < N → Th (Zb p q) x y z) ∧ ¬ TZ (Zb p q) c a := by
  constructor
  · rintro ⟨Z, hZ, hT⟩ N
    choose b hb using fun x y z => (nice_Th x y z).1
    obtain ⟨b0, hb0⟩ := (Nice.T c a).1
    let B := (Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).sup fun t => b t.1 t.2.1 t.2.2
    obtain ⟨p, q, h⟩ := approx Z (b0 + B)
    refine ⟨p, q, fun x hx y hy z hz => ?_, fun h' => hT ?_⟩
    · refine (hb x y z _ _ fun i hi => h i ?_).2 (hZ x y z)
      have : b x y z ≤ B := Finset.le_sup (f := fun t : ℕ × ℕ × ℕ => b t.1 t.2.1 t.2.2) (b := (x, y, z))
        (by simp [hx, hy, hz])
      omega
    · exact (hb0 _ _ fun i hi => h i (by omega)).1 h'
  · intro h
    choose p q h1 h2 using h
    refine ⟨fun i => ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), Zb (p n) (q n) i, fun x y z => ?_, ?_⟩
    · refine ((nice_Th x y z).2 (Filter.hyperfilter ℕ) fun n => Zb (p n) (q n)).2 ?_
      refine ((Filter.eventually_gt_atTop (x + y + z)).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
      exact h1 n x (by omega) y (by omega) z (by omega)
    · refine ((Nice.T c a).not.2 (Filter.hyperfilter ℕ) fun n => Zb (p n) (q n)).2 ?_
      exact Filter.Eventually.of_forall h2

theorem Df.ap {f g : (ℕ → ℕ) → ℕ} (i : ℕ) (hf : Df f) (hg : Df g) : Df fun ρ => ap i (f ρ) (g ρ) :=
  ((Df.const i).pair (hf.pair hg)).add Df.one

theorem Dp.zb {f g e : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) (he : Df e) :
    Dp fun ρ => Zb (f ρ) (g ρ) (e ρ) := Dp.dvd (((he.add Df.one).mul hg).add Df.one) hf

theorem Dp.eZ (p q : ℕ) {f g : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) :
    Dp fun ρ => EZ (Zb (ρ p) (ρ q)) (f ρ) (g ρ) :=
  Dp.zb (Df.var p) (Df.var q) ((Df.const 2).mul (hf.pair hg))
theorem Dp.tZ (p q : ℕ) {f g : (ℕ → ℕ) → ℕ} (hf : Df f) (hg : Df g) :
    Dp fun ρ => TZ (Zb (ρ p) (ρ q)) (f ρ) (g ρ) :=
  Dp.zb (Df.var p) (Df.var q) (((Df.const 2).mul (hf.pair hg)).add Df.one)

theorem Dp.th (p q x y z : ℕ) : Dp fun ρ => Th (Zb (ρ p) (ρ q)) (ρ x) (ρ y) (ρ z) := by
  unfold Th nS nadd nmul nAp ncs nwit njw nE nK nHD nsh nfS nfadd nfmul neq nimp nall nfls
  repeat' first
    | exact Df.var _
    | exact Df.const _
    | apply Df.ap
    | apply Dp.eZ
    | apply Dp.tZ
    | apply Dp.and
    | apply Dp.iff
    | apply Dp.not
    | apply Dp.imp
    | exact (Df.var _).add Df.one

def RR (e : ℕ) : Prop := ∃ k c, e = Nat.pair k c ∧
  ∃ Z, (∀ x y z, Th Z x y z) ∧ ¬ TZ Z c (ncs (nE (k * e)) 0)

theorem dp_RR : Dp fun ρ => RR (ρ 0) := by
  have h : Dp fun ρ => ∃ k, ∃ c, ρ 0 = Nat.pair k c ∧ ∀ N, ∃ p, ∃ q,
      (∀ x, x < N → ∀ y, y < N → ∀ z, z < N → Th (Zb p q) x y z) ∧ ¬ TZ (Zb p q) c (ncs (nE (k * ρ 0)) 0) := by
    refine Dp.ex (Dp.ex (Dp.and (Dp.eq (Df.var 2) ((Df.var 1).pair (Df.var 0))) (Dp.all (Dp.ex (Dp.ex (Dp.and ?_ ?_))))))
    · refine Dp.all (Dp.imp (Dp.lt (Df.var 0) (Df.var 3)) (Dp.all (Dp.imp (Dp.lt (Df.var 0) (Df.var 4))
        (Dp.all (Dp.imp (Dp.lt (Df.var 0) (Df.var 5)) (Dp.th 4 3 2 1 0))))))
    · exact (Dp.tZ 1 0 (Df.var 3) (Df.ap 4 (Df.ap 7 ((Df.var 4).mul (Df.var 5)) (Df.const 0)) (Df.const 0))).not
  refine h.congr fun ρ => ?_
  unfold RR
  exact exists_congr fun k => exists_congr fun c => and_congr Iff.rfl (compact _ _).symm

def tc : Tm → (ℕ → ℕ) → ℕ
  | .var v, u => u v
  | .zero, _ => nK 0
  | .succ t, u => nfS (tc t u)
  | .add s t, u => nfadd (tc s u) (tc t u)
  | .mul s t, u => nfmul (tc s u) (tc t u)

def cl : Fml → (ℕ → ℕ) → ℕ
  | .eq s t, u => neq (tc s u) (tc t u)
  | .lt s t, u => nimp (nall (nimp (neq (nfadd (nsh (tc s u)) (nfS nHD)) (nsh (tc t u))) nfls)) nfls
  | .fls, _ => nfls
  | .imp φ ψ, u => nimp (cl φ u) (cl ψ u)
  | .all v φ, u => nall (cl φ (Function.update (fun w => nsh (u w)) v nHD))

structure Nst (Z : ℕ → Prop) (M : Str) (val : ℕ → M.Dom) : Prop where
  surj : ∀ d, ∃ x, val x = d
  E : ∀ a b, EZ Z a b ↔ val a = val b
  zero : val 0 = M.zero
  succ : ∀ x, val (nS x) = M.succ (val x)
  add : ∀ x y, val (nadd x y) = M.add (val x) (val y)
  mul : ∀ x y, val (nmul x y) = M.mul (val x) (val y)
  lt : ∀ a b, M.lt a b ↔ ∃ d, M.add a (M.succ d) = b
  th : ∀ x y z, Th Z x y z

section
variable {Z : ℕ → Prop} {M : Str} {val : ℕ → M.Dom}

theorem tc_spec (h : Nst Z M val) (t : Tm) (u : ℕ → ℕ) (a : ℕ) :
    val (nAp (tc t u) a) = t.eval M fun v => val (nAp (u v) a) := by
  have hh := h.th
  simp only [Th, h.E, h.succ, h.add, h.mul] at hh
  induction t with
  | var v => rfl
  | zero => simp only [tc, Tm.eval, ← h.zero]; have this := hh 0 a 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c15
  | succ t ih =>
    simp only [tc, Tm.eval, ← ih]; have this := hh (tc t u) a 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c18
  | add s t i1 i2 =>
    simp only [tc, Tm.eval, ← i1, ← i2]; have this := hh (tc s u) (tc t u) a; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c19
  | mul s t i1 i2 =>
    simp only [tc, Tm.eval, ← i1, ← i2]; have this := hh (tc s u) (tc t u) a; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c20

theorem T_eq (h : Nst Z M val) (x y a : ℕ) : TZ Z (neq x y) a ↔ val (nAp x a) = val (nAp y a) := by
  rw [← h.E]; have this := h.th x y a; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c21
theorem T_imp (h : Nst Z M val) (x y a : ℕ) : TZ Z (nimp x y) a ↔ (TZ Z x a → TZ Z y a) := by
  have this := h.th x y a; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c22
theorem T_fls (h : Nst Z M val) (a : ℕ) : ¬ TZ Z nfls a := by
  have this := h.th a 0 0; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c23
theorem T_all (h : Nst Z M val) (x a : ℕ) : TZ Z (nall x) a ↔ ∀ d, TZ Z x (ncs d a) := by
  constructor
  · intro h' d; have this := h.th x a d; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c24 h'
  · intro h'; have h1 := h' (nwit x a); have this := h.th x a 0; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c25 h1
theorem T_ind (h : Nst Z M val) (x a : ℕ) (h0 : TZ Z x (ncs 0 a))
    (hs : ∀ d, TZ Z x (ncs d a) → TZ Z x (ncs (nS d) a)) (d : ℕ) : TZ Z x (ncs d a) := by
  have h1 := hs (njw x a); have this := h.th x a d; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c26 h0 h1
theorem v_HD (h : Nst Z M val) (x a : ℕ) : val (nAp nHD (ncs x a)) = val x := by
  rw [← h.E]; have this := h.th x a 0; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c16
theorem v_sh (h : Nst Z M val) (x d a : ℕ) : val (nAp (nsh x) (ncs d a)) = val (nAp x a) := by
  rw [← h.E]; have this := h.th x d a; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c17
theorem v_K (h : Nst Z M val) (x a : ℕ) : val (nAp (nK x) a) = val x := by
  rw [← h.E]; have this := h.th x a 0; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c15
theorem v_fS (h : Nst Z M val) (x a : ℕ) : val (nAp (nfS x) a) = M.succ (val (nAp x a)) := by
  rw [← h.succ, ← h.E]; have this := h.th x a 0; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c18
theorem v_fadd (h : Nst Z M val) (x y a : ℕ) :
    val (nAp (nfadd x y) a) = M.add (val (nAp x a)) (val (nAp y a)) := by
  rw [← h.add, ← h.E]; have this := h.th x y a; unfold Th at this; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c19

theorem upd_val (h : Nst Z M val) (u : ℕ → ℕ) (v d a : ℕ) :
    (fun w => val (nAp (Function.update (fun w => nsh (u w)) v nHD w) (ncs d a))) =
      Function.update (fun w => val (nAp (u w) a)) v (val d) := by
  funext w
  by_cases hw : w = v
  · subst hw; simp [v_HD h]
  · simp [Function.update_of_ne hw, v_sh h]

theorem cl_spec (h : Nst Z M val) (φ : Fml) : ∀ (u : ℕ → ℕ) (a : ℕ),
    TZ Z (cl φ u) a ↔ φ.Sat M fun v => val (nAp (u v) a) := by
  induction φ with
  | eq s t => intro u a; rw [cl, T_eq h, tc_spec h, tc_spec h]; rfl
  | lt s t =>
    intro u a
    rw [cl, T_imp h, T_all h, Fml.Sat, h.lt]
    simp only [T_imp h, T_eq h, T_fls h, v_fadd h, v_sh h, v_fS h, v_HD h, tc_spec h]
    constructor
    · intro h1; by_contra h2; exact h1 fun d hd => h2 ⟨_, hd⟩
    · rintro ⟨d, hd⟩ h1
      obtain ⟨x, rfl⟩ := h.surj d
      exact h1 x hd
  | fls => intro u a; exact iff_of_false (T_fls h a) id
  | imp φ ψ i1 i2 => intro u a; rw [cl, T_imp h, i1, i2]; rfl
  | all v φ ih =>
    intro u a
    rw [cl, T_all h]
    simp only [ih, upd_val h, Fml.Sat]
    constructor
    · intro h1 d; obtain ⟨x, rfl⟩ := h.surj d; exact h1 x
    · intro h1 d; exact h1 _

end

theorem eval_subst (M : Str) (t : Tm) (v : ℕ) (r : Tm) (ρ : ℕ → M.Dom) :
    (t.subst v r).eval M ρ = t.eval M (Function.update ρ v (r.eval M ρ)) := by
  induction t with
  | var w =>
    by_cases hw : w = v
    · subst hw; simp [Tm.subst, Tm.eval]
    · simp [Tm.subst, Tm.eval, hw]
  | zero => rfl
  | succ t ih => simp only [Tm.subst, Tm.eval, ih]
  | add s t i1 i2 => simp only [Tm.subst, Tm.eval, i1, i2]
  | mul s t i1 i2 => simp only [Tm.subst, Tm.eval, i1, i2]

theorem sat_subst (M : Str) (φ : Fml) (v : ℕ) (r : Tm)
    (hr : ∀ (ρ : ℕ → M.Dom) (w : ℕ) (d : M.Dom), w ≠ v → r.eval M (Function.update ρ w d) = r.eval M ρ) :
    ∀ ρ : ℕ → M.Dom, (φ.subst v r).Sat M ρ ↔ φ.Sat M (Function.update ρ v (r.eval M ρ)) := by
  induction φ with
  | eq s t => intro ρ; simp only [Fml.subst, Fml.Sat, eval_subst]
  | lt s t => intro ρ; simp only [Fml.subst, Fml.Sat, eval_subst]
  | fls => intro ρ; rfl
  | imp φ ψ i1 i2 => intro ρ; simp only [Fml.subst, Fml.Sat, i1, i2]
  | all w φ ih =>
    intro ρ
    by_cases hw : w = v
    · subst hw; simp [Fml.subst, Fml.Sat]
    · simp only [Fml.subst, hw, if_false, Fml.Sat, ih, hr _ _ _ hw]
      refine forall_congr' fun d => ?_
      rw [Function.update_comm hw]

theorem nst_PA {Z : ℕ → Prop} {M : Str} {val : ℕ → M.Dom} (h : Nst Z M val) (ψ : Fml) (hψ : PA ψ) :
    M.Models ψ := by
  have hh := h.th
  simp only [Th, h.E, h.succ, h.add, h.mul, h.zero] at hh
  intro ρ
  choose r hr using fun w => h.surj (ρ w)
  cases hψ with
  | succ_ne_zero =>
    simp only [Fml.neg, Fml.Sat, Tm.eval, ← hr]; have this := hh (r 0) 0 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c9
  | succ_inj => simp only [Fml.Sat, Tm.eval, ← hr]; have this := hh (r 0) (r 1) 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c10
  | add_zero => simp only [Fml.Sat, Tm.eval, ← hr]; have this := hh (r 0) (r 1) 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c11
  | add_succ => simp only [Fml.Sat, Tm.eval, ← hr]; have this := hh (r 0) (r 1) 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c12
  | mul_zero => simp only [Fml.Sat, Tm.eval, ← hr]; have this := hh (r 0) (r 1) 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c13
  | mul_succ => simp only [Fml.Sat, Tm.eval, ← hr]; have this := hh (r 0) (r 1) 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c14
  | lt_elim =>
    intro h1
    rw [sat_ex]
    obtain ⟨d, hd⟩ := (h.lt _ _).1 h1
    exact ⟨d, by simpa [Fml.Sat, Tm.eval] using hd⟩
  | lt_intro =>
    intro h1
    rw [sat_ex] at h1
    obtain ⟨d, hd⟩ := h1
    exact (h.lt _ _).2 ⟨d, by simpa [Fml.Sat, Tm.eval] using hd⟩
  | induction φ v =>
    intro h0 hs d
    rw [sat_subst M φ v .zero (fun _ _ _ _ => rfl)] at h0
    have hs' : ∀ d, φ.Sat M (Function.update ρ v d) → φ.Sat M (Function.update ρ v (M.succ d)) := by
      intro d hd
      have := hs d hd
      rw [sat_subst M φ v (.succ (.var v)) (fun ρ w d hw => by
        simp [Tm.eval, Function.update_of_ne (Ne.symm hw)])] at this
      simpa [Tm.eval] using this
    have key : ∀ x, TZ Z (cl φ (Function.update (fun w => nsh (nK (r w))) v nHD)) (ncs x 0) ↔
        φ.Sat M (Function.update ρ v (val x)) := by
      intro x
      rw [cl_spec h, upd_val h (fun w => nK (r w))]
      simp only [v_K h, hr]
    obtain ⟨x, rfl⟩ := h.surj d
    rw [← key]
    refine T_ind h _ _ ?_ ?_ x
    · rw [key, h.zero]; exact h0
    · intro d; rw [key, key, h.succ]; exact hs' _

/-- A model from a set of atoms. -/
theorem exists_model (Z : ℕ → Prop) (hZ : ∀ x y z, Th Z x y z) : ∃ (M : Str) (val : ℕ → M.Dom), Nst Z M val := by
  have hh := hZ
  unfold Th at hh
  let s : Setoid ℕ := ⟨EZ Z, ⟨fun x => (hh x 0 0).1, fun {x y} => (hh x y 0).2.1, fun {x y z} => (hh x y z).2.2.1⟩⟩
  let M : Str := 
    { Dom := Quotient s
      zero := Quotient.mk s 0
      succ := Quotient.map nS fun x y (e : EZ Z x y) => (hh x y 0).2.2.2.1 e
      add := Quotient.map₂ nadd fun x y (e : EZ Z x y) z w (e' : EZ Z z w) =>
        (hh (nadd x z) (nadd y z) (nadd y w)).2.2.1 ((hh x y z).2.2.2.2.1 e) ((hh z w y).2.2.2.2.2.1 e')
      mul := Quotient.map₂ nmul fun x y (e : EZ Z x y) z w (e' : EZ Z z w) =>
        (hh (nmul x z) (nmul y z) (nmul y w)).2.2.1 ((hh x y z).2.2.2.2.2.2.1 e) ((hh z w y).2.2.2.2.2.2.2.1 e')
      lt := fun a b => ∃ d, Quotient.map₂ nadd (fun x y (e : EZ Z x y) z w (e' : EZ Z z w) =>
        (hh (nadd x z) (nadd y z) (nadd y w)).2.2.1 ((hh x y z).2.2.2.2.1 e) ((hh z w y).2.2.2.2.2.1 e')) a
          (Quotient.map nS (fun x y (e : EZ Z x y) => (hh x y 0).2.2.2.1 e) d) = b }
  refine ⟨M, fun x => Quotient.mk s x, ?_, ?_, rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => Iff.rfl, hZ⟩
  · intro d; exact Quotient.exists_rep d
  · intro a b; exact (Quotient.eq (r := s)).symm

/-- The standard values of the codes. -/
structure Dst where
  n : ℕ
  f : (ℕ → ℕ) → ℕ
  s : (ℕ → ℕ) → Prop
  a : ℕ → ℕ

def d0 : Dst := ⟨0, fun _ => 0, fun _ => False, fun _ => 0⟩

open Classical in
noncomputable def opD (i r : ℕ) (x y : Dst) : Dst := match i with
  | 0 => { d0 with n := x.n + 1 }
  | 1 => { d0 with n := x.n + y.n }
  | 2 => { d0 with n := x.n * y.n }
  | 3 => { d0 with n := x.f y.a }
  | 4 => { d0 with a := cons x.n y.a }
  | 5 => { d0 with n := Classical.epsilon fun d => ¬ x.s (cons d y.a) }
  | 6 => { d0 with n := Classical.epsilon fun d => x.s (cons d y.a) ∧ ¬ x.s (cons (d+1) y.a) }
  | 7 => { d0 with n := 2 ^ r }
  | 8 => { d0 with f := fun _ => x.n }
  | 9 => { d0 with f := fun a => a 0 }
  | 10 => { d0 with f := fun a => x.f fun i => a (i+1) }
  | 11 => { d0 with f := fun a => x.f a + 1 }
  | 12 => { d0 with f := fun a => x.f a + y.f a }
  | 13 => { d0 with f := fun a => x.f a * y.f a }
  | 14 => { d0 with s := fun a => x.f a = y.f a }
  | 15 => { d0 with s := fun a => x.s a → y.s a }
  | 16 => { d0 with s := fun a => ∀ d, x.s (cons d a) }
  | _ => d0

noncomputable def hh : ℕ → Dst
  | 0 => d0
  | m+1 => opD (Nat.unpair m).1 (Nat.unpair (Nat.unpair m).2).1
      (hh (Nat.unpair (Nat.unpair m).2).1) (hh (Nat.unpair (Nat.unpair m).2).2)
termination_by m => m
decreasing_by
  · exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans (Nat.unpair_right_le _))

theorem hh_ap (i a b : ℕ) : hh (ap i a b) = opD i a (hh a) (hh b) := by
  rw [ap, hh]; simp only [Nat.unpair_pair]

def ZN (i : ℕ) : Prop :=
  if i % 2 = 0 then (hh (Nat.unpair (i/2)).1).n = (hh (Nat.unpair (i/2)).2).n
  else (hh (Nat.unpair (i/2)).1).s (hh (Nat.unpair (i/2)).2).a

theorem EN (a b : ℕ) : EZ ZN a b ↔ (hh a).n = (hh b).n := by
  have h1 : 2 * Nat.pair a b % 2 = 0 := by omega
  have h2 : 2 * Nat.pair a b / 2 = Nat.pair a b := by omega
  unfold EZ ZN; rw [if_pos h1, h2, Nat.unpair_pair]
theorem TN (a b : ℕ) : TZ ZN a b ↔ (hh a).s (hh b).a := by
  have h1 : ¬ (2 * Nat.pair a b + 1) % 2 = 0 := by omega
  have h2 : (2 * Nat.pair a b + 1) / 2 = Nat.pair a b := by omega
  unfold TZ ZN; rw [if_neg h1, h2, Nat.unpair_pair]

theorem hh0 : hh 0 = d0 := by rw [hh]

theorem nat_th (x y z : ℕ) : Th ZN x y z := by
  unfold Th
  simp only [EN, TN]
  simp only [nS, nadd, nmul, nAp, ncs, nwit, njw, nE, nK, nHD, nsh, nfS, nfadd, nfmul, neq, nimp, nall, nfls,
    hh_ap, opD, hh0, d0, cons]
  refine ⟨trivial, Eq.symm, Eq.trans, fun h => by rw [h], fun h => by rw [h], fun h => by rw [h], fun h => by rw [h],
    fun h => by rw [h], by omega, by omega, by omega, by omega, by simp, by ring, trivial, trivial, trivial, trivial, trivial, trivial,
    trivial, trivial, id, fun h => h _, ?_, ?_, by norm_num, by ring⟩
  · intro h d
    by_contra h'
    exact Classical.epsilon_spec (p := fun d => ¬ (hh x).s (cons d (hh y).a)) ⟨d, h'⟩ h
  · intro h h1
    have h2 : ∀ d, (hh x).s (cons d (hh y).a) → (hh x).s (cons (d+1) (hh y).a) := by
      intro d hd
      by_contra h'
      have := Classical.epsilon_spec
        (p := fun d => (hh x).s (cons d (hh y).a) ∧ ¬ (hh x).s (cons (d+1) (hh y).a)) ⟨d, hd, h'⟩
      exact this.2 (h1 this.1)
    have h3 : ∀ d, (hh x).s (cons d (hh y).a) := by
      intro d
      induction d with
      | zero => exact h
      | succ d ih => exact h2 d ih
    exact h3 _

theorem nat_nst : Nst ZN natStr fun x => (hh x).n := by
  refine ⟨fun d => ?_, EN, by rw [hh0]; rfl, fun x => ?_, fun x y => ?_, fun x y => ?_, fun a b => ?_, nat_th⟩
  · induction d with
    | zero => exact ⟨0, by rw [hh0]; rfl⟩
    | succ d ih => obtain ⟨x, hx⟩ := ih; exact ⟨nS x, by rw [nS, hh_ap, ← hx]; rfl⟩
  · rw [nS, hh_ap]; rfl
  · rw [nadd, hh_ap]; rfl
  · rw [nmul, hh_ap]; rfl
  · have key : ∀ a b : ℕ, a < b ↔ ∃ d : ℕ, a + (d + 1) = b := by
      intro a b
      constructor
      · intro h; exact ⟨b - a - 1, by omega⟩
      · rintro ⟨d, hd⟩; omega
    exact key a b

def num (M : Str) : ℕ → M.Dom
  | 0 => M.zero
  | n+1 => M.add (num M n) (M.succ M.zero)

def snT : ℕ → Tr
  | 0 => .zero
  | n+1 => .bin false false (snT n) .one

theorem snT_sem (M : Str) (n : ℕ) : ∀ x, (snT n).sem M x ↔ x = num M n := by
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    simp only [snT, Tr.sem, ih, atomM, opM, num]
    constructor
    · rintro ⟨y, z, h, rfl, rfl⟩; exact h
    · intro h; exact ⟨_, _, h, rfl, rfl⟩

theorem num_nat (n : ℕ) : num natStr n = (n : ℕ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [num, ih]; rfl

theorem val_nE {Z : ℕ → Prop} {M : Str} {val : ℕ → M.Dom} (h : Nst Z M val) (n : ℕ) :
    val (nE n) = num M (2 ^ n) := by
  have hh := h.th
  simp only [Th, h.E, h.succ, h.add, h.mul, h.zero] at hh
  have a0 : ∀ x, M.add x M.zero = x := by
    intro x; obtain ⟨x, rfl⟩ := h.surj x; have this := hh x 0 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c11
  have a1 : ∀ x y, M.add x (M.succ y) = M.succ (M.add x y) := by
    intro x y; obtain ⟨x, rfl⟩ := h.surj x; obtain ⟨y, rfl⟩ := h.surj y; have this := hh x y 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c12
  have a2 : ∀ a b, num M (a + b) = M.add (num M a) (num M b) := by
    intro a b
    induction b with
    | zero => exact (a0 _).symm
    | succ b ih =>
      change M.add (num M (a + b)) (M.succ M.zero) = M.add _ (M.add (num M b) (M.succ M.zero))
      rw [ih, a1, a0, a1, a0, a1]
  have e0 : val (nE 0) = M.succ M.zero := by have this := hh 0 0 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c27
  have e1 : ∀ n, val (nE (n+1)) = M.add (val (nE n)) (val (nE n)) := by
    intro n; have this := hh n 0 0; obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28⟩ := this; exact c28
  induction n with
  | zero =>
    change _ = M.add M.zero (M.succ M.zero)
    rw [e0, a1, a0]
  | succ n ih => rw [e1, ih, ← a2]; congr 1; ring

theorem T_fml {Z : ℕ → Prop} {M : Str} {val : ℕ → M.Dom} (h : Nst Z M val) (A : Tr) (m : ℕ) :
    TZ Z (cl (A.fml 0 1) fun _ => nHD) (ncs (nE m) 0) ↔ A.sem M (num M (2 ^ m)) := by
  rw [cl_spec h, sat_fml M A 0 1 _ (by omega), v_HD h, val_nE h]

def sen (A : Tr) (n : ℕ) : Fml := Fml.ex 0 ((Tr.inter (snT n) A).fml 0 1)

theorem sen_models (M : Str) (A : Tr) (n : ℕ) : M.Models (sen A n) ↔ A.sem M (num M n) := by
  have : ∀ ρ, (sen A n).Sat M ρ ↔ A.sem M (num M n) := by
    intro ρ
    rw [sen, sat_ex]
    simp only [sat_fml M _ 0 1 _ (Nat.zero_lt_one), Tr.sem, snT_sem, Function.update_self]
    simp
  exact ⟨fun h => (this fun _ => M.zero).1 (h _), fun h ρ => (this ρ).2 h⟩

theorem sen_neg (M : Str) (A : Tr) (n : ℕ) (h : M.Models (sen A n)) : ¬ M.Models (sen A n).neg :=
  fun h' => h' (fun _ => M.zero) (h _)

theorem sen_good (A : Tr) (n : ℕ) :
    (sen A n).IsSentence ∧ (sen A n).IsRectified ∧ (sen A n).IsFlat ∧ (sen A n).IsAcyclic := by
  obtain ⟨b1, b2⟩ := fml_bound (Tr.inter (snT n) A) 0 1
  obtain ⟨e1, e2⟩ := fml_edges (Tr.inter (snT n) A) 0 1 (by omega)
  have fr : (sen A n).free = ∅ := by
    rw [sen, free_ex]; exact Set.sdiff_eq_empty.2 (fml_free _ 0 1)
  refine ⟨fr, ⟨?_, fun v _ => by rw [fr]; exact id⟩, ?_, ?_⟩
  · rw [sen, bound_ex]
    exact List.nodup_cons.2 ⟨fun h => by have := b2 0 h; omega, b1⟩
  · exact ⟨⟨fml_flat _ 0 1, trivial⟩, trivial⟩
  · refine acyc _ ?_ ?_
    · rw [sen, edges_ex]; exact e1
    · rw [sen, emax_ex, e2]; exact b1

theorem exists_A : ∃ (k : ℕ) (A : Tr), ∀ e, A.sem natStr (2 ^ (k * e) : ℕ) ↔ RR e := by
  obtain ⟨n0, h⟩ := (dp_RR id).tr
  obtain ⟨k, h⟩ := h (n0 + 1) (by omega)
  obtain ⟨S, hS, h⟩ := h k le_rfl
  obtain ⟨A, hA⟩ := hS.pre (∑ i ∈ Finset.range n0, 2 ^ (i + 1))
  refine ⟨k, A, fun e => ?_⟩
  rw [hA]
  have := h (fun i => if i = 0 then e else 0)
  rw [cod, Finset.sum_range_succ'] at this
  simpa [add_comm] using this

end OMA.P_mo_451072_c2

open OMA.P_mo_451072_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_451072_c2.main := by
  obtain ⟨k, A, hA⟩ := exists_A
  let c := cl (A.fml 0 1) fun _ => nHD
  let e := Nat.pair k c
  have hR : RR e := by
    by_contra hR
    refine hR ⟨k, c, rfl, ZN, nat_th, fun h => hR ?_⟩
    have := (T_fml nat_nst A (k * e)).1 h
    rw [num_nat] at this
    exact (hA e).1 this
  have hN : natStr.Models (sen A (2 ^ (k * e))) := by
    rw [sen_models, num_nat]; exact (hA e).2 hR
  obtain ⟨g1, g2, g3, g4⟩ := sen_good A (2 ^ (k * e))
  refine ⟨_, g1, g2, g3, g4, hN, fun h => ?_, fun h => ?_⟩
  · obtain ⟨k', c', h1, Z, hZ, hT⟩ := hR
    obtain ⟨rfl, rfl⟩ := Nat.pair_eq_pair.1 h1
    obtain ⟨M, val, hM⟩ := exists_model Z hZ
    exact hT ((T_fml hM A _).2 ((sen_models M A _).1 (h M fun ψ hψ => nst_PA hM ψ hψ)))
  · exact sen_neg _ _ _ hN (h natStr fun ψ hψ => nst_PA nat_nst ψ hψ)
