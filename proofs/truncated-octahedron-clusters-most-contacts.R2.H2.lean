import OMAReductions.R_truncated_octahedron_clusters_most_contacts_R2

-- Credit: @deetilya
-- Root statement by @vmancier. Thanks to @drdedge for R2 and the local comparison.
-- Background: Strachan, Bezdek and Reid, Szalkai, and the layer estimates of
-- Xinglang Zhang and Zhiqing Cui cited in R2.

/-!
# Moving two layers to triangular lattices

We preserve the two counts separately. Write m for the size of the first layer,
e for its unit edges, and k(q) for the number of contacts with q in the second
layer. The three integer deficits used below are

  D = 3m − e,   T = m − #{q | k(q) = 3},   C = 2m − ∑ q, max 0 (k(q) − 1).

The contact bound for n sites in the second layer is the minimum of
3n, 2n + m − T, n + 2m − C and 3m. On the lattice this minimum is attained
using the deficits for all possible bases. The proof constructs a first
layer whose three lattice deficits are bounded by D, T and C.

The argument for planar graphs uses a walk of directed edges. A vertex
can contribute more than one turn. The signed incidence calculation below
retains those visits, including returns to the supporting vertex.
-/

/- Angles in units of π/6. The positive arc from a ray to itself has length 12. -/
open Real Finset
noncomputable section
namespace ClosePacking

def unitA := π/6
lemma up : 0 < unitA := by unfold unitA; positivity
def rot : ℝ →+ Real.Angle where
  toFun x := ↑(x*unitA)
  map_zero' := by simp
  map_add' x y := by rw [add_mul,Real.Angle.coe_add]

lemma rot12 : rot 12 = 0 := by
  change ((12*unitA : ℝ) : Real.Angle) = 0
  rw [show 12*unitA = 2*π by unfold unitA; ring,Real.Angle.coe_two_pi]

lemma unique {x y : ℝ} (h : rot x = rot y) (h₁ : x-y < 12) (h₂ : y-x < 12) :
    x = y := by
  have t : rot (x-y) = 0 := by rw [map_sub,h,sub_self]
  change (((x-y)*unitA : ℝ) : Real.Angle) = 0 at t
  obtain ⟨n,e⟩ := Real.Angle.coe_eq_zero_iff.mp t
  rw [zsmul_eq_mul,show 2*π = 12*unitA by unfold unitA; ring, ← mul_assoc] at e
  have v := mul_right_cancel₀ up.ne' e
  rcases lt_trichotomy n 0 with l|l|l
  · have f : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith
  · subst n; norm_num at v; linarith
  · have f : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith

def arc (x y : ℝ) := toIocMod two_pi_pos 0 ((y-x)*unitA) / unitA

lemma arcB (x y : ℝ) : 0 < arc x y ∧ arc x y ≤ 12 := by
  have t := toIocMod_mem_Ioc two_pi_pos 0 ((y-x)*unitA)
  unfold arc
  refine ⟨div_pos t.1 up,(div_le_iff₀ up).mpr ?_⟩
  exact t.2.trans_eq (by unfold unitA; ring)

lemma rotArc (x y : ℝ) : rot (arc x y) = rot y - rot x := by
  rw [← map_sub]
  change ((arc x y * unitA : ℝ) : Real.Angle) = ↑((y-x)*unitA)
  rw [arc,div_mul_cancel₀ _ up.ne',Real.Angle.coe_toIocMod]

lemma arc_eq {x y t : ℝ} (h : rot t = rot y - rot x) (l : 0 < t) (u : t ≤ 12) :
    arc x y = t := by
  have b := arcB x y
  exact unique ((rotArc x y).trans h.symm) (by linarith) (by linarith)

@[simp] lemma arc_self (x : ℝ) : arc x x = 12 :=
  arc_eq (by rw [rot12,sub_self]) (by norm_num) le_rfl

lemma arc_lt {x y : ℝ} (h : rot x ≠ rot y) : arc x y < 12 := by
  refine lt_of_le_of_ne (arcB x y).2 fun e ↦ h ?_
  have := rotArc x y
  rw [e,rot12] at this
  exact (sub_eq_zero.mp this.symm).symm

lemma arc_add {x y z : ℝ} (h : arc x y < arc x z) :
    arc x y + arc y z = arc x z := by
  have r : arc y z = arc x z - arc x y := by
    apply arc_eq
    · rw [map_sub,rotArc,rotArc]; abel
    · linarith
    linarith [(arcB x z).2,(arcB x y).1]
  linarith

lemma arc_rev {x y : ℝ} (h : rot x ≠ rot y) : arc x y + arc y x = 12 := by
  have := arc_add (z:=x) (show arc x y < arc x x by rw [arc_self]; exact arc_lt h)
  rwa [arc_self] at this

lemma arc_inj {x y z : ℝ} (h : arc x y = arc x z) : rot y = rot z := by
  have e := congrArg rot h
  rwa [rotArc,rotArc,sub_left_inj] at e

lemma arc_diff {x y : ℝ} (l : x < y) (u : y-x ≤ 12) : arc x y = y-x :=
  arc_eq (map_sub _ _ _) (by linarith) u

end ClosePacking
end

/- Complex arguments give directions and principal viewing angles. -/
open Real Finset
noncomputable section
namespace ClosePacking

abbrev Pt := ℝ × ℝ
abbrev Points := Finset Pt
def ds (p q : Pt) := (p.1-q.1)^2 + (p.2-q.2)^2
def ray (p q : Pt) : ℂ := ⟨q.1-p.1,q.2-p.2⟩
def dir (p q : Pt) := (ray p q).arg / unitA
def angle (p q r : Pt) := (ray p r / ray p q).arg / unitA

variable {p q r s : Pt}

lemma ds_comm (p q : Pt) : ds p q = ds q p := by unfold ds; ring
@[simp] lemma ds_self (p : Pt) : ds p p = 0 := by simp [ds]

lemma ray_ne (h : p ≠ q) : ray p q ≠ 0 := by
  intro e
  apply h
  have u := congrArg Complex.re e
  have v := congrArg Complex.im e
  simp [ray] at u v
  exact Prod.ext (by linarith) (by linarith)

lemma ray_sq (p q : Pt) : ‖ray p q‖^2 = ds p q := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  simp only [ray,ds]; ring

lemma rot_dir (p q : Pt) : rot (dir p q) = ↑(ray p q).arg := by
  change ((dir p q * unitA : ℝ) : Real.Angle) = _
  rw [dir,div_mul_cancel₀ _ up.ne']

lemma rot_rev (h : p ≠ q) : rot (dir q p) = rot (dir p q) + rot 6 := by
  have eq : ray q p = -ray p q := by apply Complex.ext <;> simp [ray]
  rw [rot_dir,eq,Complex.arg_neg_coe_angle (ray_ne h),rot_dir]
  change _ = _ + ((6 * unitA : ℝ) : Real.Angle)
  rw [show 6*unitA = π by unfold unitA; ring]

lemma rot_angle (h : p ≠ q) (k : p ≠ r) :
    rot (angle p q r) = rot (dir p r) - rot (dir p q) := by
  rw [rot_dir,rot_dir,← Complex.arg_div_coe_angle (ray_ne k) (ray_ne h)]
  change ((angle p q r * unitA : ℝ) : Real.Angle) = _
  rw [angle,div_mul_cancel₀ _ up.ne']

lemma angleB (p q r : Pt) : |angle p q r| ≤ 6 := by
  rw [angle,abs_div,abs_of_pos up,div_le_iff₀ up,show 6*unitA = π by unfold unitA; ring]
  exact abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩

lemma cosine (h : p ≠ q) (k : p ≠ r) :
    2*‖ray p q‖*‖ray p r‖*Real.cos (|angle p q r| *unitA) = ds p q + ds p r - ds q r := by
  rw [angle,abs_div,abs_of_pos up,div_mul_cancel₀ _ up.ne',Real.cos_abs,
    Complex.cos_arg (div_ne_zero (ray_ne k) (ray_ne h)),Complex.div_re,norm_div,
    Complex.normSq_eq_norm_sq]
  have h₁ := norm_ne_zero_iff.mpr (ray_ne h)
  have h₂ := norm_ne_zero_iff.mpr (ray_ne k)
  field_simp
  simp only [ray,ds]
  ring

lemma acute (h : p ≠ q) (k : p ≠ r) (a : ds q r < ds p q + ds p r) :
    |angle p q r| < 3 := by
  by_contra! n
  have e := cosine h k
  have l : π/2 ≤ |angle p q r| * unitA := by unfold unitA; nlinarith [pi_pos]
  have u : |angle p q r| * unitA ≤ π := by unfold unitA; nlinarith [pi_pos,angleB p q r]
  have t := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) u l
  rw [Real.cos_pi_div_two] at t
  linarith only [a,e,mul_nonpos_of_nonneg_of_nonpos
    (show 0 ≤ 2*‖ray p q‖*‖ray p r‖ by positivity) t]

end ClosePacking
end

/- The successor is the first counterclockwise ray after the incoming ray viewed backwards.
The four viewing angles of disjoint edges cancel modulo 12, hence exactly by acuteness.
For incident edges, inc records the endpoint correction with its sign. -/
open Real Finset
noncomputable section
namespace ClosePacking

structure Net where
  P : Points
  N : Pt → Points
  sub : ∀ {x y}, y ∈ N x → y ∈ P
  rev : ∀ {x y}, y ∈ N x → x ∈ N y
  ne : ∀ {x y}, y ∈ N x → x ≠ y
  inj : ∀ {x y z}, y ∈ N x → z ∈ N x → rot (dir x y) = rot (dir x z) → y = z
  acu : ∀ {x y z}, y ∈ N x → z ∈ P → z ≠ x → z ≠ y → |angle z x y| < 3
  rich : ∀ {x}, x ∈ P → 2 ≤ (N x).card

variable {g : Net} {p q r s z : Pt}

def gap (p a b : Pt) := arc (dir p a) (dir p b)
structure Next (g : Net) (p a b : Pt) : Prop where
  left : a ∈ g.N p
  right : b ∈ g.N p
  best : ∀ {c}, c ∈ g.N p → gap p a b ≤ gap p a c

lemma Next.diff (h : Next g p q r) : q ≠ r := by
  rintro rfl
  obtain ⟨s,hs,ns⟩ := exists_mem_ne (g.rich (g.sub (g.rev h.left))) q
  have t := h.best hs
  unfold gap at t
  rw [arc_self] at t
  exact (arc_lt (fun e ↦ ns (g.inj hs h.left e.symm))).not_ge t

lemma Next.strict (h : Next g p q r) (hs : s ∈ g.N p) (n : s ≠ r) :
    gap p q r < gap p q s :=
  lt_of_le_of_ne (h.best hs) fun e ↦ n (g.inj hs h.right (arc_inj e.symm))

lemma gap_rev (a : q ∈ g.N p) (b : r ∈ g.N p) (n : q ≠ r) :
    gap p q r + gap p r q = 12 := arc_rev (fun e ↦ n (g.inj a b e))

lemma Next.prev (h : Next g p q s) (k : Next g p r s) : q = r := by
  by_contra n
  have a := arc_add (h.strict k.left k.diff)
  have b := arc_add (k.strict h.left h.diff)
  have u := gap_rev h.left k.left n
  have v := gap_rev h.left h.right h.diff
  have w := gap_rev k.left k.right k.diff
  unfold gap at *
  linarith

def view (z p q : Pt) := if z=p ∨ z=q then 0 else angle z p q

@[simp] lemma view_left (p q : Pt) : view p p q = 0 := by simp [view]
@[simp] lemma view_right (p q : Pt) : view q p q = 0 := by simp [view]
lemma viewB (e : q ∈ g.N p) (hz : z ∈ g.P) : |view z p q| < 3 := by
  unfold view
  split
  · norm_num
  exact g.acu e hz (by tauto) (by tauto)

lemma rot_view (a : z ≠ p) (b : z ≠ q) :
    rot (view z p q) = rot (dir z q) - rot (dir z p) := by
  simp only [view,if_neg (not_or.mpr ⟨a,b⟩),rot_angle a b]

lemma view_rev (e : q ∈ g.N p) (hz : z ∈ g.P) : view z q p = -view z p q := by
  by_cases h : z = p ∨ z = q
  · rcases h with rfl|rfl <;> simp
  have l := abs_lt.mp (viewB e hz)
  have u := abs_lt.mp (viewB (g.rev e) hz)
  apply unique _ (by linarith) (by linarith)
  rw [map_neg,rot_view (by tauto : z ≠ q) (by tauto : z ≠ p),
    rot_view (by tauto : z ≠ p) (by tauto : z ≠ q)]
  abel

def pair (p q r s : Pt) := view p r s - view q r s - view r p q + view s p q

lemma pair_ne (e : q ∈ g.N p) (f : s ∈ g.N r) (a : p ≠ r) (b : p ≠ s)
    (c : q ≠ r) (d : q ≠ s) : pair p q r s = 0 := by
  have v₁ := abs_lt.mp (viewB e (g.sub (g.rev f)))
  have v₂ := abs_lt.mp (viewB e (g.sub f))
  have v₃ := abs_lt.mp (viewB f (g.sub (g.rev e)))
  have v₄ := abs_lt.mp (viewB f (g.sub e))
  unfold pair
  apply unique _ (by linarith) (by linarith)
  rw [map_add,map_sub,map_sub,map_zero,rot_view a b,rot_view c d,rot_view a.symm c.symm,
    rot_view b.symm d.symm,rot_rev a,rot_rev b,rot_rev c,rot_rev d]
  abel

lemma pair_out (e : q ∈ g.N p) (f : s ∈ g.N p) (a : q ≠ s) :
    pair p q p s = 6-gap p q s := by
  have v₁ := abs_lt.mp (viewB e (g.sub f))
  have v₂ := abs_lt.mp (viewB f (g.sub e))
  have l := arc_lt (fun u ↦ a (g.inj e f u))
  have u := (arcB (dir p q) (dir p s)).1
  unfold pair gap
  rw [view_left,view_left]
  apply unique _ (by linarith) (by linarith)
  have i := g.ne e
  have j := g.ne f
  rw [map_add,map_sub,map_sub,map_zero,rot_view i.symm a,rot_view j.symm a.symm,
    rot_rev i,rot_rev j,rot_rev a,map_sub,rotArc]
  abel

lemma pair_flip (e : q ∈ g.N p) (f : s ∈ g.N r) : pair q p r s = -pair p q r s := by
  unfold pair
  rw [view_rev e (g.sub f),view_rev e (g.sub (g.rev f))]
  ring

lemma pair_flip' (e : q ∈ g.N p) (f : s ∈ g.N r) : pair p q s r = -pair p q r s := by
  unfold pair
  rw [view_rev f (g.sub e),view_rev f (g.sub (g.rev e))]
  ring

def inc (z a p q : Pt) :=
  (if p = z then (if q = a then 6 else 6-gap z q a) else 0) -
  (if q = z then 6-gap z p a else 0)

lemma interaction (e : q ∈ g.N p) (f : s ∈ g.N r) (n : p = r → q ≠ s) :
    pair p q r s = inc r s p q - inc s r p q := by
  have i := g.ne e
  have j := g.ne f
  by_cases a : p = r
  · subst r
    rw [pair_out e f (n rfl)]
    simp [inc,i.symm,j,n rfl]
  by_cases b : p = s
  · subst s
    by_cases c : q = r
    · subst r
      norm_num [inc,pair,i,i.symm,gap]
    rw [pair_flip' e (g.rev f),pair_out e (g.rev f) c]
    simp [inc,a,i.symm,c]
  by_cases c : q = r
  · subst r
    rw [pair_flip (g.rev e) f,pair_out (g.rev e) f b]
    simp [inc,a,b,j]
  by_cases d : q = s
  · subst s
    rw [pair_flip (g.rev e) f,pair_flip' (g.rev e) (g.rev f),pair_out (g.rev e) (g.rev f) a]
    simp [inc,a,b,c]
  rw [pair_ne e f a b c d]
  simp [inc,a,b,c,d]

end ClosePacking
end

/- Choose a supporting vertex and follow the successor until the first return to the initial dart. -/
open Real Finset
noncomputable section
namespace ClosePacking

structure Walk (g : Net) where
  n : ℕ
  x : ℕ → Pt
  loop : x (n+1) = x 0
  again : x (n+2) = x 1
  step : ∀ {i}, i ≤ n → Next g (x (i+1)) (x i) (x (i+2))
  distinct : ∀ {i j}, i ≤ n → j ≤ n → x i = x j → x (i+1) = x (j+1) → i = j
  low : ∀ {y}, y ∈ g.N (x 0) → dir (x 0) (x 1) ≤ dir (x 0) y
  supp : ∀ {y}, y ∈ g.P → -3 < dir (x 0) y ∧ dir (x 0) y ≤ 3

variable {g : Net}

lemma Net.next {x y : Pt} (e : y ∈ g.N x) : ∃ z, Next g y x z := by
  obtain ⟨z,h,t⟩ := exists_min_image (g.N y) (gap y x) ⟨x,g.rev e⟩
  exact ⟨z,g.rev e,h,fun {w} hw ↦ t w hw⟩

lemma closing {α : Type} [Finite α] (f : α → α) (hf : Function.Injective f) (a : α) :
    ∃ n : ℕ, f^[n+1] a = a ∧
      ∀ i j : ℕ, i ≤ n → j ≤ n → f^[i] a = f^[j] a → i = j := by
  classical
  have diff (i j : ℕ) (h : i < j) (e : f^[i] a = f^[j] a) : f^[j-i-1+1] a = a := by
    apply hf.iterate i
    rw [← Function.iterate_add_apply,show i+(j-i-1+1)=j by omega,e]
  have ex : ∃ n : ℕ, f^[n+1] a = a := by
    by_contra! neg
    have h : Function.Injective (fun i : ℕ ↦ f^[i] a) := by
      intro i j h
      rcases lt_trichotomy i j with l|l|l
      · exact False.elim (neg _ (diff i j l h))
      · exact l
      · exact False.elim (neg _ (diff j i l h.symm))
    have : Finite ℕ := Finite.of_injective _ h
    exact not_finite ℕ
  refine ⟨Nat.find ex,Nat.find_spec ex,?_⟩
  intro i j hi hj h
  rcases lt_trichotomy i j with l|l|l
  · have := Nat.find_min' ex (diff i j l h); omega
  · exact l
  · have := Nat.find_min' ex (diff j i l h.symm); omega

lemma exists_walk (h : g.P.Nonempty) : Nonempty (Walk g) := by
  classical
  obtain ⟨o,ho,hm⟩ := exists_min_image g.P (fun p ↦ toLex p) h
  obtain ⟨b,hb,low⟩ := exists_min_image (g.N o) (dir o) (card_pos.mp (by have := g.rich ho; omega))
  let D := (g.P ×ˢ g.P).filter (fun p ↦ p.2 ∈ g.N p.1)
  have mem (p : Pt × Pt) : p ∈ D ↔ p.2 ∈ g.N p.1 :=
    ⟨fun a ↦ (mem_filter.mp a).2,
      fun a ↦ mem_filter.mpr ⟨mem_product.mpr ⟨g.sub (g.rev a),g.sub a⟩,a⟩⟩
  have ex (p : D) : ∃ t : D, t.val.1 = p.val.2 ∧ Next g p.val.2 p.val.1 t.val.2 := by
    obtain ⟨z,hz⟩ := Net.next ((mem _).mp p.property)
    exact ⟨⟨(p.val.2,z),(mem _).mpr hz.right⟩,rfl,hz⟩
  choose f hf hstep using ex
  have fi : Function.Injective f := by
    intro i j he
    have eq := (hf i).symm.trans ((congrArg (fun t : D ↦ t.val.1) he).trans (hf j))
    have a := hstep i
    rw [eq,he] at a
    exact Subtype.ext (Prod.ext (a.prev (hstep j)) eq)
  let d : D := ⟨(o,b),(mem _).mpr hb⟩
  obtain ⟨n,hn,dist⟩ := closing f fi d
  let x (i : ℕ) := (f^[i] d).val.1
  have snd (i : ℕ) : x (i+1) = (f^[i] d).val.2 := by
    unfold x; rw [Function.iterate_succ_apply',hf]
  have x1 : x 1 = b := snd 0
  refine ⟨⟨n,x,?_,?_,?_,?_,?_,?_⟩⟩
  · exact congrArg (fun t : D ↦ t.val.1) hn
  · rw [snd (n+1),hn,x1]
  · intro i _
    rw [snd (i+1),snd i,Function.iterate_succ_apply']
    exact hstep _
  · intro i j hi hj a e
    rw [snd,snd] at e
    exact dist i j hi hj (Subtype.ext (Prod.ext a e))
  · intro y hy
    rw [x1]; exact low y hy
  · intro y hy
    change -3 < dir o y ∧ dir o y ≤ 3
    have r : o.1 < y.1 ∨ o.1 = y.1 ∧ o.2 ≤ y.2 := Prod.Lex.le_iff.mp (hm y hy)
    unfold dir
    rw [lt_div_iff₀ up,div_le_iff₀ up,show -3*unitA = -(π/2) by unfold unitA; ring,
      show 3*unitA = π/2 by unfold unitA; ring]
    refine ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr ?_,Complex.arg_le_pi_div_two_iff.mpr
      (Or.inl (sub_nonneg.mpr (by grind : o.1 ≤ y.1)))⟩
    rcases r with r|r
    · exact Or.inl (sub_pos.mpr r)
    exact Or.inr (sub_nonneg.mpr r.2)

end ClosePacking
end

/- For each later dart, telescope the two signed incidences of each earlier visit.
The potential accumulates viewing angles and the turns at the observer. -/
open Real Finset
noncomputable section
namespace ClosePacking
variable {g : Net} {p q a b z : Pt}

lemma inc_out (u : Next g z a b) (t : q ∈ g.N z) (n : q ≠ b) :
    inc z b z q - inc z a z q = -gap z a b := by
  have e := g.ne t
  by_cases h : q = a
  · subst q
    simp [inc,n,e.symm]
  simp only [inc,if_neg e.symm,if_true,if_neg n,if_neg h]
  have x := arc_add (u.strict t n)
  have y := gap_rev u.left t (Ne.symm h)
  have w := gap_rev u.right t n.symm
  unfold gap at *
  linarith

lemma inc_in (u : Next g z a b) (t : p ∈ g.N z) (n : p ≠ a) :
    inc z b p z - inc z a p z = gap z a b := by
  have e := g.ne t
  simp only [inc,if_neg e.symm,if_true]
  by_cases h : p = b
  · subst p
    have y := gap_rev u.left t n.symm
    unfold gap at *
    rw [arc_self]
    linarith
  have x := arc_add (u.strict t h)
  have y := gap_rev u.left t n.symm
  have w := gap_rev u.right t (Ne.symm h)
  unfold gap at *
  linarith

namespace Walk
variable (W : Walk g) {i j : ℕ}
def turn (i : ℕ) := gap (W.x (i+1)) (W.x i) (W.x (i+2))

lemma edge (hi : i ≤ W.n) : W.x (i+1) ∈ g.N (W.x i) := g.rev (W.step hi).left
lemma point (hi : i ≤ W.n+1) : W.x i ∈ g.P := by
  cases i with
  | zero => exact g.sub (g.rev (W.edge (Nat.zero_le _)))
  | succ i => exact g.sub (W.edge (by omega))

def charge (z : Pt) (i : ℕ) := if W.x (i+1) = z then W.turn i else 0
def signal (j i : ℕ) := inc (W.x i) (W.x (i+1)) (W.x j) (W.x (j+1))
def potential (j : ℕ) (z : Pt) := ∑ i ∈ range j,
  (view z (W.x i) (W.x (i+1)) + W.charge z i)

lemma potStep (j : ℕ) (z : Pt) :
    W.potential (j+1) z = W.potential j z + view z (W.x j) (W.x (j+1)) + W.charge z j := by
  rw [potential,sum_range_succ,potential,add_assoc]

lemma earlier (hi : i < j) (hj : j ≤ W.n) :
    W.signal j (i+1) - inc (W.x (i+1)) (W.x i) (W.x j) (W.x (j+1)) =
    W.charge (W.x (j+1)) i - W.charge (W.x j) i + if i+1 = j then 12 else 0 := by
  have h := W.step (i:=i) (by omega)
  have n := g.ne (W.edge hj)
  unfold signal charge turn
  by_cases e : i+1 = j
  · subst j
    have u := gap_rev h.left h.right h.diff
    simp [inc,n,n.symm,h.diff.symm]
    linarith
  rw [if_neg e,add_zero]
  by_cases a : W.x (i+1) = W.x j
  · have l : W.x (j+1) ≠ W.x (i+2) := fun f ↦ e
      (W.distinct (i:=i+1) (by omega) hj a f.symm)
    rw [if_pos a,if_neg (by rw [a]; exact n),zero_sub]
    rw [a] at h ⊢
    exact inc_out h (W.edge hj) l
  by_cases b : W.x (i+1) = W.x (j+1)
  · have l : W.x j ≠ W.x i := fun f ↦ hi.ne (W.distinct (hi.le.trans hj) hj f.symm b)
    rw [if_pos b,if_neg a,sub_zero]
    rw [b] at h ⊢
    exact inc_in h (g.rev (W.edge hj)) l
  simp [inc,a,b,Ne.symm a,Ne.symm b]

lemma balance (hj : j ≤ W.n) (h0 : 0 < j) :
    W.potential j (W.x j) - W.potential j (W.x (j+1)) =
    W.signal j 0 + view (W.x 0) (W.x j) (W.x (j+1)) + 6 := by
  have aux (i : ℕ) (hi : i ∈ range j) :
      (view (W.x j) (W.x i) (W.x (i+1)) + W.charge (W.x j) i) -
      (view (W.x (j+1)) (W.x i) (W.x (i+1)) + W.charge (W.x (j+1)) i) =
      -(W.signal j (i+1)-W.signal j i) -
      (view (W.x (i+1)) (W.x j) (W.x (j+1)) - view (W.x i) (W.x j) (W.x (j+1))) +
      if i+1=j then 12 else 0 := by
    have l := mem_range.mp hi
    have h := interaction (W.edge hj) (W.edge (i:=i) (by omega)) (fun a b ↦
      l.ne (W.distinct (by omega) hj a.symm b.symm))
    have r := W.earlier l hj
    unfold pair at h
    unfold signal at *
    linarith only [h,r]
  have eq : (∑ i ∈ range j, if i+1=j then (12 : ℝ) else 0) = 12 := by
    cases j with
    | zero => omega
    | succ m => simp
  have iden : W.signal j j = 6 := by simp [signal,inc,(g.ne (W.edge hj)).symm]
  unfold potential
  rw [← sum_sub_distrib,sum_congr rfl aux,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,
    sum_range_sub,sum_range_sub (fun i ↦ view (W.x i) (W.x j) (W.x (j+1))),eq,iden,view_left]
  ring

end Walk
end ClosePacking
end

/- At the supporting vertex the lifts fit in a half-open semicircle. Exactly one visit wraps.
The root potential ends at 12, and balance converts this into the total turn. -/
open Real Finset
noncomputable section
namespace ClosePacking.Walk
variable {g : Net} (W : Walk g) {i j : ℕ} {p q : Pt}

def bearing (p : Pt) := dir (W.x 0) p
def height (i : ℕ) := if W.x i = W.x 0 then W.bearing (W.x (i+1)) else W.bearing (W.x i)
def adj (p : Pt) := if p = W.x 0 then 0 else W.bearing p - W.bearing (W.x 1) - 6

lemma rangeB (p : Pt) (h : p ∈ g.P) : -3 < W.bearing p ∧ W.bearing p ≤ 3 :=
  W.supp h

lemma measured (e : q ∈ g.N p) (a : p ≠ W.x 0) (b : q ≠ W.x 0) :
    view (W.x 0) p q = W.bearing q - W.bearing p := by
  have v := abs_lt.mp (viewB e (W.point (Nat.zero_le _)))
  have u := W.rangeB _ (g.sub e)
  have w := W.rangeB _ (g.sub (g.rev e))
  exact unique ((rot_view a.symm b.symm).trans (map_sub rot _ _).symm) (by linarith) (by linarith)

lemma around (h : p ∈ g.N (W.x 0)) :
    gap (W.x 0) p (W.x 1) = W.bearing (W.x 1) - W.bearing p + 12 := by
  have v := W.rangeB _ (g.sub h)
  have u := W.rangeB _ (W.point (i:=1) (by omega))
  have f : W.bearing (W.x 1) ≤ W.bearing p := W.low h
  apply arc_eq
  · rw [map_add,rot12,add_zero,map_sub]; rfl
  · linarith
  linarith

lemma other (h : Next g (W.x 0) p q) (n : q ≠ W.x 1) :
    gap (W.x 0) p q = W.bearing q - W.bearing p := by
  have a := h.strict (W.edge (Nat.zero_le _)) n.symm
  rw [W.around h.left] at a
  have t : W.bearing (W.x 1) ≤ W.bearing q := W.low h.right
  have v := W.rangeB _ (g.sub h.left)
  have w := W.rangeB _ (g.sub h.right)
  have b : 0 < gap (W.x 0) p q := (arcB _ _).1
  apply unique _ (by linarith) (by linarith)
  rw [map_sub]; exact rotArc _ _

lemma endpoint (hi : i ≤ W.n) :
    view (W.x 0) (W.x i) (W.x (i+1)) + W.charge (W.x 0) i =
      W.height (i+1) - W.height i + if i = W.n then 12 else 0 := by
  have e := W.edge hi
  have f := W.step hi
  have n := g.ne e
  unfold height charge turn
  by_cases b : W.x (i+1) = W.x 0
  · have a : W.x i ≠ W.x 0 := by rw [b] at n; exact n
    rw [if_neg a,if_pos b,if_pos b,b,view_right]
    rw [b] at f
    by_cases z : i = W.n
    · subst i
      rw [if_pos rfl,W.again,W.around f.left]; ring
    have u : W.x (i+2) ≠ W.x 1 := fun l ↦ by
      have := W.distinct (i:=i+1) (j:=0) (by omega) (by omega) b l
      omega
    rw [if_neg z,W.other f u]; ring
  have r : i ≠ W.n := fun l ↦ b (l ▸ W.loop)
  rw [if_neg b,if_neg b,if_neg r]
  by_cases a : W.x i = W.x 0
  · rw [if_pos a,a,view_left]; ring
  rw [if_neg a,W.measured e a b]

lemma pot_root : W.potential (W.n+1) (W.x 0) = 12 := by
  unfold potential
  rw [sum_congr rfl (fun i hi ↦ W.endpoint (Nat.le_of_lt_succ (mem_range.mp hi))),
    sum_add_distrib,sum_range_sub]
  have h : W.height (W.n+1) = W.height 0 := by
    simp [height,W.loop,W.again]
  simp [h]

lemma initial (hj : j ≤ W.n) (h0 : 0 < j) :
    W.signal j 0 + view (W.x 0) (W.x j) (W.x (j+1)) =
      W.adj (W.x (j+1)) - W.adj (W.x j) := by
  have e := W.edge hj
  have n := g.ne e
  unfold signal inc adj
  by_cases a : W.x j = W.x 0
  · rw [a] at e n ⊢
    have f : W.x (j+1) ≠ W.x 1 := fun t ↦ h0.ne'
      (W.distinct hj (Nat.zero_le _) a t)
    simp only [if_true,if_neg n.symm,if_neg f,view_left,W.around e]
    ring
  by_cases b : W.x (j+1) = W.x 0
  · rw [b] at e ⊢
    simp only [if_true,if_neg a,view_right,W.around (g.rev e)]
    ring
  simp [a,b,W.measured e a b]

lemma cum (j : ℕ) (hj : j ≤ W.n+1) : W.potential j (W.x j) + W.adj (W.x j) =
    (∑ i ∈ range j, W.turn i) - 6*j := by
  induction j with
  | zero => simp [potential,adj]
  | succ j ih =>
    have jn : j ≤ W.n := by omega
    rw [W.potStep,view_right,charge,if_pos rfl,sum_range_succ,Nat.cast_succ]
    by_cases h : j = 0
    · subst j
      have n := g.ne (W.edge jn)
      simp [adj,potential,n.symm]
      ring
    have l : 0 < j := by omega
    linarith only [W.balance jn l,W.initial jn l,ih (by omega)]

lemma turning : (∑ i ∈ range (W.n+1), W.turn i) = 6*(W.n+1 : ℝ)+12 := by
  have t := W.cum (W.n+1) le_rfl
  rw [W.loop,W.pot_root,adj,if_pos rfl,Nat.cast_succ] at t
  linarith

end ClosePacking.Walk
end

/- An elementary packing inequality for open intervals on the circle.
Apart quantifies over all lifts, so an arc can meet both ends of the angular cut. -/
open Real Finset
noncomputable section
namespace ClosePacking

structure Span where
  l : ℝ
  r : ℝ
namespace Span
def len (s : Span) := s.r - s.l
def Apart (s t : Span) := 0 < s.len → 0 < t.len → ∀ d, rot d = 0 → s.r ≤ t.l+d ∨ t.r+d ≤ s.l
lemma Apart.symm {s t : Span} (h : Apart s t) : Apart t s := by
  intro u v d a
  rcases h v u (-d) (by rw [map_neg,a,neg_zero]) with b|b
  · right; linarith
  left; linarith

variable {α : Type} {S : Finset α} {f : α → Span}

lemma line (l r : ℝ) (h : l ≤ r)
    (mem : ∀ i ∈ S, l ≤ (f i).l ∧ (f i).l < (f i).r ∧ (f i).r ≤ r)
    (d : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (f i).r ≤ (f j).l ∨ (f j).r ≤ (f i).l) :
    ∑ i ∈ S, (f i).len ≤ r-l := by
  classical
  induction S using Finset.strongInductionOn generalizing r with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with e|n
    · subst S; simpa using h
    obtain ⟨j,hj,m⟩ := exists_max_image S (fun i ↦ (f i).l) n
    have t := mem j hj
    have b (i : α) (hi : i ∈ S.erase j) := (mem_erase.mp hi).2
    have u := ih (S.erase j) (erase_ssubset hj) (f j).l t.1 (by
      intro i hi
      have w := mem i (b i hi)
      exact ⟨w.1,w.2.1,(d i (b i hi) j hj (mem_erase.mp hi).1).resolve_right
        (not_le.mpr ((m i (b i hi)).trans_lt t.2.1))⟩)
      (fun i hi k hk ↦ d i (b i hi) k (b k hk))
    rw [← add_sum_erase _ _ hj]
    unfold len at *
    linarith

lemma packed (h : ∀ i ∈ S, (f i).len ≤ 12)
    (d : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Apart (f i) (f j)) :
    ∑ i ∈ S, (f i).len ≤ 12 := by
  classical
  let T := S.filter (fun i ↦ 0 < (f i).len)
  have sub : T ⊆ S := filter_subset _ _
  have le : ∑ i ∈ S, (f i).len ≤ ∑ i ∈ T, (f i).len := by
    unfold T
    rw [sum_filter]
    exact sum_le_sum fun i _ ↦ by split <;> linarith
  refine le.trans ?_
  rcases T.eq_empty_or_nonempty with e|⟨a,ha⟩
  · rw [e,sum_empty]; norm_num
  let b := (f a).l
  let k (i : α) := b+12-arc (f i).l b-(f i).l
  let F (i : α) : Span := ⟨(f i).l+k i,(f i).r+k i⟩
  have shift (i : α) : rot (k i) = 0 := by
    unfold k; rw [map_sub,map_sub,map_add,rot12,rotArc]; abel
  have spec (i : α) (hi : i ∈ T) : b ≤ (F i).l ∧ (F i).l < (F i).r ∧ (F i).r ≤ b+12 := by
    have p := (mem_filter.mp hi).2
    have v := arcB (f i).l b
    unfold len at p
    simp only [F]
    refine ⟨by unfold k; linarith,by linarith,?_⟩
    by_cases n : i = a
    · subst i
      have u := h a (sub ha)
      unfold len at u
      simp only [k,b,arc_self]; linarith
    have w := (mem_filter.mp ha).2
    unfold len at w
    rcases d i (sub hi) a (sub ha) n p w (12-k i) (by rw [map_sub,shift,rot12,sub_self]) with z|z
    · unfold b; linarith
    · unfold k at z; unfold b at *; linarith
  have ds (i : α) (hi : i ∈ T) (j : α) (hj : j ∈ T) (n : i ≠ j) :
      (F i).r ≤ (F j).l ∨ (F j).r ≤ (F i).l := by
    simp only [F]
    rcases d i (sub hi) j (sub hj) n (mem_filter.mp hi).2 (mem_filter.mp hj).2 (k j-k i) (by rw [map_sub,shift,shift,sub_self]) with t|t
    · left; linarith
    right; linarith
  have e : ∀ i, (f i).len = (F i).len := fun i ↦ by simp [len,F]
  rw [sum_congr rfl (fun i _ ↦ e i)]
  exact (line b (b+12) (by linarith) spec ds).trans_eq (by ring)

end Span

def Sep (x y r : ℝ) := ∀ t, rot t = rot y - rot x → r ≤ |t|
def disk (x r : ℝ) : Span := ⟨x-r,x+r⟩

lemma Sep.apart {x y r : ℝ} (h : Sep x y (2*r)) : (disk x r).Apart (disk y r) := by
  intro _ _ d hd
  have t := h (y+d-x) (by rw [map_sub,map_add,hd,add_zero])
  simp only [disk]
  rcases le_abs.mp t with l|l
  · left; linarith
  right; linarith

lemma occupied {α : Type} (S : Finset α) (f : α → ℝ) (r : ℝ) (hr : 2*r ≤ 12)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Sep (f i) (f j) (2*r)) :
    S.card * (2*r) ≤ (12 : ℝ) := by
  have e := Span.packed (S:=S) (f:=fun i ↦ disk (f i) r)
    (by intros; simp only [Span.len,disk]; linarith) (fun i hi j hj n ↦ (sep i hi j hj n).apart)
  simpa [Span.len,disk,show ∀ a : ℝ, a+r-(a-r)=2*r by intro a; ring] using e

end ClosePacking
end

/- Group visits by vertex. The trimmed gaps and occupied arcs share a budget of 12. -/
open Real Finset
noncomputable section
namespace ClosePacking

variable {g : Net} {p q a b : Pt}
lemma Next.outside (h : Next g p a b) (hq : q ∈ g.N p) (t : ℝ)
    (ht : rot t = rot (dir p q) - rot (dir p a)) :
    t ≤ 0 ∨ gap p a b ≤ t := by
  by_cases l : t ≤ 0
  · exact Or.inl l
  right
  refine (h.best hq).trans ?_
  by_cases u : t ≤ 12
  · exact (arc_eq ht (lt_of_not_ge l) u).le
  exact (arcB _ _).2.trans (le_of_not_ge u)

namespace Walk
variable (W : Walk g) {i j : ℕ}
def times := range (W.n+1)
def R := W.times.image (fun i ↦ W.x (i+1))
def slots (p : Pt) := W.times.filter (fun i ↦ W.x (i+1) = p)

@[simp] lemma time : i ∈ W.times ↔ i ≤ W.n := by simp [times]
@[simp] lemma slot : i ∈ W.slots p ↔ i ≤ W.n ∧ W.x (i+1) = p := by simp [slots]
lemma exists_slot (hp : p ∈ W.R) : ∃ i, i ≤ W.n ∧ W.x (i+1) = p := by
  simpa only [R,mem_image,time] using hp

lemma here (hi : i ≤ W.n) : W.x (i+1) ∈ W.R := mem_image.mpr ⟨i,W.time.mpr hi,rfl⟩
lemma first : W.x 0 ∈ W.R := W.loop ▸ W.here (i:=W.n) le_rfl
lemma prev (hi : i ≤ W.n) : W.x i ∈ W.R := by
  cases i with
  | zero => exact W.first
  | succ i => exact W.here (by omega)
lemma post (hi : i ≤ W.n) : W.x (i+2) ∈ W.R := by
  rcases hi.eq_or_lt with h|h
  · subst i; rw [W.again]; exact W.here (i:=0) (by omega)
  exact W.here (i:=i+1) h
lemma sub : W.R ⊆ g.P := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := W.exists_slot hp
  exact W.point (by omega)

lemma localNext (h : i ∈ W.slots p) : Next g p (W.x i) (W.x (i+2)) := by
  obtain ⟨hi,rfl⟩ := W.slot.mp h; exact W.step hi

def middleArc (p : Pt) (trim : Pt → ℝ) (i : ℕ) : Span :=
  ⟨dir p (W.x i)+trim (W.x i),dir p (W.x i)+W.turn i-trim (W.x (i+2))⟩

lemma separate {trim : Pt → ℝ} (nn : ∀ u, 0 ≤ trim u)
    (a : i ∈ W.slots p) (b : j ∈ W.slots p) (n : i ≠ j) :
    (W.middleArc p trim i).Apart (W.middleArc p trim j) := by
  intro _ _ d hd
  have ea := W.slot.mp a
  have eb := W.slot.mp b
  let t := dir p (W.x j)+d-dir p (W.x i)
  have r : rot t = rot (dir p (W.x j))-rot (dir p (W.x i)) := by
    unfold t; rw [map_sub,map_add,hd,add_zero]
  have h := (W.localNext a).outside (W.localNext b).left t r
  have k := (W.localNext b).outside (W.localNext a).left (-t) (by rw [map_neg,r]; abel)
  have u : t ≠ 0 := by
    intro e
    rw [e,map_zero] at r
    have eq := g.inj (W.localNext b).left (W.localNext a).left (sub_eq_zero.mp r.symm)
    exact n (W.distinct ea.1 eb.1 eq.symm (ea.2.trans eb.2.symm))
  simp only [middleArc,turn,ea.2,eb.2]
  rcases lt_or_gt_of_ne u with l|l
  · have := k.resolve_left (by linarith)
    unfold t at *
    right; linarith [nn (W.x (j+2)),nn (W.x i)]
  have := h.resolve_left (by linarith)
  unfold t at *
  left; linarith [nn (W.x (i+2)),nn (W.x j)]

def safe (g : Net) (p : Pt) (trim : Pt → ℝ) (S : Points) (r : ℝ) :=
  ∀ a b, Next g p a b → trim a + trim b < gap p a b → ∀ q ∈ S, ∀ t, rot t = rot (dir p q) - rot (dir p a) →
    t+r ≤ trim a ∨ gap p a b - trim b ≤ t-r

lemma budget (p : Pt) (trim : Pt → ℝ) (nn : ∀ u, 0 ≤ trim u)
    (S : Points) (r : ℝ) (hr : 2*r ≤ 12)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Sep (dir p i) (dir p j) (2*r))
    (ok : safe g p trim S r) :
    (∑ i ∈ W.slots p, W.turn i) + S.card*(2*r) ≤
      12 + ∑ i ∈ W.slots p, (trim (W.x i)+trim (W.x (i+2))) := by
  let f : ℕ ⊕ Pt → Span := Sum.elim (W.middleArc p trim) (fun q ↦ disk (dir p q) r)
  have between (i : ℕ) (hi : i ∈ W.slots p) (q : Pt) (hq : q ∈ S) :
      (f (.inl i)).Apart (f (.inr q)) := by
    intro pos _ d hd
    have m := (W.slot.mp hi).2
    simp only [f,Sum.elim_inl,Span.len,middleArc,turn,m] at pos
    have k := ok _ _ (W.localNext hi) (by linarith) q hq (dir p q+d-dir p (W.x i))
      (by rw [map_sub,map_add,hd,add_zero])
    simp only [f,Sum.elim_inl,Sum.elim_inr,middleArc,disk,turn,m]
    rcases k with h|h
    · right; linarith
    left; linarith
  have t := Span.packed (S:=(W.slots p).disjSum S) (f:=f) (by
    rintro (i|q) _
    · simp only [f,Sum.elim_inl,Span.len,middleArc,turn,gap]
      linarith [(arcB (dir (W.x (i+1)) (W.x i)) (dir (W.x (i+1)) (W.x (i+2)))).2,
        nn (W.x i),nn (W.x (i+2))]
    simp only [f,Sum.elim_inr,Span.len,disk]; linarith)
    (by
      rintro (i|i) hi (j|j) hj n <;> simp only [inl_mem_disjSum,inr_mem_disjSum] at hi hj
      · exact W.separate nn hi hj (fun e ↦ n (congrArg Sum.inl e))
      · exact between i hi j hj
      · exact (between j hj i hi).symm
      exact (sep i hi j hj (fun e ↦ n (congrArg Sum.inr e))).apart)
  have e (i : ℕ) : (f (.inl i)).len = W.turn i - (trim (W.x i)+trim (W.x (i+2))) := by
    simp only [f,Sum.elim_inl,Span.len,middleArc]; ring
  have v (q : Pt) : (f (.inr q)).len = 2*r := by
    simp only [f,Sum.elim_inr,Span.len,disk]; ring
  rw [sum_disjSum] at t
  simp only [e,v,sum_sub_distrib,sum_const,nsmul_eq_mul] at t
  linarith

end Walk
end ClosePacking
end

/- Cosine estimates for unit edges, crossing contacts and the longer marked edges. -/
open Real Finset
noncomputable section
namespace ClosePacking
variable {p q r s : Pt}

lemma apart_of_ne {x y : Pt} (h : 0 < ds x y) : x ≠ y := by
  rintro rfl; simp at h

lemma ge_cos {k : ℝ} (l : 0 ≤ k) (u : k ≤ 6) (a : p ≠ q) (b : p ≠ r)
    (h : Real.cos (|angle p q r| * unitA) ≤ Real.cos (k*unitA)) :
    Sep (dir p q) (dir p r) k := by
  have v : k ≤ |angle p q r| := by
    by_contra! e
    have h₁ : |angle p q r| * unitA ∈ Set.Icc (0:ℝ) π :=
      ⟨mul_nonneg (abs_nonneg _) up.le,by unfold unitA; nlinarith [pi_pos,angleB p q r]⟩
    have h₂ : k * unitA ∈ Set.Icc (0:ℝ) π :=
      ⟨mul_nonneg l up.le,by unfold unitA; nlinarith [pi_pos]⟩
    exact (Real.strictAntiOn_cos h₁ h₂ (mul_lt_mul_of_pos_right e up)).not_ge h
  intro t ht
  by_contra! n
  have d := abs_lt.mp n
  have w := abs_le.mp (angleB p q r)
  have eq := unique (ht.trans (rot_angle a b).symm) (by linarith) (by linarith)
  exact n.not_ge (eq ▸ v)

lemma cross_len (h : ds p q = 1/3) : ‖ray p q‖ = √3/3 := by
  nlinarith [norm_nonneg (ray p q),ray_sq p q,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),
    Real.sqrt_nonneg 3]

lemma unit_len (h : ds p q = 1) : ‖ray p q‖ = 1 := by
  nlinarith [norm_nonneg (ray p q),ray_sq p q]

lemma sep_cross (a : ds p q = 1/3) (b : ds p r = 1/3) (h : 1 ≤ ds q r) :
    Sep (dir p q) (dir p r) (2*2) := by
  have i := apart_of_ne (show 0 < ds p q by linarith)
  have j := apart_of_ne (show 0 < ds p r by linarith)
  apply ge_cos (by norm_num) (by norm_num) i j
  have c := cosine i j
  have m : 2*‖ray p q‖*‖ray p r‖ = 2/3 := by
    rw [cross_len a,cross_len b]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  rw [m] at c
  rw [show 2*2*unitA = π-π/3 by unfold unitA; ring,Real.cos_pi_sub,Real.cos_pi_div_three]
  linarith

lemma sep_unit (a : ds p q = 1) (b : ds p r = 1) (h : 1 ≤ ds q r) :
    Sep (dir p q) (dir p r) (2*1) := by
  have i := apart_of_ne (show 0 < ds p q by linarith)
  have j := apart_of_ne (show 0 < ds p r by linarith)
  apply ge_cos (by norm_num) (by norm_num) i j
  have c := cosine i j
  rw [unit_len a,unit_len b] at c
  rw [show 2*1*unitA = π/3 by unfold unitA; ring,Real.cos_pi_div_three]
  linarith

lemma sep_center (a : ds p q = 1) (b : ds p r = 1/3) (h : 1/3 ≤ ds q r) :
    Sep (dir p q) (dir p r) 1 := by
  have i := apart_of_ne (show 0 < ds p q by linarith)
  have j := apart_of_ne (show 0 < ds p r by linarith)
  apply ge_cos (by norm_num) (by norm_num) i j
  have c := cosine i j
  rw [unit_len a,cross_len b] at c
  rw [one_mul,unitA,Real.cos_pi_div_six]
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt 3 by positivity)
  unfold unitA at c
  linarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

lemma near_center (a : 1 ≤ ds p q) (b : ds p r = 1/3) (h : ds q r = 1/3) :
    |angle p r q| ≤ 1 := by
  have i := apart_of_ne (show 0 < ds p q by linarith)
  have j := apart_of_ne (show 0 < ds p r by linarith)
  have c := cosine j i
  rw [ds_comm r q,cross_len b] at c
  have l : 1 ≤ ‖ray p q‖ := by nlinarith [norm_nonneg (ray p q),ray_sq p q]
  have v : Real.cos unitA ≤ Real.cos (|angle p r q| * unitA) := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(√3/3)*‖ray p q‖ by positivity)
    rw [c, show Real.cos unitA = √3/2 from Real.cos_pi_div_six]
    have e : 2*(√3/3)*‖ray p q‖*(√3/2) = ‖ray p q‖ := by
      linear_combination ‖ray p q‖ / 3 * Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    rw [e]; nlinarith [ray_sq p q]
  by_contra! e
  have hu : unitA ∈ Set.Icc (0:ℝ) π := ⟨up.le,by unfold unitA; linarith [pi_pos]⟩
  have hv : |angle p r q| * unitA ∈ Set.Icc (0:ℝ) π :=
    ⟨mul_nonneg (abs_nonneg _) up.le,by unfold unitA; nlinarith [pi_pos,angleB p r q]⟩
  exact (Real.strictAntiOn_cos hu hv (by simpa using mul_lt_mul_of_pos_right e up)).not_ge v

lemma sep_long_aux {x : ℝ} (h : 1 ≤ x^2) (k : x^2 ≤ 4/3) (p : 0 ≤ x) :
    1 ≤ x ∧ x ≤ 7/6 := by constructor <;> nlinarith

lemma sep_long (a : 1 ≤ ds p q) (b : 1 ≤ ds p r) (u : ds p q ≤ 4/3)
    (v : ds p r ≤ 4/3) (h : 1 ≤ ds q r) : Sep (dir p q) (dir p r) 1 := by
  have i := apart_of_ne (show 0 < ds p q by linarith)
  have j := apart_of_ne (show 0 < ds p r by linarith)
  apply ge_cos (by norm_num) (by norm_num) i j
  have c := cosine i j
  rw [one_mul]
  have sq : 3/4 ≤ Real.cos unitA := by
    rw [unitA,Real.cos_pi_div_six]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num),Real.sqrt_nonneg 3]
  refine le_trans ?_ sq
  have e := ray_sq p q
  have f := ray_sq p r
  have m := sep_long_aux (e.symm ▸ a) (e.symm ▸ u) (norm_nonneg (ray p q))
  have n := sep_long_aux (f.symm ▸ b) (f.symm ▸ v) (norm_nonneg (ray p r))
  apply le_of_mul_le_mul_left _ (show 0 < 2*‖ray p q‖*‖ray p r‖ by have := m.1; have := n.1; positivity)
  rw [c]
  nlinarith [mul_le_mul m.2 n.2 (norm_nonneg _) (by norm_num),
    mul_nonneg (show 0 ≤ 1/6+‖ray p q‖-‖ray p r‖ by linarith)
      (show 0 ≤ 1/6+‖ray p r‖-‖ray p q‖ by linarith)]

end ClosePacking
end

/- Contact counts and their changes on deleting a subset of the first layer. -/
open Real Finset
noncomputable section
namespace ClosePacking

abbrev sz {α : Type} (A : Finset α) : ℤ := A.card
def nbr (P : Points) (r : ℝ) (p : Pt) := P.filter (fun q ↦ ds p q = r)
def N (P : Points) := nbr P (1/3)
def U (P : Points) := nbr P 1
def deg (P : Points) (p : Pt) := sz (N P p)
def unitDeg (P : Points) (p : Pt) := sz (U P p)
def cross (P Q : Points) := ∑ p ∈ P, deg Q p
def twice (P : Points) := ∑ p ∈ P, unitDeg P p
def D (P : Points) := 3*sz P - twice P/2
def full (P Q : Points) := Q.filter (fun q ↦ deg P q = 3)
def active (P Q : Points) := Q.filter (fun q ↦ 2 ≤ deg P q)
def T (P Q : Points) := sz P - sz (full P Q)
def C (P Q : Points) := 2*sz P - ∑ q ∈ Q, max 0 (deg P q - 1)
def SepSet (P : Points) := ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 1 ≤ ds p q
structure Layers (P Q : Points) : Prop where
  L : SepSet P
  R : SepSet Q
  B : ∀ p ∈ P, ∀ q ∈ Q, 1/3 ≤ ds p q

variable {P Q R S : Points} {p q s : Pt}
lemma Layers.flip (h : Layers P Q) : Layers Q P :=
  ⟨h.R,h.L,fun x a y b ↦ by rw [ds_comm]; exact h.B _ b _ a⟩

lemma Layers.sub (h : Layers P Q) (a : R ⊆ P) (b : S ⊆ Q) : Layers R S :=
  ⟨fun _ i _ j ↦ h.L _ (a i) _ (a j),fun _ i _ j ↦ h.R _ (b i) _ (b j),
   fun _ i _ j ↦ h.B _ (a i) _ (b j)⟩

@[simp] lemma memN : q ∈ N P p ↔ q ∈ P ∧ ds p q = 1/3 := mem_filter
@[simp] lemma memU : q ∈ U P p ↔ q ∈ P ∧ ds p q = 1 := mem_filter
lemma Nsub : N P p ⊆ P := filter_subset _ _
lemma Usub : U P p ⊆ P := filter_subset _ _

lemma N_sep (h : SepSet P) (p : Pt) :
    ∀ i ∈ N P p, ∀ j ∈ N P p, i ≠ j → Sep (dir p i) (dir p j) (2*2) :=
  fun _ a _ b n ↦ sep_cross (memN.mp a).2 (memN.mp b).2 (h _ (Nsub a) _ (Nsub b) n)

lemma U_sep (h : SepSet P) (p : Pt) :
    ∀ i ∈ U P p, ∀ j ∈ U P p, i ≠ j → Sep (dir p i) (dir p j) (2*1) :=
  fun _ a _ b n ↦ sep_unit (memU.mp a).2 (memU.mp b).2 (h _ (Usub a) _ (Usub b) n)

lemma deg_le (h : SepSet P) (p : Pt) : deg P p ≤ 3 := by
  have t := occupied _ _ _ (by norm_num) (N_sep h p)
  have k : ((N P p).card : ℝ) ≤ 3 := by linarith
  unfold deg sz; exact_mod_cast k

lemma unit_le (h : SepSet P) (p : Pt) : unitDeg P p ≤ 6 := by
  have t := occupied _ _ _ (by norm_num) (U_sep h p)
  have k : ((U P p).card : ℝ) ≤ 6 := by linarith
  unfold unitDeg sz; exact_mod_cast k

lemma cardinal {α : Type} (s : Finset α) (f : α → Prop) [DecidablePred f] :
    sz (s.filter f) = ∑ x ∈ s, if f x then (1:ℤ) else 0 := by
  rw [← sum_filter]; simp [sz]

lemma split_nbr (h : R ⊆ P) (p : Pt) (r : ℝ) :
    sz (nbr (P \ R) r p) + sz (nbr R r p) = sz (nbr P r p) := by
  have e : nbr (P \ R) r p = nbr P r p \ nbr R r p := by
    ext; simp [nbr]; tauto
  rw [e]
  have t : nbr R r p ⊆ nbr P r p := filter_subset_filter _ h
  exact_mod_cast card_sdiff_add_card_eq_card t

lemma split_deg (h : R ⊆ P) (q : Pt) : deg (P \ R) q + deg R q = deg P q :=
  split_nbr h q _
lemma split_unit (h : R ⊆ P) (q : Pt) :
    unitDeg (P \ R) q + unitDeg R q = unitDeg P q := split_nbr h q _

lemma commute (P Q : Points) (r : ℝ) : ∑ p ∈ P, sz (nbr Q r p) = ∑ q ∈ Q, sz (nbr P r q) := by
  simp only [nbr,cardinal]
  rw [sum_comm]
  exact sum_congr rfl fun q _ ↦ sum_congr rfl fun p _ ↦ by rw [ds_comm]

lemma flip_cross (P Q : Points) : cross P Q = cross Q P := commute _ _ _
lemma cross_le (h : SepSet Q) (P : Points) : cross P Q ≤ 3 * sz P := by
  have t := sum_le_sum (s:=P) fun p _ ↦ deg_le h p
  simpa [cross,sz,mul_comm] using t

lemma split_size {α : Type} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    sz (B \ A) + sz A = sz B := by exact_mod_cast card_sdiff_add_card_eq_card h

lemma split_twice (h : R ⊆ P) : twice P - twice (P \ R) =
    ∑ p ∈ R, (2*unitDeg P p - unitDeg R p) := by
  have a := sum_sdiff (f:=unitDeg P) h
  have b := sum_congr (s₁:=P \ R) rfl (fun p _ ↦ split_unit h p)
  have c := sum_congr (s₁:=R) rfl (fun p _ ↦ split_unit h p)
  rw [sum_add_distrib] at b c
  have e : ∑ q ∈ P \ R, unitDeg R q = ∑ q ∈ R, unitDeg (P \ R) q := commute _ _ _
  rw [sum_sub_distrib,← mul_sum]
  unfold twice
  linarith only [a,b,c,e]

lemma parity (P : Points) : 2*(twice P / 2) = twice P := by
  induction P using Finset.induction_on with
  | empty => simp [twice]
  | @insert a S ha ih =>
    have e := split_twice (singleton_subset_iff.mpr (mem_insert_self a S))
    have z : unitDeg {a} a = 0 := by simp [unitDeg,U,nbr,sz]
    rw [sdiff_singleton_eq_erase,erase_insert ha,sum_singleton,z] at e
    omega

end ClosePacking
end

/- A pair has at most one common center. A triple forms a unit triangle.
The augmented graph also includes each edge supported by a center of degree two. -/
open Real Finset
noncomputable section
namespace ClosePacking
variable {P Q R : Points} {p q r a b c s : Pt}

lemma memN' (h : a ∈ N P q) : ds a q = 1/3 := by rw [ds_comm]; exact (memN.mp h).2
lemma common_bound (u : a ∈ N P q) (v : b ∈ N P q) : ds a b ≤ 4/3 := by
  have h := memN' u
  have k := memN' v
  unfold ds at *
  nlinarith only [h,k,sq_nonneg (a.1+b.1-2*q.1),sq_nonneg (a.2+b.2-2*q.2)]

lemma common_unique (h : Layers P Q) (hq : q ∈ Q) (hr : r ∈ Q)
    (u : a ∈ N P q) (v : b ∈ N P q) (w : a ∈ N P r) (t : b ∈ N P r)
    (n : a ≠ b) : q = r := by
  by_contra e
  have j := h.L _ (Nsub u) _ (Nsub v) n
  have l := h.R _ hq _ hr e
  have d := memN' u
  have f := memN' v
  have g := memN' w
  have i := memN' t
  unfold ds at *
  linarith only [j,l,d,f,g,i,sq_nonneg (a.1+b.1-q.1-r.1),sq_nonneg (a.2+b.2-q.2-r.2)]

lemma two {α : Type} [DecidableEq α] {x y : α} {A : Finset α}
    (a : x ∈ A) (b : y ∈ A) (h : x ≠ y) : 2 ≤ sz A := by
  have t : ({x,y} : Finset α) ⊆ A := by simp [insert_subset_iff,a,b]
  have := card_le_card t
  simp [h] at this
  unfold sz; omega

lemma third {α : Type} [DecidableEq α] {A : Finset α} (c : 3 ≤ sz A)
    (x y : α) : ∃ z ∈ A, z ≠ x ∧ z ≠ y := by
  by_contra! h
  have t : A ⊆ {x,y} := by intro z hz; simp; exact or_iff_not_imp_left.mpr (h z hz)
  have e := (card_le_card t).trans (card_insert_le _ _)
  rw [card_singleton] at e; unfold sz at c; omega

lemma three {α : Type} [DecidableEq α] {x y z : α} {A : Finset α}
    (a : x ∈ A) (b : y ∈ A) (c : z ∈ A) (h : x ≠ y) (k : z ≠ x) (l : z ≠ y) :
    3 ≤ sz A := by
  have t : ({z,x,y} : Finset α) ⊆ A := by simp [insert_subset_iff,a,b,c]
  have := card_le_card t
  simp [h,k,l] at this
  unfold sz; omega

lemma triangle (h : SepSet P) (e : deg P q = 3) (u : a ∈ N P q) (v : b ∈ N P q)
    (n : a ≠ b) : ds a b = 1 := by
  obtain ⟨z,hz,ha,hb⟩ := third (A:=N P q) e.ge a b
  have x := h _ (Nsub u) _ (Nsub v) n
  have y := h _ (Nsub hz) _ (Nsub u) ha
  have w := h _ (Nsub hz) _ (Nsub v) hb
  have i := memN' u
  have j := memN' v
  have k := memN' hz
  unfold ds at *
  linarith only [x,y,w,i,j,k,sq_nonneg (a.1+b.1+z.1-3*q.1),sq_nonneg (a.2+b.2+z.2-3*q.2)]

def Mark (P Q : Points) (a b : Pt) := a ≠ b ∧
  ∃ q ∈ Q, deg P q = 2 ∧ a ∈ N P q ∧ b ∈ N P q
def netN (P Q : Points) (aug : Bool) (a : Pt) : Points := by
  classical
  exact P.filter (fun b ↦ a ∈ P ∧ (ds a b = 1 ∨ aug = true ∧ Mark P Q a b))

variable {aug : Bool}
lemma net_mem : b ∈ netN P Q aug a ↔
    b ∈ P ∧ a ∈ P ∧ (ds a b = 1 ∨ aug = true ∧ Mark P Q a b) := by
  classical
  simp [netN]

lemma net_bounds (h : SepSet P) (e : b ∈ netN P Q aug a) :
    a ≠ b ∧ 1 ≤ ds a b ∧ ds a b ≤ 4/3 := by
  obtain ⟨u,v,l|⟨_,n,q,_,_,w,t⟩⟩ := net_mem.mp e
  · exact ⟨apart_of_ne (by linarith),by linarith,by linarith⟩
  exact ⟨n,h _ v _ u n, common_bound w t⟩

lemma support (h : SepSet P) (hq : q ∈ Q) (u : a ∈ N P q) (v : b ∈ N P q)
    (n : a ≠ b) : b ∈ netN P Q true a := by
  refine net_mem.mpr ⟨Nsub v,Nsub u,?_⟩
  rcases (deg_le h q).eq_or_lt with t|t
  · exact Or.inl (triangle h t u v n)
  have s : 2 ≤ deg P q := two u v n
  exact Or.inr ⟨rfl,n,q,hq,by omega,u,v⟩

def net (h : Layers P Q) (aug : Bool)
    (hd : ∀ a ∈ P, 2 ≤ (netN P Q aug a).card) : Net where
  P := P
  N := netN P Q aug
  sub e := (net_mem.mp e).1
  rev := by
    intro x y e
    obtain ⟨i,j,t⟩ := net_mem.mp e
    refine net_mem.mpr ⟨j,i,?_⟩
    rw [ds_comm]
    rcases t with t|⟨f,n,q,hq,d,u,v⟩
    · exact Or.inl t
    exact Or.inr ⟨f,n.symm,q,hq,d,v,u⟩
  ne e := (net_bounds h.L e).1
  inj := by
    intro x y z e f t
    by_contra n
    obtain ⟨_,l,u⟩ := net_bounds h.L e
    obtain ⟨_,m,v⟩ := net_bounds h.L f
    have w := sep_long l m u v (h.L _ (net_mem.mp e).1 _ (net_mem.mp f).1 n)
      0 (by rw [map_zero,t,sub_self])
    norm_num at w
  acu := by
    intro x y z e hz i j
    apply acute i j
    linarith only [(net_bounds h.L e).2.2,h.L _ hz _ (net_mem.mp e).2.1 i,
      h.L _ hz _ (net_mem.mp e).1 j]
  rich := fun {_} ↦ hd _

end ClosePacking
end

/- Local angle estimates, retaining the two ends of one visit at each vertex. -/
open Real Finset
noncomputable section
namespace ClosePacking
variable {g : Net} {p q a b : Pt} {P Q : Points}

namespace Walk
variable (W : Walk g)

lemma fiber {α : Type} [AddCommMonoid α] (f : ℕ → α) :
    ∑ p ∈ W.R, ∑ i ∈ W.slots p, f i = ∑ i ∈ W.times, f i :=
  sum_fiberwise_of_maps_to (g:=fun i ↦ W.x (i+1)) (fun _ h ↦ W.here (W.time.mp h)) f

def len := (W.n:ℤ)+1
lemma count : ∑ p ∈ W.R, sz (W.slots p) = W.len := by
  simpa [sz,times,len] using W.fiber (fun _ ↦ (1:ℤ))
lemma few : sz W.R ≤ W.len := by
  have t := card_image_le (s:=W.times) (f:=fun i ↦ W.x (i+1))
  unfold R sz len; simp only [times,card_range] at *; omega

lemma add_up (f : Pt → ℤ) (c b : ℤ)
    (h : ∀ p ∈ W.R, (∑ i ∈ W.slots p, W.turn i) + f p ≤ (c:ℝ) + b*(W.slots p).card) :
    6*W.len+12 + ∑ p ∈ W.R, f p ≤ c*sz W.R+b*W.len := by
  have t := sum_le_sum h
  rw [sum_add_distrib,W.fiber,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at t
  have e : ∑ p ∈ W.R, ((W.slots p).card : ℝ) = (W.len : ℝ) := by
    exact_mod_cast W.count
  rw [e,show (∑ i ∈ W.times, W.turn i) = 6*(W.len:ℝ)+12 by
    simpa [len,times] using W.turning,mul_comm _ (c:ℝ)] at t
  exact_mod_cast t

lemma trim_sum {trim : Pt → ℝ} (hp : p ∈ W.R) (l k : ℝ)
    (h : ∀ i ∈ W.slots p, trim (W.x i)+trim (W.x (i+2)) ≤ l)
    (h' : ∀ i ∈ W.slots p, trim (W.x i)+trim (W.x (i+2)) ≤ k) :
    (∑ i ∈ W.slots p, (trim (W.x i)+trim (W.x (i+2)))) ≤
      l*((W.slots p).card-1) + k := by
  obtain ⟨i,hi,he⟩ := W.exists_slot hp
  have u := W.slot.mpr ⟨hi,he⟩
  have t := sum_le_sum (s:=(W.slots p).erase i) (fun j jh ↦ h j (mem_of_mem_erase jh))
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem u,Nat.cast_sub (card_pos.mpr ⟨i,u⟩),
    Nat.cast_one,mul_comm] at t
  rw [← sum_erase_add _ _ u]
  exact add_le_add t (h' i u)

lemma local_size (hp : p ∈ W.R) : 1 ≤ sz (W.slots p) := by
  obtain ⟨i,hi⟩ := W.exists_slot hp
  have t := card_pos.mpr ⟨i,W.slot.mpr hi⟩
  unfold sz; omega

lemma internal_size (hp : p ∈ W.R) : 2 ≤ sz (g.N p ∩ W.R) := by
  obtain ⟨i,hi,rfl⟩ := W.exists_slot hp
  have s := W.step hi
  exact two (mem_inter.mpr ⟨s.left,W.prev hi⟩) (mem_inter.mpr ⟨s.right,W.post hi⟩) s.diff

lemma neighbors_safe (r : ℝ) (p : Pt) :
    safe g p (fun _ ↦ r) (g.N p) r := by
  intro a b h _ q hq t ht
  rcases h.outside hq t ht with h|h
  · left; linarith
  right; linarith

end Walk

lemma rotate_gap {p a b q : Pt} {t : ℝ} (h : rot t = rot (dir p q) - rot (dir p a)) :
    rot (t-gap p a b) = rot (dir p q) - rot (dir p b) := by
  rw [map_sub,h,gap,rotArc]; abel

def trU (p a : Pt) : ℝ := if ds p a = 1 then 1 else 0
lemma trU_nn (p a : Pt) : 0 ≤ trU p a := by unfold trU; split <;> norm_num
lemma trU_le (p a : Pt) : trU p a ≤ 1 := by unfold trU; split <;> norm_num

variable {aug : Bool} {hd : ∀ a ∈ P, 2 ≤ (netN P Q aug a).card}
lemma unit_safe (h : Layers P Q) (p : Pt) (hp : p ∈ P) :
    Walk.safe (net h aug hd) p (trU p) (U P p) 1 := by
  intro a b e _ q hq t ht
  have u := (memU.mp hq).2
  have near (z : Pt) (hz : z ∈ netN P Q aug p) (x : ℝ) (l : x ≤ 0)
      (r : rot x = rot (dir p q) - rot (dir p z) ∨ rot (-x) = rot (dir p q) - rot (dir p z)) :
      x+1 ≤ trU p z := by
    unfold trU; split
    · linarith
    obtain ⟨_,d,f⟩ := net_bounds h.L hz
    have v := sep_long d u.ge f (by linarith)
      (h.L _ (net_mem.mp hz).1 _ (Usub hq) (by intro eq; subst z; contradiction))
    rcases r with r|r
    · have := v x r; rw [abs_of_nonpos l] at this; linarith
    have := v _ r; rw [abs_neg,abs_of_nonpos l] at this; linarith
  have v : q ∈ netN P Q aug p := net_mem.mpr ⟨Usub hq,hp,Or.inl u⟩
  rcases e.outside v t ht with l|l
  · exact Or.inl (near _ e.left _ l (Or.inl ht))
  right
  have z := near _ e.right (-(t-gap p a b)) (by linarith)
    (Or.inr (by rw [neg_neg]; exact rotate_gap ht))
  linarith

lemma unit_trim {i : ℕ} (h : Layers P Q) (W : Walk (net h aug hd)) (hi : i ∈ W.slots p) :
    trU p (W.x i) + trU p (W.x (i+2)) ≤ (unitDeg W.R p : ℝ) := by
  have e := W.localNext hi
  have a := W.prev (W.slot.mp hi).1
  have b := W.post (W.slot.mp hi).1
  have f (x : Pt) (hx : x ∈ W.R) (d : ds p x = 1) : 1 ≤ unitDeg W.R p := by
    have t := card_pos.mpr ⟨x,memU.mpr ⟨hx,d⟩⟩
    unfold unitDeg sz; omega
  unfold trU
  split_ifs with u v v
  · have t := two (memU.mpr ⟨a,u⟩) (memU.mpr ⟨b,v⟩) e.diff
    norm_num; unfold unitDeg sz; exact_mod_cast t
  · simpa using (show (1:ℝ) ≤ unitDeg W.R p by exact_mod_cast f _ a u)
  · simpa using (show (1:ℝ) ≤ unitDeg W.R p by exact_mod_cast f _ b v)
  · unfold unitDeg sz; simp

end ClosePacking
end

/- The walk bounds both the perimeter and its decrease on removing the visited set. -/
open Real Finset
noncomputable section
namespace ClosePacking
variable {P Q R : Points} {p q : Pt} {aug : Bool}
variable {hd : ∀ a ∈ P, 2 ≤ (netN P Q aug a).card}
variable (h : Layers P Q) (W : Walk (net h aug hd))

lemma unit_budget (hp : p ∈ W.R) :
    (∑ i ∈ W.slots p, W.turn i) + (unitDeg P p : ℝ)*2 ≤
      12 + (∑ i ∈ W.slots p, (trU p (W.x i)+trU p (W.x (i+2)))) := by
  simpa [unitDeg,sz] using W.budget p (trU p) (trU_nn p) (U P p) 1 (by norm_num)
    (U_sep h.L p) (unit_safe h p (W.sub hp))

lemma unit_cost :
    6*W.len+12 + 2*(∑ p ∈ W.R, unitDeg P p) ≤ 12*sz W.R+2*W.len := by
  rw [mul_sum]
  apply W.add_up (fun p ↦ 2*unitDeg P p) 12 2
  intro p hp
  have u := unit_budget h W hp
  have v := sum_le_sum (s:=W.slots p) (fun i _ ↦
    add_le_add (trU_le p (W.x i)) (trU_le p (W.x (i+2))))
  rw [sum_const,nsmul_eq_mul] at v
  push_cast
  linarith

lemma unit_drop : 6 + D (P \ W.R) ≤ D P := by
  have t : W.R ⊆ P := W.sub
  have r := W.add_up (fun p ↦ 2*unitDeg P p - unitDeg W.R p) 10 2 (by
    intro p hp
    have u := unit_budget h W hp
    have e := W.trim_sum (trim:=trU p) hp 2 (unitDeg W.R p)
      (fun i _ ↦ by linarith [trU_le p (W.x i),trU_le p (W.x (i+2))])
      (fun _ hi ↦ unit_trim h W hi)
    push_cast
    linarith)
  have k := split_twice t
  have e := split_size t
  have f := W.few
  have u := parity P
  have v := parity (P \ W.R)
  unfold D
  omega

lemma perimeter : W.len+3 ≤ D P := by
  have t : W.R ⊆ P := W.sub
  have v := sum_le_sum (s:=P \ W.R) (fun p _ ↦ unit_le h.L p)
  rw [sum_const,nsmul_eq_mul] at v
  have u := sum_sdiff (f:=unitDeg P) t
  have a := unit_cost h W
  have b := W.few
  have c := split_size t
  have k := parity P
  unfold D twice sz at *
  omega

lemma netU (hp : p ∈ P) : U P p ⊆ netN P Q aug p :=
  fun _ e ↦ net_mem.mpr ⟨Usub e,hp,Or.inl (memU.mp e).2⟩

lemma low_drop (hp : p ∈ P) (l : (netN P Q aug p).card ≤ 1) :
    2 + D (P \ {p}) ≤ D P := by
  have r := singleton_subset_iff.mpr hp
  have e := split_twice r
  rw [sum_singleton] at e
  have f := split_size r
  have u := (card_le_card (netU hp)).trans l
  have z := parity (P \ {p})
  have y := parity P
  unfold D
  unfold unitDeg sz at *
  rw [card_singleton] at f
  omega

lemma Dlower (h : Layers P Q) (hp : P.Nonempty) : 3 ≤ D P := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases l : ∀ p ∈ P, 2 ≤ (netN P Q false p).card
    · obtain ⟨V⟩ := exists_walk (g:=net h false l) hp
      exact le_trans (by unfold Walk.len; omega : 3 ≤ V.len+3) (perimeter h V)
    push Not at l
    obtain ⟨p,hp,t⟩ := l
    have s : ({p} : Points) ⊆ P := singleton_subset_iff.mpr hp
    by_cases v : P = {p}
    · subst P
      norm_num [D,twice,unitDeg,sz,U,nbr,filter_singleton]
    have n : (P \ {p}).Nonempty := sdiff_nonempty.mpr (fun e ↦ v (Subset.antisymm e s))
    have y := ih _ (sdiff_ssubset s (singleton_nonempty p))
      (h.sub sdiff_subset Subset.rfl) n
    have u := low_drop hp (show (netN P Q false p).card ≤ 1 by omega)
    omega

end ClosePacking
end

/- For the bipartite graph each class accounts for at most half the visits. -/
open Real Finset
noncomputable section
namespace ClosePacking

variable {P Q R S : Points} {p q : Pt}

lemma Layers.disjoint (h : Layers P Q) : Disjoint P Q := by
  apply disjoint_left.mpr
  intro p a b
  have t := h.B p a p b
  rw [ds_self] at t; norm_num at t

lemma no_cross (h : SepSet P) (a : p ∈ P) (b : q ∈ P) (e : ds p q = 1/3) : False :=
  (show ¬ 1 ≤ ds p q by linarith) (h p a q b (apart_of_ne (by linarith)))

lemma unionN (h : SepSet P) (Q : Points) (a : p ∈ P) : N (P ∪ Q) p = N Q p := by
  ext q; simp only [memN,mem_union]
  exact ⟨fun ⟨k,e⟩ ↦ ⟨k.resolve_left (fun b ↦ no_cross h a b e),e⟩,fun ⟨b,e⟩ ↦ ⟨.inr b,e⟩⟩

lemma unionN' (h : SepSet Q) (P : Points) (a : p ∈ Q) : N (P ∪ Q) p = N P p := by
  rw [union_comm,unionN h P a]

lemma unionSep (h : Layers P Q) (a : p ∈ P ∪ Q) (b : q ∈ P ∪ Q) (n : p ≠ q) :
    1/3 ≤ ds p q := by
  rcases mem_union.mp a with i|i <;> rcases mem_union.mp b with j|j
  · linarith [h.L _ i _ j n]
  · exact h.B _ i _ j
  · exact h.flip.B _ i _ j
  · linarith [h.R _ i _ j n]

lemma union_rays (h : Layers P Q) (a : p ∈ P ∪ Q) :
    ∀ i ∈ N (P ∪ Q) p, ∀ j ∈ N (P ∪ Q) p, i ≠ j → Sep (dir p i) (dir p j) (2*2) := by
  rcases mem_union.mp a with t|t
  · rw [unionN h.L Q t]; exact N_sep h.R p
  rw [unionN' h.R P t]; exact N_sep h.L p

def bigraph (h : Layers P Q) (l : ∀ p ∈ P, 2 ≤ deg Q p) (r : ∀ p ∈ Q, 2 ≤ deg P p) : Net where
  P := P ∪ Q
  N x := if x ∈ P ∪ Q then N (P ∪ Q) x else ∅
  sub := by
    intro x y e
    split at e
    · exact Nsub e
    simp at e
  rev := by
    intro x y e
    split at e
    · rw [if_pos (Nsub e)]
      rw [memN,ds_comm]; exact ⟨by assumption,(memN.mp e).2⟩
    simp at e
  ne := by
    intro x y e
    split at e
    · exact apart_of_ne (by rw [(memN.mp e).2]; norm_num)
    simp at e
  inj := by
    intro x y z e f d
    split at e
    next a =>
      rw [if_pos a] at f
      by_contra n
      have w := union_rays h a y e z f n 0 (by rw [map_zero,d,sub_self])
      norm_num at w
    simp at e
  acu := by
    intro x y z e hz i j
    split at e
    next a =>
      apply acute i j
      linarith [(memN.mp e).2,unionSep h hz a i,unionSep h hz (Nsub e) j]
    simp at e
  rich := by
    intro x hx
    rw [if_pos hx]
    rcases mem_union.mp hx with t|t
    · rw [unionN h.L Q t]
      have := l x t
      unfold deg sz at this; omega
    rw [unionN' h.R P t]
    have := r x t
    unfold deg sz at this; omega

lemma split_R (s : R ⊆ P ∪ Q) : R ∩ P ∪ R ∩ Q = R := by
  ext x
  by_cases e : x ∈ R
  · have := mem_union.mp (s e)
    simp [e,this]
  simp [e]

lemma sumR (h : Layers P Q) (s : R ⊆ P ∪ Q) (f : Pt → ℤ) :
    ∑ p ∈ R, f p = (∑ p ∈ R ∩ P, f p) + ∑ p ∈ R ∩ Q, f p := by
  rw [← sum_union (h.disjoint.mono inter_subset_right inter_subset_right),split_R s]

lemma sizeR (h : Layers P Q) (s : R ⊆ P ∪ Q) :
    sz R = sz (R ∩ P) + sz (R ∩ Q) := by
  simpa [sz] using sumR h s (fun _ ↦ (1:ℤ))

variable {h : Layers P Q} {l : ∀ p ∈ P, 2 ≤ deg Q p} {r : ∀ p ∈ Q, 2 ≤ deg P p}
variable (W : Walk (bigraph h l r))
lemma biN (a : p ∈ W.R) : (bigraph h l r).N p = N (P ∪ Q) p :=
  if_pos (show p ∈ P ∪ Q from W.sub a)

lemma halfR {S : Points} (u : SepSet S) : 2*sz (W.R ∩ S) ≤ W.len := by
  let f (i : ℕ) : ℤ := if W.x i ∈ S then 1 else 0
  have b := W.fiber (fun i ↦ f (i+1))
  have m : sz (W.R ∩ S) ≤ ∑ i ∈ W.times, f (i+1) := by
    have t : W.R ∩ S = W.R.filter (· ∈ S) := by ext; simp
    rw [t,cardinal,← b]
    apply sum_le_sum
    intro p hp
    have v : (∑ i ∈ W.slots p, f (i+1)) = ∑ _i ∈ W.slots p, if p ∈ S then (1:ℤ) else 0 := by
      exact sum_congr rfl fun i hi ↦ by unfold f; rw [(W.slot.mp hi).2]
    rw [v]
    split
    · simpa [sz] using W.local_size hp
    simp
  have e : (∑ i ∈ W.times, f (i+1)) - ∑ i ∈ W.times, f i = 0 := by
    rw [← sum_sub_distrib,Walk.times,sum_range_sub]
    unfold f; rw [W.loop,sub_self]
  have k : ∑ i ∈ W.times, (f (i+1)+f i) ≤ ∑ _i ∈ W.times, (1:ℤ) := by
    apply sum_le_sum
    intro i hi
    have a := W.edge (W.time.mp hi)
    rw [biN W (W.prev (W.time.mp hi))] at a
    have w := (memN.mp a).2
    unfold f; split_ifs with a' b' b' <;> norm_num
    exact (no_cross u b' a' w).elim
  rw [sum_add_distrib] at k
  have z : ∑ _i ∈ W.times, (1:ℤ) = W.len := by simp [Walk.times, Walk.len]
  omega

end ClosePacking
end

/- Integer capacity bounds. Enlarge compares the integral capacities even where the
polynomial mass decreases. The perimeter bound saturates at a triangular number. -/
namespace ClosePacking

def mass (x y : ℤ) := 4*x*y-x^2-y^2-3*x+3*y
def Cone (x y : ℤ) := y ≤ 2*x ∧ x ≤ 2*y

variable {m d z x y a b : ℤ}

lemma even_pair (x : ℤ) : ∃ t : ℤ, x*(x+1) = 2*t := by
  rcases Int.even_or_odd x with ⟨k,h⟩|⟨k,h⟩
  · exact ⟨k*(x+1), by rw [h]; ring⟩
  · exact ⟨x*(k+1), by rw [h]; ring⟩

lemma boundX (h : 6*m ≤ mass x y) (c : Cone x y) : 2*m ≤ x*(x+1) := by
  unfold mass at h
  nlinarith [c.1, sq_nonneg (2*x-y)]

lemma boundY (h : 6*m ≤ mass x y) : 2*m ≤ (y-1)*y := by
  obtain ⟨t,ht⟩ := even_pair (y-1)
  rw [sub_add_cancel] at ht
  have : 6*m ≤ 3*((y-1)*y)+2 := by
    unfold mass at h
    rcases le_or_gt (2*y-x) 1 with u|u
    · nlinarith [mul_nonneg (show 0 ≤ 1-(2*y-x) by omega) (show 0 ≤ 2-(2*y-x) by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ 2*y-x-1 by omega) (show 0 ≤ 2*y-x-2 by omega)]
  omega

lemma enlarge (h : 6*m ≤ mass a b) (c : Cone a b) (C : Cone x y)
    (u : a ≤ x) (v : b ≤ y) : 6*m ≤ mass x y := by
  have cb := boundY h
  unfold Cone at *
  unfold mass at *
  by_cases e : 2*y-x ≤ 2
  · by_cases g : y = 0
    · have : b = 0 := by omega
      have : x = 0 := by omega
      subst b x y
      linarith
    nlinarith [mul_nonneg (show 0 ≤ 2*y-x by omega) (show 0 ≤ 3-(2*y-x) by omega),
      mul_nonneg (show 0 ≤ y-b by omega) (show 0 ≤ b+y-1 by omega)]
  · nlinarith only [h, mul_nonneg (sub_nonneg.mpr u)
      (show 0 ≤ 2*y-x+(2*b-a)-3 by omega), mul_nonneg (sub_nonneg.mpr v)
      (show 0 ≤ 2*x-y+(2*a-b)+3 by omega)]

lemma massSmall (c : Cone x y) (d₀ : ℤ) (hd : 0 ≤ d₀) (hd' : d₀ ≤ 1)
    (c' : Cone (x-1+d₀) (y-2+d₀))
    (h : 6*(m-1) ≤ mass (x-1+d₀) (y-2+d₀)) : 6*m ≤ mass x y := by
  unfold Cone at c c'
  unfold mass at *
  rcases (show d₀ = 0 ∨ d₀ = 1 by omega) with rfl|rfl
  · nlinarith [show 1 ≤ x by omega]
  · by_cases hxy : 2*x = y
    · subst y
      obtain ⟨t,ht⟩ := even_pair x
      have : m ≤ t := by nlinarith
      nlinarith
    nlinarith [show y+1 ≤ 2*x by omega]

lemma massLeaf (c : Cone x y) (d₀ : ℤ) (hd : 0 ≤ d₀) (hd' : d₀ ≤ 1)
    (c' : Cone (x-2+d₀) (y-1+d₀))
    (h : 6*m ≤ mass (x-2+d₀) (y-1+d₀)) : 6*m ≤ mass x y :=
  enlarge h c' c (by omega) (by omega)

def G (d z : ℤ) := d^2 + 3 - 3*(max 0 (d-1-2*z))^2
def cap (d z : ℤ) := if d < 3*z then G d z else 6*z*(z+1)

lemma cap_le (hz : 1 ≤ z) (h : d ≤ 3*z+3) : cap d z ≤ G d z := by
  unfold cap
  split
  · exact le_rfl
  · unfold G
    rw [max_eq_right (by omega)]
    nlinarith [mul_nonneg (show 0 ≤ d-3*z by omega) (show 0 ≤ 3*z+3-d by omega)]

lemma GmonoD (h : 3 ≤ a) (e : a ≤ d) (f : d ≤ 3*z) : G a z ≤ G d z := by
  unfold G
  have p := mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 6*z+3-a-d by omega)
  by_cases u : 0 ≤ a-1-2*z
  · rw [max_eq_right u, max_eq_right (by omega)]
    nlinarith
  rw [max_eq_left (by omega : a-1-2*z ≤ 0)]
  by_cases v : 0 ≤ d-1-2*z
  · rw [max_eq_right v]
    nlinarith [mul_nonneg (show 0 ≤ d-1-2*z by omega) (show 0 ≤ d+a-3*(d-1-2*z) by omega),
      mul_nonneg (show 0 ≤ 1+2*z-a by omega) (show 0 ≤ d+a by omega)]
  rw [max_eq_left (by omega)]
  nlinarith

lemma capMonoD (hz : 1 ≤ z) (h : 3 ≤ a) (e : a ≤ d) : cap a z ≤ cap d z := by
  by_cases s : d < 3*z
  · rw [cap, if_pos (by omega), cap, if_pos s]
    exact GmonoD h e s.le
  rw [cap, cap, if_neg s]
  split
  · have r := GmonoD (z:=z) (d:=3*z) h (by omega) le_rfl
    unfold G at *
    rw [max_eq_right (by omega : 0 ≤ 3*z-1-2*z)] at r
    linarith
  exact le_rfl

lemma capMonoZ (h : 1 ≤ z) (e : z ≤ b) : cap d z ≤ cap d b := by
  induction b, e using Int.leInduction with
  | base => exact le_rfl
  | succ b hb ih =>
    refine ih.trans ?_
    by_cases g : d < 3*(b+1)
    · refine (cap_le (z:=b) (by omega) (by omega)).trans ?_
      rw [cap, if_pos g]
      unfold G
      have := max_le_max (le_refl (0 : ℤ)) (by omega : d-1-2*(b+1) ≤ d-1-2*b)
      nlinarith [le_max_left (0 : ℤ) (d-1-2*(b+1))]
    rw [cap, if_neg (by omega), cap, if_neg g]
    nlinarith

end ClosePacking

/- Perimeter recurrences and integer choice of the lattice deficits.
At the central even value, divisibility by four removes a possible rounding error. -/
namespace ClosePacking

variable {d z m x y a b : ℤ}

lemma stepD (h : d < 3*z) (r : 3 ≤ a) (s : 1 ≤ b)
    (u : a ≤ d-2) (v : b ≤ z-1) : cap a b + 12 ≤ cap d z := by
  have e := (capMonoD s r u).trans (capMonoZ s v)
  have f := e.trans (cap_le (by omega) (by omega))
  rw [show cap d z = G d z by rw [cap, if_pos h]]
  unfold G at *
  rw [show d-2-1-2*(z-1) = d-1-2*z by ring] at f
  linarith

lemma stepSix (h : d < 3*z) (r : 3 ≤ a) (s : 1 ≤ b)
    (u : a ≤ d-6) (v : b ≤ z-3) : cap a b + 12*(d-3) ≤ cap d z := by
  have e := (capMonoD s r u).trans (capMonoZ s v)
  have f := e.trans (cap_le (by omega) (by omega))
  rw [show cap d z = G d z by rw [cap, if_pos h]]
  unfold G at *
  rw [show d-6-1-2*(z-3) = d-1-2*z by ring] at f
  linarith

lemma stepTri (h : d < 3*z) (r : 3 ≤ a) (s : 1 ≤ b)
    (u : a ≤ d-6) (v : b ≤ z-2) : cap a b + 36 ≤ cap d z := by
  have e := (capMonoD s r u).trans (capMonoZ s v)
  have f := e.trans (cap_le (by omega) (by omega))
  rw [show cap d z = G d z by rw [cap, if_pos h]]
  unfold G at *
  let k := max 0 (d-1-2*z)
  let l := max 0 (d-6-1-2*(z-2))
  have kl : k^2-l^2 ≤ 4*k := by
    have : 0 ≤ l := by unfold l; omega
    have : l ≤ k := by unfold l k; omega
    nlinarith [mul_nonneg (show 0 ≤ l+2-k by unfold l k; omega) (show 0 ≤ l+k by omega)]
  have : k ≤ d-6 := by unfold k; omega
  linarith

lemma stepEnd (h : d < 3*z) : 12*(d-3) ≤ cap d z := by
  rw [show cap d z = G d z by rw [cap, if_pos h]]
  unfold G
  rcases le_total (d-1-2*z) 0 with g|g
  · rw [max_eq_left g]; nlinarith [sq_nonneg (d-6)]
  rw [max_eq_right g]
  nlinarith only [sq_nonneg (2*d-13), mul_nonneg
    (show 0 ≤ d-5-3*(d-1-2*z) by omega) (show 0 ≤ d-5+3*(d-1-2*z) by omega)]

lemma select (hm : 1 ≤ m) (hd : 3 ≤ d) (hx : 1 ≤ x) (hy : 2 ≤ y)
    (c : Cone x y) (h : 6*m ≤ mass x y)
    (f : 12*m ≤ cap d (min x (y-1))) :
    ∃ a b : ℤ, 1 ≤ a ∧ 2 ≤ b ∧ a ≤ x ∧ b ≤ y ∧ a+b ≤ d ∧
      b ≤ 2*a ∧ a ≤ 2*b-3 ∧ 6*m ≤ mass a b := by
  have hy' := boundY h
  unfold Cone at c
  by_cases g : 2*y-3 ≤ x ∧ 3*(y-1) ≤ d
  · refine ⟨2*y-3,y,by omega,hy,g.1,le_rfl,by omega,by omega,by omega,?_⟩
    unfold mass; linarith
  by_cases l : x+y ≤ d
  · exact ⟨x,y,hx,hy,le_rfl,le_rfl,l,c.1,by omega,h⟩
  rw [cap, if_pos (by omega)] at f
  unfold G at f
  have hd2 : 12*m ≤ d^2+3 := by linarith [sq_nonneg (max 0 (d-1-2*min x (y-1)))]
  by_cases h4 : d = 4
  · subst d
    refine ⟨1,2,by decide,by decide,hx,hy,by decide,by decide,by decide,?_⟩
    norm_num [mass] at hd2 ⊢; omega
  let t := (d-1)/2
  let k := min x (max (d-y) t)
  have ha : d ≤ 3*k ∧ 3*k ≤ 2*d-3 := by unfold k t; omega
  refine ⟨k,d-k,by omega,by omega,by unfold k; omega,by unfold k; omega,
    by omega,by omega,by omega,?_⟩
  have iden : 2*mass k (d-k) = d^2+3-3*(d-1-2*k)^2 := by unfold mass; ring
  by_cases mid : d-1-2*k = 1
  · have q : d^2 = 4*(k+1)^2 := by rw [show d = 2*(k+1) by omega]; ring
    rw [mid] at iden
    norm_num at iden
    omega
  let r := max 0 (d-1-2*min x (y-1))
  have hr : -(r) ≤ d-1-2*k ∧ d-1-2*k ≤ r := by unfold r k t at *; omega
  have : (d-1-2*k)^2 ≤ r^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ r+(d-1-2*k) by omega) (show 0 ≤ r-(d-1-2*k) by omega)]
  linarith

end ClosePacking

/- Deletion in the bipartite graph decreases each of X and Y by at least three
when the minimum degree is at least two. -/
open Real Finset
noncomputable section
namespace ClosePacking
variable {P Q R S : Points} {p q : Pt}

lemma cross_cut (s : R ⊆ P) (Q : Points) :
    cross (P \ R) Q + cross R Q = cross P Q := sum_sdiff s

lemma cross_loss (s : R ⊆ P) (t : S ⊆ Q) :
    cross P Q - cross (P \ R) (Q \ S) = cross R Q + cross S P - cross R S := by
  have a := cross_cut s Q
  have b := cross_cut t (P \ R)
  have c := cross_cut s S
  rw [flip_cross (Q \ S), flip_cross S, flip_cross Q] at b
  rw [flip_cross S P]
  linarith

lemma cross_min (R Q : Points) (h : ∀ p ∈ R, 2 ≤ deg Q p) :
    2*sz R ≤ cross R Q := by
  have t := sum_le_sum h
  simpa [sz,cross,mul_comm] using t

lemma cross_def (s : R ⊆ P) (h : SepSet Q) :
    3*sz R - cross R Q ≤ 3*sz P - cross P Q := by
  linarith only [cross_cut s Q,cross_le h (P \ R), split_size s]

variable {h : Layers P Q} {l : ∀ p ∈ P, 2 ≤ deg Q p} {r : ∀ p ∈ Q, 2 ≤ deg P p}
variable (W : Walk (bigraph h l r))

lemma bi_cost :
    2*W.len+12 + 4*(cross (W.R ∩ P) Q + cross (W.R ∩ Q) P) ≤ 12*sz W.R := by
  have t := W.add_up (fun p ↦ 4*deg (P ∪ Q) p) 12 4 (by
    intro p hp
    have e := W.budget p (fun _ ↦ 2) (by intros; norm_num) ((bigraph h l r).N p) 2 (by norm_num)
      (by rw [biN W hp]; exact union_rays h (W.sub hp)) (Walk.neighbors_safe _ _)
    rw [biN W hp,sum_const,nsmul_eq_mul] at e
    unfold deg sz; push_cast; linarith)
  rw [← mul_sum, sumR h W.sub (deg (P ∪ Q))] at t
  have a : (∑ p ∈ W.R ∩ P, deg (P ∪ Q) p) = cross (W.R ∩ P) Q :=
    sum_congr rfl fun _ hp ↦ by unfold deg; rw [unionN h.L Q (mem_inter.mp hp).2]
  have b : (∑ p ∈ W.R ∩ Q, deg (P ∪ Q) p) = cross (W.R ∩ Q) P :=
    sum_congr rfl fun _ hp ↦ by unfold deg; rw [unionN' h.R P (mem_inter.mp hp).2]
  omega

lemma internal_bi : sz W.R ≤ cross (W.R ∩ P) (W.R ∩ Q) := by
  have eq (S : Points) (p : Pt) : N S p ∩ W.R = N (W.R ∩ S) p := by
    ext; simp; tauto
  have a := cross_min (W.R ∩ P) (W.R ∩ Q) (by
    intro x hx
    obtain ⟨u,v⟩ := mem_inter.mp hx
    have d := W.internal_size u
    rw [biN W u,unionN h.L _ v,eq] at d
    exact d)
  have b := cross_min (W.R ∩ Q) (W.R ∩ P) (by
    intro x hx
    obtain ⟨u,v⟩ := mem_inter.mp hx
    have d := W.internal_size u
    rw [biN W u,unionN' h.R _ v,eq] at d
    exact d)
  rw [flip_cross] at b
  have c := sizeR h W.sub
  omega

def X (P Q : Points) := sz P + 2*sz Q - cross P Q
def Y (P Q : Points) := 2*sz P + sz Q - cross P Q
def Estimate (P Q : Points) := 6*sz P ≤ mass (X P Q) (Y P Q)

lemma cone (h : Layers P Q) : Cone (X P Q) (Y P Q) := by
  have u := cross_le h.R P
  have v := cross_le h.L Q
  rw [flip_cross] at v
  unfold X Y Cone; omega

lemma bi_geometry :
    2*X P Q-Y P Q ≥ 3 ∧ 2*Y P Q-X P Q ≥ 3 ∧ X P Q+Y P Q ≥ sz (W.R ∩ P)+3 ∧
    X (P \ (W.R ∩ P)) (Q \ (W.R ∩ Q)) ≤ X P Q-3 ∧
    Y (P \ (W.R ∩ P)) (Q \ (W.R ∩ Q)) ≤ Y P Q-3 := by
  have a := halfR W h.L
  have b := halfR W h.R
  have c := bi_cost W
  have d := sizeR h W.sub
  have e := internal_bi W
  have f := cross_min (W.R ∩ P) Q (fun x hx ↦ l x (mem_inter.mp hx).2)
  have g := cross_min (W.R ∩ Q) P (fun x hx ↦ r x (mem_inter.mp hx).2)
  have i : W.R ∩ P ⊆ P := inter_subset_right
  have j : W.R ∩ Q ⊆ Q := inter_subset_right
  have m := split_size i
  have n := split_size j
  have k := cross_loss i j
  have u := cross_def i h.R
  have v := cross_def j h.L
  rw [flip_cross Q] at v
  unfold X Y
  omega

lemma heavy (ih : Estimate (P \ (W.R ∩ P)) (Q \ (W.R ∩ Q))) : Estimate P Q := by
  obtain ⟨a,b,c,d,e⟩ := bi_geometry W
  have i : W.R ∩ P ⊆ P := inter_subset_right
  have t := enlarge ih (cone (h.sub sdiff_subset sdiff_subset))
    (by unfold Cone; omega) d e
  have m := split_size i
  unfold Estimate
  unfold mass at t ⊢
  linarith only [t,c,m]

end ClosePacking
end

/- Induct on both classes, then restrict the second layer to active centers. -/
open Finset
noncomputable section
namespace ClosePacking

variable {P Q : Points} {p : Pt}

lemma peelP (h : Layers P Q) (hp : p ∈ P) (e : deg Q p ≤ 1)
    (ih : Estimate (P \ {p}) Q) : Estimate P Q := by
  have t := cone (h.sub (sdiff_subset : P \ {p} ⊆ P) Subset.rfl)
  have u := singleton_subset_iff.mpr hp
  have a := split_size u
  have b := cross_cut u Q
  rw [show cross {p} Q = deg Q p by simp [cross]] at b
  rw [show sz {p} = 1 by simp [sz]] at a
  have l : X (P \ {p}) Q = X P Q - 1 + deg Q p := by unfold X; omega
  have r : Y (P \ {p}) Q = Y P Q - 2 + deg Q p := by unfold Y; omega
  unfold Estimate at ih
  rw [l,r] at t ih
  rw [show sz (P \ {p}) = sz P-1 by omega] at ih
  exact massSmall (cone h) _ (by unfold deg sz; omega) e t ih

lemma peelQ (h : Layers P Q) (hp : p ∈ Q) (e : deg P p ≤ 1)
    (ih : Estimate P (Q \ {p})) : Estimate P Q := by
  have t := cone (h.sub Subset.rfl (sdiff_subset : Q \ {p} ⊆ Q))
  have u := singleton_subset_iff.mpr hp
  have a := split_size u
  have b := cross_cut u P
  rw [show cross {p} P = deg P p by simp [cross],flip_cross (Q \ {p}),flip_cross Q] at b
  rw [show sz {p} = 1 by simp [sz]] at a
  have l : X P (Q \ {p}) = X P Q - 2 + deg P p := by unfold X; omega
  have r : Y P (Q \ {p}) = Y P Q - 1 + deg P p := by unfold Y; omega
  unfold Estimate at ih
  rw [l,r] at t ih
  exact massLeaf (cone h) _ (by unfold deg sz; omega) e t ih

lemma mass_estimate {P Q : Points} (h : Layers P Q) : Estimate P Q := by
  by_cases l : ∀ x ∈ P, 2 ≤ deg Q x
  · by_cases r : ∀ y ∈ Q, 2 ≤ deg P y
    · rcases (P ∪ Q).eq_empty_or_nonempty with e|n
      · obtain ⟨rfl,rfl⟩ := union_eq_empty.mp e
        norm_num [Estimate,X,Y,cross,sz,mass]
      obtain ⟨W⟩ := exists_walk (g:=bigraph h l r) n
      have h₁ := card_le_card (show W.R ∩ P ⊆ P from inter_subset_right)
      have h₂ := card_le_card (show W.R ∩ Q ⊆ Q from inter_subset_right)
      have h₃ := sizeR h W.sub
      have h₄ := card_pos.mpr ⟨_,W.first⟩
      unfold sz at h₃
      apply heavy W
      exact mass_estimate (h.sub sdiff_subset sdiff_subset)
    push Not at r
    obtain ⟨p,hp,d⟩ := r
    exact peelQ h hp (by omega) (mass_estimate (h.sub Subset.rfl sdiff_subset))
  push Not at l
  obtain ⟨p,hp,d⟩ := l
  exact peelP h hp (by omega) (mass_estimate (h.sub sdiff_subset Subset.rfl))
termination_by P.card + Q.card
decreasing_by
  · rw [card_sdiff_of_subset inter_subset_right, card_sdiff_of_subset inter_subset_right]
    have eq := sizeR h W.sub
    unfold sz at eq
    omega
  all_goals rw [sdiff_singleton_eq_erase,card_erase_of_mem hp]; have := card_pos.mpr ⟨_,hp⟩; omega

lemma active_X (h : SepSet P) (Q : Points) : X P (active P Q) = T P Q := by
  have e : (∑ q ∈ active P Q, (deg P q-2)) = sz (full P Q) := by
    unfold full active
    rw [sum_filter,cardinal]
    apply sum_congr rfl
    intro q _
    have := deg_le h q
    split_ifs <;> omega
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  unfold X T
  rw [flip_cross]
  unfold cross sz
  unfold sz at e
  omega

lemma active_Y (P Q : Points) : Y P (active P Q) = C P Q := by
  have e : (∑ q ∈ active P Q, (deg P q-1)) = ∑ q ∈ Q, max 0 (deg P q-1) := by
    unfold active
    rw [sum_filter]
    apply sum_congr rfl
    intro q _; split <;> omega
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at e
  unfold Y C
  rw [flip_cross]
  unfold cross sz
  omega

lemma limits (h : Layers P Q) (hp : P.Nonempty) :
    Cone (T P Q) (C P Q) ∧ 6*sz P ≤ mass (T P Q) (C P Q) ∧
    2*sz P ≤ T P Q*(T P Q+1) ∧ 2*sz P ≤ (C P Q-1)*C P Q ∧
    1 ≤ T P Q ∧ 2 ≤ C P Q := by
  have l := h.sub Subset.rfl (show active P Q ⊆ Q from filter_subset _ _)
  have c := cone l
  have e := mass_estimate l
  unfold Estimate at e
  rw [active_X h.L,active_Y] at c e
  have a := boundX e c
  have b := boundY e
  refine ⟨c,e,a,b,?_⟩
  unfold Cone at c
  have p : 0 < sz P := by have := card_pos.mpr hp; unfold sz; omega
  constructor
  · by_contra! n
    rw [show T P Q = 0 by omega] at a
    omega
  by_contra! n
  rcases (show C P Q = 0 ∨ C P Q = 1 by omega) with v|v <;> rw [v] at b <;> omega

end ClosePacking
end

/- A marked end costs three angular units, an unmarked end one. A center inside
a gap has a supporting ray at an end. Two such rays leave no positive middle. -/
open Finset
noncomputable section
namespace ClosePacking
open scoped Classical
variable {P Q : Points} {p a b c q : Pt} {t : ℝ}
  {hd : ∀ x ∈ P, 2 ≤ (netN P Q true x).card}

def cut (P Q : Points) (x y : Pt) : ℝ := if Mark P Q x y then 3 else 1
lemma cut_b (P Q : Points) (x y : Pt) : 1 ≤ cut P Q x y ∧ cut P Q x y ≤ 3 := by
  unfold cut; split <;> norm_num

lemma outside_touch (h : Layers P Q) (e : a ∈ netN P Q true p)
    (hq : q ∈ Q) (hp : p ∈ N P q)
    (ht : rot t = rot (dir p q) - rot (dir p a)) :
    2 ≤ |t| + cut P Q p a := by
  unfold cut
  split
  · linarith [abs_nonneg t]
  next n =>
    have d := (net_mem.mp e).2.2.resolve_right (fun v ↦ n v.2)
    have f := h.B _ (net_mem.mp e).1 _ hq
    linarith [sep_center d (memN' hp) f t ht]

lemma endeq (h : Layers P Q) (ha : a ∈ netN P Q true p) (hc : c ∈ netN P Q true p)
    (u : -1 < t) (v : t < 1) (ht : rot t = rot (dir p c) - rot (dir p a)) : c = a := by
  by_contra n
  have w := net_bounds h.L ha
  have z := net_bounds h.L hc
  have s := sep_long w.2.1 z.2.1 w.2.2 z.2.2
    (h.L _ (net_mem.mp ha).1 _ (net_mem.mp hc).1 (Ne.symm n)) t ht
  exact s.not_gt (abs_lt.mpr ⟨u,v⟩)

lemma touch (h : Layers P Q) (e : Next (net h true hd) p a b)
    (hq : q ∈ Q) (hp : p ∈ N P q)
    (ht : rot t = rot (dir p q) - rot (dir p a)) (l : 0 < t) (u : t < gap p a b)
    (hc : c ∈ N P q) (n : c ≠ p) :
    c = a ∧ t ≤ 1 ∨ c = b ∧ gap p a b ≤ t+1 := by
  have d := h.L _ (Nsub hp) _ (Nsub hc) n.symm
  have v := support h.L hq hp hc n.symm
  have w := abs_le.mp (near_center d (memN' hp) (memN' hc))
  have g : rot (t+angle p q c) = rot (dir p c) - rot (dir p a) := by
    rw [map_add,ht,rot_angle (apart_of_ne (by rw [memN' hp]; norm_num)) n.symm]; abel
  rcases e.outside v _ g with x|x
  · left; exact ⟨endeq h e.left v (by linarith) (by linarith) g,by linarith⟩
  right
  exact ⟨endeq h e.right v (by linarith) (by linarith) (rotate_gap g),by linarith⟩

lemma marked_safe (h : Layers P Q) (p : Pt) :
    Walk.safe (net h true hd) p (cut P Q p) (N (active P Q) p) 2 := by
  intro a b e room q hq t ht
  obtain ⟨hv,d⟩ := memN.mp hq
  obtain ⟨j,k⟩ := mem_filter.mp hv
  have hp : p ∈ N P q := memN.mpr ⟨(net_mem.mp e.left).2.1,(ds_comm q p).trans d⟩
  by_cases l : t ≤ 0
  · have u := outside_touch h e.left j hp ht
    rw [abs_of_nonpos l] at u
    left; linarith
  by_cases u : gap p a b ≤ t
  · have v := outside_touch h e.right j hp (rotate_gap ht)
    rw [abs_of_nonneg (sub_nonneg.mpr u)] at v
    right; linarith
  have z (y : Pt) := touch (c:=y) h e j hp ht (lt_of_not_ge l) (lt_of_not_ge u)
  obtain ⟨c,hc,n⟩ := exists_mem_ne (show 1 < (N P q).card by unfold deg sz at k; omega) p
  have ma := (cut_b P Q p a).1
  have mb := (cut_b P Q p b).1
  by_cases s : deg P q = 2
  · rcases z c hc n with ⟨rfl,m⟩|⟨rfl,m⟩
    · left; rw [cut, if_pos (show Mark P Q p c from ⟨n.symm,q,j,s,hp,hc⟩)]; linarith
    right; rw [cut, if_pos (show Mark P Q p c from ⟨n.symm,q,j,s,hp,hc⟩)]; linarith
  obtain ⟨y,hy,v,w⟩ := third (A:=N P q) (show 3 ≤ deg P q by omega) p c
  have small : gap p a b ≤ 2 := by
    rcases z c hc n with ⟨rfl,m⟩|⟨rfl,m⟩ <;>
      rcases z y hy v with ⟨t',u'⟩|⟨t',u'⟩ <;> first | contradiction | linarith
  exfalso; linarith

end ClosePacking
end

/- Charge a marked end to its degree-two center. Count both lost contacts
when both ends disappear, with one refund in the excess over degree one. -/
open Finset
noncomputable section
namespace ClosePacking
open scoped Classical
variable {P Q R : Points} {p a b c q : Pt}

def pairs (P Q R : Points) := Q.filter (fun q ↦ deg P q = 2 ∧ deg R q = 2)

lemma promote (m : Mark P Q p a) (s : R ⊆ P) (hp : p ∈ R) (ha : a ∈ R) :
    ∃ q ∈ N (pairs P Q R) p, a ∈ N P q ∧ deg P q = 2 := by
  obtain ⟨n,q,hq,e,u,v⟩ := m
  have h : 2 ≤ deg R q := two (memN.mpr ⟨hp,(memN.mp u).2⟩) (memN.mpr ⟨ha,(memN.mp v).2⟩) n
  have f := split_deg s q
  have z : 0 ≤ deg (P \ R) q := by unfold deg sz; omega
  exact ⟨q,memN.mpr ⟨mem_filter.mpr ⟨hq,e,by omega⟩,memN' u⟩,v,e⟩

lemma pair_cut (s : R ⊆ P) (hp : p ∈ R) (ha : a ∈ R) (hb : b ∈ R) (d : a ≠ b) :
    cut P Q p a + cut P Q p b ≤ 2+2*(deg (pairs P Q R) p : ℝ) := by
  have one (x : Pt) (hx : x ∈ R) (m : Mark P Q p x) : 1 ≤ (deg (pairs P Q R) p : ℝ) := by
    obtain ⟨q,u,_⟩ := promote m s hp hx
    have t := card_pos.mpr ⟨_,u⟩
    unfold deg sz; exact_mod_cast t
  unfold cut
  split_ifs with u v v
  · obtain ⟨q,t,k,e⟩ := promote u s hp ha
    obtain ⟨r,w,l,_⟩ := promote v s hp hb
    have neq : q ≠ r := by
      rintro rfl
      have y : p ∈ N P q := memN.mpr ⟨s hp,(ds_comm q p).trans (memN.mp t).2⟩
      have z := three y k l u.1 v.1.symm d.symm
      unfold deg at e; omega
    have z : (2:ℝ) ≤ deg (pairs P Q R) p := by unfold deg sz; exact_mod_cast two t w neq
    linarith
  · linarith [one _ ha u]
  · linarith [one _ hb v]
  unfold deg sz; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (N (pairs P Q R) p).card]

lemma pair_loss (s : R ⊆ P) (Q : Points) :
    2*((∑ q ∈ Q, max 0 (deg P q-1)) - ∑ q ∈ Q, max 0 (deg (P \ R) q-1)) ≤
      2*cross R (active P Q) - cross R (pairs P Q R) := by
  rw [flip_cross R,flip_cross R, cross,cross,active,pairs,sum_filter,sum_filter,
    ← sum_sub_distrib,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro q _
  have t := split_deg s q
  have u : 0 ≤ deg (P \ R) q := by unfold deg sz; omega
  have v : 0 ≤ deg R q := by unfold deg sz; omega
  split_ifs <;> omega

variable {hd : ∀ x ∈ P, 2 ≤ (netN P Q true x).card}
lemma Cdrop (h : Layers P Q) (W : Walk (net h true hd)) :
    3+C (P \ W.R) Q ≤ C P Q := by
  have s : W.R ⊆ P := W.sub
  have t := W.add_up (fun p ↦ 4*deg (active P Q) p-2*deg (pairs P Q W.R) p) 8 6 (by
    intro p hp
    have v := W.budget p (cut P Q p) (fun x ↦ by linarith [(cut_b P Q p x).1])
      (N (active P Q) p) 2 (by norm_num)
      (N_sep (P:=active P Q) (fun _ i _ j ↦ h.R _ (mem_filter.mp i).1 _ (mem_filter.mp j).1) p)
      (marked_safe h p)
    have z := W.trim_sum (trim:=cut P Q p) hp 6 (2+2*(deg (pairs P Q W.R) p : ℝ))
      (fun i _ ↦ by linarith [(cut_b P Q p (W.x i)).2,(cut_b P Q p (W.x (i+2))).2])
      (fun i hi ↦ pair_cut s hp (W.prev (W.slot.mp hi).1) (W.post (W.slot.mp hi).1)
        (W.localNext hi).diff)
    unfold deg sz at z ⊢
    push_cast at z ⊢
    linarith)
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at t
  have v := pair_loss s Q
  unfold cross at v
  have z := split_size s
  unfold C
  omega

end ClosePacking
end

/- At a vertex visited once, reserve its two walk edges. At a repeated vertex
keep all incidences available. Find an exit from any proper set of visited vertices. -/
open Finset
noncomputable section
namespace ClosePacking
open scoped Classical

namespace Walk
variable {g : Net} (W : Walk g) {p q : Pt} {i : ℕ}

def seen (p q : Pt) := ∃ i ≤ W.n, W.x i = p ∧ W.x (i+1) = q
def ban (p : Pt) := W.R.filter fun q ↦
  sz (W.slots p) = 1 ∧ (W.seen p q ∨ W.seen q p)
def avail (P : Points) (p : Pt) := U P p \ W.ban p

lemma seen_out : W.seen p q ↔ ∃ i ∈ W.slots p, W.x (i+2) = q := by
  constructor
  · rintro ⟨i,hi,rfl,rfl⟩
    cases i with
    | zero => exact ⟨W.n,W.slot.mpr ⟨le_rfl,W.loop⟩,W.again⟩
    | succ i => exact ⟨i,W.slot.mpr ⟨by omega,rfl⟩,rfl⟩
  rintro ⟨i,h,rfl⟩
  obtain ⟨hi,rfl⟩ := W.slot.mp h
  rcases hi.eq_or_lt with t|t
  · subst i
    exact ⟨0,Nat.zero_le _,W.loop.symm,W.again.symm⟩
  exact ⟨i+1,t,rfl,rfl⟩

lemma uniqueSlot (hi : i ∈ W.slots p) (u : sz (W.slots p) = 1) :
    ∀ j ∈ W.slots p, j = i := by
  have h : (W.slots p).card = 1 := by unfold sz at u; omega
  obtain ⟨k,e⟩ := card_eq_one.mp h
  simp only [e,mem_singleton] at hi ⊢; grind

lemma banned (hi : i ∈ W.slots p) (u : sz (W.slots p) = 1) :
    W.ban p = {W.x i,W.x (i+2)} := by
  obtain ⟨h,rfl⟩ := W.slot.mp hi
  ext q
  simp only [ban,mem_filter,mem_insert,mem_singleton,u,true_and]
  constructor
  · rintro ⟨_,v|⟨j,hj,rfl,t⟩⟩
    · obtain ⟨j,hj,rfl⟩ := W.seen_out.mp v
      rw [W.uniqueSlot hi u j hj]; exact Or.inr rfl
    rw [W.uniqueSlot hi u j (W.slot.mpr ⟨hj,t⟩)]; exact Or.inl rfl
  rintro (rfl|rfl)
  · exact ⟨W.prev h,Or.inr ⟨i,h,rfl,rfl⟩⟩
  exact ⟨W.post h,Or.inl (W.seen_out.mpr ⟨i,hi,rfl⟩)⟩

lemma escape (hand : p ∈ W.R) {S : Points} (hp : p ∈ S) (e : ¬W.R ⊆ S) :
    ∃ i ≤ W.n, W.x (i+1) ∈ S ∧ W.x (i+2) ∉ S := by
  by_contra! n
  have step (i : ℕ) (hi : i ≤ W.n) (a : W.x i ∈ S) : W.x (i+1) ∈ S := by
    cases i with
    | zero => simpa [W.again] using n W.n le_rfl (by rwa [W.loop])
    | succ i => exact n i (by omega) a
  have reach (i j : ℕ) (l : i ≤ j) (u : j ≤ W.n+1) (a : W.x i ∈ S) : W.x j ∈ S := by
    induction j, l using Nat.le_induction with
    | base => exact a
    | succ j _ ih => exact step j (by omega) (ih (by omega))
  obtain ⟨i,hi,rfl⟩ := W.exists_slot hand
  have t := reach (i+1) (W.n+1) (by omega) le_rfl hp
  rw [W.loop] at t
  apply e
  intro q hq
  obtain ⟨j,hj,rfl⟩ := W.exists_slot hq
  exact reach 0 (j+1) (by omega) (by omega) t

lemma free_pair {S : Points} (hand : p ∈ W.R) (hp : p ∈ S) (e : ¬W.R ⊆ S)
    (all : S ⊆ W.R) (card : 3 ≤ sz S) (once : ∀ a ∈ S, sz (W.slots a) = 1) :
    ∃ a ∈ W.R, ∃ b ∈ W.R, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ b ∉ W.ban a ∧ a ∉ W.ban b := by
  obtain ⟨i,hi,t,u⟩ := W.escape hand hp e
  obtain ⟨b,hb,l,r⟩ := third card (W.x (i+1)) (W.x i)
  have n : ¬W.seen (W.x (i+1)) b ∧ ¬W.seen b (W.x (i+1)) ∨
      sz (W.slots (W.x (i+1))) ≠ 1 := by
    by_cases s : sz (W.slots (W.x (i+1))) = 1
    · left
      have w := W.uniqueSlot (W.slot.mpr ⟨hi,rfl⟩) s
      constructor
      · intro v
        obtain ⟨j,hj,rfl⟩ := W.seen_out.mp v
        rw [w j hj] at hb; contradiction
      rintro ⟨j,hj,rfl,f⟩
      exact r (congrArg W.x (w j (W.slot.mpr ⟨hj,f⟩)))
    exact Or.inr s
  rcases n with h|h
  · exact ⟨_,all t,_,all hb,t,hb,l.symm,by simp [ban,h.1,h.2],by simp [ban,h.1,h.2]⟩
  exact (h (once _ t)).elim

end Walk
end ClosePacking
end

/- Each lost full center requires two available incidences unless its three neighbors
are exactly the visited set. Different centers use disjoint incidences. -/
open Finset
noncomputable section
namespace ClosePacking
namespace Walk
variable {g : Net} (W : Walk g) {p q : Pt} {P Q : Points}

def pay (P : Points) (q p : Pt) : Points :=
  if p ∈ N P q then N P q ∩ W.avail P p else ∅

lemma earns (h : SepSet P) (e : deg P q = 3) {a b : Pt}
    (u : a ∈ N P q) (v : b ∈ N P q) (n : a ≠ b) (w : b ∉ W.ban a) :
    b ∈ W.pay P q a := by
  rw [pay,if_pos u]
  exact mem_inter.mpr ⟨v,mem_sdiff.mpr
    ⟨memU.mpr ⟨Nsub v,triangle h e u v n⟩,w⟩⟩

lemma paid_one (h : SepSet P) (e : deg P q = 3) {a b c : Pt}
    (u : a ∈ N P q) (v : b ∈ N P q) (z : c ∈ N P q)
    (n : a ≠ b) (l : c ≠ a) (r : c ≠ b) (w : b ∉ W.ban a) (k : c ∉ W.ban a) (m : a ∈ W.R) :
    2 ≤ ∑ p ∈ W.R, sz (W.pay P q p) := by
  have t := two (W.earns h e u v n w) (W.earns h e u z l.symm k) r.symm
  exact t.trans (single_le_sum (f:=fun p ↦ sz (W.pay P q p))
    (fun _ _ ↦ by unfold sz; omega) m)

lemma paid_two {a b c d : Pt} (u : a ∈ W.R) (v : b ∈ W.R) (n : a ≠ b)
    (l : c ∈ W.pay P q a) (r : d ∈ W.pay P q b) :
    2 ≤ ∑ p ∈ W.R, sz (W.pay P q p) := by
  have hl := card_pos.mpr ⟨c,l⟩
  have hr := card_pos.mpr ⟨d,r⟩
  have sub : ({a,b} : Points) ⊆ W.R := by simp [insert_subset_iff,u,v]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub
    (f:=fun p ↦ sz (W.pay P q p)) (by intros; unfold sz; omega))
  rw [sum_pair n]
  unfold sz; omega

lemma paid (h : SepSet P) (e : deg P q = 3) (u : p ∈ N P q) (v : p ∈ W.R)
    (neq : N P q ≠ W.R) : 2 ≤ ∑ a ∈ W.R, sz (W.pay P q a) := by
  by_cases sub : N P q ⊆ W.R
  · by_cases once : ∀ a ∈ N P q, sz (W.slots a) = 1
    · obtain ⟨a,ha,b,hb,ta,tb,n,f,k⟩ :=
        W.free_pair v u (fun t ↦ neq (Subset.antisymm sub t)) sub e.ge once
      exact W.paid_two ha hb n (W.earns h e ta tb n f) (W.earns h e tb ta n.symm k)
    push Not at once
    obtain ⟨a,ha,n⟩ := once
    obtain ⟨b,hb,l⟩ := exists_mem_ne (show 1 < (N P q).card by unfold deg sz at e; omega) a
    obtain ⟨c,hc,r,k⟩ := third (A:=N P q) e.ge a b
    exact W.paid_one h e ha hb hc l.symm r k (by simp [ban,n]) (by simp [ban,n]) (sub ha)
  obtain ⟨b,hb,out⟩ := not_subset.mp sub
  have n : p ≠ b := by rintro rfl; contradiction
  obtain ⟨c,hc,r,k⟩ := third (A:=N P q) e.ge p b
  by_cases l : c ∈ W.R
  · exact W.paid_two v l r.symm (W.earns h e u hb n (by simp [ban,out]))
      (W.earns h e hc hb k (by simp [ban,out]))
  exact W.paid_one h e u hb hc n r k (by simp [ban,out]) (by simp [ban,l]) v

lemma budget_pay (h : Layers P Q) {S : Points} (sub : S ⊆ Q) (p : Pt) :
    ∑ q ∈ S, sz (W.pay P q p) ≤ sz (W.avail P p) := by
  classical
  have spec (q b : Pt) (hb : b ∈ W.pay P q p) :
      p ∈ N P q ∧ b ∈ N P q ∧ b ∈ W.avail P p := by
    unfold pay at hb
    split at hb
    · exact ⟨by assumption,mem_inter.mp hb⟩
    simp at hb
  have dis : (S : Set Pt).PairwiseDisjoint (fun q ↦ W.pay P q p) := by
    intro a ha b hb n
    apply disjoint_left.mpr
    intro x hx h'
    obtain ⟨u,v,w⟩ := spec _ _ hx
    obtain ⟨i,j,_⟩ := spec _ _ h'
    have f := (memU.mp (mem_sdiff.mp w).1).2
    exact n (common_unique h (sub ha) (sub hb) u v i j (apart_of_ne (by linarith)))
  have s : S.biUnion (fun q ↦ W.pay P q p) ⊆ W.avail P p := by
    intro x hx
    obtain ⟨a,_,u⟩ := mem_biUnion.mp hx
    exact (spec a x u).2.2
  have e := card_le_card s
  rw [card_biUnion dis] at e
  unfold sz
  exact_mod_cast e

end Walk
end ClosePacking
end

/- There is at most one exceptional center, and then the peel has size three. -/
open Finset
noncomputable section
namespace ClosePacking
variable {P Q R S : Points} {p q : Pt}

lemma deg_nonneg (P : Points) (q : Pt) : 0 ≤ deg P q := by unfold deg sz; omega

lemma lost_full (q : Pt) (hq : q ∈ full P Q \ full (P \ R) Q) :
    q ∈ Q ∧ deg P q = 3 ∧ ∃ p ∈ N P q, p ∈ R := by
  obtain ⟨a,b⟩ := mem_sdiff.mp hq
  obtain ⟨c,d⟩ := mem_filter.mp a
  refine ⟨c,d,?_⟩
  by_contra! n
  have e : N (P \ R) q = N P q := by
    ext p
    rw [memN,mem_sdiff]
    exact ⟨fun ⟨⟨u,_⟩,v⟩ ↦ memN.mpr ⟨u,v⟩,fun u ↦ ⟨⟨Nsub u,n _ u⟩,(memN.mp u).2⟩⟩
  exact b (mem_filter.mpr ⟨c,by unfold deg; rw [e]; exact d⟩)

lemma full_sub (h : SepSet P) (s : R ⊆ P) (Q : Points) : full (P \ R) Q ⊆ full P Q := by
  intro q e
  obtain ⟨a,b⟩ := mem_filter.mp e
  exact mem_filter.mpr ⟨a,by have := split_deg s q; have := deg_le h q; have := deg_nonneg R q; omega⟩

variable {hd : ∀ x ∈ P, 2 ≤ (netN P Q false x).card}

lemma avail_cost (h : Layers P Q) (W : Walk (net h false hd)) (hp : p ∈ W.R) :
    sz (W.avail P p) ≤ unitDeg P p - 4 + 2*sz (W.slots p) := by
  by_cases f : sz (W.slots p) = 1
  · obtain ⟨i,hi⟩ := W.exists_slot hp
    have y := W.slot.mpr hi
    have t := W.localNext y
    have e : (net h false hd).N p ⊆ U P p := by
      intro x hx
      obtain ⟨a,_,b|⟨b,_⟩⟩ := net_mem.mp hx
      · exact memU.mpr ⟨a,b⟩
      contradiction
    have u : W.ban p ⊆ U P p := by
      rw [W.banned y f]; simp [insert_subset_iff,e t.left,e t.right]
    have w : sz (W.ban p) = 2 := by rw [W.banned y f]; simp [sz,t.diff]
    have a := split_size u
    unfold Walk.avail unitDeg; omega
  have b := W.local_size hp
  have a : sz (W.avail P p) ≤ unitDeg P p := Int.ofNat_le.mpr (card_le_card sdiff_subset)
  omega

lemma short_pay (h : Layers P Q) (W : Walk (net h false hd))
    (s : S ⊆ full P Q \ full (P \ W.R) Q) (n : ∀ q ∈ S, N P q ≠ W.R) :
    sz S ≤ sz W.R - 3 := by
  have e : 2 * sz S ≤ ∑ p ∈ W.R, sz (W.avail P p) := by
    have t := sum_le_sum (s:=S) (fun q hq ↦ by
      obtain ⟨_,d,x,hx,u⟩ := lost_full _ (s hq)
      exact W.paid h.L d hx u (n q hq))
    rw [sum_const,nsmul_eq_mul,mul_comm,sum_comm] at t
    exact t.trans (sum_le_sum (fun p _ ↦ W.budget_pay h
      (fun q hq ↦ (lost_full q (s hq)).1) p))
  have b := sum_le_sum (s:=W.R) (fun _ hp ↦ avail_cost h W hp)
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,W.count,sum_const,nsmul_eq_mul] at b
  have k := unit_cost h W
  unfold sz at *
  omega

lemma Tdrop (h : Layers P Q) (W : Walk (net h false hd)) :
    3+T (P \ W.R) Q ≤ T P Q ∨ sz W.R = 3 ∧ 2+T (P \ W.R) Q ≤ T P Q := by
  let L := full P Q \ full (P \ W.R) Q
  have sub : W.R ⊆ P := W.sub
  have r := split_size (full_sub h.L sub Q)
  have a := split_size sub
  unfold T
  by_cases f : ∀ q ∈ L, N P q ≠ W.R
  · have := short_pay h W Subset.rfl f
    unfold L at *
    left; omega
  push Not at f
  obtain ⟨q,hq,eq⟩ := f
  obtain ⟨v,d,p,hp,_⟩ := lost_full q hq
  have card : sz W.R = 3 := by rw [← eq]; exact d
  have t := short_pay h W (S:=L.erase q) (erase_subset _ _) (by
    intro y hy e
    obtain ⟨n,u⟩ := mem_erase.mp hy
    have g := (lost_full y u).1
    obtain ⟨z,hz,l⟩ := exists_mem_ne (show 1 < (N P q).card by unfold deg sz at d; omega) p
    have m : N P q = N P y := eq.trans e.symm
    exact n (common_unique h v g hp hz (m ▸ hp) (m ▸ hz) l.symm).symm)
  have k := card_erase_of_mem hq
  unfold L at *
  right; refine ⟨card,?_⟩
  unfold sz at *
  omega

end ClosePacking
end

/- Use the unit graph for T and the augmented graph for C − 1. -/
open Finset
noncomputable section
namespace ClosePacking
variable {P Q : Points} {p q : Pt}

lemma loneT (h : Layers P Q) (hp : p ∈ P) (l : (netN P Q false p).card ≤ 1) :
    1+T (P \ {p}) Q ≤ T P Q := by
  have u := singleton_subset_iff.mpr hp
  have sub := full_sub h.L u Q
  have e : full P Q = full (P \ {p}) Q := by
    apply Subset.antisymm _ sub
    intro q a
    by_contra b
    obtain ⟨_,d,x,hx,t⟩ := lost_full q (mem_sdiff.mpr ⟨a,b⟩)
    obtain rfl := mem_singleton.mp t
    obtain ⟨y,hy,n⟩ := exists_mem_ne (show 1 < (N P q).card by unfold deg sz at d; omega) x
    obtain ⟨z,hz,k,m⟩ := third (A:=N P q) d.ge x y
    have f : 2 ≤ sz (netN P Q false x) := two
      (netU hp (memU.mpr ⟨Nsub hy,triangle h.L d hx hy n.symm⟩))
      (netU hp (memU.mpr ⟨Nsub hz,triangle h.L d hx hz k.symm⟩)) m.symm
    unfold sz at f; omega
  have t := split_size u
  unfold T
  rw [e]
  unfold sz at *
  rw [card_singleton] at t; omega

lemma loneC (h : Layers P Q) (hp : p ∈ P) (l : (netN P Q true p).card ≤ 1) :
    1+C (P \ {p}) Q ≤ C P Q := by
  have e (q : Pt) (hq : q ∈ N (active P Q) p) :
      q ∈ Q ∧ p ∈ N P q ∧ ∃ y ∈ netN P Q true p, y ∈ N P q ∧ y ≠ p := by
    obtain ⟨a,b⟩ := memN.mp hq
    obtain ⟨v,d⟩ := mem_filter.mp a
    have w : p ∈ N P q := memN.mpr ⟨hp,(ds_comm q p).trans b⟩
    obtain ⟨y,hy,n⟩ := exists_mem_ne (show 1 < (N P q).card by unfold deg sz at d; omega) p
    exact ⟨v,w,y,support h.L v w hy n.symm,hy,n⟩
  have k : deg (active P Q) p ≤ 1 := by
    apply Int.ofNat_le.mpr
    apply card_le_one.mpr
    intro q hq r hr
    obtain ⟨v,a,y,hy,u,n⟩ := e q hq
    obtain ⟨w,b,z,hz,t,_⟩ := e r hr
    obtain rfl := card_le_one.mp l y hy z hz
    exact common_unique h v w a u b t n.symm
  have s := singleton_subset_iff.mpr hp
  have f := pair_loss s Q
  have t := split_size s
  rw [show sz {p} = 1 by simp [sz]] at t
  simp only [cross,sum_singleton] at f
  unfold C
  have u := deg_nonneg (pairs P Q {p}) p
  omega

def Z (P Q : Points) (aug : Bool) := if aug then C P Q-1 else T P Q

lemma Zpos (h : Layers P Q) (hp : P.Nonempty) (aug : Bool) : 1 ≤ Z P Q aug := by
  obtain ⟨_,_,_,_,l,r⟩ := limits h hp
  unfold Z; split <;> omega

lemma Zlow (h : Layers P Q) (hp : p ∈ P) (aug : Bool) (l : (netN P Q aug p).card ≤ 1) :
    1+Z (P \ {p}) Q aug ≤ Z P Q aug := by
  cases aug
  · exact loneT h hp l
  have := loneC h hp l
  simp [Z]; omega

lemma Zhigh (h : Layers P Q) (aug : Bool) {hd : ∀ x ∈ P, 2 ≤ (netN P Q aug x).card}
    (W : Walk (net h aug hd)) :
    3+Z (P \ W.R) Q aug ≤ Z P Q aug ∨
      sz W.R = 3 ∧ 2+Z (P \ W.R) Q aug ≤ Z P Q aug := by
  cases aug
  · exact Tdrop h W
  have := Cdrop h W
  left; simp [Z]; omega

lemma planar (h : Layers P Q) (hp : P.Nonempty) (aug : Bool) :
    12*sz P ≤ cap (D P) (Z P Q aug) := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases c : D P < 3*Z P Q aug
    · have d := Dlower h hp
      by_cases l : ∀ p ∈ P, 2 ≤ (netN P Q aug p).card
      · obtain ⟨W⟩ := exists_walk (g:=net h aug l) hp
        have su : W.R ⊆ P := W.sub
        have szR := split_size su
        have u := W.few
        have v := perimeter h W
        rcases (P \ W.R).eq_empty_or_nonempty with e|n
        · rw [e,show sz (∅ : Points) = 0 by simp [sz]] at szR
          have := stepEnd c; omega
        have hh := h.sub (sdiff_subset : P \ W.R ⊆ P) Subset.rfl
        have t := ih _ (sdiff_ssubset su ⟨_,W.first⟩) hh n
        have r := Dlower hh n
        have s := Zpos hh n aug
        have j := unit_drop h W
        rcases Zhigh h aug W with g|⟨a,g⟩
        · have := stepSix c r s (by omega) (by omega); omega
        have := stepTri c r s (by omega) (by omega); omega
      push Not at l
      obtain ⟨p,a,k⟩ := l
      have w := split_size (singleton_subset_iff.mpr a)
      rw [show sz {p} = 1 by simp [sz]] at w
      have m : (netN P Q aug p).card ≤ 1 := by omega
      rcases (P \ {p}).eq_empty_or_nonempty with e|n
      · rw [e,show sz (∅ : Points) = 0 by simp [sz]] at w
        have v := Zpos h hp aug
        have o := capMonoD v (show 3 ≤ 3 by omega) d
        have r := capMonoZ (show 1 ≤ 1 by omega) (d:=3) v
        norm_num [show cap 3 1 = 12 by decide] at r
        omega
      have hh := h.sub (sdiff_subset : P \ {p} ⊆ P) Subset.rfl
      have t := ih _ (sdiff_ssubset (singleton_subset_iff.mpr a) (singleton_nonempty p)) hh n
      have f := low_drop a m
      have g := Zlow h a aug m
      have := stepD c (Dlower hh n) (Zpos hh n aug) (by omega) (by omega)
      omega
    rw [cap,if_neg c]
    obtain ⟨_,_,a,b,_⟩ := limits h hp
    cases aug <;> simp only [Z,Bool.false_eq_true,if_false,if_true] <;> linarith

end ClosePacking
end

/- The intersection and union of three translates give the full bases and the support.
Removing a maximizer of 2i+j loses at most one full base and at least one support point.
Start with a triangle minus three disjoint balanced corners. Its full bases form a
smaller such triangle, and a translated larger shape contains its support. -/
open Finset
noncomputable section
namespace ClosePacking
abbrev ZP := ℤ × ℤ
abbrev Sites := Finset ZP

def E : ZP := (1,0)
def F : ZP := (0,1)
def back (A : Sites) (v : ZP) := A.image (· - v)
def lo (A : Sites) := A ∩ back A E ∩ back A F
def hi (A : Sites) := A ∪ back A E ∪ back A F

@[simp] lemma back_mem {A : Sites} {v p : ZP} : p ∈ back A v ↔ p+v ∈ A := by
  simp [back, sub_eq_iff_eq_add]

lemma back_sz (A : Sites) (v : ZP) : sz (back A v) = sz A := by
  unfold sz back
  rw [card_image_of_injective _ (fun _ _ h ↦ sub_left_inj.mp h)]

lemma crop {A : Sites} {n : ℕ} (h : n ≤ A.card) :
    ∃ B : Sites, B.card = n ∧ sz B - sz (lo B) ≤ sz A - sz (lo A) ∧
      sz (hi B) - sz B ≤ sz (hi A) - sz A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases h.eq_or_lt with e|l
    · exact ⟨A,e.symm,le_rfl,le_rfl⟩
    obtain ⟨p,hp,hm⟩ := exists_max_image A (fun p ↦ 2*p.1+p.2)
      (card_pos.mp (by omega))
    let B := A.erase p
    have cb : B.card = A.card - 1 := card_erase_of_mem hp
    have hp' : p ∉ hi B := by
      simp only [hi, B, mem_union, back_mem, mem_erase]
      rintro ((⟨ne,_⟩|⟨_,hx⟩)|⟨_,hx⟩)
      · exact ne rfl
      · have := hm _ hx
        simp [E] at this
      have := hm _ hx
      simp [F] at this
    have hv : insert p (hi B) ⊆ hi A := by
      simp only [hi, B, subset_iff, mem_insert, mem_union, back_mem, mem_erase]
      grind
    have hl : lo A ⊆ insert (p-E) (lo B) := by
      simp only [lo, B, subset_iff, mem_insert, mem_inter, back_mem, mem_erase]
      rintro x ⟨⟨hx,he⟩,hf⟩
      have t := hm _ he
      by_cases v : x + E = p
      · exact Or.inl (eq_sub_iff_add_eq.mpr v)
      right
      refine ⟨⟨⟨?_,hx⟩,v,he⟩,?_,hf⟩
      · intro e; rw [← e] at t; simp [E] at t
      intro e; rw [← e] at t; simp [E,F] at t; omega
    have u := card_le_card hv
    rw [card_insert_of_notMem hp'] at u
    have v := (card_le_card hl).trans (card_insert_le _ _)
    obtain ⟨D,hd,hd₁,hd₂⟩ := ih B (erase_ssubset hp) (by omega)
    exact ⟨D,hd,by unfold sz at *; omega,by unfold sz at *; omega⟩

def triSet (a : ℤ) : Sites :=
  ((Ico 0 a) ×ˢ (Ico 0 a)).filter (fun p ↦ p.1+p.2 < a)

@[simp] lemma mem_tri {x : ZP} {a : ℤ} :
    x ∈ triSet a ↔ 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 < a := by
  simp only [triSet, mem_filter, mem_product, mem_Ico]
  omega

lemma triSize (a : ℤ) (ha : 0 ≤ a) : 2*sz (triSet a) = a*(a+1) := by
  induction a, ha using Int.leInduction with
  | base =>
    have h : triSet 0 = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr; intro x; rw [mem_tri]; omega
    simp [h,sz]
  | succ a ha ih =>
    let col : Sites := (Ico 0 (a+1)).image (fun i ↦ (0,i))
    have hc (x : ZP) : x ∈ col ↔ x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 < a+1 := by
      obtain ⟨x,y⟩ := x
      simp [col, eq_comm]; tauto
    have he : triSet (a+1) = col ∪ back (triSet a) (-E) := by
      ext x
      simp only [mem_union, hc, mem_tri, back_mem, E, Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg]
      omega
    have hd : Disjoint col (back (triSet a) (-E)) := by
      simp only [disjoint_left, hc, back_mem, mem_tri, E, Prod.fst_add, Prod.snd_add,
        Prod.fst_neg, Prod.snd_neg]
      intros; omega
    have cc : sz col = a+1 := by
      unfold sz col
      rw [card_image_of_injective _ (by intro x y e; exact congrArg Prod.snd e),
        Int.card_Ico]
      omega
    have he' : sz (triSet (a+1)) = sz col + sz (back (triSet a) (-E)) := by
      unfold sz; rw [he,card_union_of_disjoint hd, Nat.cast_add]
    rw [he',cc,back_sz]
    linarith

def shape (a u v w : ℤ) : Sites :=
  (triSet a).filter (fun p ↦ p.1 < a-u ∧ p.2 < a-v ∧ w ≤ p.1+p.2)

@[simp] lemma mem_shape {x : ZP} {a u v w : ℤ} :
    x ∈ shape a u v w ↔ (0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 < a) ∧
      x.1 < a-u ∧ x.2 < a-v ∧ w ≤ x.1+x.2 := by
  simp [shape]

lemma shapeSize {a u v w : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (huv : u+v ≤ a) (huw : u+w ≤ a) (hvw : v+w ≤ a) :
    2*sz (shape a u v w) = a*(a+1)-u*(u+1)-v*(v+1)-w*(w+1) := by
  let U := back (triSet u) (u-a,0)
  let V := back (triSet v) (0,v-a)
  let W := triSet w
  let S := shape a u v w
  have he : triSet a = S ∪ U ∪ V ∪ W := by
    ext x
    simp only [U,V,W,S,mem_union,back_mem,mem_tri,mem_shape,Prod.fst_add,Prod.snd_add]
    omega
  have h₁ : Disjoint S U := by
    simp only [disjoint_left,U,S,back_mem,mem_tri,mem_shape,Prod.fst_add,Prod.snd_add]
    intros; omega
  have h₂ : Disjoint (S ∪ U) V := by
    simp only [disjoint_left,U,S,V,mem_union,back_mem,mem_tri,mem_shape,Prod.fst_add,Prod.snd_add]
    intros; omega
  have h₃ : Disjoint (S ∪ U ∪ V) W := by
    simp only [disjoint_left,U,S,V,W,mem_union,back_mem,mem_tri,mem_shape,Prod.fst_add,Prod.snd_add]
    intros; omega
  have eq : sz (triSet a) = sz S + sz U + sz V + sz W := by
    unfold sz
    rw [he,card_union_of_disjoint h₃,card_union_of_disjoint h₂,card_union_of_disjoint h₁]
    push_cast; rfl
  unfold S U V W at eq
  rw [back_sz,back_sz] at eq
  linarith only [eq,triSize a (by omega),triSize u hu,triSize v hv,triSize w hw]

lemma lattice {a b : ℤ} {m : ℕ} (_ha : 1 ≤ a) (h : b ≤ 2*a) (k : a ≤ 2*b-3)
    (hm : 6*(m:ℤ) ≤ mass a b) :
    ∃ A : Sites, A.card = m ∧ sz A - sz (lo A) ≤ a ∧ sz (hi A) - sz A ≤ b := by
  let u := (2*a-b)/3
  let v := (2*a-b+1)/3
  let w := (2*a-b+2)/3
  have cuts : 0 ≤ u ∧ u ≤ v ∧ v ≤ w ∧ w ≤ u+1 ∧ v+w ≤ a-1 ∧ u+v+w = 2*a-b := by
    unfold u v w; omega
  let A := shape a u v w
  have e := shapeSize (u:=u) (v:=v) (w:=w) (a:=a) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  have l : lo A = shape (a-1) u v w := by
    ext
    simp only [A,lo,mem_inter,back_mem,mem_shape,E,F,Prod.fst_add,Prod.snd_add]
    omega
  have r : hi A ⊆ back (shape (a+2) (u+1) (v+1) (w+1)) (1,1) := by
    simp only [A,hi,subset_iff,mem_union,back_mem,mem_shape,E,F,Prod.fst_add,Prod.snd_add]
    intros; omega
  have lc : sz A - sz (lo A) ≤ a := by
    unfold A at *
    rw [l]
    linarith only [e, shapeSize (u:=u) (v:=v) (w:=w) (a:=a-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  have rc : sz (hi A) - sz A ≤ b := by
    have hr : sz (hi A) ≤ sz (back (shape (a+2) (u+1) (v+1) (w+1)) (1,1)) :=
      Int.ofNat_le.mpr (card_le_card r)
    rw [back_sz] at hr
    have r' := shapeSize (u:=u+1) (v:=v+1) (w:=w+1) (a:=a+2)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have eq : u+v+w = 2*a-b := by omega
    unfold A at *
    linarith only [hr,r',e,eq]
  have card : m ≤ A.card := by
    have iden : mass a b - 6*sz A = (u-v)^2+(v-w)^2+(w-u)^2 := by
      unfold A mass
      rw [show b = 2*a-(u+v+w) by omega]
      linarith only [e]
    have d : (u-v)^2+(v-w)^2+(w-u)^2 ≤ 3 := by
      have t (x : ℤ) (hx : -1 ≤ x ∧ x ≤ 1) : x^2 ≤ 1 := by
        nlinarith [mul_nonneg (show 0 ≤ x+1 by omega) (show 0 ≤ 1-x by omega)]
      linarith only [t (u-v) (by omega), t (v-w) (by omega), t (w-u) (by omega)]
    unfold sz at *
    omega
  obtain ⟨B,hB,uB,vB⟩ := crop card
  exact ⟨B,hB,uB.trans lc,vB.trans rc⟩

end ClosePacking
end

/- Order bases by multiplicity. The nested sets of bases of score at least 3, 2, 1
are the intersection, middle and union. Their sizes also give the internal edge count. -/
open Finset
namespace ClosePacking
def middle (X Y Z : Sites) := (X ∪ Y) ∩ Z ∪ X ∩ Y

lemma cUI (X Y : Sites) : sz (X ∪ Y) + sz (X ∩ Y) = sz X + sz Y := by
  exact_mod_cast card_union_add_card_inter X Y

lemma tier (X Y Z : Sites) :
    sz (X ∩ Y ∩ Z) + sz (middle X Y Z) + sz (X ∪ Y ∪ Z) = sz X + sz Y + sz Z := by
  have e : (X ∪ Y) ∩ Z ∩ (X ∩ Y) = X ∩ Y ∩ Z := by ext; simp; tauto
  have h := cUI ((X ∪ Y) ∩ Z) (X ∩ Y)
  rw [e] at h
  unfold middle
  linarith only [h,cUI X Y,cUI (X ∪ Y) Z]

lemma splits (A B : Sites) :
    sz (B ∩ A) + sz (B ∩ back A E) + sz (B ∩ back A F) =
      sz (B ∩ lo A) + sz (B ∩ middle A (back A E) (back A F)) + sz (B ∩ hi A) := by
  rw [← tier]
  unfold middle lo hi
  congr 2 <;> first | rfl | congr 1
  all_goals first | rfl | apply Finset.ext; intro x; simp only [mem_union, mem_inter]; tauto

lemma total (A : Sites) :
    sz (lo A) + sz (middle A (back A E) (back A F)) + sz (hi A) = 3*sz A := by
  unfold lo hi
  rw [tier, back_sz, back_sz]
  ring

lemma middleSize (X Y Z : Sites) :
    sz (X ∩ Y) + sz (X ∩ Z) + sz (Y ∩ Z) = sz (middle X Y Z) + 2*sz (X ∩ Y ∩ Z) := by
  have e : (X ∪ Y) ∩ Z ∩ (X ∩ Y) = X ∩ Y ∩ Z := by ext; simp; tauto
  have h := cUI ((X ∪ Y) ∩ Z) (X ∩ Y)
  rw [e] at h
  have h' := cUI (X ∩ Z) (Y ∩ Z)
  rw [show X ∩ Z ∪ Y ∩ Z = (X ∪ Y) ∩ Z by ext; simp; tauto,
    show X ∩ Z ∩ (Y ∩ Z) = X ∩ Y ∩ Z by ext; simp] at h'
  unfold middle
  linarith only [h,h']

lemma internal (A : Sites) :
    sz (A ∩ back A E) + sz (A ∩ back A F) + sz (A ∩ back A (1,-1)) =
      3*sz A + sz (lo A) - sz (hi A) := by
  have t : back A E ∩ back A F = back (A ∩ back A (1,-1)) F := by
    ext x
    simp only [mem_inter, back_mem, add_assoc, show F+(1,-1) = E by decide]
    tauto
  have e := middleSize A (back A E) (back A F)
  rw [t,back_sz] at e
  unfold lo
  have h := total A
  unfold lo at h
  linarith only [e,h]

lemma between {X Y : Sites} (h : X ⊆ Y) {n : ℕ} (l : X.card ≤ n) (r : n ≤ Y.card) :
    ∃ B : Sites, X ⊆ B ∧ B ⊆ Y ∧ B.card = n := by
  obtain ⟨C,hC,c⟩ := exists_subset_card_eq (s:=Y \ X) (n:=n-X.card)
    (by rw [card_sdiff_of_subset h]; omega)
  have g : Disjoint C X := disjoint_left.mpr fun _ ht ↦ (mem_sdiff.mp (hC ht)).2
  exact ⟨C ∪ X,subset_union_right,union_subset (hC.trans sdiff_subset) h,by
    rw [card_union_of_disjoint g,c]; omega⟩

lemma chooseTier (A : Sites) (n : ℕ) (g : ℤ)
    (h₀ : g ≤ 3*n) (h₁ : g ≤ 2*n + sz (lo A))
    (h₂ : g ≤ n + 3*sz A - sz (hi A)) (h₃ : g ≤ 3*sz A) :
    ∃ B : Sites, B.card = n ∧
      g ≤ sz (B ∩ A) + sz (B ∩ back A E) + sz (B ∩ back A F) := by
  let X := lo A
  let Y := middle A (back A E) (back A F)
  let Z := hi A
  have p : X ⊆ Y := by
    simp only [X,Y,lo,middle,subset_iff,mem_union,mem_inter]; tauto
  have q : Y ⊆ Z := by
    simp only [Y,Z,hi,middle,subset_iff,mem_union,mem_inter]; tauto
  have t : sz X + sz Y + sz Z = 3*sz A := total A
  change g ≤ 2*n + sz X at h₁
  change g ≤ n + 3*sz A - sz Z at h₂
  suffices ∃ B : Sites, B.card = n ∧ g ≤ sz (B ∩ X) + sz (B ∩ Y) + sz (B ∩ Z) by
    simpa only [splits] using this
  rcases le_total n X.card with l|l
  · obtain ⟨B,b,c⟩ := exists_subset_card_eq l
    refine ⟨B,c,?_⟩
    rw [inter_eq_left.mpr b,inter_eq_left.mpr (b.trans p),inter_eq_left.mpr (b.trans (p.trans q))]
    unfold sz at *; omega
  rcases le_total n Y.card with r|r
  · obtain ⟨B,b,a,c⟩ := between p l r
    refine ⟨B,c,?_⟩
    rw [inter_eq_right.mpr b,inter_eq_left.mpr a,inter_eq_left.mpr (a.trans q)]
    unfold sz at *; omega
  rcases le_total n Z.card with s|s
  · obtain ⟨B,b,a,c⟩ := between q r s
    refine ⟨B,c,?_⟩
    rw [inter_eq_right.mpr (p.trans b),inter_eq_right.mpr b,inter_eq_left.mpr a]
    unfold sz at *; omega
  let W : Sites := (range n).image (fun i : ℕ ↦ ((i:ℤ),0))
  have w : n ≤ (W ∪ Z).card := by
    have u : W.card = n := by
      unfold W
      rw [card_image_of_injective _ (by intro i j e; simpa using congrArg Prod.fst e),card_range]
    exact u.ge.trans (card_le_card subset_union_left)
  obtain ⟨B,b,_,c⟩ := between subset_union_right s w
  refine ⟨B,c,?_⟩
  rw [inter_eq_right.mpr ((p.trans q).trans b),inter_eq_right.mpr (q.trans b),
    inter_eq_right.mpr b]
  omega

lemma asCount (B A : Sites) (v : ZP) :
    (∑ x ∈ B, if x+v ∈ A then (1 : ℝ) else 0) = (sz (B ∩ back A v) : ℝ) := by
  have : B ∩ back A v = B.filter (fun x ↦ x+v ∈ A) := by ext; simp
  rw [this, ← sum_filter]
  simp [sz]

end ClosePacking

/- Combine the two comparisons and convert the counts to real numbers. -/
open Finset
noncomputable section
namespace ClosePacking
variable {P Q : Points}

lemma steps (h : SepSet P) (Q : Points) :
    cross P Q ≤ 2*sz Q + sz P - T P Q ∧ cross P Q ≤ sz Q + 2*sz P - C P Q := by
  rw [flip_cross]
  unfold cross T full C
  rw [cardinal]
  have a := sum_le_sum (s:=Q) (f:=deg P) (g:=fun q ↦ 2 + if deg P q = 3 then (1:ℤ) else 0)
    (by intro q _; have := deg_le h q; split <;> omega)
  have b := sum_le_sum (s:=Q) (f:=deg P) (g:=fun q ↦ 1 + max 0 (deg P q-1))
    (by intro q _; omega)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at a b
  unfold sz; omega

lemma deficits (h : Layers P Q) (hp : P.Nonempty) :
    ∃ A : Sites, A.card = P.card ∧
      sz A - sz (lo A) ≤ T P Q ∧ sz (hi A) - sz A ≤ C P Q ∧
      sz (hi A) - sz (lo A) ≤ D P := by
  obtain ⟨c,e,_,_,a,b⟩ := limits h hp
  have f : 12*sz P ≤ cap (D P) (min (T P Q) (C P Q-1)) := by
    rcases min_choice (T P Q) (C P Q-1) with g|g
    · rw [g]; exact planar h hp false
    rw [g]; exact planar h hp true
  have p : 1 ≤ sz P := by have := card_pos.mpr hp; unfold sz; omega
  obtain ⟨x,y,hx,_,u,v,d,l,r,m⟩ := select p (Dlower h hp) a b c e f
  obtain ⟨A,k,s,t⟩ := lattice (m:=P.card) hx l r m
  exact ⟨A,k,s.trans u,t.trans v,by omega⟩

lemma compare (h : Layers P Q) (hp : P.Nonempty) :
    ∃ A B : Sites, A.card = P.card ∧ B.card = Q.card ∧
      twice P+2*cross P Q ≤
      2*(sz (A ∩ back A E) + sz (A ∩ back A F) + sz (A ∩ back A (1,-1))) +
      2*(sz (B ∩ A) + sz (B ∩ back A E) + sz (B ∩ back A F)) := by
  obtain ⟨A,k,u,v,d⟩ := deficits h hp
  have e : sz A = sz P := by unfold sz; rw [k]
  have l := cross_le h.R P
  have r := cross_le h.L Q
  rw [flip_cross] at r
  obtain ⟨a,b⟩ := steps h.L Q
  obtain ⟨B,hB,hg⟩ := chooseTier A Q.card (cross P Q)
    r (by change _ ≤ 2*sz Q + _; omega) (by change _ ≤ sz Q + _ - _; omega) (by omega)
  refine ⟨A,B,k,hB,?_⟩
  rw [internal]
  unfold D at d
  have := parity P
  omega

lemma realEdges (P Q : Points) (r : ℝ) :
    (∑ p ∈ P, ∑ q ∈ Q, if ds p q = r then (1:ℝ) else 0) =
      ((∑ p ∈ P, sz (nbr Q r p) : ℤ) : ℝ) := by
  simp only [nbr,cardinal,Int.cast_sum,Int.cast_ite,Int.cast_one,Int.cast_zero]

end ClosePacking
end

open ClosePacking in
theorem OMA.solution : OMA.R_truncated_octahedron_clusters_most_contacts_R2.H2 := by
  unfold OMA.R_truncated_octahedron_clusters_most_contacts_R2.H2
  intro D₀ E₀ S₀ C₀ P Q m hP hQ hPQ
  obtain ⟨A,B,a,b,h⟩ := ClosePacking.compare (P:=P) (Q:=Q) ⟨hP,hQ,hPQ⟩ (card_pos.mp m)
  refine ⟨A,B,a,b,?_⟩
  change (∑ p ∈ P, ∑ q ∈ P, if ds p q = 1 then (1:ℝ) else 0) / 2 +
    (∑ p ∈ P, ∑ q ∈ Q, if ds p q = 1/3 then (1:ℝ) else 0) ≤ _
  rw [realEdges,realEdges]
  unfold C₀
  rw [asCount,asCount,asCount,asCount,asCount,asCount,
    show back A (0,0) = A by change back A 0 = A; ext; simp]
  change ((twice P : ℝ) / 2 + (cross P Q : ℝ)) ≤
    ((sz (A ∩ back A E) : ℝ) + sz (A ∩ back A F) + sz (A ∩ back A (1,-1))) +
    ((sz (B ∩ A) : ℝ) + sz (B ∩ back A E) + sz (B ∩ back A F))
  have r := (Int.cast_le (R:=ℝ)).mpr h
  push_cast at r ⊢
  linarith only [r]
