import OMAReductions.R_mo_168940_R1

/-!
# A decision procedure for bounded surface substitutions

John R Ramsden posed MathOverflow question 168940. The Lean statement is
by @chenyangsu (#329282) and the reduction by @MonMothma1ABY (#419718).
Proof of the bounded test by @deetilya.

We solve finite systems over the algebraic closure of the rationals by
searching simultaneously for a parametrization and an ideal certificate.
Surjective representations let us prove the algorithms primitive recursive
on arbitrary names, even when decoding collects repeated monomials.
The only unbounded search is in the general system solver.

The geometric part uses one polynomial quotient for each divisibility
condition and a point on the hypersurface for each nonvanishing condition.
At positive height we restrict only the coefficients of the proposed maps.
-/

noncomputable section
open MvPolynomial OMA.S_mo_168940 OMA.R_mo_168940_R1
open scoped Classical
namespace SurfTest

/-! ## Representations and primitive recursion -/

section
/- A representation may have many names for the same object. All operations
   below work uniformly on arbitrary names. -/
class Rep (α : Type) where
  name : Type
  pc : Primcodable name
  read : name → α
  onto : Function.Surjective read

abbrev Nm (α : Type) [Rep α] := Rep.name α
instance (α : Type) [Rep α] : Primcodable (Nm α) := Rep.pc
abbrev val {α : Type} [Rep α] : Nm α → α := Rep.read

abbrev plain (α : Type) [Primcodable α] : Rep α := ⟨α, inferInstance, id, Function.surjective_id⟩
instance : Rep ℕ := plain _
instance : Rep ℤ := plain _
instance {n : ℕ} : Rep (Fin n) := plain _
instance : Rep Prop :=
  ⟨Bool, inferInstance, fun b => b = true, fun p => ⟨decide p, propext (decide_eq_true_iff)⟩⟩

variable {α β γ δ : Type} [Rep α] [Rep β] [Rep γ] [Rep δ]

instance : Rep (α × β) where
  name := Nm α × Nm β
  pc := inferInstanceAs (Primcodable (Nm α × Nm β))
  read := fun p => (val p.1, val p.2)
  onto := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := Rep.onto a
    obtain ⟨y,rfl⟩ := Rep.onto b
    exact ⟨(x,y),rfl⟩

instance : Rep (List α) where
  name := List (Nm α)
  pc := inferInstanceAs (Primcodable (List (Nm α)))
  read := List.map val
  onto := by
    intro l
    induction l with
    | nil => exact ⟨[],rfl⟩
    | cons a l ih =>
      obtain ⟨x,rfl⟩ := Rep.onto a
      obtain ⟨y,rfl⟩ := ih
      exact ⟨x::y,rfl⟩

def Pr (f : α → β) : Prop :=
  ∃ g : Nm α → Nm β, Primrec g ∧ ∀ x, val (g x) = f (val x)

theorem pid : Pr (@id α) := ⟨id, Primrec.id, fun _ => rfl⟩
theorem pf : Pr (@Prod.fst α β) :=
  ⟨@Prod.fst (Nm α) (Nm β), Primrec.fst, fun _ => rfl⟩
theorem ps : Pr (@Prod.snd α β) :=
  ⟨@Prod.snd (Nm α) (Nm β), Primrec.snd, fun _ => rfl⟩
theorem pk (b : β) : Pr (fun _ : α => b) := by
  obtain ⟨x,rfl⟩ := Rep.onto b
  exact ⟨_, Primrec.const x, fun _ => rfl⟩

namespace Pr
variable {f : α → β} {g : α → γ}
theorem eq (h : Pr f) {f' : α → β} (e : ∀ x, f x = f' x) : Pr f' :=
  funext e ▸ h
theorem comp {u : β → γ} (hu : Pr u) (hf : Pr f) : Pr (fun x => u (f x)) := by
  obtain ⟨v,hv,ev⟩ := hu
  obtain ⟨a,ha,ea⟩ := hf
  exact ⟨_,hv.comp ha,fun x => (ev _).trans (congrArg u (ea x))⟩
theorem pair (hf : Pr f) (hg : Pr g) : Pr (fun x => (f x,g x)) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  exact ⟨fun x => (a x,b x),ha.pair hb,fun x => Prod.ext (ea x) (eb x)⟩
theorem fst {u : α → β × γ} (h : Pr u) : Pr (fun x => (u x).1) := pf.comp h
theorem snd {u : α → β × γ} (h : Pr u) : Pr (fun x => (u x).2) := ps.comp h
theorem lift (h : Pr f) : Pr (fun x : α × γ => f x.1) := h.comp pf
theorem on {u : β → γ → δ} (h : Pr (fun p : β × γ => u p.1 p.2))
    (hf : Pr f) (hg : Pr g) : Pr (fun x => u (f x) (g x)) := h.comp (hf.pair hg)

theorem test {p : α → Prop} :
    Pr p ↔ ∃ b : Nm α → Bool, Primrec b ∧ ∀ x, b x = true ↔ p (val x) := by
  change (∃ b : Nm α → Bool, Primrec b ∧ ∀ x, (b x = true) = p (val x)) ↔ _
  simp only [eq_iff_iff]
theorem branch {p : α → Prop} [DecidablePred p] {t : α → β}
    (hp : Pr p) (hf : Pr f) (ht : Pr t) :
    Pr (fun x => if p x then f x else t x) := by
  obtain ⟨b,hb,eb⟩ := test.mp hp
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨c,hc,ec⟩ := ht
  refine ⟨_,Primrec.cond hb ha hc,fun x => ?_⟩
  dsimp only
  cases e : b x with
  | true => rw [if_pos ((eb x).mp e)]; exact ea _
  | false => rw [if_neg (mt (eb x).mpr (by simp [e]))]; exact ec _
theorem conj {p q : α → Prop} (hp : Pr p) (hq : Pr q) :
    Pr (fun x => p x ∧ q x) :=
  (hp.branch hq (pk False)).eq fun x => by simp
theorem negp {p : α → Prop} (hp : Pr p) : Pr (fun x => ¬p x) :=
  (hp.branch (pk False) (pk True)).eq fun x => by simp
theorem disj {p q : α → Prop} (hp : Pr p) (hq : Pr q) :
    Pr (fun x => p x ∨ q x) :=
  (hp.branch (pk True) hq).eq fun x => by by_cases h : p x <;> simp [h]

theorem cons {l : α → List β} (hf : Pr f) (hl : Pr l) :
    Pr (fun x => f x :: l x) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hl
  refine ⟨fun x => a x :: b x,Primrec.list_cons.comp ha hb,fun x => ?_⟩
  exact congrArg₂ List.cons (ea x) (eb x)

theorem fold {l : α → List β} {u : α → β → γ → γ}
    (hl : Pr l) (hg : Pr g)
    (hu : Pr (fun x : α × β × γ => u x.1 x.2.1 x.2.2)) :
    Pr (fun x => (l x).foldr (u x) (g x)) := by
  obtain ⟨a,ha,ea⟩ := hl
  obtain ⟨b,hb,eb⟩ := hg
  obtain ⟨c,hc,ec⟩ := hu
  let v := fun (x : Nm α) (y : Nm β × Nm γ) => c (x,y)
  have hv : Primrec₂ v := hc
  have hd : Primrec (fun x => (a x : List (Nm β)).foldr (fun i j => v x (i,j)) (b x)) :=
    Primrec.list_foldr ha hb hv
  refine ⟨_,hd,fun x => ?_⟩
  dsimp only
  rw [← ea x]
  change val (List.foldr _ _ (a x : List (Nm β))) =
    List.foldr _ _ (List.map val (a x : List (Nm β)))
  induction (a x : List (Nm β)) with
  | nil => exact eb x
  | cons i l ih =>
    rw [List.foldr_cons, List.map_cons, List.foldr_cons, ← ih]
    exact ec (x,i,_)

theorem map {l : α → List β} {u : α → β → γ} (hl : Pr l)
    (hu : Pr (fun x : α × β => u x.1 x.2)) :
    Pr (fun x => (l x).map (u x)) := by
  obtain ⟨a,ha,ea⟩ := hl
  obtain ⟨b,hb,eb⟩ := hu
  have hc : Primrec₂ (fun (x : Nm α) (i : Nm β) => b (x,i)) := hb
  refine ⟨_,Primrec.list_map ha hc,fun x => ?_⟩
  dsimp only
  rw [← ea x]
  change List.map val ((a x : List (Nm β)).map _) = List.map _ (List.map val (a x : List (Nm β)))
  simp only [List.map_map]
  exact List.map_congr_left fun i _ => eb (x,i)
end Pr

end

/-! ## Transfer along surjections -/

section
variable {α β γ δ : Type} [Rep α] [Rep β] [Rep γ] [Rep δ]

/-- Transport a representation through a surjection. -/
abbrev via {A B : Type} [Rep A] (u : A → B) (h : Function.Surjective u) : Rep B :=
  ⟨Nm A, inferInstance, fun x => u (val x), h.comp Rep.onto⟩

theorem up {A B : Type} [Rep A] (u : A → B) (h : Function.Surjective u) :
    letI := via u h
    Pr u := by
  let _ := via u h
  exact ⟨@id (Nm A),Primrec.id,fun _ => rfl⟩

theorem down {A B : Type} [Rep A] (u : A → B) (h : Function.Surjective u)
    {f : B → γ} (hf : Pr (fun x => f (u x))) :
    letI := via u h
    Pr f := hf

theorem down2 {A B : Type} [Rep A] (u : A → B) (h : Function.Surjective u)
    {f : B × γ → δ} (hf : Pr (fun x : A × γ => f (u x.1,x.2))) :
    letI := via u h
    Pr f := hf

theorem downBoth {A B : Type} [Rep A] (u : A → B) (h : Function.Surjective u)
    {f : B × B → γ} (hf : Pr (fun x : A × A => f (u x.1,u x.2))) :
    letI := via u h
    Pr f := hf

class PEq (A : Type) [Rep A] : Prop where
  ok : Pr (fun x : A × A => x.1 = x.2)
class PAdd (A : Type) [Rep A] [Add A] : Prop where
  ok : Pr (fun x : A × A => x.1 + x.2)
class PMul (A : Type) [Rep A] [Mul A] : Prop where
  ok : Pr (fun x : A × A => x.1 * x.2)

instance : PEq ℕ := ⟨Pr.test.mpr ⟨_,(Primrec.eq (α := ℕ)).decide,fun _ => decide_eq_true_iff⟩⟩
instance {n : ℕ} : PEq (Fin n) :=
  ⟨Pr.test.mpr ⟨_,(Primrec.eq (α := Fin n)).decide,fun _ => decide_eq_true_iff⟩⟩
instance : PAdd ℕ := ⟨⟨_,Primrec.nat_add,fun _ => rfl⟩⟩
instance : PMul ℕ := ⟨⟨_,Primrec.nat_mul,fun _ => rfl⟩⟩

namespace Pr
variable {f g : α → β} {m n : α → ℕ} {l : α → List β}

theorem same [PEq β] (hf : Pr f) (hg : Pr g) :
    Pr (fun x => f x = g x) := PEq.ok.comp (hf.pair hg)
theorem add [Add β] [PAdd β] (hf : Pr f) (hg : Pr g) :
    Pr (fun x => f x + g x) := PAdd.ok.comp (hf.pair hg)
theorem mul [Mul β] [PMul β] (hf : Pr f) (hg : Pr g) :
    Pr (fun x => f x * g x) := PMul.ok.comp (hf.pair hg)
theorem subN (hm : Pr m) (hn : Pr n) : Pr (fun x => m x - n x) :=
  show Pr (fun x => (m x,n x).1 - (m x,n x).2) from
  (show Pr (fun x : ℕ × ℕ => x.1 - x.2) from ⟨_, Primrec.nat_sub,fun _ => rfl⟩).comp (hm.pair hn)
theorem le (hm : Pr m) (hn : Pr n) : Pr (fun x => m x ≤ n x) :=
  ((hm.subN hn).same (pk 0)).eq fun _ => propext Nat.sub_eq_zero_iff_le
theorem range (hm : Pr m) : Pr (fun x => List.range (m x)) := by
  suffices ht : Pr List.range from ht.comp hm
  refine ⟨List.range,Primrec.list_range,fun x => ?_⟩
  change List.map id _ = _
  exact List.map_id _
theorem sum [AddMonoid β] [PAdd β] (hl : Pr l) : Pr (fun x => (l x).sum) := by
  refine (hl.fold (u := fun _ a b => a + b) (pk (0 : β)) (ps.fst.add ps.snd)).eq fun x => ?_
  induction l x <;> simp [*]
theorem prod [Monoid β] [PMul β] (hl : Pr l) : Pr (fun x => (l x).prod) := by
  refine (hl.fold (u := fun _ a b => a * b) (pk (1 : β)) (ps.fst.mul ps.snd)).eq fun x => ?_
  induction l x <;> simp [*]
theorem pow [Monoid β] [PMul β] (hf : Pr f) (hn : Pr n) :
    Pr (fun x => f x ^ n x) := by
  refine ((hn.range.map (u := fun x _ => f x) hf.lift).prod).eq fun x => ?_
  simp
theorem all {p : α → β → Prop} (hl : Pr l)
    (hp : Pr (fun x : α × β => p x.1 x.2)) :
    Pr (fun x => ∀ i ∈ l x, p x i) := by
  refine (hl.fold (u := fun x i r => p x i ∧ r) (pk True)
    ((hp.comp (pf.pair ps.fst)).conj ps.snd)).eq fun x => ?_
  induction l x <;> simp [*]
theorem mem [PEq β] (hf : Pr f) (hl : Pr l) :
    Pr (fun x => f x ∈ l x) := by
  refine (hl.fold (u := fun x i r => f x = i ∨ r) (pk False)
    ((hf.lift.same ps.fst).disj ps.snd)).eq fun x => ?_
  induction l x <;> simp [*]
theorem append {k : α → List β} (hl : Pr l) (hk : Pr k) :
    Pr (fun x => l x ++ k x) := by
  refine (hl.fold (u := fun _ i r => i :: r) hk (ps.fst.cons ps.snd)).eq fun x => ?_
  simp
theorem flat {u : α → β → List γ} (hl : Pr l)
    (hu : Pr (fun x : α × β => u x.1 x.2)) :
    Pr (fun x => (l x).flatMap (u x)) := by
  refine (hl.fold (u := fun x i r => u x i ++ r) (pk [])
    ((hu.comp (pf.pair ps.fst)).append ps.snd)).eq fun x => ?_
  induction l x <;> simp [*]

end Pr

instance [PEq α] [PEq β] : PEq (α × β) :=
  ⟨((pf.fst.same ps.fst).conj (pf.snd.same ps.snd)).eq fun _ => propext Prod.ext_iff.symm⟩

theorem fsOnto (A : Type) [DecidableEq A] :
    Function.Surjective (@List.toFinset A _) :=
  fun s => ⟨s.toList, Finset.toList_toFinset _⟩

instance : Rep (Finset α) := via List.toFinset (fsOnto α)
theorem pfs {l : α → List β} (hl : Pr l) :
    Pr (fun x => (l x).toFinset) := (up List.toFinset (fsOnto β)).comp hl

namespace Pr
variable {s t : α → Finset β} {f : α → β}

theorem oneSet (hf : Pr f) : Pr (fun x => ({f x} : Finset β)) :=
  (pfs (hf.cons (pk []))).eq fun _ => by simp
theorem union (hs : Pr s) (ht : Pr t) :
    Pr (fun x => s x ∪ t x) := by
  suffices h : Pr (fun a : Finset β × Finset β => a.1 ∪ a.2) from h.comp (hs.pair ht)
  apply downBoth List.toFinset (fsOnto β)
  exact (pfs (pf.append ps)).eq fun _ => by simp
theorem bi {u : α → β → Finset γ} (hs : Pr s)
    (hu : Pr (fun x : α × β => u x.1 x.2)) :
    Pr (fun x => (s x).biUnion (u x)) := by
  suffices h : Pr (fun x : Finset β × α => x.1.biUnion (u x.2)) from h.comp (hs.pair pid)
  apply down2 List.toFinset (fsOnto β)
  refine (pf.fold (u := fun x i r => u x.2 i ∪ r) (pk (∅ : Finset γ))
    ((hu.comp (pf.snd.pair ps.fst)).union ps.snd)).eq ?_
  rintro ⟨l,x⟩
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons, List.toFinset_cons, Finset.biUnion_insert, ih]
theorem every {p : α → β → Prop} (hs : Pr s)
    (hp : Pr (fun x : α × β => p x.1 x.2)) :
    Pr (fun x => ∀ i ∈ s x, p x i) := by
  suffices h : Pr (fun x : Finset β × α => ∀ i ∈ x.1, p x.2 i) from h.comp (hs.pair pid)
  apply down2 List.toFinset (fsOnto β)
  exact (pf.all (p := fun x i => p x.2 i) (hp.comp (pf.snd.pair ps))).eq fun _ => by simp

end Pr

end

/-! ## Finite products and rational arithmetic -/

section
variable {α β γ : Type} [Rep α] [Rep β] [Rep γ]
namespace Pr
variable {l : α → List β} {s : α → Finset β}

theorem dedup [PEq β] (hl : Pr l) : Pr (fun x => (l x).dedup) := by
  refine (hl.fold (u := fun _ i r => if i ∈ r then r else i :: r) (pk ([] : List β))
    ((ps.fst.mem ps.snd).branch ps.snd (ps.fst.cons ps.snd))).eq fun x => ?_
  induction l x <;> simp [List.dedup_cons', *]

theorem fsSum [PEq β] [AddCommMonoid γ] [PAdd γ] {u : α → β → γ} (hs : Pr s)
    (hu : Pr (fun x : α × β => u x.1 x.2)) :
    Pr (fun x => ∑ i ∈ s x, u x i) := by
  suffices h : Pr (fun x : Finset β × α => ∑ i ∈ x.1, u x.2 i) from h.comp (hs.pair pid)
  apply down2 List.toFinset (fsOnto β)
  refine (pf.dedup.map (u := fun x i => u x.2 i) (hu.comp (pf.snd.pair ps))).sum.eq fun x => ?_
  simp only [← List.sum_toFinset _ (List.nodup_dedup x.1), show x.1.dedup.toFinset = x.1.toFinset by ext; simp]

theorem fsProd [PEq β] [CommMonoid γ] [PMul γ] {u : α → β → γ} (hs : Pr s)
    (hu : Pr (fun x : α × β => u x.1 x.2)) :
    Pr (fun x => ∏ i ∈ s x, u x i) := by
  suffices h : Pr (fun x : Finset β × α => ∏ i ∈ x.1, u x.2 i) from h.comp (hs.pair pid)
  apply down2 List.toFinset (fsOnto β)
  refine (pf.dedup.map (u := fun x i => u x.2 i) (hu.comp (pf.snd.pair ps))).prod.eq fun x => ?_
  simp only [← List.prod_toFinset _ (List.nodup_dedup x.1), show x.1.dedup.toFinset = x.1.toFinset by ext; simp]

theorem fsMap {u : α → β → γ} [DecidableEq γ] (hs : Pr s)
    (hu : Pr (fun x : α × β => u x.1 x.2)) :
    Pr (fun x => (s x).image (u x)) := by
  refine (hs.bi (u := fun x i => {u x i}) hu.oneSet).eq fun x => ?_
  ext
  simp [eq_comm]
theorem fsFilter {u : α → β → Prop} [∀ x, DecidablePred (u x)] (hs : Pr s)
    (hu : Pr (fun x : α × β => u x.1 x.2)) :
    Pr (fun x => (s x).filter (u x)) := by
  refine (hs.bi (u := fun x i => if u x i then {i} else ∅)
    (hu.branch ps.oneSet (pk ∅))).eq fun x => ?_
  ext i
  simp [apply_ite (fun r : Finset β => i ∈ r)]
theorem fsRange {m : α → ℕ} (hm : Pr m) : Pr (fun x => Finset.range (m x)) := by
  refine (pfs hm.range).eq fun x => ?_
  ext
  simp

end Pr

instance {n : ℕ} : Rep (Fin n → α) where
  name := Fin n → Nm α
  pc := inferInstanceAs (Primcodable (Fin n → Nm α))
  read := fun f i => val (f i)
  onto := by
    intro f
    choose g hg using fun i => Rep.onto (f i)
    exact ⟨g,funext hg⟩

theorem Pr.atFin {n : ℕ} {f : α → Fin n → β} {i : α → Fin n}
    (hf : Pr f) (hi : Pr i) : Pr (fun x => f x (i x)) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hi
  refine ⟨_,Primrec.fin_app.comp ha hb,fun x => ?_⟩
  exact (congrFun (ea x) (b x)).trans (congrArg (f (val x)) (eb x))

theorem prFun {n : ℕ} {f : α → Fin n → β} (h : ∀ i, Pr (fun x => f x i)) : Pr f := by
  choose a ha ea using fun i => show ∃ g : Nm α → Nm β, Primrec g ∧
      ∀ x, val (g x) = f (val x) i from h i
  exact ⟨fun x i => a i x,Primrec.fin_curry.mpr
    (Primrec₂.swap (Primrec.fin_curry₁.mpr ha)),fun x => funext fun i => ea i x⟩

abbrev QC := ℕ × ℕ × ℕ
def frac (x : QC) : ℚ := ((x.1 : ℚ) - x.2.1) / ((x.2.2 : ℚ)+1)
def raw (a : ℤ) (k : ℕ) := (a.toNat,(-a).toNat,k)

lemma frac_raw (a : ℤ) (k : ℕ) : frac (raw a k) = (a : ℚ) / ((k : ℚ)+1) := by
  have h : ((a.toNat : ℚ) - (-a).toNat) = a := by exact_mod_cast
    (show (a.toNat : ℤ) - (-a).toNat = a by omega)
  exact congrArg (· / ((k : ℚ)+1)) h

lemma frac_onto : Function.Surjective frac := by
  intro q
  refine ⟨raw q.num (q.den-1),?_⟩
  rw [frac_raw, ← Nat.cast_one (R := ℚ), ← Nat.cast_add,
    Nat.sub_add_cancel q.den_pos, Rat.num_div_den]

instance : Rep ℚ := via frac frac_onto
lemma pfrac : Pr frac := up _ frac_onto

def botD (x : QC) := x.2.2 + 1
lemma pbot : Pr botD := ps.snd.add (pk 1)
lemma frac_den (x : QC) : frac x * (botD x : ℚ) = (x.1 : ℚ) - x.2.1 := by
  simp only [frac,botD,Nat.cast_add,Nat.cast_one]
  exact div_mul_cancel₀ _ (by positivity)

instance : PAdd ℚ where
  ok := by
    apply downBoth frac frac_onto
    refine (pfrac.comp (((pf.fst.mul (pbot.comp ps)).add (ps.fst.mul (pbot.comp pf))).pair
      (((pf.snd.fst.mul (pbot.comp ps)).add (ps.snd.fst.mul (pbot.comp pf))).pair
      (((pbot.comp pf).mul (pbot.comp ps)).subN (pk 1))))).eq ?_
    rintro ⟨x,y⟩
    dsimp only [frac]
    rw [Nat.cast_sub (show 1 ≤ botD x * botD y by unfold botD; exact Nat.mul_pos (by omega) (by omega))]
    simp only [botD, Nat.cast_mul, Nat.cast_add, Nat.cast_one, sub_add_cancel]
    field_simp
    ring

instance : PMul ℚ where
  ok := by
    apply downBoth frac frac_onto
    refine (pfrac.comp (((pf.fst.mul ps.fst).add (pf.snd.fst.mul ps.snd.fst)).pair
      (((pf.fst.mul ps.snd.fst).add (pf.snd.fst.mul ps.fst)).pair
      (((pbot.comp pf).mul (pbot.comp ps)).subN (pk 1))))).eq ?_
    rintro ⟨x,y⟩
    dsimp only [frac]
    rw [Nat.cast_sub (show 1 ≤ botD x * botD y by unfold botD; exact Nat.mul_pos (by omega) (by omega))]
    simp only [botD, Nat.cast_mul, Nat.cast_add, Nat.cast_one, sub_add_cancel]
    field_simp
    ring

instance : PEq ℚ where
  ok := by
    apply downBoth frac frac_onto
    refine (((pf.fst.mul (pbot.comp ps)).add (ps.snd.fst.mul (pbot.comp pf))).same
      ((ps.fst.mul (pbot.comp pf)).add (pf.snd.fst.mul (pbot.comp ps)))).eq ?_
    rintro ⟨x,y⟩
    dsimp only [frac,botD]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    apply propext
    rw [← Nat.cast_inj (R := ℚ)]
    push_cast
    constructor <;> intro h <;> linarith

lemma pInt : Pr (fun i : ℤ => (i.toNat,(-i).toNat)) := by
  have h : Pr (fun i : ℤ => Encodable.encode i) := ⟨_,Primrec.encode,fun _ => rfl⟩
  have mod2 : Pr (fun n : ℕ => n % 2) :=
    ⟨_,Primrec.nat_mod.comp Primrec.id (Primrec.const 2),fun _ => rfl⟩
  have div2 : Pr (fun n : ℕ => n / 2) :=
    ⟨_,Primrec.nat_div.comp Primrec.id (Primrec.const 2),fun _ => rfl⟩
  refine ((((mod2.comp h).same (pk 0)).branch ((div2.comp h).pair (pk 0))
    ((pk 0).pair ((div2.comp h).add (pk 1))))).eq ?_
  intro i
  cases i with
  | ofNat n =>
    change (if 2*n % 2 = 0 then (2*n / 2,0) else (0,2*n / 2+1)) = _
    simp
  | negSucc n =>
    change (if (2*n+1) % 2 = 0 then ((2*n+1) / 2,0) else (0,(2*n+1) / 2+1)) = _
    rw [if_neg (by omega)]
    exact Prod.ext (by simp) (by dsimp; omega)

end

/-! ## Sparse polynomials -/

section
/- Sparse vectors. Duplicates add, and the support is filtered only after
   the coefficients have been collected. -/
section Sparse
variable {I R V : Type} [AddCommMonoid V]

def pack (b : I → R → V) (l : List (I × R)) : V :=
  (l.map (fun t => b t.1 t.2)).sum

lemma pack_add (b : I → R → V) (l m : List (I × R)) :
    pack b (l ++ m) = pack b l + pack b m := by simp [pack]

variable [Rep I] [Rep R] (b : I → R → V) (hb : Function.Surjective (pack b))

theorem packAdd : letI := via (pack b) hb
    PAdd V := by
  let _ := via (pack b) hb
  constructor
  apply downBoth (pack b) hb
  exact ((up (pack b) hb).comp (pf.append ps)).eq fun _ => pack_add _ _ _

theorem packSingle : letI := via (pack b) hb
    Pr (fun t : I × R => b t.1 t.2) := by
  let _ := via (pack b) hb
  exact ((up (pack b) hb).comp (pid.cons (pk []))).eq fun _ => by simp [pack]

variable [PEq I] [AddCommMonoid R] [PAdd R]
  (c : I → V → R) (hc : ∀ (i : I) (l : List (I × R)), c i (pack b l) =
    (l.map (fun t => if t.1 = i then t.2 else 0)).sum)

include hc in
theorem packGet : letI := via (pack b) hb
    Pr (fun t : V × I => c t.2 t.1) := by
  let _ := via (pack b) hb
  apply down2 (pack b) hb
  exact (pf.map (u := fun x t => if t.1 = x.2 then t.2 else 0)
    ((ps.fst.same pf.snd).branch ps.snd (pk 0))).sum.eq fun _ => (hc _ _).symm

variable [PEq R] (s : V → Finset I) (hs : ∀ i v, i ∈ s v ↔ c i v ≠ 0)

include hc hs in
theorem packSupp : letI := via (pack b) hb
    Pr s := by
  let _ := via (pack b) hb
  have pc := packGet b hb c hc
  apply down (pack b) hb
  refine ((pfs (pid.map (u := fun _ t => t.1) ps.fst)).fsFilter
    (u := fun l i => c i (pack b l) ≠ 0)
    (((pc.comp (((up (pack b) hb).comp pf).pair ps)).same (pk 0)).negp)).eq ?_
  intro l
  ext i
  rw [Finset.mem_filter,List.mem_toFinset,hs]
  refine and_iff_right_of_imp fun h => ?_
  by_contra hn
  apply h
  rw [hc]
  have e : ∀ t ∈ l, (if t.1 = i then t.2 else (0 : R)) = 0 := by
    intro t ht
    rw [if_neg (fun he => hn (List.mem_map.mpr ⟨t,ht,he⟩))]
  rw [List.map_congr_left e]
  simp

include hc hs in
theorem packEq (he : ∀ x y, (∀ i, c i x = c i y) → x = y) :
    letI := via (pack b) hb
    PEq V := by
  let _ := via (pack b) hb
  have pc := packGet b hb c hc
  have pt := packSupp b hb c hc s hs
  constructor
  refine (((pt.comp pf).union (pt.comp ps)).every
    (p := fun x i => c i x.1 = c i x.2)
    ((pc.comp (pf.fst.pair ps)).same (pc.comp (pf.snd.pair ps)))).eq ?_
  rintro ⟨x,y⟩
  apply propext
  constructor
  · intro h
    apply he
    intro i
    by_cases h1 : c i x = 0
    · by_cases h2 : c i y = 0
      · exact h1.trans h2.symm
      · exact h i (Finset.mem_union_right _ ((hs _ _).mpr h2))
    · exact h i (Finset.mem_union_left _ ((hs _ _).mpr h1))
  · intro h i _
    exact congrArg (c i) h

end Sparse

variable {α σ R : Type} [Rep α] [Rep σ] [Rep R]

abbrev exps (σ : Type) := @Finsupp.single σ ℕ _
lemma expsOnto (σ : Type) : Function.Surjective (pack (exps σ)) := by
  intro m
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨[],rfl⟩
  | single i n => exact ⟨[(i,n)],by simp [pack,exps]⟩
  | add a b ha hb =>
    obtain ⟨l,rfl⟩ := ha
    obtain ⟨k,rfl⟩ := hb
    exact ⟨l ++ k,pack_add _ _ _⟩

instance : Rep (σ →₀ ℕ) := via _ (expsOnto σ)
instance : PAdd (σ →₀ ℕ) := packAdd _ (expsOnto σ)
omit [Rep σ] in
theorem cnt (i : σ) (l : List (σ × ℕ)) :
    pack (exps σ) l i = (l.map (fun t => if t.1 = i then t.2 else 0)).sum := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change (exps σ a.1 a.2 + pack (exps σ) l) i = _
    rw [Finsupp.add_apply,ih]
    simp [exps,Finsupp.single_apply]

theorem Pr.single {i : α → σ} {n : α → ℕ} (hi : Pr i) (hn : Pr n) :
    Pr (fun x => Finsupp.single (i x) (n x)) :=
  (packSingle _ (expsOnto σ)).comp (hi.pair hn)

section
variable [PEq σ]
instance : PEq (σ →₀ ℕ) := packEq _ (expsOnto σ) (fun i m => m i) cnt
  Finsupp.support (fun _ _ => Finsupp.mem_support_iff) (fun _ _ => Finsupp.ext)

theorem Pr.get {m : α → σ →₀ ℕ} {i : α → σ} (hm : Pr m) (hi : Pr i) :
    Pr (fun x => m x (i x)) :=
  (packGet _ (expsOnto σ) (fun j m => m j) cnt).comp (hm.pair hi)

theorem Pr.supp {m : α → σ →₀ ℕ} (hm : Pr m) :
    Pr (fun x => (m x).support) :=
  (packSupp _ (expsOnto σ) (fun i m => m i) cnt
    Finsupp.support (fun _ _ => Finsupp.mem_support_iff)).comp hm
end

variable [CommSemiring R]
abbrev mons (σ R : Type) [CommSemiring R] := fun m : σ →₀ ℕ => fun r : R => monomial m r
lemma monsOnto (σ R : Type) [CommSemiring R] : Function.Surjective (pack (mons σ R)) := by
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial m r => exact ⟨[(m,r)],by simp [pack,mons]⟩
  | add a b ha hb =>
    obtain ⟨l,rfl⟩ := ha
    obtain ⟨k,rfl⟩ := hb
    exact ⟨l ++ k,pack_add _ _ _⟩

instance : Rep (MvPolynomial σ R) := via _ (monsOnto σ R)
instance : PAdd (MvPolynomial σ R) := packAdd _ (monsOnto σ R)

theorem Pr.mon {m : α → σ →₀ ℕ} {a : α → R} (hm : Pr m) (ha : Pr a) :
    Pr (fun x => monomial (m x) (a x)) :=
  (packSingle _ (monsOnto σ R)).comp (hm.pair ha)
theorem Pr.constP {a : α → R} (ha : Pr a) :
    Pr (fun x => C (σ := σ) (a x)) := (pk 0).mon ha
theorem Pr.var {i : α → σ} (hi : Pr i) :
    Pr (fun x => X (R := R) (i x)) := (hi.single (pk 1)).mon (pk 1)

instance [PMul R] : PMul (MvPolynomial σ R) where
  ok := by
    apply downBoth _ (monsOnto σ R)
    refine ((up _ (monsOnto σ R)).comp (pf.flat
      (u := fun x a => x.2.map fun b => (a.1+b.1,a.2*b.2))
      (pf.snd.map (u := fun (x : _ × ((σ →₀ ℕ) × R)) (b : (σ →₀ ℕ) × R) => (x.2.1+b.1,x.2.2*b.2))
        ((pf.snd.fst.add ps.fst).pair (pf.snd.snd.mul ps.snd))))).eq ?_
    rintro ⟨l,k⟩
    induction l with
    | nil => simp [pack]
    | cons a l ih =>
      dsimp only at *
      rw [List.flatMap_cons,pack_add,show pack (mons σ R) (a :: l) =
        monomial a.1 a.2 + pack (mons σ R) l by rfl, add_mul,ih]
      apply congrArg (· + pack (mons σ R) l * pack (mons σ R) k)
      clear ih
      induction k with
      | nil => simp [pack]
      | cons b k hk =>
        simp only [pack,mons,List.map_cons,List.sum_cons] at hk ⊢
        rw [mul_add,monomial_mul,hk]

section
variable [PEq σ] [PAdd R]
omit [Rep σ] [Rep R] [PEq σ] [PAdd R] in
lemma collect (m : σ →₀ ℕ) (l : List ((σ →₀ ℕ) × R)) :
    coeff m (pack (mons σ R) l) =
      (l.map (fun t => @ite R (t.1 = m) (Classical.propDecidable _) t.2 0)).sum := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    change coeff m (monomial a.1 a.2 + pack (mons σ R) l) = _
    rw [coeff_add,ih]
    by_cases h : a.1 = m <;> simp [h]

theorem Pr.coef {p : α → MvPolynomial σ R} {m : α → σ →₀ ℕ} (hp : Pr p) (hm : Pr m) :
    Pr (fun x => coeff (m x) (p x)) :=
  (packGet _ (monsOnto σ R) coeff collect).comp (hp.pair hm)

variable [PEq R]
instance : PEq (MvPolynomial σ R) := packEq _ (monsOnto σ R) coeff collect
  MvPolynomial.support (fun _ _ => mem_support_iff) (fun _ _ => MvPolynomial.ext _ _)

theorem Pr.support {p : α → MvPolynomial σ R} (hp : Pr p) :
    Pr (fun x => (p x).support) :=
  (packSupp _ (monsOnto σ R) coeff collect
    MvPolynomial.support (fun _ _ => mem_support_iff)).comp hp
end

end

/-! ## Evaluation and certificate search -/

section
variable {α β σ R S : Type} [Rep α] [Rep β] [Rep σ] [Rep R] [Rep S]
namespace Pr

theorem sub [Ring R] [PAdd R] [PMul R] {f g : α → R} (hf : Pr f) (hg : Pr g) :
    Pr (fun x => f x - g x) :=
  (hf.add ((pk (-1 : R)).mul hg)).eq fun _ => by simp [sub_eq_add_neg]

theorem ev [PEq σ] [CommSemiring R] [PEq R] [PAdd R]
    [CommSemiring S] [PAdd S] [PMul S] {p : α → MvPolynomial σ R}
    {v : α → σ → S} {h : R →+* S}
    (hp : Pr p) (hh : Pr h) (hv : Pr (fun x : α × σ => v x.1 x.2)) :
    Pr (fun x => eval₂ h (v x) (p x)) := by
  simp only [eval₂_eq]
  apply hp.support.fsSum
  apply mul (hh.comp (hp.lift.coef ps))
  apply ps.supp.fsProd
  exact (hv.comp (pf.fst.pair ps)).pow (pf.snd.get ps)

theorem anyOf {p : α → β → Prop} {s : α → Finset β} (hs : Pr s)
    (hp : Pr (fun x : α × β => p x.1 x.2)) :
    Pr (fun x => ∃ i ∈ s x, p x i) :=
  (hs.every (p := fun x i => ¬p x i) hp.negp).negp.eq fun _ => by simp

theorem inside [PEq β] {f : α → β} {s : α → Finset β} (hf : Pr f) (hs : Pr s) :
    Pr (fun x => f x ∈ s x) :=
  (hs.anyOf (p := fun x i => i = f x) (ps.same hf.lift)).eq fun _ => by simp

theorem getD {l : α → List β} {i : α → ℕ} (hl : Pr l) (hi : Pr i) (d : β) :
    Pr (fun x => (l x).getD (i x) d) := by
  obtain ⟨a,ha,ea⟩ := hl
  obtain ⟨b,hb,eb⟩ := hi
  obtain ⟨z,rfl⟩ := Rep.onto d
  refine ⟨_, (Primrec.list_getD z).comp ha hb,fun x => ?_⟩
  dsimp only
  rw [← ea,← eb]
  change val (List.getD (a x : List (Nm β)) (b x) z) =
    (List.map val (a x : List (Nm β))).getD (b x) (val z)
  simp only [List.getD,List.getElem?_map]
  exact (show ∀ o : Option (Nm β), val (o.getD z) = (o.map val).getD (val z) by
    intro o; cases o <;> rfl) _
end Pr

/-- Decidability for all names, including redundant ones. -/
def Dec (p : α → Prop) : Prop :=
  ∃ b : Nm α → Bool, Computable b ∧ ∀ x, b x = true ↔ p (val x)

lemma Pr.dec {p : α → Prop} (hp : Pr p) : Dec p := by
  obtain ⟨b,hb,e⟩ := Pr.test.mp hp
  exact ⟨b,hb.to_comp,e⟩

namespace Dec
variable {p q : α → Prop}
lemma comp {r : β → Prop} {f : α → β} (hr : Dec r) (hf : Pr f) :
    Dec (fun x => r (f x)) := by
  obtain ⟨b,hb,e⟩ := hr
  obtain ⟨g,hg,t⟩ := hf
  exact ⟨_,hb.comp hg.to_comp,fun x => (e _).trans (by rw [t])⟩
lemma conj (hp : Dec p) (hq : Dec q) : Dec (fun x => p x ∧ q x) := by
  obtain ⟨b,hb,e⟩ := hp
  obtain ⟨c,hc,d⟩ := hq
  refine ⟨_,Computable.cond hb hc (Computable.const false),fun x => ?_⟩
  dsimp only
  rw [← e,← d]
  cases b x <;> simp
lemma neg (hp : Dec p) : Dec (fun x => ¬p x) := by
  obtain ⟨b,hb,e⟩ := hp
  refine ⟨_,Computable.cond hb (Computable.const false) (Computable.const true),fun x => ?_⟩
  dsimp only
  rw [← e]
  cases b x <;> simp
lemma iff (hp : Dec p) (e : ∀ x, p x ↔ q x) : Dec q :=
  (show p = q from funext fun x => propext (e x)) ▸ hp

lemma enumerate [Nonempty β] {r : α × β → Prop} (hr : Pr r) :
    ∃ b : Nm α × ℕ → Bool, Computable b ∧
      ∀ x, (∃ j, b (x,j) = true) ↔ ∃ y, r (val x,y) := by
  obtain ⟨c,hc,e⟩ := Pr.test.mp hr
  obtain ⟨z,_⟩ := Rep.onto (Classical.arbitrary β)
  let a := fun j => (Encodable.decode (α := Nm β) j).getD z
  have ha : Primrec a := Primrec.option_getD.comp Primrec.decode (Primrec.const z)
  refine ⟨_,(hc.comp (Primrec.fst.pair (ha.comp Primrec.snd))).to_comp,fun x => ?_⟩
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨val (a j),(e (x,a j)).mp hj⟩
  · rintro ⟨y,hy⟩
    obtain ⟨w,rfl⟩ := Rep.onto y
    refine ⟨Encodable.encode w, (e _).mpr ?_⟩
    change r (val x,val (a (Encodable.encode w)))
    simpa [a] using hy

lemma race {γ : Type} [Rep γ] [Nonempty γ] [Nonempty β]
    {u : α × β → Prop} {v : α × γ → Prop}
    (hu : Pr u) (hv : Pr v)
    (yes : ∀ x, (∃ w, u (x,w)) ↔ p x)
    (no : ∀ x, (∃ w, v (x,w)) ↔ ¬p x) : Dec p := by
  obtain ⟨a,ha,ea⟩ := enumerate hu
  obtain ⟨b,hb,eb⟩ := enumerate hv
  obtain ⟨t,ht,et⟩ := search_both a b ha hb
  choose d hd ed using fun x => et x (p (val x))
    ((ea x).trans (yes _)) ((eb x).trans (no _))
  exact ⟨d,ht.of_eq_tot fun x => Part.eq_some_iff.mp (hd x),ed⟩
end Dec

abbrev K := AlgebraicClosure ℚ
abbrev Pol := MvPolynomial ℕ ℚ
abbrev Sys := Finset Pol

def sat (s : Sys) := ∃ x : ℕ → K, ∀ p ∈ s, aeval x p = 0
def used (s : Sys) := s.biUnion fun p => p.vars
lemma shrink {s : Sys} {p : Pol} (hp : p ∈ s) :
    ∃ q : MvPolynomial (↥(used s)) ℚ, rename (fun i => i.val) q = p := by
  apply exists_rename_eq_of_vars_subset_range _ _ Subtype.val_injective
  exact fun i hi => ⟨⟨i,Finset.mem_biUnion.mpr ⟨p,hp,hi⟩⟩,rfl⟩

lemma agree {s : Sys} {p : Pol} (hp : p ∈ s) {T : Type} [CommSemiring T]
    [Algebra ℚ T] {x y : ℕ → T} (e : ∀ i ∈ used s, x i = y i) :
    aeval x p = aeval y p := by
  obtain ⟨q,rfl⟩ := shrink hp
  rw [aeval_rename,aeval_rename]
  exact congrArg (fun z => aeval z q) (funext fun i => e i i.property)

lemma proper_sat (s : Sys) : sat s ↔ (1 : Pol) ∉ Ideal.span (↑s : Set Pol) := by
  constructor
  · rintro ⟨x,hx⟩ h
    have hx' : x ∈ zeroLocus K (Ideal.span (↑s : Set Pol)) := by
      rw [zeroLocus_span]
      exact hx
    exact one_ne_zero ((map_one (aeval x : Pol →ₐ[ℚ] K)).symm.trans (hx' _ h))
  intro h
  let f := fun i : ↥(used s) => i.val
  let I := Ideal.comap (rename f : MvPolynomial (↥(used s)) ℚ →ₐ[ℚ] Pol)
    (Ideal.span (↑s : Set Pol))
  have hn : I ≠ ⊤ := by
    intro ht
    have hm : (1 : MvPolynomial (↥(used s)) ℚ) ∈ I := by rw [ht]; trivial
    apply h
    simpa using (show rename f (1 : MvPolynomial (↥(used s)) ℚ) ∈ Ideal.span (↑s : Set Pol) from hm)
  have hz : (zeroLocus K I).Nonempty := by
    by_contra he
    have hI := vanishingIdeal_zeroLocus_eq_radical (K := K) I
    rw [Set.not_nonempty_iff_eq_empty.mp he,vanishingIdeal_empty] at hI
    exact hn (Ideal.radical_eq_top.mp hI.symm)
  obtain ⟨x,hx⟩ := hz
  let y := fun i => if h : i ∈ used s then x ⟨i,h⟩ else 0
  have e : y ∘ f = x := funext fun i => by simp [y,f,i.property]
  refine ⟨y,fun p hp => ?_⟩
  obtain ⟨q,rfl⟩ := shrink hp
  rw [aeval_rename,e]
  exact hx q (show rename f q ∈ Ideal.span (↑s : Set Pol) from Ideal.subset_span hp)

end

/-! ## Solvability over the algebraic closure -/

section
/- Refutations are ideal membership certificates. Positive witnesses give
   a parametrization modulo a proper principal ideal. -/
abbrev Refutation := Finset (Pol × Pol)
def refutes (x : Sys × Refutation) :=
  (∀ a ∈ x.2, a.2 ∈ x.1) ∧ ∑ a ∈ x.2, a.1 * a.2 = 1

lemma pRefutes : Pr refutes := by
  unfold refutes
  apply Pr.conj
  · apply ps.every
    exact ps.snd.inside pf.fst
  · apply Pr.same _ (pk _)
    apply ps.fsSum
    exact ps.fst.mul ps.snd

lemma refutes_iff (s : Sys) : (∃ w, refutes (s,w)) ↔ ¬sat s := by
  rw [proper_sat,not_not]
  constructor
  · rintro ⟨w,hw,e⟩
    change ∑ a ∈ w, a.1 * a.2 = 1 at e
    rw [← e]
    exact Ideal.sum_mem _ fun a ha => Ideal.mul_mem_left _ _ (Ideal.subset_span (hw a ha))
  · intro h
    let v : ↥s → Pol := Subtype.val
    have he : Set.range v = (↑s : Set Pol) := Subtype.range_coe
    rw [← he] at h
    obtain ⟨c,hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    let f := fun i => (c i,v i)
    have hi : Function.Injective f := fun _ _ e => Subtype.ext (congrArg Prod.snd e)
    refine ⟨Finset.univ.image f,fun a ha => ?_,?_⟩
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      exact i.property
    · change ∑ a ∈ Finset.univ.image f, a.1 * a.2 = 1
      rw [Finset.sum_image hi.injOn]
      exact hc

abbrev Param := Pol × List Pol × Finset Pol
def instAt (l : List Pol) (p : Pol) := aeval (fun i => l.getD i 0) p
def cert (x : Sys × Param) :=
  ¬IsUnit x.2.1 ∧ ∀ p ∈ x.1, ∃ q ∈ x.2.2.2, instAt x.2.2.1 p = x.2.1 * q

lemma pUnit : Pr (fun p : Pol => IsUnit p) := by
  have h : Pr (fun p : Pol => coeff 0 p) := pid.coef (pk 0)
  refine ((h.same (pk 0)).negp.conj (pid.same h.constP)).eq fun p => ?_
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced,isUnit_iff_ne_zero,
    totalDegree_eq_zero_iff_eq_C]
  rfl

lemma pInst : Pr (fun x : List Pol × Pol => instAt x.1 x.2) := by
  simp only [instAt,aeval_def,MvPolynomial.algebraMap_eq]
  exact Pr.ev (α := List Pol × Pol) (p := Prod.snd) (h := (C : ℚ →+* Pol))
    (v := fun x i => x.1.getD i 0) ps (Pr.constP (σ := ℕ) (R := ℚ) pid)
      (Pr.getD (β := Pol) pf.fst ps 0)

lemma pCert : Pr cert := by
  unfold cert
  apply Pr.conj (pUnit.comp ps.fst).negp
  apply pf.every
  apply pf.snd.snd.snd.anyOf
  exact (pInst.comp (pf.fst.snd.snd.fst.pair pf.snd)).same (pf.fst.snd.fst.mul ps)

lemma root_of_nonunit (h : Pol) (hh : ¬IsUnit h) : ∃ z : ℕ → K, aeval z h = 0 := by
  have hs : sat {h} := by
    rw [proper_sat,Finset.coe_singleton,Ideal.mem_span_singleton,isUnit_iff_dvd_one.symm]
    exact hh
  obtain ⟨z,hz⟩ := hs
  exact ⟨z,hz _ (Finset.mem_singleton_self _)⟩

lemma one_generator (s : Finset ℕ) (x : ℕ → K) :
    ∃ (a : K) (r : ℕ → Polynomial ℚ), ∀ i ∈ s, Polynomial.aeval a (r i) = x i := by
  have haK : Algebra.IsAlgebraic ℚ K := AlgebraicClosure.isAlgebraic ℚ
  let F := IntermediateField.adjoin ℚ (Set.range (fun i : ↥s => x i))
  have : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) y).isIntegral)
  obtain ⟨b,hb⟩ := Field.exists_primitive_element ℚ F
  have ha := IntermediateField.adjoin_eq_top_iff.mp hb
  have h (i : ℕ) : ∃ p : Polynomial ℚ, i ∈ s → Polynomial.aeval (F.val b) p = x i := by
    by_cases hi : i ∈ s
    · let y : F := ⟨x i,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (⟨i,hi⟩ : ↥s))⟩
      have hy : y ∈ Algebra.adjoin ℚ ({b} : Set F) := by rw [ha]; trivial
      obtain ⟨p,hp⟩ := Algebra.adjoin_mem_exists_aeval ℚ b hy
      exact ⟨p,fun _ => by rw [Polynomial.aeval_algHom_apply,hp]; rfl⟩
    · exact ⟨0,fun t => False.elim (hi t)⟩
  choose r hr using h
  exact ⟨F.val b,r,hr⟩

lemma tabulate (s : Finset ℕ) (g : ℕ → Pol) :
    ∃ l : List Pol, ∀ i ∈ s, l.getD i 0 = g i := by
  let n := s.sup id + 1
  refine ⟨(List.range n).map g, fun i hi => ?_⟩
  have h : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  simp [List.getD,h]

lemma cert_iff (s : Sys) : (∃ w, cert (s,w)) ↔ sat s := by
  constructor
  · rintro ⟨⟨h,l,t⟩,hh,hc⟩
    obtain ⟨z,hz⟩ := root_of_nonunit h hh
    refine ⟨fun i => aeval z (l.getD i 0),fun p hp => ?_⟩
    obtain ⟨q,_,he⟩ := hc p hp
    change aeval (fun i => l.getD i 0) p = h * q at he
    rw [← comp_aeval_apply,he,map_mul,hz,zero_mul]
  · rintro ⟨x,hx⟩
    obtain ⟨a,r,hr⟩ := one_generator (used s) x
    let j : Polynomial ℚ →ₐ[ℚ] Pol := Polynomial.aeval (X 0 : Pol)
    let h := j (minpoly ℚ a)
    have hh : ¬IsUnit h := by
      intro hu
      have hz := hu.map (aeval (fun _ : ℕ => a) : Pol →ₐ[ℚ] K)
      change IsUnit (aeval (fun _ : ℕ => a) (Polynomial.aeval (X 0 : Pol) (minpoly ℚ a))) at hz
      rw [← Polynomial.aeval_algHom_apply,aeval_X,minpoly.aeval] at hz
      exact not_isUnit_zero hz
    obtain ⟨l,hl⟩ := tabulate (used s) (fun i => j (r i))
    have hd (p : ↥s) : ∃ q, instAt l p = h * q := by
      have hz : Polynomial.aeval a (aeval r p.val) = 0 := by
        rw [comp_aeval_apply,agree p.property hr]
        exact hx _ p.property
      obtain ⟨q,hq⟩ := minpoly.dvd ℚ a hz
      refine ⟨j q,?_⟩
      unfold instAt
      rw [agree p.property hl,← comp_aeval_apply,hq,map_mul]
    choose q hq using hd
    exact ⟨(h,l,Finset.univ.image q),hh,fun p hp =>
      ⟨q ⟨p,hp⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hq ⟨p,hp⟩⟩⟩

theorem sat_dec : Dec sat := Dec.race pCert pRefutes cert_iff refutes_iff

end

/-! ## Systems with shared parameters -/

section
abbrev Env := ℕ → K
def holds (s : Sys) (x : Env) := ∀ p ∈ s, aeval x p = 0

def mix (x y : Env) (n : ℕ) := if n % 2 = 0 then x (n/2) else y (n/2)
lemma mixL (x y : Env) (n : ℕ) : mix x y (2*n) = x n := by simp [mix]
lemma mixR (x y : Env) (n : ℕ) : mix x y (2*n+1) = y n := by
  unfold mix
  rw [if_neg (by omega),show (2*n+1) / 2 = n by omega]

lemma splitEnv (z : Env) : ∃ x y, z = mix x y := by
  refine ⟨fun n => z (2*n),fun n => z (2*n+1),funext fun n => ?_⟩
  unfold mix
  split <;> congr 1 <;> omega

def sh (i n : ℕ) := if n % 2 = 0 then n else 2*(2*(n/2)+i)+1
lemma pSh (i : ℕ) : Pr (sh i) := by
  have e : Pr (fun n : ℕ => n % 2) :=
    ⟨_,Primrec.nat_mod.comp Primrec.id (Primrec.const 2),fun _ => rfl⟩
  have d : Pr (fun n : ℕ => n / 2) :=
    ⟨_,Primrec.nat_div.comp Primrec.id (Primrec.const 2),fun _ => rfl⟩
  exact (e.same (pk 0)).branch pid (((pk 2).mul (((pk 2).mul d).add (pk i))).add (pk 1))

def shift (i : ℕ) (s : Sys) : Sys := s.image (rename (sh i))
lemma pShift (i : ℕ) : Pr (shift i) := by
  have hr : Pr (rename (sh i) : Pol → Pol) := by
    have he : Pr (fun p : Pol => eval₂ (C : ℚ →+* Pol) (fun n => X (sh i n)) p) := by
      exact Pr.ev (α := Pol) (p := id) (h := (C : ℚ →+* Pol))
        (v := fun _ n => X (sh i n)) pid (Pr.constP (σ := ℕ) (R := ℚ) pid)
          (((pSh i).comp ps).var)
    exact he.eq fun p => by rw [rename_eq_aeval,aeval_def,algebraMap_eq]; rfl
  exact pid.fsMap (u := fun _ => rename (sh i)) (hr.comp ps)

lemma shiftMix (i : ℕ) (s : Sys) (x y : Env) :
    holds (shift i s) (mix x y) ↔ holds s (mix x (fun n => y (2*n+i))) := by
  have he : mix x y ∘ sh i = mix x (fun n => y (2*n+i)) := by
    funext n
    rw [Function.comp_apply,sh]
    split
    · rename_i h
      simp [mix,h]
    · rename_i h
      rw [mixR]
      simp [mix,h]
  simp [holds,shift,aeval_rename,he]

lemma Pr.join {α : Type} [Rep α] {s t : α → Sys} (hs : Pr s) (ht : Pr t) :
    Pr (fun a => s a ∪ t a) := (hs.union ht).eq fun _ => by ext; simp

/-- An existential system with parameters on the even indices. Conjunction
    keeps the parameters fixed and splits the auxiliary indices. -/
def Rel {α : Type} [Rep α] (p : α → Env → Prop) : Prop :=
  ∃ b : α → Sys, Pr b ∧ ∀ a x, p a x ↔ ∃ y, holds (b a) (mix x y)

variable {α β : Type} [Rep α] [Rep β]
namespace Rel
variable {p q : α → Env → Prop}
lemma iff (hp : Rel p) (e : ∀ a x, p a x ↔ q a x) : Rel q :=
  (show p = q from funext fun a => funext fun x => propext (e a x)) ▸ hp
lemma comp {f : β → α} (hp : Rel p) (hf : Pr f) : Rel (fun a => p (f a)) := by
  obtain ⟨b,hb,e⟩ := hp
  exact ⟨_,hb.comp hf,fun _ => e _⟩

lemma conj (hp : Rel p) (hq : Rel q) : Rel (fun a x => p a x ∧ q a x) := by
  obtain ⟨b,hb,eb⟩ := hp
  obtain ⟨c,hc,ec⟩ := hq
  refine ⟨_,((pShift 0).comp hb).join ((pShift 1).comp hc),fun a x => ?_⟩
  have hu (s t : Sys) (z : Env) : holds (s ∪ t) z ↔ holds s z ∧ holds t z := by
    simp [holds,or_imp,forall_and]
  simp only [eb,ec,hu,shiftMix,Nat.add_zero]
  constructor
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    exact ⟨mix y z,by simpa only [mixL,mixR] using And.intro hy hz⟩
  · rintro ⟨y,hy,hz⟩
    exact ⟨⟨_,hy⟩,⟨_,hz⟩⟩

lemma all3 {p : Fin 3 → α → Env → Prop} (hp : ∀ i, Rel (p i)) :
    Rel (fun a x => ∀ i, p i a x) :=
  ((hp 0).conj ((hp 1).conj (hp 2))).iff fun a x => by
    simp [Fin.forall_fin_succ]

lemma solve (hp : Rel p) : Dec (fun a => ∃ x, p a x) := by
  obtain ⟨b,hb,eb⟩ := hp
  refine (sat_dec.comp hb).iff fun a => ?_
  simp only [eb]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,y,rfl⟩ := splitEnv z
    exact ⟨x,y,hz⟩
  · rintro ⟨x,y,hy⟩
    exact ⟨_,hy⟩
end Rel

abbrev Tri (R : Type) [CommSemiring R] := MvPolynomial (Fin 3) R
abbrev T := Tri Pol
abbrev P := Tri K
abbrev Exp3 := Fin 3 →₀ ℕ
def spec (x : Env) : T →+* P := MvPolynomial.map (aeval x : Pol →ₐ[ℚ] K).toRingHom
def eqs (p : T) : Sys := p.support.image (fun m => coeff m p)
lemma pEqs : Pr eqs := by
  unfold eqs
  apply pid.support.fsMap
  exact pf.coef ps
lemma eqs_iff (p : T) (z : Env) : holds (eqs p) z ↔ spec z p = 0 := by
  simp only [holds,eqs,Finset.forall_mem_image]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro i
    rw [spec,coeff_map,coeff_zero]
    by_cases hi : i ∈ p.support
    · exact h hi
    · rw [notMem_support_iff.mp hi,map_zero]
  · intro h i _
    have e := congrArg (coeff i) h
    rw [spec,coeff_map,coeff_zero] at e
    exact e

def Sym (p : α → Env → P) : Prop :=
  ∃ b : α → T, Pr b ∧ ∀ a x y, spec (mix x y) (b a) = p a x

namespace Sym
variable {p q : α → Env → P}
lemma comp {f : β → α} (hp : Sym p) (hf : Pr f) : Sym (fun a => p (f a)) := by
  obtain ⟨b,hb,e⟩ := hp
  exact ⟨_,hb.comp hf,fun _ => e _⟩
lemma mul (hp : Sym p) (hq : Sym q) : Sym (fun a x => p a x * q a x) := by
  obtain ⟨b,hb,eb⟩ := hp
  obtain ⟨c,hc,ec⟩ := hq
  exact ⟨_,hb.mul hc,fun _ _ _ => by rw [map_mul,eb,ec]⟩
lemma sub (hp : Sym p) (hq : Sym q) : Sym (fun a x => p a x - q a x) := by
  obtain ⟨b,hb,eb⟩ := hp
  obtain ⟨c,hc,ec⟩ := hq
  exact ⟨_,hb.sub hc,fun _ _ _ => by rw [map_sub,eb,ec]⟩
lemma var (i : Fin 3) : Sym (fun (_ : α) (_ : Env) => X i) :=
  ⟨_,pk (X i),fun _ _ _ => map_X _ _⟩
lemma zero (hp : Sym p) : Rel (fun a x => p a x = 0) := by
  obtain ⟨b,hb,e⟩ := hp
  exact ⟨_,pEqs.comp hb,fun _ _ => by simp only [eqs_iff,e,exists_const]⟩
end Sym

end

/-! ## Trivariate coefficient tables -/

section
variable {α β γ : Type} [Rep α] [Rep β] [Rep γ]

theorem Pr.cross {s : α → Finset β} {t : α → Finset γ} (hs : Pr s) (ht : Pr t) :
    Pr (fun x => (s x) ×ˢ (t x)) := by
  refine (hs.bi (u := fun x i => (t x).image fun j => (i,j))
    (ht.lift.fsMap (u := fun x j => (x.2,j)) (pf.snd.pair ps))).eq ?_
  intro x
  ext ⟨i,j⟩
  simp

theorem Pr.npair {m n : α → ℕ} (hm : Pr m) (hn : Pr n) :
    Pr (fun x => Nat.pair (m x) (n x)) :=
  (show Pr (fun a : ℕ × ℕ => Nat.pair a.1 a.2) from
    ⟨_,Primrec₂.natPair,fun _ => rfl⟩).comp (hm.pair hn)

theorem Pr.sup {s : α → Finset β} {f : β → ℕ} (hs : Pr s) (hf : Pr f) :
    Pr (fun a => (s a).sup f) := by
  have mx : Pr (fun p : ℕ × ℕ => max p.1 p.2) := ⟨_,Primrec.nat_max,fun _ => rfl⟩
  suffices h : Pr (fun t : Finset β => t.sup f) from h.comp hs
  apply down _ (fsOnto β)
  refine (pid.fold (u := fun _ i r => max (f i) r) (pk 0)
    (mx.comp ((hf.comp ps.fst).pair ps.snd))).eq fun l => ?_
  simp only [id_eq]
  induction l with
  | nil => simp
  | cons a l ih => rw [List.foldr_cons, ih, List.toFinset_cons, Finset.sup_insert]

def wt (m : Exp3) := m.sum (fun _ e => e)
lemma wt_eq (m : Exp3) : wt m = ∑ i, m i :=
  Finsupp.sum_fintype _ _ (by simp)
lemma wt_le (m : Exp3) (i : Fin 3) : m i ≤ wt m := by
  rw [wt_eq]
  exact Finset.single_le_sum (f := fun j => m j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
lemma pWt : Pr wt := by
  simp only [show wt = fun m : Exp3 => ∑ i, m i from funext wt_eq]
  apply Pr.fsSum (pk _)
  exact pf.get ps
lemma Pr.td {R : Type} [CommSemiring R] [Rep R] [PEq R] [PAdd R]
    {p : α → Tri R} (hp : Pr p) : Pr (fun a => (p a).totalDegree) :=
  hp.support.sup pWt

def exp3 (a b c : ℕ) : Exp3 :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
lemma exp3_eta (m : Exp3) : exp3 (m 0) (m 1) (m 2) = m := by
  ext i
  fin_cases i <;> simp [exp3]

def slots (d : ℕ) : Finset Exp3 :=
  let r := Finset.range (d+1)
  ((r ×ˢ (r ×ˢ r)).image fun t => exp3 t.1 t.2.1 t.2.2).filter (fun m => wt m ≤ d)

lemma pSlots : Pr slots := by
  have h : Pr (fun d : ℕ => Finset.range (d+1)) := (pid.add (pk 1)).fsRange
  have e : Pr (fun t : ℕ × ℕ × ℕ => exp3 t.1 t.2.1 t.2.2) :=
    (((pk 0).single pf).add ((pk 1).single ps.fst)).add ((pk 2).single ps.snd)
  unfold slots
  dsimp only
  apply Pr.fsFilter
  · apply (h.cross (h.cross h)).fsMap
    exact e.comp ps
  · exact (pWt.comp ps).le pf

lemma mem_slots {m : Exp3} {d : ℕ} : m ∈ slots d ↔ wt m ≤ d := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  have h' (i : Fin 3) : m i ∈ Finset.range (d+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le ((wt_le m i).trans h))
  exact Finset.mem_image.mpr ⟨(m 0,m 1,m 2),Finset.mem_product.mpr
    ⟨h' 0,Finset.mem_product.mpr ⟨h' 1,h' 2⟩⟩,exp3_eta m⟩

section
variable {R : Type} [CommSemiring R]
def table (d : ℕ) (a : Exp3 → R) : Tri R :=
  ∑ m ∈ slots d, monomial m (a m)

theorem prTable [Rep R] [PAdd R] {d : α → ℕ} {a : α → Exp3 → R}
    (hd : Pr d) (ha : Pr (fun x : α × Exp3 => a x.1 x.2)) :
    Pr (fun x => table (d x) (a x)) := by
  unfold table
  apply (pSlots.comp hd).fsSum
  exact ps.mon ha

lemma coeff_table (d : ℕ) (a : Exp3 → R) (m : Exp3) :
    coeff m (table d a) = if m ∈ slots d then a m else 0 := by
  simp [table,coeff_sum,coeff_monomial]

lemma table_bound (d : ℕ) (a : Exp3 → R) : (table d a).totalDegree ≤ d :=
  totalDegree_finsetSum_le fun _ hm => (totalDegree_monomial_le _ _).trans (mem_slots.mp hm)

lemma supp_slots {p : Tri R} {d : ℕ} (hp : p.totalDegree ≤ d) : p.support ⊆ slots d :=
  fun _ hm => mem_slots.mpr ((le_totalDegree hm).trans hp)

lemma table_repr {d : ℕ} {p : Tri R} (h : p.totalDegree ≤ d) :
    table d (fun m => coeff m p) = p := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_table]
  split
  · rfl
  · rename_i hm
    exact (notMem_support_iff.mp (fun hx => hm (supp_slots h hx))).symm
end

lemma spec_table (d : ℕ) (a : Exp3 → Pol) (x : Env) :
    spec x (table d a) = table d (fun m => aeval x (a m)) := by
  unfold table
  rw [map_sum]
  exact Finset.sum_congr rfl fun m _ => map_monomial _ _ _

def idx (m : Exp3) : ℕ := Nat.pair (m 0) (Nat.pair (m 1) (m 2))
def unpack (n : ℕ) := exp3 n.unpair.1 n.unpair.2.unpair.1 n.unpair.2.unpair.2
lemma unpack_idx (m : Exp3) : unpack (idx m) = m := by
  simp [idx,unpack,exp3_eta]
lemma pIdx : Pr idx :=
  (pid.get (pk 0)).npair ((pid.get (pk 1)).npair (pid.get (pk 2)))

def block (d k : ℕ) (x : Env) := table d (fun m => x (Nat.pair k (idx m)))
lemma block_degree (d k : ℕ) (x : Env) : (block d k x).totalDegree ≤ d := table_bound _ _
lemma symBlock {d k : α → ℕ} (hd : Pr d) (hk : Pr k) :
    Sym (fun a => block (d a) (k a)) := by
  refine ⟨_,prTable (a := fun a m => (X (2 * Nat.pair (k a) (idx m)) : Pol))
    hd (((pk 2).mul (hk.lift.npair (pIdx.comp ps))).var), fun a x y => ?_⟩
  simp [spec_table,aeval_X,mixL,block]

lemma realize (d : ℕ) (p : ℕ → P) (hp : ∀ k, (p k).totalDegree ≤ d) :
    ∃ x : Env, ∀ k, block d k x = p k := by
  refine ⟨fun n => coeff (unpack n.unpair.2) (p n.unpair.1),fun k => ?_⟩
  simp only [block,Nat.unpair_pair,unpack_idx]
  exact table_repr (hp k)

end

/-! ## Quotients and points -/

section
/- Principal ideal membership and its complement. The quotient has bounded
   degree. On an irreducible hypersurface a point witnesses nonmembership. -/
variable {α : Type} [Rep α] {f p : α → Env → P}

def quotientVars (d : ℕ) : T := table d (fun m => X (2*idx m+1))
lemma pQuot : Pr quotientVars :=
  prTable (a := fun _ m => (X (2*idx m+1) : Pol)) pid
    ((((pk 2).mul (pIdx.comp ps)).add (pk 1)).var)
lemma spec_quot (d : ℕ) (x y : Env) :
    spec (mix x y) (quotientVars d) = table d (fun m => y (idx m)) := by
  simp [quotientVars,spec_table,mixR]

lemma Sym.divides (hf : Sym f) (hp : Sym p) :
    Rel (fun a x => f a x ∣ p a x) := by
  obtain ⟨b,hb,eb⟩ := hf
  obtain ⟨c,hc,ec⟩ := hp
  refine ⟨_,pEqs.comp (hc.sub (hb.mul (pQuot.comp hc.td))),fun a x => ?_⟩
  simp only [eqs_iff,map_sub,map_mul,eb,ec,spec_quot,sub_eq_zero]
  constructor
  · intro h
    by_cases h0 : p a x = 0
    · exact ⟨fun _ => 0,by simp [h0,table]⟩
    obtain ⟨q,e⟩ := h
    have hd : q.totalDegree ≤ (c a).totalDegree := by
      apply (totalDegree_le_of_dvd_of_isDomain (show q ∣ p a x by
        rw [e]; exact dvd_mul_left _ _) h0).trans
      rw [← ec a x (fun _ => 0)]
      unfold spec totalDegree
      exact Finset.sup_mono (support_map_subset _ _)
    refine ⟨fun n => coeff (unpack n) q,?_⟩
    simp only [unpack_idx,table_repr hd,e]
  · rintro ⟨y,hy⟩
    exact ⟨_,hy⟩

def away (g q : P) := ∃ z : Fin 3 → K, eval z g = 0 ∧ eval z q ≠ 0
lemma away_iff {g q : P} (hg : Irreducible g) : away g q ↔ ¬g ∣ q := by
  have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime
  have h : g ∣ q ↔ ∀ z : Fin 3 → K, eval z g = 0 → eval z q = 0 := by
    rw [← Ideal.mem_span_singleton,← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus
      (K := K) (Ideal.span {g}),mem_vanishingIdeal_iff,zeroLocus_span]
    simp [aeval_eq_eval]
  simp [away,h]

def pointSub (p : T) := eval (fun i : Fin 3 => (X (2*i.val+1) : Pol)) p
lemma pPoint : Pr pointSub := by
  have pi : Pr (fun i : Fin 3 => i.val) := ⟨_,Primrec.fin_val,fun _ => rfl⟩
  exact Pr.ev (α := T) (p := id) (h := RingHom.id Pol)
    (v := fun _ i => X (2*i.val+1)) pid pid ((((pk 2).mul (pi.comp ps)).add (pk 1)).var)
lemma pointSub_spec (p : T) (x y : Env) :
    aeval (mix x y) (pointSub p) = eval (fun i : Fin 3 => y i.val) (spec (mix x y) p) := by
  let h := (aeval (mix x y) : Pol →ₐ[ℚ] K).toRingHom
  change h (eval _ p) = eval _ (MvPolynomial.map h p)
  rw [eval₂_comp,eval_map]
  have he : h ∘ (fun i : Fin 3 => (X (2*i.val+1) : Pol)) = (fun i : Fin 3 => y i.val) := by
    funext i
    change aeval (mix x y) (X (2*i.val+1) : Pol) = _
    rw [aeval_X,mixR]
  rw [he]

lemma Sym.witness (hf : Sym f) (hp : Sym p) :
    Rel (fun a x => away (f a x) (p a x)) := by
  obtain ⟨b,hb,eb⟩ := hf
  obtain ⟨c,hc,ec⟩ := hp
  refine ⟨_,(pPoint.comp hb).oneSet.join
    (((pk (X 7 : Pol)).mul (pPoint.comp hc)).sub (pk 1)).oneSet, fun a x => ?_⟩
  have aux (y : Env) : aeval (mix x y) (X 7 : Pol) = y 3 :=
    (aeval_X _ _).trans (mixR x y 3)
  simp only [holds,Finset.mem_union,Finset.mem_singleton,or_imp,forall_and,
    forall_eq,pointSub_spec,eb,ec,map_sub,map_mul,aux,map_one,sub_eq_zero]
  constructor
  · rintro ⟨z,hz,hq⟩
    let y := fun n => if h : n < 3 then z ⟨n,h⟩ else (eval z (p a x))⁻¹
    have hy : (fun i : Fin 3 => y i.val) = z := funext fun i => dif_pos i.isLt
    refine ⟨y,?_⟩
    rw [hy]
    exact ⟨hz,inv_mul_cancel₀ hq⟩
  · rintro ⟨y,hy,e⟩
    exact ⟨_,hy,right_ne_zero_of_mul_eq_one e⟩

end

/-! ## Input decoding and geometric irreducibility -/

section
abbrev Code := List (ℕ × ℕ × ℕ × ℤ × ℕ)
abbrev Q := Tri ℚ
def extQ : Q →+* P := MvPolynomial.map (algebraMap ℚ K)
def surface (c : Code) := extQ (decodeSurface c)

lemma pDecode : Pr decodeSurface := by
  have h : Pr (fun u : ℤ × ℕ => (u.1 : ℚ) / ((u.2 : ℚ)+1)) := by
    exact (pfrac.comp ((pInt.comp pf).fst.pair ((pInt.comp pf).snd.pair ps))).eq
      fun u => frac_raw u.1 u.2
  unfold decodeSurface
  apply Pr.sum
  apply Pr.map pid
  exact (((h.comp ps.snd.snd.snd).constP.mul ((pk (X 0)).pow ps.fst)).mul
    ((pk (X 1)).pow ps.snd.fst)).mul ((pk (X 2)).pow ps.snd.snd.fst)

lemma pBase : Pr (MvPolynomial.map (σ := Fin 3) (C : ℚ →+* Pol)) := by
  have h : Pr (fun p : Q => ∑ m ∈ p.support, monomial m (C (coeff m p) : Pol)) := by
    apply pid.support.fsSum
    exact ps.mon (pf.coef ps).constP
  refine h.eq fun p => ?_
  conv_rhs => arg 2; rw [p.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_monomial _ _ _).symm

lemma symSurface : Sym (fun c _ => surface c) := by
  refine ⟨_,pBase.comp pDecode,fun c x y => ?_⟩
  unfold surface extQ spec
  rw [map_map]
  have h : ((aeval (mix x y) : Pol →ₐ[ℚ] K).toRingHom.comp (C : ℚ →+* Pol)) =
      algebraMap ℚ K := by
    ext r
    exact aeval_C _ r
  rw [h]

lemma degreeQ (p : Q) : (extQ p).totalDegree = p.totalDegree := by
  unfold extQ totalDegree
  rw [support_map_of_injective _ (algebraMap ℚ K).injective]

lemma unit_degree {p : P} (hp : p ≠ 0) : IsUnit p ↔ p.totalDegree = 0 := by
  rw [MvPolynomial.isUnit_iff_totalDegree_of_isReduced,isUnit_iff_ne_zero]
  refine and_iff_right_of_imp fun hd hz => hp ?_
  exact (totalDegree_eq_zero_iff_eq_C.mp hd).trans (by rw [hz,map_zero])

def factors (p : P) (d : ℕ) := ∃ x, p = block d 0 x * block d 1 x

lemma irr_iff (p : P) : Irreducible p ↔
    p.totalDegree ≠ 0 ∧ ¬factors p (p.totalDegree-1) := by
  constructor
  · intro h
    have hd := mt (unit_degree h.ne_zero).mpr h.not_isUnit
    refine ⟨hd,?_⟩
    rintro ⟨x,e⟩
    have hn := h.ne_zero
    rw [e] at hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    have he := (congrArg totalDegree e).trans (totalDegree_mul_of_isDomain ha hb)
    have ha' := block_degree (p.totalDegree-1) 0 x
    have hb' := block_degree (p.totalDegree-1) 1 x
    rcases h.isUnit_or_isUnit e with hu|hu
    · have := (unit_degree ha).mp hu
      omega
    · have := (unit_degree hb).mp hu
      omega
  · rintro ⟨hd,hf⟩
    have hn : p ≠ 0 := by rintro rfl; exact hd totalDegree_zero
    refine ⟨mt (unit_degree hn).mp hd,?_⟩
    intro a b he
    rw [he] at hn
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hn
    rw [unit_degree ha,unit_degree hb]
    have e := (congrArg totalDegree he).trans (totalDegree_mul_of_isDomain ha hb)
    by_contra h
    apply hf
    obtain ⟨x,hx⟩ := realize (p.totalDegree-1) (fun i => if i = 0 then a else b)
      (fun i => by split <;> omega)
    exact ⟨x,by rw [hx,hx]; exact he⟩

lemma decIrred : Dec (fun c => Irreducible (surface c)) := by
  let d := fun c => (decodeSurface c).totalDegree
  have pd : Pr d := pDecode.td
  have h := pd.subN (pk 1)
  have r := (symSurface.sub ((symBlock h (pk 0)).mul (symBlock h (pk 1)))).zero
  refine ((pd.same (pk 0)).negp.dec.conj r.solve.neg).iff fun c => ?_
  rw [irr_iff]
  simp only [surface,degreeQ,d,factors,sub_eq_zero]

end

/-! ## The rational height box -/

section
/- At positive height only the original coefficient blocks are restricted.
   The equations use the whole rational box, including nonreduced names. -/
def box (h : ℕ) : Finset ℚ :=
  let r := Finset.range (h+1)
  (r ×ˢ (r ×ˢ Finset.range h)).image frac

lemma pBox : Pr box := by
  have hr : Pr (fun h : ℕ => Finset.range (h+1)) := (pid.add (pk 1)).fsRange
  exact (hr.cross (hr.cross pid.fsRange)).fsMap (u := fun _ => frac) (pfrac.comp ps)

lemma reduced_bound (n : ℤ) (d : ℕ) (hd : d ≠ 0) :
    ((n : ℚ) / (d : ℚ)).num.natAbs ≤ n.natAbs ∧ ((n : ℚ) / (d : ℚ)).den ≤ d := by
  obtain ⟨c,hn,hc⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den n (d := (d : ℤ))
    (by exact_mod_cast hd)
  rw [Int.cast_natCast] at hn hc
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0,zero_mul] at hc
    exact hd (by exact_mod_cast hc)
  have hc1 := Int.natAbs_pos.mpr hc0
  have h1 := congrArg Int.natAbs hn
  have h2 := congrArg Int.natAbs hc
  rw [Int.natAbs_mul] at h1
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at h2
  exact ⟨le_trans (Nat.le_mul_of_pos_left _ hc1) (le_of_eq h1.symm),
    le_trans (Nat.le_mul_of_pos_left _ hc1) (le_of_eq h2.symm)⟩

lemma mem_box {h : ℕ} {q : ℚ} : q ∈ box h ↔ q.num.natAbs ≤ h ∧ q.den ≤ h := by
  constructor
  · intro hq
    obtain ⟨⟨a,b,k⟩,ht,rfl⟩ := Finset.mem_image.mp hq
    simp only [Finset.mem_product,Finset.mem_range] at ht
    have e : frac (a,b,k) = (((a : ℤ)-b : ℤ) : ℚ) / ((k+1 : ℕ) : ℚ) := by
      simp [frac]
    rw [e]
    obtain ⟨hn,hd⟩ := reduced_bound ((a : ℤ)-b) (k+1) (Nat.succ_ne_zero k)
    exact ⟨hn.trans (by omega),hd.trans ht.2.2⟩
  · rintro ⟨hn,hd⟩
    refine Finset.mem_image.mpr ⟨raw q.num (q.den-1),?_,?_⟩
    · simp only [raw,Finset.mem_product,Finset.mem_range]
      have := q.den_pos
      omega
    · rw [frac_raw,← Nat.cast_one (R := ℚ),← Nat.cast_add,
        Nat.sub_add_cancel q.den_pos,Rat.num_div_den]

def good (h : ℕ) (a : K) := h = 0 ∨ ∃ q ∈ box h, algebraMap ℚ K q = a
lemma good_zero (h : ℕ) : good h 0 := by
  by_cases e : h = 0
  · exact Or.inl e
  · exact Or.inr ⟨0,mem_box.mpr (by simp; omega),map_zero _⟩

def height (h : ℕ) (p : P) := ∀ m, good h (coeff m p)
def bounded (d h : ℕ) (p : Q) := p.totalDegree ≤ d ∧
  ∀ j ∈ p.support, (coeff j p).num.natAbs ≤ h ∧ (coeff j p).den ≤ h

lemma rational_height {h d : ℕ} (hh : h ≠ 0) (p : P) :
    p.totalDegree ≤ d ∧ height h p ↔ ∃ q, bounded d h q ∧ extQ q = p := by
  constructor
  · rintro ⟨hd,hp⟩
    choose a ha ea using fun i => (hp i).resolve_left hh
    refine ⟨table d a,⟨table_bound _ _,fun j hj => ?_⟩,?_⟩
    · have ht := supp_slots (table_bound d a) hj
      rw [coeff_table,if_pos ht]
      exact mem_box.mp (ha j)
    · apply MvPolynomial.ext
      intro i
      rw [extQ,coeff_map,coeff_table]
      split
      · exact ea i
      · rename_i hi
        rw [map_zero,notMem_support_iff.mp (fun t => hi (supp_slots hd t))]
  · rintro ⟨q,⟨hd,hq⟩,rfl⟩
    refine ⟨(degreeQ q).le.trans hd,fun m => ?_⟩
    rw [extQ,coeff_map]
    by_cases hm : m ∈ q.support
    · exact Or.inr ⟨_,mem_box.mpr (hq m hm),rfl⟩
    · rw [notMem_support_iff.mp hm,map_zero]
      exact good_zero _

def restrictEq (h : ℕ) (b : Pol) : Pol :=
  if h = 0 then 0 else ∏ q ∈ box h, (b - C q)
lemma restrict_spec (h : ℕ) (b : Pol) (z : Env) :
    aeval z (restrictEq h b) = 0 ↔ good h (aeval z b) := by
  by_cases hh : h = 0
  · simp [restrictEq,hh,good]
  · simp only [restrictEq,ite_false,good,hh,false_or,map_prod,Finset.prod_eq_zero_iff,
      map_sub,aeval_C,sub_eq_zero]
    simp only [eq_comm]

lemma pRestrict : Pr (fun t : ℕ × Pol => restrictEq t.1 t.2) := by
  unfold restrictEq
  apply (pf.same (pk 0)).branch (pk 0)
  apply (pBox.comp pf).fsProd
  exact pf.snd.sub ps.constP

def heightSys (h : ℕ) (b : T) := b.support.image fun m => restrictEq h (coeff m b)
lemma height_spec (h : ℕ) (b : T) (z : Env) :
    holds (heightSys h b) z ↔ height h (spec z b) := by
  simp only [holds,heightSys,Finset.forall_mem_image,restrict_spec,height,spec,coeff_map]
  constructor
  · intro t m
    by_cases hm : m ∈ b.support
    · exact t hm
    · rw [notMem_support_iff.mp hm,map_zero]
      exact good_zero _
  · exact fun t m _ => t m

lemma Sym.ht {α : Type} [Rep α] {p : α → Env → P} {h : α → ℕ}
    (hp : Sym p) (hh : Pr h) : Rel (fun a x => height (h a) (p a x)) := by
  obtain ⟨b,hb,eb⟩ := hp
  have hr : Pr (fun a => heightSys (h a) (b a)) := by
    unfold heightSys
    apply hb.support.fsMap
    exact pRestrict.comp (hh.lift.pair (hb.lift.coef ps))
  exact ⟨_,hr,fun a x => by simp only [height_spec,eb,exists_const]⟩

end

/-! ## Clearing the denominators -/

section
/- Homogeneous clearing in three variables. Use all degree slots, so that
   specialization can cancel coefficients without changing the formula. -/
def cleared {R : Type} [CommSemiring R] (k : ℕ) (n d : Fin 3 → Tri R) (p : Tri R) :=
  ∑ m ∈ slots k, C (coeff m p) *
    ∏ i, (n i ^ m i * d i ^ (k - m i))

variable {α : Type} [Rep α]

lemma pCleared {k : α → ℕ} {n d : α → Fin 3 → T} {p : α → T}
    (hk : Pr k) (hn : Pr n) (hd : Pr d) (hp : Pr p) :
    Pr (fun a => cleared (k a) (n a) (d a) (p a)) := by
  unfold cleared
  apply (pSlots.comp hk).fsSum
  apply Pr.mul (hp.lift.coef ps).constP
  apply Pr.fsProd (pk _)
  exact ((hn.lift.lift.atFin ps).pow (pf.snd.get ps)).mul
    ((hd.lift.lift.atFin ps).pow (hk.lift.lift.subN (pf.snd.get ps)))

lemma spec_cleared (x : Env) (k : ℕ) (n d : Fin 3 → T) (p : T) :
    spec x (cleared k n d p) =
    cleared k (fun i => spec x (n i)) (fun i => spec x (d i)) (spec x p) := by
  simp only [cleared,spec,map_sum,map_mul,map_C,map_prod,map_pow,coeff_map]

lemma symCleared {k : α → ℕ} {n d : α → Env → Fin 3 → P} {p : α → Env → P}
    (hk : Pr k) (hn : ∀ i, Sym (fun a x => n a x i))
    (hd : ∀ i, Sym (fun a x => d a x i)) (hp : Sym p) :
    Sym (fun a x => cleared (k a) (n a x) (d a x) (p a x)) := by
  unfold Sym at hn hd
  choose b hb eb using hn
  choose c hc ec using hd
  obtain ⟨w,hw,ew⟩ := hp
  refine ⟨_,pCleared (n := fun a i => b i a) (d := fun a i => c i a)
    hk (prFun hb) (prFun hc) hw,fun a x y => ?_⟩
  simp only [spec_cleared,eb,ec,ew]

section
variable {L : Type} [Field L] [Algebra K L]

lemma clearing (B u : P →ₐ[K] L) (k : ℕ) (n d : Fin 3 → P)
    (he : ∀ i, B (n i) = u (X i) * B (d i)) (p : P) (hp : p.totalDegree ≤ k) :
    B (cleared k n d p) = u p * (∏ i, B (d i)) ^ k := by
  conv_rhs => lhs; rw [← table_repr hp]
  unfold table cleared
  rw [map_sum,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hh (i) : B (n i ^ m i * d i ^ (k - m i)) = u (X i) ^ m i * B (d i) ^ k := by
    rw [map_mul,map_pow,he,mul_pow,map_pow,mul_assoc,← pow_add,
      Nat.add_sub_of_le ((wt_le m i).trans (mem_slots.mp hm))]
  have hc (z : K) : B (C z) = u (C z) := (B.commutes _).trans (u.commutes _).symm
  rw [map_mul,hc,map_prod,monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_mul,map_prod,mul_assoc,← Finset.prod_pow,← Finset.prod_mul_distrib]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => by rw [hh,map_pow])
end

abbrev Triple := Fin 3 → P
/-- Conditions on the map into the function field of g. The last two
    congruences express the pullback of the opposite coordinate pair. -/
def side (f g : P) (D : ℕ) (n d m e : Triple) :=
  (∀ i, away g (d i)) ∧
  g ∣ cleared f.totalDegree n d f ∧
  ∀ i, away g (cleared D n d (e i)) ∧
    g ∣ cleared D n d (m i) - X i * cleared D n d (e i)

lemma relSide {f g : α → Env → P} {D k : α → ℕ}
    {n d m e : α → Env → Triple} (hf : Sym f) (hg : Sym g)
    (hD : Pr D) (hk : Pr k) (ek : ∀ a x, (f a x).totalDegree = k a)
    (hn : ∀ i, Sym (fun a x => n a x i)) (hd : ∀ i, Sym (fun a x => d a x i))
    (hm : ∀ i, Sym (fun a x => m a x i)) (he : ∀ i, Sym (fun a x => e a x i)) :
    Rel (fun a x => side (f a x) (g a x) (D a) (n a x) (d a x) (m a x) (e a x)) := by
  simp only [side,ek]
  apply Rel.conj
  · apply Rel.all3
    exact fun i => hg.witness (hd i)
  apply Rel.conj (hg.divides (symCleared hk hn hd hf))
  apply Rel.all3
  intro i
  have hr := symCleared (n := n) (d := d) hD hn hd (he i)
  exact (hg.witness hr).conj
    (hg.divides ((symCleared hD hn hd (hm i)).sub ((Sym.var i).mul hr)))

end

/-! ## Equivalence with the substitution conditions -/

section
section
variable {L : Type} [Field L] [Algebra K L] {g : P} (B : P →ₐ[K] L)
  (hg : Irreducible g) (hB : ∀ p, B p = 0 ↔ g ∣ p)
  (f : P) (D : ℕ) (n d m e : Triple)
  (hm : ∀ i, (m i).totalDegree ≤ D) (he : ∀ i, (e i).totalDegree ≤ D)

def direct (u : P →ₐ[K] L) (n d : Triple) :=
  ∀ i, B (d i) ≠ 0 ∧ B (n i) = u (X i) * B (d i)
def pulled (u : P →ₐ[K] L) (m e : Triple) :=
  ∀ i, u (e i) ≠ 0 ∧ u (m i) = B (X i) * u (e i)

include hg hB hm he in
lemma side_fixed (u : P →ₐ[K] L) (h : direct B u n d) :
    side f g D n d m e ↔ u f = 0 ∧ pulled B u m e := by
  have ha (p : P) : away g p ↔ B p ≠ 0 := (away_iff hg).trans (not_congr (hB p).symm)
  have hn (k : ℕ) : (∏ i, B (d i)) ^ k ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => (h i).1)
  have hc (k : ℕ) := clearing B u k n d (fun i => (h i).2)
  have hf : g ∣ cleared f.totalDegree n d f ↔ u f = 0 := by
    rw [← hB,hc _ _ le_rfl,mul_eq_zero,or_iff_left (hn _)]
  have hi (i) : away g (cleared D n d (e i)) ∧
      g ∣ cleared D n d (m i) - X i * cleared D n d (e i) ↔
      u (e i) ≠ 0 ∧ u (m i) = B (X i) * u (e i) := by
    rw [ha,← hB,map_sub,map_mul,hc _ _ (he i),hc _ _ (hm i),sub_eq_zero,
      ← mul_assoc,mul_left_inj' (hn D)]
    simp [hn]
  exact (and_iff_right (fun i => (ha _).mpr (h i).1)).trans
    (and_congr hf (forall_congr' hi))

include hg hB hm he in
lemma side_iff :
    side f g D n d m e ↔
      ∃ u : P →ₐ[K] L, u f = 0 ∧ direct B u n d ∧ pulled B u m e := by
  constructor
  · intro hs
    let u : P →ₐ[K] L := aeval (fun i => B (n i) / B (d i))
    have hu : direct B u n d := by
      intro i
      have hz := (not_congr (hB _)).mpr ((away_iff hg).mp (hs.1 i))
      refine ⟨hz,?_⟩
      rw [show u (X i) = B (n i) / B (d i) from aeval_X _ _,div_mul_cancel₀ _ hz]
    obtain ⟨hf,ht⟩ := (side_fixed B hg hB f D n d m e hm he u hu).mp hs
    exact ⟨u,hf,hu,ht⟩
  · rintro ⟨u,hf,hu,ht⟩
    exact (side_fixed B hg hB f D n d m e hm he u hu).mpr ⟨hf,ht⟩
end

def admiss (D H : ℕ) (p : P) := p.totalDegree ≤ D ∧ height H p

def rows (D H : ℕ) (n : Triple) := ∀ i, admiss D H (n i)

def trial (f g : P) (D H : ℕ) :=
  ∃ n d m e : Triple, rows D H n ∧ rows D H d ∧ rows D H m ∧ rows D H e ∧
    side f g D n d m e ∧ side g f D m e n d

section
variable {U V : Type} [Field U] [Field V] [Algebra K U] [Algebra K V]
  (A : P →ₐ[K] U) (B : P →ₐ[K] V)

def substitutions {W : Type} (j : W → P) (ok : W → Prop) (f g : P) :=
  ∃ (u : P →ₐ[K] V) (v : P →ₐ[K] U), u f = 0 ∧ v g = 0 ∧
    (∀ i : Fin 3, ∃ n d, ok n ∧ ok d ∧
      B (j d) ≠ 0 ∧ B (j n) = u (X i) * B (j d) ∧
      v (j d) ≠ 0 ∧ v (j n) = A (X i) * v (j d)) ∧
    (∀ i : Fin 3, ∃ n d, ok n ∧ ok d ∧
      A (j d) ≠ 0 ∧ A (j n) = v (X i) * A (j d) ∧
      u (j d) ≠ 0 ∧ u (j n) = B (X i) * u (j d))

lemma trial_iff {W : Type} (j : W → P) (ok : W → Prop) {f g : P}
    (hf : Irreducible f) (hg : Irreducible g)
    (hA : ∀ p, A p = 0 ↔ f ∣ p) (hB : ∀ p, B p = 0 ↔ g ∣ p) (D H : ℕ)
    (goodRep : ∀ p, admiss D H p ↔ ∃ w, ok w ∧ j w = p) :
    trial f g D H ↔ substitutions A B j ok f g := by
  constructor
  · rintro ⟨n,d,m,e,hn,hd,hm,he,s,t⟩
    obtain ⟨u,hu,u1,u2⟩ := (side_iff B hg hB f D n d m e
      (fun i => (hm i).1) (fun i => (he i).1)).mp s
    obtain ⟨v,hv,v1,v2⟩ := (side_iff A hf hA g D m e n d
      (fun i => (hn i).1) (fun i => (hd i).1)).mp t
    refine ⟨u,v,hu,hv,fun i => ?_,fun i => ?_⟩
    · obtain ⟨a,ha,ea⟩ := (goodRep _).mp (hn i)
      obtain ⟨b,hb,eb⟩ := (goodRep _).mp (hd i)
      refine ⟨a,b,ha,hb,?_⟩
      rw [ea,eb]
      exact ⟨(u1 i).1,(u1 i).2,v2 i⟩
    · obtain ⟨a,ha,ea⟩ := (goodRep _).mp (hm i)
      obtain ⟨b,hb,eb⟩ := (goodRep _).mp (he i)
      refine ⟨a,b,ha,hb,?_⟩
      rw [ea,eb]
      exact ⟨(v1 i).1,(v1 i).2,u2 i⟩
  · rintro ⟨u,v,hu,hv,s,t⟩
    choose n d hn hd u1 u2 v3 v4 using s
    choose m e hm he v1 v2 u3 u4 using t
    have h (w : Fin 3 → W) (hw : ∀ i, ok (w i)) : rows D H (j ∘ w) :=
      fun i => (goodRep _).mpr ⟨_,hw i,rfl⟩
    refine ⟨_,_,_,_,h n hn,h d hd,h m hm,h e he,?_,?_⟩
    · exact (side_iff B hg hB f D _ _ _ _
        (fun i => (h m hm i).1) (fun i => (h e he i).1)).mpr
        ⟨u,hu,fun i => ⟨u1 i,u2 i⟩,fun i => ⟨u3 i,u4 i⟩⟩
    · exact (side_iff A hf hA g D _ _ _ _
        (fun i => (h n hn i).1) (fun i => (h d hd i).1)).mpr
        ⟨v,hv,fun i => ⟨v1 i,v2 i⟩,fun i => ⟨v3 i,v4 i⟩⟩
end

end

/-! ## The total test -/

section
/- Four rows with three entries apiece. Every coefficient uses the same
   slot wherever its polynomial occurs in a direct or inverse condition. -/
def row (d k : ℕ) (x : Env) (i : Fin 3) : P := block d (Nat.pair k i.val) x

lemma rows_realize {D H : ℕ} {n d m e : Triple}
    (hn : rows D H n) (hd : rows D H d) (hm : rows D H m) (he : rows D H e) :
    ∃ x, row D 0 x = n ∧ row D 1 x = d ∧ row D 2 x = m ∧ row D 3 x = e := by
  let r := fun k => if k = 0 then n else if k = 1 then d else if k = 2 then m else e
  have hr (k) : rows D H (r k) := by
    unfold r
    split_ifs <;> assumption
  let c := fun j : ℕ => r j.unpair.1 (Fin.ofNat 3 j.unpair.2)
  obtain ⟨x,hx⟩ := realize D c (fun j => (hr _ _).1)
  have eq (k) : row D k x = r k := by
    funext i
    rw [row,hx]
    unfold c
    rw [Nat.unpair_pair]
    exact congrArg (r k) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  exact ⟨x,eq 0,eq 1,eq 2,eq 3⟩

abbrev Input := ((Code × Code) × ℕ) × ℕ
def leftP (a : Input) := surface a.1.1.1
def rightP (a : Input) := surface a.1.1.2
def deg (a : Input) := a.1.2
def arr (k : ℕ) (a : Input) := row (deg a) k

lemma symArr (k : ℕ) (i : Fin 3) : Sym (fun a x => arr k a x i) :=
  symBlock pf.snd (pk _)

lemma relRows (k : ℕ) : Rel (fun a x => rows (deg a) a.2 (arr k a x)) := by
  unfold rows
  apply Rel.all3
  intro i
  exact ((symArr k i).ht ps).iff fun _ _ =>
    (and_iff_right (block_degree _ _ _)).symm

def combined (a : Input) (x : Env) :=
  rows (deg a) a.2 (arr 0 a x) ∧ rows (deg a) a.2 (arr 1 a x) ∧
  rows (deg a) a.2 (arr 2 a x) ∧ rows (deg a) a.2 (arr 3 a x) ∧
  side (leftP a) (rightP a) (deg a) (arr 0 a x) (arr 1 a x) (arr 2 a x) (arr 3 a x) ∧
  side (rightP a) (leftP a) (deg a) (arr 2 a x) (arr 3 a x) (arr 0 a x) (arr 1 a x)

lemma relCombined : Rel combined := by
  have hf : Sym (fun a _ => leftP a) := symSurface.comp pf.fst.fst
  have hg : Sym (fun a _ => rightP a) := symSurface.comp pf.fst.snd
  have pd : Pr deg := pf.snd
  unfold combined
  refine (relRows 0).conj ((relRows 1).conj ((relRows 2).conj ((relRows 3).conj
    (Rel.conj ?_ ?_))))
  · exact relSide (n := arr 0) (d := arr 1) (m := arr 2) (e := arr 3) hf hg
      pd (pDecode.td.comp pf.fst.fst) (fun a _ => degreeQ _)
      (symArr 0) (symArr 1) (symArr 2) (symArr 3)
  · exact relSide (n := arr 2) (d := arr 3) (m := arr 0) (e := arr 1) hg hf
      pd (pDecode.td.comp pf.fst.snd) (fun a _ => degreeQ _)
      (symArr 2) (symArr 3) (symArr 0) (symArr 1)

lemma combined_iff (a : Input) :
    (∃ x, combined a x) ↔ trial (leftP a) (rightP a) (deg a) a.2 := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨arr 0 a x,arr 1 a x,arr 2 a x,arr 3 a x,hx⟩
  · rintro ⟨n,d,m,e,hn,hd,hm,he,s,t⟩
    obtain ⟨x,h1,h2,h3,h4⟩ := rows_realize hn hd hm he
    refine ⟨x,?_⟩
    unfold combined arr
    rw [h1,h2,h3,h4]
    exact ⟨hn,hd,hm,he,s,t⟩

def accepts (a : Input) :=
  Irreducible (leftP a) ∧ Irreducible (rightP a) ∧ trial (leftP a) (rightP a) (deg a) a.2

lemma decAccepts : Dec accepts :=
  (decIrred.comp pf.fst.fst).conj
    ((decIrred.comp pf.fst.snd).conj (relCombined.solve.iff combined_iff))

lemma readCode (c : Code) : val (α := Code) c = c := by
  change List.map id c = c
  exact List.map_id _

lemma testExists : ∃ test : Input → Bool, Computable test ∧ ∀ a, test a = true ↔ accepts a := by
  obtain ⟨b,hb,eb⟩ := decAccepts
  refine ⟨b,hb,fun a => ?_⟩
  have e : val (α := Input) a = a := by
    rcases a with ⟨⟨⟨c,d⟩,k⟩,h⟩
    change (((val (α := Code) c,val (α := Code) d),k),h) = _
    rw [readCode,readCode]
  exact (eb a).trans (by rw [e])

end

end SurfTest

open SurfTest

theorem OMA.solution : OMA.R_mo_168940_R1.H2 := by
  obtain ⟨test,ht,et⟩ := testExists
  refine ⟨test,ht,fun c₁ c₂ D H => ?_⟩
  rw [et]
  unfold accepts
  apply and_congr_right
  intro h₁
  apply and_congr_right
  intro h₂
  let f := surface c₁
  let g := surface c₂
  have hf : Irreducible f := h₁
  have hg : Irreducible g := h₂
  have : (Ideal.span {f}).IsPrime := (Ideal.span_singleton_prime hf.ne_zero).mpr hf.prime
  have : (Ideal.span {g}).IsPrime := (Ideal.span_singleton_prime hg.ne_zero).mpr hg.prime
  let U := FractionRing (P ⧸ Ideal.span {f})
  let V := FractionRing (P ⧸ Ideal.span {g})
  let A := (IsScalarTower.toAlgHom K (P ⧸ Ideal.span {f}) U).comp
    (Ideal.Quotient.mkₐ K (Ideal.span {f}))
  let B := (IsScalarTower.toAlgHom K (P ⧸ Ideal.span {g}) V).comp
    (Ideal.Quotient.mkₐ K (Ideal.span {g}))
  have hA (p : P) : A p = 0 ↔ f ∣ p := coords_zero A (fun _ => rfl)
  have hB (p : P) : B p = 0 ↔ g ∣ p := coords_zero B (fun _ => rfl)
  change trial f g D H ↔ if H = 0 then
    substitutions A B id (fun p : P => p.totalDegree ≤ D) f g
    else substitutions A B extQ (bounded D H) f g
  split
  · rename_i hz
    subst H
    apply trial_iff A B _ _ hf hg hA hB
    intro p
    simp [admiss,height,good]
  · rename_i hz
    exact trial_iff A B extQ (bounded D H) hf hg hA hB D H (rational_height hz)

end
