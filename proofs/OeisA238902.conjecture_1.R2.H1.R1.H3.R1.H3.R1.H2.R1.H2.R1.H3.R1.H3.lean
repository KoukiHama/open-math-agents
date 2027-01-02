import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 73.
A word gives each prime and the inverse of 162 modulo that prime.
Masks for the 2358 primes between 5 and 20999 account for all possible
divisors below 21000, since the progression avoids two and three.
The span of a mask is 400000 progression indices.

Adapted from the wheel sieve by @para1lel and @ksepehr in
proofs/OeisA238902.conjecture_1.R1.H1.R2.H3.lean, with the initial mask
and column lemmas of @Eloitor in PR #263289.
The geometric series identity below and the initial mask argument draw
on the certificate by @Dolcruz for conjecture 2, which credits work
from Neal Patel's refutation of A262995,
https://github.com/thatnealpatel/proofs, file
Proofs/Sorry/NumberComplexity/A262995Refutation.lean at commit
e0c9810910fd2faa896326257d0a7b95216756cc, used under the MIT License:

  MIT License

  Copyright (c) 2026 Neal Patel

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the 'Software'), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED 'AS IS', WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.

(Double quotes in the license notice are written as single quotes because this
repository forbids the double-quote character.)
-/

namespace LaneSieve
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b96f94bd0a7765677920e086281d37b42df8102d/proofs/OeisA238902.conjecture_2.R1.H1.lean (via LTS Wiki)
theorem geo_succ {q : ℕ} (hq : 2 ≤ q) (L : ℕ) :
    (q ^ (L + 1) - 1) / (q - 1) = q * ((q ^ L - 1) / (q - 1)) + 1 := by
  obtain ⟨s, hs⟩ : q - 1 ∣ q ^ L - 1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow q 1 L
  have h1 : 1 ≤ q ^ L := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ q ^ (L + 1) := Nat.one_le_pow _ _ (by omega)
  have hpos : 0 < q - 1 := by omega
  have key : q ^ (L + 1) - 1 = (q - 1) * (q * s + 1) := by
    zify [h1, h2, (by omega : 1 ≤ q)] at hs ⊢
    rw [pow_succ]
    have hsm := congrArg (fun z : ℤ => (q : ℤ) * z) hs
    nlinarith only [hsm]
  rw [key, hs, Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem stripe {d : ℕ} (hd : 0 < d) (L i : ℕ) (hi : i < d * L) :
    (((2^d)^L - 1) / (2^d - 1)).testBit i = true ↔ d ∣ i := by
  induction L generalizing i with
  | zero => simp at hi
  | succ L ih =>
    have h : 2 ≤ 2^d := (show 2 ≤ 2^1 by decide).trans (Nat.pow_le_pow_right (by decide) hd)
    rw [geo_succ h, Nat.testBit_two_pow_mul_add _ (show 1 < 2^d by omega)]
    rw [Nat.mul_succ] at hi
    split_ifs with hs
    · rw [Nat.testBit_one_eq_true_iff_self_eq_zero]
      exact ⟨fun e => e.symm ▸ dvd_zero d, fun dv => Nat.eq_zero_of_dvd_of_lt dv hs⟩
    · rw [ih _ (by omega)]
      exact ⟨fun dv => by simpa [Nat.sub_add_cancel (by omega : d ≤ i)] using Nat.dvd_add dv (dvd_refl d),
         fun dv => Nat.dvd_sub dv (dvd_refl d)⟩

/-- Sieve the entire initial interval with one bit per integer. Each stripe begins at 2d. -/
theorem bit_sieve (N : ℕ) (ds : List ℕ)
    (hall : ∀ p : ℕ, p.Prime → p * p < N → p ∈ ds) (hds : ∀ d ∈ ds, 2 ≤ d)
    {i : ℕ} (hi : i < N) :
    (ds.foldl (fun B d =>
      let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^N-1) ^^^ 3)).testBit i = true ↔ i.Prime := by
  have aux (l : List ℕ) (hl : ∀ d ∈ l, 2 ≤ d) (B : ℕ) :
      (l.foldl (fun B d =>
        let M := (((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)
        B ^^^ (B &&& M)) B).testBit i = true ↔
      B.testBit i = true ∧ ∀ d ∈ l, ¬ (2*d ≤ i ∧ d ∣ i) := by
    induction l generalizing B with
    | nil => simp
    | cons d l ih =>
      have hd : 0 < d := lt_of_lt_of_le (by decide : 0 < 2) (hl d List.mem_cons_self)
      have bound := Nat.lt_mul_div_succ N hd
      have hm : ((((2^d)^(N/d+1) - 1) / (2^d - 1)) <<< (2*d)).testBit i = true ↔
          2*d ≤ i ∧ d ∣ i := by
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff, stripe hd _ _ (by omega)]
        have dv : d ∣ 2*d := dvd_mul_left _ _
        exact ⟨fun ⟨a,b⟩ => ⟨a, by simpa [Nat.sub_add_cancel a] using Nat.dvd_add b dv⟩,
          fun ⟨a,b⟩ => ⟨a, Nat.dvd_sub b dv⟩⟩
      rw [List.foldl_cons, ih (fun e he => hl e (List.mem_cons_of_mem d he)),
        List.forall_mem_cons, ← hm, Nat.testBit_xor, Nat.testBit_land]
      cases B.testBit i <;> simp
      grind
  rw [aux ds hds]
  have hinit : ((2^N-1) ^^^ 3).testBit i = true ↔ 2 ≤ i := by
    rw [show (3:ℕ) = 2^2-1 by decide, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_xor, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega
  rw [hinit]
  constructor
  · rintro ⟨h2, hn⟩
    by_contra hc
    have hp := Nat.minFac_prime (show i ≠ 1 by omega)
    have hs := Nat.minFac_sq_le_self (show 0 < i by omega) hc
    rw [sq] at hs
    exact hn _ (hall _ hp (hs.trans_lt hi))
      ⟨(Nat.mul_le_mul_right _ hp.two_le).trans hs, Nat.minFac_dvd i⟩
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    rintro d hd ⟨h, dv⟩
    have := hds d hd
    rcases hp.eq_one_or_self_of_dvd d dv with e | e <;> omega


/-- Count a column of bits. Base 65536 is one modulo 65535, and the column
    is short enough that reduction modulo 65535 loses no information. -/
theorem column (L : ℕ) (hl : L < 65535) (x : ℕ) :
    (x &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535 =
      Nat.count (fun i => x.testBit (16*i) = true) L := by
  induction L generalizing x with
  | zero => simp
  | succ L ih =>
    have step : x &&& (((2^16)^(L+1) - 1) / (2^16 - 1)) =
        2^16 * ((x / 2^16) &&& (((2^16)^L - 1) / (2^16 - 1))) + x%2 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [geo_succ (by decide : 2 ≤ (2:ℕ)^16), Nat.testBit_land,
        Nat.testBit_two_pow_mul_add _ (by decide : 1 < 2^16),
        Nat.testBit_two_pow_mul_add _ (show x%2 < 2^16 by omega)]
      split_ifs with h
      · by_cases hi : i = 0
        · subst i
          simp [Nat.testBit_zero]
        · have hz : Nat.testBit 1 i = false := Bool.eq_false_iff.mpr
            (fun ht => hi (Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht))
          rw [hz, Bool.and_false]
          rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e, hz]
      · rw [Nat.testBit_land, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
    rw [step, Nat.count_succ']
    simp only [Nat.mul_succ, Nat.add_comm (16 * _ : ℕ) 16]
    have h := ih (by omega) (x / 2^16)
    simp only [Nat.testBit_div_two_pow, Nat.add_comm (16 * _ : ℕ) 16] at h
    have hc := Nat.count_le (n := L) (fun i => x.testBit (16 + 16*i) = true)
    simp only [Nat.mul_zero, Nat.testBit_zero, decide_eq_true_iff]
    rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp only [e, ↓reduceIte, zero_ne_one] <;> omega

theorem columns (x L : ℕ) (hl : L < 65535) :
    (((List.range 16).map (fun r => ((x >>> r) &&& (((2^16)^L - 1) / (2^16 - 1))) % 65535))).sum =
      Nat.count (fun i => x.testBit i = true) (16*L) := by
  simp only [column L hl, Nat.testBit_shiftRight]
  have aux (n : ℕ) :
      ((List.range n).map (fun r => Nat.count (fun i => x.testBit (r + 16*i) = true) L)).sum =
        ∑ r ∈ range n, Nat.count (fun i => x.testBit (r + 16*i) = true) L := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, sum_range_succ]; simp
  rw [aux]
  clear aux hl
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [Nat.count_succ (fun i => x.testBit (_ + 16*i) = true) L, sum_add_distrib, ih]
    rw [Nat.mul_succ, Nat.count_add, Nat.count_eq_card_filter_range _ 16, sum_boole, Nat.cast_id]
    congr 2
    exact filter_congr fun i _ => by rw [Nat.add_comm i]



private abbrev rough (x : ℕ) := 21000 ≤ x.minFac
namespace Wheel
/-- Double the number of repeats at every step. -/
def bands (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 =>
    let x := bands d k
    x ||| (x <<< (d <<< k))

def stripeFor (n d : ℕ) := bands d ((n/d+1).log2+1)

theorem bands_bit {d : ℕ} (hd : 0 < d) (k j : ℕ) :
    (bands d k).testBit j = true ↔ j < d*2^k ∧ d ∣ j := by
  induction k generalizing j with
  | zero =>
    rw [bands,Nat.testBit_one_eq_true_iff_self_eq_zero,pow_zero,mul_one]
    exact ⟨fun e => e.symm ▸ ⟨hd,dvd_zero _⟩,fun h => Nat.eq_zero_of_dvd_of_lt h.2 h.1⟩
  | succ k ih =>
    rw [bands,Nat.testBit_or, Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_iff,Nat.shiftLeft_eq,ih,ih,pow_succ,← mul_assoc]
    have hdv : d ∣ d*2^k := dvd_mul_right _ _
    constructor
    · rintro (⟨a,b⟩|⟨a,b,c⟩)
      · exact ⟨by omega,b⟩
      · exact ⟨by omega,by simpa [Nat.sub_add_cancel a] using Nat.dvd_add c hdv⟩
    · rintro ⟨a,b⟩
      by_cases h : j < d*2^k
      · exact Or.inl ⟨h,b⟩
      · exact Or.inr ⟨by omega,by omega,Nat.dvd_sub b hdv⟩

lemma stripeFor_bit {d S x : ℕ} (hd : 0 < d) (hx : x < S+d) :
    (stripeFor S d).testBit x = true ↔ d ∣ x := by
  rw [stripeFor,bands_bit hd,and_iff_right_iff_imp]
  intro
  have h := Nat.lt_log2_self (n:=S/d+1)
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ,Nat.mul_succ] at h'
  exact hx.trans_le (by have := Nat.lt_mul_div_succ S hd; rw [Nat.mul_succ] at this; omega)

/-- A word stores a prime and the inverse of the stride modulo that prime. -/
def composites (ps : List ℕ) (a S r : ℕ) : ℕ :=
  ps.foldl (fun (B c : ℕ) =>
    let p := c%65536
    let v := c/65536
    let M := stripeFor S p >>> ((a + r*v)%p)
    B ||| M) 0

def correct (ps : List ℕ) (D : ℕ) : Prop :=
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < D → ∃ c ∈ ps, p=c%65536) ∧
  (∀ c ∈ ps, 5 ≤ c%65536 ∧ c%65536 < D ∧ 162*(c/65536) ≡ 1 [MOD c%65536])

lemma progression {p v : ℕ} (he : 162*v ≡ 1 [MOD p]) (a r i : ℕ) :
    p ∣ (a+r*v)%p+i ↔ p ∣ 162*(a+i)+r := by
  have m : p ∣ (a+r*v)%p+i ↔ p ∣ a+r*v+i := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod,Nat.dvd_iff_mod_eq_zero]
  rw [m]
  have hm : 162*(a+r*v+i) ≡ 162*(a+i)+r [MOD p] := by
    convert (he.mul_left r).add_left (162*(a+i)) using 1 <;> ring
  have hn : (162*(a+i)+r)*v ≡ a+r*v+i [MOD p] := by
    convert (he.mul_left (a+i)).add_right (r*v) using 1 <;> ring
  constructor
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_right h 162)))
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (hn.symm.trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_of_dvd_left h v)))

lemma nonsmall {a i r p : ℕ} (hr : r%6=1 ∨ r%6=5) (hp : Nat.Prime p)
    (hd : p ∣ 162*(a+i)+r) : 5 ≤ p := by
  have := hp.two_le
  have h : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) hp
  by_contra! e
  have h' : p = 2 ∨ p = 3 := by omega
  rcases h' with rfl|rfl <;> omega

theorem comp_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 21000)
    (ha : 21000 ≤ r)
    (hr : r%6=1 ∨ r%6=5) (hi : i < S) :
    (composites ps a S r).testBit i = false ↔ rough (162*(a+i)+r) := by
  have aux (l : List ℕ) (hl : ∀ c ∈ l, 5 ≤ c%65536 ∧ c%65536 < 21000 ∧
      162*(c/65536) ≡ 1 [MOD c%65536]) (B : ℕ) :
      (l.foldl (fun (B c : ℕ) =>
        let p := c%65536
        let v := c/65536
        let M := stripeFor S p >>> ((a + r*v)%p)
        B ||| M) B).testBit i = false ↔
      B.testBit i = false ∧ ∀ c ∈ l, ¬ c%65536 ∣ 162*(a+i)+r := by
    induction l generalizing B with
    | nil => simp
    | cons c l ih =>
      obtain ⟨h5,_,he⟩ := hl c List.mem_cons_self
      have hp : 0 < c % 65536 := by omega
      have hs := Nat.mod_lt (a+r*(c/65536)) hp
      have hit : ((stripeFor S (c%65536)) >>> ((a+r*(c/65536))%(c%65536))).testBit i = true ↔
          c%65536 ∣ 162*(a+i)+r := by
        rw [Nat.testBit_shiftRight,stripeFor_bit hp (by omega),progression he]
      rw [List.foldl_cons,ih (by exact fun z hz => hl z (List.mem_cons_of_mem c hz)),
        List.forall_mem_cons,Nat.testBit_or,Bool.or_eq_false_iff,← hit]
      simp [and_assoc]
  unfold composites
  rw [aux ps hc.2, Nat.zero_testBit,eq_self,true_and]
  constructor
  · intro hn
    unfold rough
    by_contra! h
    have hlow : 2 ≤ 162*(a+i)+r := by omega
    have hp := Nat.minFac_prime (show 162*(a+i)+r ≠ 1 by omega)
    have hdiv := Nat.minFac_dvd (162*(a+i)+r)

    obtain ⟨c,hm,he⟩ := hc.1 _ hp (nonsmall hr hp hdiv) h
    exact hn c hm (he ▸ hdiv)
  · intro h c hm hv
    obtain ⟨h5,hD,_⟩ := hc.2 c hm
    exact hD.not_ge (h.trans (Nat.minFac_le_of_dvd (by omega) hv))

def primeBits (ps : List ℕ) (a S r : ℕ) : ℕ :=
  let m := 2^S-1
  m ^^^ (m &&& composites ps a S r)

lemma bits_spec {ps : List ℕ} {a S i r : ℕ} (hc : correct ps 21000)
    (ha : 21000 ≤ r)
    (hr : r%6=1 ∨ r%6=5) (hi : i < S) :
    (primeBits ps a S r).testBit i = true ↔ rough (162*(a+i)+r) := by
  simp only [primeBits,Nat.testBit_xor,Nat.testBit_land,Nat.testBit_two_pow_sub_one,
    decide_eq_true hi,Bool.true_and,Bool.true_xor,Bool.not_eq_true']
  exact comp_spec hc ha hr hi
def pop (b n : ℕ) : ℕ :=
  let x := b % 2^n
  let L := n/16+1
  let mask := ((2^16)^L - 1) / (2^16 - 1)
  ((List.range 16).map (fun r => ((x >>> r) &&& mask) % 65535)).sum

lemma pop_spec {b n S : ℕ} {p : ℕ → Prop} [DecidablePred p] (hS : S ≤ 1000000)
    (hn : n ≤ S) (hb : ∀ i < S, b.testBit i = true ↔ p i) :
    pop b n = Nat.count p n := by
  unfold pop
  rw [columns _ _ (by omega),Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range]
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_range,Nat.testBit_mod_two_pow,
    Bool.and_eq_true,decide_eq_true_iff]
  by_cases hi : i < n
  · rw [hb i (hi.trans_le hn)]
    simp [hi,show i < 16*(n/16+1) by omega]
  · simp [hi]

def hits (ps : List ℕ) : ℕ := ps.foldl (fun m c => m ||| (1 <<< (c%65536))) 12

lemma hits_spec {ps : List ℕ} {i : ℕ} (hi : 5 ≤ i)
    (hv : (hits ps).testBit i=true) : ∃ c ∈ ps, i=c%65536 := by
  have aux (l : List ℕ) (m : ℕ) (h : (l.foldl (fun m c => m ||| (1 <<< (c%65536))) m).testBit i=true) :
      m.testBit i=true ∨ ∃ c ∈ l, i=c%65536 := by
    induction l generalizing m with
    | nil => exact Or.inl h
    | cons c l ih =>
      rcases ih _ h with hm|⟨j,hj,he⟩
      · rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
          decide_eq_true_iff,Nat.testBit_one_eq_true_iff_self_eq_zero] at hm
        rcases hm with hm|⟨h₁,h₂⟩
        · exact Or.inl hm
        · exact Or.inr ⟨c,List.mem_cons_self,by omega⟩
      · exact Or.inr ⟨j,List.mem_cons_of_mem c hj,he⟩
  apply (aux ps 12 hv).resolve_left
  have hl : 12 < 2^i := lt_of_lt_of_le (by decide : 12 < 2^5)
    (Nat.pow_le_pow_right (by decide) hi)
  rw [Nat.testBit_eq_false_of_lt hl]
  decide

def basic (D : ℕ) : ℕ :=
  (List.range' 2 254).foldl (fun (B d : ℕ) =>
      let M := (((2^d)^(D/d+1) - 1) / (2^d - 1)) <<< (2*d)
      B ^^^ (B &&& M)) ((2^D-1) ^^^ 3)

lemma supply_ok {ps : List ℕ} {D : ℕ} (hl : D ≤ 65536) (hp : basic D = hits ps)
    (hv : ps.all (fun c => decide (5 ≤ c%65536 ∧ c%65536 < D ∧
      162*(c/65536) % (c%65536) = 1)) = true) : correct ps D := by
  constructor
  · intro p h h5 hD
    apply hits_spec h5
    rw [← hp]
    unfold basic
    apply (bit_sieve D (List.range' 2 254) _ _ hD).mpr h
    · intro q hq hsq
      have ht := hq.two_le
      have hx : q < 256 := by nlinarith
      exact List.mem_range'.mpr ⟨q-2, by omega, by omega⟩
    · intro q hq
      obtain ⟨i, _, rfl⟩ := List.mem_range'.mp hq
      omega
  · intro c hc
    obtain ⟨h₁,h₂,h₃⟩ := of_decide_eq_true (List.all_eq_true.mp hv c hc)
    exact ⟨h₁,h₂,h₃.trans (Nat.mod_eq_of_lt (by omega : 1 < c%65536)).symm⟩

/-- Field zero is least significant. The width is measured in bits. -/
def unpack (data width i : ℕ) := (data >>> (width*i)) % 2^width

def supplyList (data n : ℕ) := (List.range n).map (unpack data 32)

private def ds := supplyList 0x331a51f73d3751f54f5c51e326ea51df3c1b51d327e351cb17b851c1038851b930e451a7512251a3008151a11db751974900518f068b518929be5179159e517123a0514924a051471b92513511885125128851230381511709825111448b510d3387510b0b815107207e50fb477150ef486f50ed2f6f50e3187350d5365b50c92d5750b70e6f50a14e22509f1b5b5093116550834a025077087150711d4150534ccf50470671504538f7503f2918503534f250290279501d41c4501b240e50030e524fff4d854ffd172b4fdb21064fd908604fcf007e4fbb1ffc4fb70c4c4faf474d4fa94c344fa518114f9134874f8735814f8505664f8102744f7b2ba74f753b534f6d1de64f6722cb4f630f2c4f49111f4f3f084f4f2d32524f25007d4f1945c44f0946bc4f0738114efb14f24ee940ba4ed72c464ed131214ecd22844ec125694eb5495b4eb319be4eaf26584ea111f44e9b20804e9548434e91083e4e8b42674e854dfd4e7945354e67064a4e5f3d674e53281f4e4f05504e3d026a4e3740354e3530bc4e2b23334e1d0dfb4e194bae4e171a7f4e0b0eee4e0510d94dfb11cf4df9035e4ded31844de14d5c4dd742c34dcf0c014dc93bf44db33ce84db105454d9b02654d952b904d8d139e4d831d2f4d8119544d6b38da4d6510b64d591ffa4d5141554d41007a4d331ef84d2f1c1a4d290be84d2706304d1b3c694d0f3e484d0533cd4cfd02604cf33f2b4cf12ff24ce713754ce147964ccd0ae04c994c1a4c931eb74c8d44784c7f06234c7936454c73171c4c6714464c61052f4c57280d4c5529ea4c4b0da44c3324354c2d37ec4c2135164c1b10704c1516114c0f1f744c0d03494c0708ea4c010ac94bf74b794bf141224be91ba44be50bb64be342f94bdf43e74bdd48924bd93b6b4bcb141b4bbf32054bbb05244bb527b84bb33e214bad18b54b8524cd4b7715e24b6d03424b652fe84b591e354b491b694b4343564b3b2c184b3126804b253cbf4b1f05194b1302514b0d3d9c4b0b29384b070d6a4aef489d4aed0e534adb247e4ad544c54ac5033b4ac32cb94ab12bb94a8f39834a893a6d4a8716894a813c3c4a7d024c4a6b378b4a5d1bfe4a57453a4a45184b4a410e344a3944304a2307c74a1d2c584a0f3f814a03390649e739ee49e525da49e1165849df31ac49d31bc149b50d3049ab0e1549972eb349732bf7496d48f549691d72496341a34955388949451627493d136f49372664492b2913491f3699491920eb490d22b44903359948f7239148ef152648e50a5648cd0b3948b938f048a115f6489b3ab348972d2f48791fbe486d20a2486b17ac485b1890485935224855108248474271483d3d0d48313de0481d1a4248193f9f481305c8480b2a3d4807378f480124e147fb306547ed3b0347e1277b47dd1f7747cb458c47c3221a47bf0db847b1105d47a5031847990a2847892ad44787471247831caf477d3f1047713ff0476f37f2475d12ee47512f18474d2ff8474b280247392c6547351204472f1f3047290cbc4723174247170d99470f0f584705414746f92a7346e5007046df19cc46d50aee46d33e8146cf43ba46c905ae46c7392a46b12f8b46a939f9469d11db468d1a90468b0c9f46814452467f2180467b41b04679146a465d09fa46452a124643006f463d1c2d463919914633431f462705a14625153246132e42460904c1460324bb4601267045f7274c45f5343c45ef1f7e45e3213345d930ac45c7143b45bb075045af082c45ad09e345a30abc458f28c1457f3154457d3675457704b645612617455526f14553118945491f35454116a3453132cf452b3f88451302fc45112be24505448e44fb006d44f930e144db351e44d7124244c904ab44bf241144bd2ad144ad334a44ab19d944a51e1444a1166e448f2fca448302f5446f39d7446543ed44591b6a44533a9e44510a8a444b3d1b4445057a443f2803443b371e44292d014423021a44172a6c440b32d144090c2b43f93f5443f1163943ed170f43eb31e143e72f5943e13e5e43cf07f343c7099e43bd006b43b53a1343af0a7143a93bb643a534244393229c438d146e438b2a0743690c0e43573ebd434f0e8643390f5a4337137f4333070c432707e043252aad431f1ae8430f0a58430733a742f111c142e32cfd42dd021042d3258542cb31df42c50bf142b52e77429d0e6342971350429102e0428906fb428507cd42832a46427d420a42733a9842613f7d425b26e642552f154253359542433656422f252a42293166422310bc421f1cf84219159a4207166a4205202c41f90f1041f3132141ef02d941e71a6641cb3a0941bf3ad741bd054641b7337b41ab2268419318a8417b1cb141771f18416b156541652d95415907a7413f372a413b09424135270a41330a0d412105394115262841113230410b32fc41092aea40f92bb640f7354c40eb307440df106a40db2f8e40bd2d2440b70dfa40b11abe40a902cb40a326a9409119e440872dbc406d327d406713794061340c405d234f404524194043280e403f1ced40313e30402b3bca402514fb40212f17401b06b73ffd09143ff13f863feb00653fe909db3fdd3d113fd3256a3fcd13483fbf21693fad1bdc3f910b603f8b158e3f7d2ea03f7912653f671a383f6502bd3f5f076e3f5936463f4117083f3d09c23f3b37cd3f3704483f0d21143f0b23633eff1b953eef3cf63ee73a9c3ee115573edb2e293ed70e573ec912363ec519f53ec339b63ebf02b63ebd06953eb919213ea12c633e8731003e8132833e7701ed3e6533383e632e903e571d973e410be73e332b603e2f0d6e3e2912073e2339213e1d347d3e1127753e0f25253e093da33e0536af3df328d33dcf04323dc932b33dc122ad3dbb2e173db5173a3daf1b073dab396e3d9d14e93d970bc83d910e0d3d85388c3d7b02a83d7906733d7507353d7333f43d6f2b7d3d432f423d3f12843d37317d3d3328683d2d01e33d21322e3d1f21923d1b22523d1916fd3d0d0aec3d0313f23cf72cc43cf111a93cdf192c3cdd07223cd108a13cc700603cbf161c3cb504de3ca71f0b3c9728bb3c89041c3c852d253c7116c03c6b1b373c651cb03c5b147b3c532c4d3c4f0d053c43029a3c3526403c293bc03c1f338f3c1709453c1135023c0d23303c012a973bff1eb83bf504113be31f6b3be120e03bd7254b3bd10f223bcb1aee3bc31c633bb937a93bb72bd63bad299c3ba71d163ba50d9e3b9f114b3b9b32593b8923a13b81005e3b7b15a63b7122d13b5f2dcb3b591e653b5327e13b45309f3b392c333b2d19eb3b231aa53b2139483b1b13533b111cc73b030d793afd36383af306e93aeb25723ae5085c3ae1179b3ad509133acd2d4e3ab70f923aa926bc3aa50ed03a8738ab3a7913d63a6d0b2d3a6728ba3a630d543a5b35a33a51061e3a4b31ee3a3108fa3a2b33553a2704aa3a1f2cd13a152d873a1326513a031e6c39fb208b39ef241c39eb0ea739e51a1339dd12e939cd1c2939bf0c7939bb17dd39b3350e39af06c339a724a439a1227e399b005b39951719399114f5398b337a3983049d397d21b43979115e396b03e5395b2030394d158f39411916393d354d392f1368392929fa39250aef39231bda391d30353901243d38ff323738e332e938e1366838dd215538d7285838d52c8938cf112d38c92de838c51dc238b7235238a7198138991ae2388f2767387d106038711757386f05eb38652fac385f21bc385737fa3853304d384b147f384731a8384120f6383527e538330ee638211eca380b22ed3805193837f70a0437f3363737f10ab137df0c1037d5334f37c9165637ab2fc237a9089637a32add378d0ebb377f03c43775295d37610e03375d359a374f33883749121537452895373f2e9a371b2f37370714093703087d3701349736f72b0c36e9109a36e31cc336d101b136cd0dda36bb149b36b909ca36af34fd36ad0c76368f0fd3368b3617366d0056366b13ce366130a53659045c36531fd9364f268c364d0e65363b23cf36372479363503ae36311e693623185d361119ae3607325a36050ba735ef164b35e705a735dd223a35d52e2135c3139335bf084b35bd301435b71b7a35a12b59359b0e3a359903a3358f1c19358d1e0e35812159357d27f2357b0d883577176c35711814356f196135651a00355130fb35410596353b21d335331fd7352d1358351d2edd351725a635091b2734ff239f34f11d0d34e113e434d3097334c911e734bb19b134af0f4634a50246349d062b3497216c34911f76348b151134810435346d1ebc3469286c34632a5334570de43455019d344527003437110c341b11b0341909f734132450340f158234012fd133fd2bed33f1075f33eb2dbf33d3042833cb27ef33c10fa533b922c533ad019833a32a6333a131ec3383187a337f10d7337925cb33731913336b0b1b3367153f335f2f3c335b1eb433470051334107e733352dd0332f30f5332b1dfe3325037733071ca232f9260e32f3132d32ed165032e9255432d109b932cf236e32cb18c432c9023132b7055232b32adb32ad073132a70050329f2b6a32992d3f328d2793327b19db32770f4332750d63326f214d326b1a7032632959325d1ba93259106d323522fd32290e8a321d2e123217022a32151fd0320931b031ff2adf31f72c1231ed267831db198831d5217e31c7036131c31efb31b112b331a908e2319f1793319910d431910b4e317f0223317305cc316d1f6931671d913161310f315d2b83314b2f24314503f4314325fb313927c4312d2077312703563121284f31190c693109157b310308c530fd2f7830fb109d30ef221b30e50a8f30df143330d7021c30d105b930cb294030c71d3030bf004d30b92af430a92e8930a32616309518e23091200c30851971307d017f30791b3630710c40306708a8305b2edb305916f930550b04303b0dfd303705a630291e9b30231180300d2dee3001220e2ff925012ff50e7f2fed0cb72fe703402fdd191c2fdb1a452fd11adb2fcf11fc2fc316ac2fb3102f2fab091e2fa5282e2f831e342f8106be2f7d004b2f7528b32f6f219b2f5725182f51183c2f4d0e4e2f4b0c8c2f451f362f411d672f2923382f27165f2f110f642f0b0ff82f09228a2f0502072eeb04ec2ee7004a2ed328282ecd29472ec329d92ec11b652eb724072eb125b82ea50c612ea31f5d2e9d18722e9701702e9322bf2e8511822e7f14f12e7916122e6f169b2e5b0a032e57271c2e3f06902e391bac2e372dea2e3312872e2d071f2e2529482e1f03b32e19241a2e0d0dec2e0725352e030c362e010b9c2ddf08342dd30efa2dc70f8a2dc509e02db50a702db329ff2da9055a2da126932d9d27122d8920422d710dbb2d6524b22d6125312d4d18e12d491c382d4311082d3b21252d1f08a22d1d296a2d0705472cff2ca82cef12052ce910592ce306ed2ce128262cdb1fcf2ccf22902ccb1e162cb703092cb301612cad21542c9f14162c9329812c870f1c2c811f042c77125e2c6925812c591c312c57101e2c4127952c392a4c2c3519e92c2f169d2c231d1f2c17171e2c0f24272c0920db2bfd0b212bf913432bf32a902beb14de2be70a012bcd04972bbd00452ba911832ba525712ba3267c2b9927042b97198a2b8d23292b7b02f32b6f16c92b6d01572b6910512b5513842b4f07c02b4b0e262b3f0eae2b3d1e222b3315102b310c852b271b632b1306a22afb29162af1192b2aeb219f2ae30cf72add02e82acd231d2ac51aa42abb1fe92ab90df12a9d1f492a9709312a8b09b72a8911952a8323e62a7306062a6d19662a6b00432a65245b2a5f255e2a55287b2a4f1c622a2f014d2a2517a82a1d0aa62a1313f72a01080729f3147229ed090e29e90c2729e3046429d704e829d5004229c310c029bf035829ab186d29a7201f29a11551299b1b73298f15ca2987014829831ef729750f9a296f12a9296907692965268e295d08eb2947110f293f28e229230041292124402911180e29051d1d29030c6428f71b0828ed218e28df167228db16f228d9197528d5277f28c1135d28bd25f728bb0bc9289f01c12897284128810ebc2875033e28671caa28611f25285d1fa3285b209a28511b1b2849013e283f2109283d1e052831072f282126e2281f1310281b0d9b281307aa280d1385280708a5280304af27ef17e227e3062527d1033127c5175027c11f2427b90c0227b3201727af1aae27a70139279d2084279b163c27950712277f24c927770ce827731cf6276d078b276b08fe275f242d275501b32753049c274d0fbc273721a427351e2b27191ea52717156726f5184626ef06f526dd243226d51c7f26cb076c26c912e726c3239826b3040f26ad1720269f265e269b0e0b268f24d92683031726811b51267b0ba0266f0a322669195c2665012f2659150e26531c9a264b113c263f06d8263b122926351c082629074d26270fc0261501a5260f03fe260b2027260525bd25f9003c25f7243e25e11ade25d9135f25cf0b6f25cd029025bd14b525b1177c25ab107d259f10f3259d246e259711dc25930c49258d1a2925810f7d25732003254f0d95254b215a254302fd253d1d2825311e0b2527137725191e7025131ba825070def250110aa24fb069e24f723d124f519b824df11fa24dd07f624d9086a24d721d924cd019724cb045024c5053724bb247b24b50eb824af20c924a102f0249b1d882485181b247f188d247d027a24791475246b16b224670db2245f21d6244d1aa3244306f024411947243d0190242905202419159c24171eed240b058f240502e323f9198523f31bba23ef1d0523e317b023dd12cd23d5141a23c9164d23c5090c23bf229723b110f523ad0baa23a707b023950a51238f03ba23830e36236b0576236321d2235914b72353191223510aab234502642335127823330116232f1351232913bf232710a8230b20a823090be32303110d22f70a2222ed018222e503a922e11d7a22db1eaa22bd213722b70a7a22a31bff229f0930229d1223229112f822871364228519c4227f0f1a22750f862273201122670b40226307d6224f09f3224b1cf12239147922310036222b1d4c22250c6e22211e1b221b13f9220f1a432209116d2203090521fb16d921f5024e21f11bd721e9129f21e5194b21dd0cbe21d7100e21c70b0b21c1178321b5106f21b3074721af017421a11c682197155a21950d732185052b217d200121730a18215f1af9215b08da21590243214f0107214912ae21410c812135171221130724210d016d20ff037620fb04ad20ef13b720ed003420e70d3220e3194920c519af20c31a7620b915ff20b1112420ab11ed20a105d320890aa1207d17d9207707672069096620650d6520631dc6205f148c20510496204d201420471cd220330295202d12dc202916d320271074201d09b6201b152e201111941fff08161ff30e621feb05b61fe70f271fe106171fd3015f1fbb03b81fb514251faf1f731fa51b201f9d0b821f9904e01f971c411f9116601f8510211f7b19701f75107a1f6707ed1f510db71f4b0e191f490a371f391c9c1f1b1a441f0f13be1f0d00311f010c6f1efd0b471ef71bb01eef15ed1ee318321edd14b81ecb02171ec710251ec500f31ec110e21ebb0b8d1ead1daf1ea10a621e9505d91e8f0ee41e8903921e7119bb1e6d1ac11e4f1b1f1e4d1cfa1e4917551e3d08031e2f13ed1e2b020c1e2510e71e1712c01e130b501e0b0d291e07055f1e011bf01df909cd1df506d31de10c591ddb1b721dd7043a1dc5197f1db70ad11db31c5f1da702611da515071d9f17341d990f281d9513821d8913de1d8700e91d7d18341d7b108c1d75125b1d710b131d690d3e1d631c751d5d09981d53059b1d4b06521d4106ae1d3f0c161d391add1d3504231d2311711d21002e1d1b19fd1d09165b1cf90ed51cf301f61ce107491cc90da61cb71ac21cb513fb1ca50df71ca3084c1c9902ff1c8d03591c8b040c1c8118691c7316361c5508901c4f16e11c4b12ac1c450ed11c3d0f7e1c3311911c2d150a1c2b07201c271b3b1c191a2b1c1314981c09081d1bf701351bef1bad1bd9002c1bd717de1bd118db1bc5023a1bbf07571ba701e01b9d0f251b910a5c1b830c0d1b7f0d0c1b73094f1b6b053e1b65063f1b5907ee1b55191e1b4f03331b4711541b41104e1b3b1b0c1b370ae91b3117531b2f17f61b25184a1b23072c1b05122a1aff01d51afb16201af306ce1ae304ce1ad71a011ad518fd1acf09181ac905c61ab90b0a1ab118891aad01271aab02cc1aa7002a1a9309aa1a8904181a8719581a7d02201a7b0d891a6b07fd1a69159b1a510e731a4d09e21a3f04b11a350c721a2f18661a2d13331a2305001a2105a31a1707901a1102bb1a05030d1a03108619fd0a6719ed18bd19db13ea19cf07cc19c70d7d19b500cb19b10e1a19ab0e6a19a9132619a30b3819990b8819970494199312bc19810c6c1979101f195b1929195115b21949093419450ec7193311e219311095191b01b41915065318fd0b3f18f50bd818eb082518e5124518df115518d90c1d18d705ab18d116ca18c7029918c10fb818b90eca18b3002718ad152718a715ba189d1606189b116f188f0c90188513cf187f0680187d107618770cd318710d6818670aaa1855178d184d0b8b184907f0184304a3183b10e418370bce183502d4181d036b181309a4180703b417ff16ec17f501ec17f3127317e9073917e1100917d500bc17cb138717c90ece17bf060117b90a6317b3160a17a50805179f1157179b107317950561178d02c1177b13d8177714111763039b175d0bea17410f9c1733130217270cb617230a64170f1653170910e016f9046516f704f416ed053c16eb097816e5150b16e1026616db02ae16d90e8316d3033d16cf092216c3084816bd145316b501d216af101616a90b97169f05ff16970ee9169305af167509d5166f0a1b166d04031669044616550ae1164f0676164500f6163d0255163912c6163300231625080d161b03691619137e161513c21613151b160f0cec16090fa3160711c315f7105015d7098e15cd151915c50a5715c1071c15bb0ff215b500ef159b02441597123d15910db5158f0022158308a0157f1270157d01b8156b0c8d15670f30156510c1155f0172154900a81543117315410bab153d0d3a15370947152b0989152903c915250a0a151f07291517040815110a43150b04cd15050c8414e714c214e3033714d513e514cb104214bd064414b7057e14b100a314a110ee149f0b92149907bd148d06f214750f04147103e9146f0e3e146b12b71459112b144d0c231445081e143b031e143311d1142f0e4a14210fc3141b009e13ff0af913f90c7013f3050b13ed078013eb134213df128013d9067d13d5044513c3082913bb024f13af1380139f001f139d0721139303051391117e138b12af13870b7013810f08137b0528136d0cd213690d0e13670099135d0aa013570e6c134f074313490872134508ae134311e913370e16132d0d5c132707e61319023c130d0c19130712df12fd0b1112df05b112d10f3412cd014612c109d612bf0f5f12b90a4712b50a8112b30ba612af08d61297064d128f0439127d055c127910f8127300cc12710b00125f0fb91253105c1247017712410e0e1237095212310eb1122b04d212290c341223013b121f0981121d0b41120d033811fb088911f505de11ef036d11e7052d11d7106311d10f0711c50b4b11c302ba11ab0f9511a70fcb11a510de11a10a53119b054f118d0b9111830bc7118109cb116f0d011169068c1163079d115f031b11590cb11147034e114503ef113900be112d02031127001b11150635110b0f061105015d10fd0d1410f30d4810f10dab10e70a7710c9064f10c1078a10bb07ef10b10f8d10af0c3a10a5032f10a3081a109d04cf109306da109101bc108701f010850257107b09dd1079001a107305fa10690c9710510abb103f0aed103d011a10390915102b0c0f1025041510210612101f07a2100f0bc310030b270ffd07cb0ffb06970fef00b00fe902400fd90fba0fd300190fd10f0d0fbb09360fb50b250fb30c4a0fad04bc0fa70ca50fa304260fa1082d0f9503ec0f7f0e5f0f6b050a0f670ab60f5b077c0f5903800f5304710f4f06540f4d00a90f47019a0f430f190f310d020f2905840f2501360f170b9d0f0d0bcb0f0b07b30f070a130ef900760eef0c410eed05980edb06af0ed502a70ed105030ec30a450eb9072d0eb7035b0eb10c5a0e9b02120e950e780e8f0c770e870cca0e7d01290e7508780e710b200e6b03d00e5d097a0e5909a60e570bbc0e4b039a0e3b063a0e35028a0e2f0d310e2704cc0e210a5e0e1d09d40e1705ce0e0901780dff01a40dfd01fb0df305940de70bec0de50c3b0ddb0d3c0dd5011c0dd309cc0dcd0aa30dc90acd0dc70b1c0dbd090f0db7006c0dab07a90da3026d0d8d0d200d8b066e0d870c9a0d85046b0d8102940d7903e40d69087a0d5507f80d4f04d30d3f020b0d3d07ba0d2d09590d2b06ba0d2103f80d1f08cc0d1300e30d0f07260d03074e0d0109b20cfb03480cf705ac0cf102500ceb06210ce50c030ce303b50cc701560cbb017e0cb90abf0cb508130cb304980c9d0b430c950c060c9108e60c8909cf0c83034f0c7708390c7300d80c6d06cd0c6106f30c5f07b40c5b0b6c0c4108810c3105f10c2f03860c2507ac0c1107360c0b0bf40c07045d0bfb0a8e0bf506fc0be909500be106140bdd07f20bcf00cd0bcb09a80bc3074f0bb908c00bb703cc0b9b03f00b9902370b9305a20b8d027e0b89007f0b7b07450b6f0b530b6509c00b5d01c00b570a210b51069d0b4708d10b3f07850b2d00c20b2900580b23063d0b1b08470b1502cd0b110aac0b03080b0af302180af1079f0aed025b0ae7027d0ae500780ad909240acf00110ac1044f0abd01a70ab50a350aab00db0aa908320a9f056e0a9903340a97088d0a9307180a8b05850a8500530a81089e0a7f05c20a7b06850a7502a40a6f04b00a6701dc0a630a0f0a6103620a5705040a49043c0a3d09670a3901320a310a110a2100100a1f018e0a1307b509fd051b09f7030309f502a309ef068d09eb053009e3056909d9044909c701da09ad06bd09a9021509a303f9099b011f098f06100989015a0985081f097701750971086e096b06a7095f0754095904c809550787094f0278094d0622094900a10943052c093506dc092f0252092b04020925041e092308d5091d064c09070466090503b608f9083d08f500f008ef078908e9055108e108cf08dd000e08db07c308cb00b408c3052108bf063408bd070408ad05d108a50486089f0044089b03bb088302c30871019c086901cf085f01e9085d026c085907a80853005c0851012c084104f0083f0709083307340829074c082707c9082300a70821065608150270080f054c0805068a07f704f107ed05ea07eb037407e1016807db074b07d3028e07cf02a607cd05b807c9056a07c301c407bb033007b50115079f048f079d02c0078d012a078b054e077905d70773023f076d04f70761003a07570605075504050751041b074f048c074b01d7074506fe0737054107270379071f02ed071300bd070900fe06fd042e06fb06ec06f702c906f1069306df040406d9054406d3037c06cd01cc06c5007506bb038706b903c006ad01ae06a3027f06a102e6069d04ca0685013f06830488067f0166067900c0066500e7065b064b0655000a06530568064d024a064900f806470599064105f8063d04d9062f0329062b01a10623040b061f0332061704fb06110353060d03c20607029f05fb05c405f3020105e702db05db015505d501b005d1026705cf055405cb004005c904dc05bf05aa05b3024705ad04dd05ab020f05a70508059f007305990346059503f50593044a058f01760581005f0577035d05650205055d02680557052705510181052f04bf052900390527033f051b00b90517030b0515050905110206050b0452050900c60503046904ff047704fd03db04eb03f204e1005404d5002604cf03f104cd02af04c7038d04c1013304bd00d704b1045804a9019304a300e2049d00fd049301e1048b007904810087047f01c504690199046303da045d00590455030f044f035c044902300445014a0443036f043f0021042d0248042702540425010a041b018b041900ba040f01eb040903c1040702ee03fd00c303fb01ee03f500da03f1039503e5006803df027103d7024903d1000603cb018403c7035503b9004c03b3029c03ad02d303a9011903a1025f039701de038f001c038b014e037701830373018d0371009d036d0125035f0277035b00a4035902530355015b03470057033d0061033b02b80337020a03350326032b00050329007b031d02f10313025e0305018a030100ca02f901f402f5003302ef026202e7019602e301c902dd00b802d7014402cf015102c500ee02bd01e202b3009c02ab011802a5026b02a1022f029501a302930187028d000402870102028302260281022d0277016b026b01b6026901d902650137025f01e60259009f0257018f02510134024b013d02410164023b01a9023900d4023300fb022d0104022300b1021d0071020b00770209001601fd003b01f701a601f3012601eb01e401e7019b01df01a201d301bb01cf002501cd010c01c9016001c1008601bb016301b7011e01b1012201af000d01a5015801a300ff01990097019100ae018d017901850165017f007c017b011201750100016f00520167009201610141015d000f015b011d0151002f014b0110013d0072013900300137010f013300d001250091011b0055011900e0011500b3010f00b5010d008a010700d30101008d00fb003d00f1005a00ef006900e9002900e500dc00e3006a00df009b00d3002b00c7002d00c5003800c1004f00bf001300b5001500b3006e00ad006400a700a200a3003f009d00370097001700950085008b000b0089005d00830062007f001e00710048006d0048006b00070067003500650003006100320059003e00530014004f0020004900200047000c0043001d003d0037003b001200350009002f001e002b00140029000800250009001f000c001d000100170002001300020011000b000d0007000b0001000700030005 2358
set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem correct_ds : correct ds 21000 := by
  apply supply_ok (by decide) (by decide +kernel) (by decide +kernel)
end Wheel
open Wheel

private abbrev pred (i : ℕ) := rough (21000+162*i+73)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21073) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21073) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21073=21000+162*(a+i)+73 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf7b883dfbdb81d32e9c0e9974c06ad6588356b2c0168f5440b47aa205995d802ccaec015b3f800ad9fbf03f69b181fb4d840f31ee40798f71037e67681bf33b00dc100806e0802036cf5f81b67af80d4474406a23a10329f948194fca00c97dac064bed503258408192c2000c1514e060a8a702f837d017c1be80bc708605e384202d6deb016b6f580b330b0059985802caa8c816554600b1b8ca058dc6402b7f0d015bf8680ad7826056bc1302b577a015abbcc0ab36e80559b7202a5f3b8152f9dc0a8fa4a0547d24029e407814f203c0a628040531400028dd408146ea040a061ca05030e5027e621013f310409e9d7804f4eba0275c62813ae30409d405804ea02a02749bf813a4dfc09d0d8a04e86c5026a1d981350ecc09a6f1204d378802695b30134ad90098cd7404c66ba0260ec78130763c097782604bbc13025b92f812dc97409622cc04b11650257c57812be2b0095a83e04ad41c02551c3812a8e1c095169604a8b490253fa00129fd00094e65404a7329024eb5b01275ad4091fda8048fed20243db80121edc009037500481ba802401da81200ed008fbf84047dfc20235cc7811ae63808d2c8e04696470233f5c8119fae408cce5e046672e0232d8d81196c6808c87000464380022e117011708b008b3e740459f3902249e881124f400874348043a1a4021869c810c34e4085ec6a042f6340215351810a9a7c084db3e0426d9e0212b8781095c300843c280421e12021097301084b98083f8a6041fc51020ecf4810767a008342d8041a16b020b44a8105a24c08276a20413b5102070a901038544081961a040cb0c0203e3b0101f1d4080b6580405b2c0200c4b8100625807f7edc03fbf6c01fb36a00fd9b4c07e5f2803f2f9401f815380fc0a9c07dd92203eec8f01f65bd80fb2de807d3e2803e9f1401f2eb880f975c007c0a6603e053301ee1f580f70fa007b5c2c03dae1601ecc1500f660a807a576203d2bb001e7abe80f3d5f4079aa9203cd54901e5fd500f2fea8078fcc203c7e6101e298400f14c140787afa03c3d7d01e194d00f0ca68077fab003bfd5801dee8900ef7448077a48603bd24201dc8f200ee47900770e3203b871801da90100ed48080764e6403b273201d83ac80ec1d60075f9ca03afce401d63bb80eb1ddc074d0de03a686f01d2ed480e97698074121003a090801cff4180e7fa0c073d2e4039e97101cea5080e7528407354ee039aa7601cc53000e62980072ea72039753801ca5b680e52db4072817603940bb01c5c6480e2e3200715ce6038ae7201c2df580e16fa4070a34c03851a501c1e7f00e0f3f406fe8d2037f46901bf50780dfa83806f071c037838e01ba30a80dd185006e62f0037317701b93a080dc9d0406e25dc03712ed01b750c00dba86006d075a03683ad01b3cb300d9e59806cca60036652f01b2d9280d96c8806c5102036288001aebca00d75e5006b9b4e035cda601ae1cc00d70e5c06b72f8035b97b01ab45c80d5a2e406abdb80355eda01a873d00d439e8069f4bc034fa5e01a693b00d349d80697d24034be9201a462c80d2315c068b4680345a3401a283300d141980683db40341eda01a0a8480d0542406802de034016f019f1dc00cf8edc067b378033d9bb019d8fd00cec7e80673c9a0339e4d019ca2d00ce5168067013c033809e019b67f80cdb3fc066c60e0336307019ac9f80cd64fc0666328033319301993fd80cc9fec066019e03300cd01967cc80cb3e640653ce00329e6e0194a4780ca523c064ee84032774201931db00c98ed8064a060032502f0190fcb00c87e5806418c80320c64019017100c80b84063f224031f910018e92e00c749700636abc031b55e018d5ec00c6af60062e3e203171f1018a57800c52bbc062483a031241d018887000c4437c061e838030f41c01866ec80c33760060dda20306ed10182de480c16f200606b7403035ba018162b00c0b158060459c03022ce0180c8d80c0646c0601f120300f89017f96c00bfcb6005fad3402fd69a017e1b580bf0dac05f619402fb0ca017cef680be77b405f160802f8b04017bc1800bde0c005ecac402f6562017a47c80bd23e405e7fa402f3fd201791cd00bc8e6805dd68002eeb40017503b00ba81d805d1b2c02e8d96017421f00ba10f805cbe0e02e5f07017187980b8c3c805c3c9a02e1e4d01705fb80b82fdc05bdffc02deffe016f37400b79ba005ba8dc02dd46e016e0ea00b7075005b4cac02da655016c55a00b62ac805af09e02d784e016b2f400b5979c05a710402d388201697a600b4bd2c05a4c2a02d26150168e7400b473a005a027e02d013f016609080b304800595dcc02caee50163c0300b1e014058de4c02c6f250162e9c00b174dc05871b802c38da01617f900b0bfc40583bae02c1dd60160a7200b0539005799a002bccd0015e1ce00af0e6c057513e02ba89f015cb3b80ae59d80571adc02b8d6e015bdbc80adede4056d25002b6928015b02280ad81140569cb402b4e57015a2ac80ad1560056206602b103301583b100ac1d84055fcce02afe670157aad00abd560055a3e602ad1f30155b8d80aadc6c0554a9802aa54c0154e2300aa7114055268a02a934501540c500aa0628054f1fc02a78fc015383380a9c198054ced402a676a0152ae580a9572c0549a2602a4d13015221d00a910e8054764202a3b21015193080a8c984054416202a20b10150c0480a86020053fb3a029fd9d014ed2180a76904053a296029d14b014db9680a6dcb405328b6029945b014c5cb80a62e5c052f36602979b1014b86d80a5c364052d054029682a014ab4600a55a300529b700294db8014a27200a51390052672c0293396014910400a4881c05221ae02910d6014841080a42080051ca6a028e5340146e4400a37220051a7e2028d3f1014613e80a309f405173b8028b9da014589a80a2c4c8051511e028a88d014500680a280340511d7e0288ebe014430f80a21878050fae00287d6f0143a7680a1d3b4050c740028639e0142d8f00a16c7805093ac02849d60141c9580a0e4a80504fa402827d20140f9200a07c8c0502d240281692014029d80a014ec04ff92c027fc96013e495009f24a804f706c027b836013d7d8809ebec004f4e48027a724013cb2b009e595804f1c120278e06013c2cb009e165004efa320277d19013ba5a809dd2d004e939602749cb013a0ad809d056c04e720c0273905013983a009cc1d004e508602728430138fd5009c7ea404e2e7402717390138751009c3a8004dfbb8026fddc0136575809b2ba804d8556026c2ab0135d27009ae93804d4242026a1210134c5f809a62f404d103a026881c0133fd88099fec004cdda20266ed1013334a80999a5404cbbd40265dea0131a258098d12c04c580c0262c0601311d880988ec004c36ac0261b55013098d00984c6804c0542026029d012f90e0097c87004bd3be025e9df012f0cb8097865c04ba24e025d126012e4690097234404b4f38025a79c012cfb780967dbc04b2e2a0259714012c75c00963ae004b0cf6025867a012bf080095f84004aeb9202575c9012b296809594b404ab9e40255cf0012aa518095528c04a88a002544500129df40094efa004a67c802533e301295ed0094af6404a4700025237f012897980944bcc049f552024faa9012750e8093a868049c3b2024e1d9012648a809324540498190024c0c80125c4d0092e26804950fa024a87d0124c0e809260700490f5602487ab0123fbe8091fdf4048ef00024777e0122f6000917b000488cb002446560121f268090f9340485bfc0242dfe01212e2009097100481b4a0240da5011fed7808ff6bc047db1c023ed8e011eacb008f56540479af2023cd79011e2bc808f15e40477aba023bd5c011dabb008ed5d80475ae2023ad71011d29c808e94e00472a16023950a011c679008e33c00470a440238522011be9c008df4e0046ea94023754a011b69e008db4f00469aea0234d75011a2c6808d162c0467b260233d930118ac6808c56340461b780230db801182e0808c1704045fb80022fdc001176e8008bb740045cbd0022e5e80116ef0008b777c045abe8022d5f40116314808b18a40456caa022b6550115333008a99980452cd6022966b01137718089bb8c044cdea02266f50112b9500895ca80447f4e0223fa70111be60088df3004460300223018011140e8088a07404440b8022205c011047b008823d404402860220143010fcbd0087e5e4043e2fa021f17d010f4d28087a694043c394021e1c9010ecfc008767dc043a464021d231010e535808729a4043755e021baaf010d96e8086cb640435612021ab08010d1a700868d3804336e60219b72010c5f680862fb4042d8e60216c72010a6ba808535d40428bb202145d80109b050084d8240425c9a0212e4d010935400849aa00423e100211f070108ba000845cfc0421ee20210f7101083f300841f9804200cc02100660107c4d8083e26c041e20a020f10401074a30083a518041c388020e1c30106d250083692404185ea020c2f30105da78082ed3c0416772020b3b801056100082b08004139600209cb00103f090081f848040ecdc020766d010376f0081bb78040ceb6020675b0102c16808160b4040a15602050ab01024918081248c040832202041910101ce68080e7340406462020323101015538080aa980402822020140e010063e008031f00400a08020050300ffec2007ff61003febb201ff5d900ff737007fb9b403fbe5201fdf2900fe814007f409c03f730c01fb98500fd8e8007ec74003f45ee01fa2f700fcdc6807e6e3403f27c801f93e400fc64f007e327803f0a8001f853e00fbef1007df78803eed3801f769c00fb788807dbc4403ecf4401f67a100f99be007ccdf003e57d801f2bec00f922f007c917403e3a3201f1d1900f8ad9007c56c003e1c6a01f0e3200f8341007c1a0403dfe2801eff1300f70cc007b866003da61c01ed30e00f65e6007b2f3003d895a01ec4ab00f5ead007af56803d6bb001eb5d800f5732007ab99003d4dde01ea6ef00f44d0007a268003d048e01e824700f3d7b0079ebd803ce6f801e737c00f2b258079592c03c9dea01e4ef300f23d280791e9003c80cc01e406600f1ca18078e50c03c559801e2acc00f11d200788e8403c386201e1c3000f0a59007852c803c0c9c01e064d00eff6d0077fb6803bee9e01df74f00ef4520077a29003bc31401de18a00eed2f8077697c03ba61201dd30900ee219007710c403b799801dbccc00edad78076d6bc03b5d0601dae8200ed0068076802c03b31e401d98f200ec8cb8076465c03b143c01d8a1e00ebdd10075ee8003ae95401d74aa00eb6c50075b62803accb201d665900eac090075604803aa17201d50b900ea4bf807525fc03a84cc01d426400e9da20074ed1003a68b401d345a00e92d7807496bc03a3d0001d1e7e00e8bbd00745de403a205001d102800e848280742410039f5ec01cfaf400e764f8073b278039cb5e01ce5af00e6f338073799c039920a01cc90400e56570072b2b80393cd401c9e6900e4b9000725c7c039206001c902f00e44b100722584038e88c01c744500e369c8071b4e4038cc2001c661000e2f5d00717ae4038af8201c57c100e24c70071263803877a201c3bd100e1a850070d4280385c1201c2e0600e136300709b180383f6a01c1fb500e0c4f00706278038151601c0a8a00e01c200700e10037f89201bfc4800df706006fb830037bfea01bdff500dec83006f6414037a46c01bd23500de580806f2c00037881001bc40800dde8d806ef46c0376bbc01bb5de00dd777006ebbb80374fb601ba7da00dccf7006e67b803725ee01b92f700dc27e806e13f0036fc3001b7e1700dbb82006ddc10036e02801b701200db48f006da474036c45e01b622f00dadb4806d6da4036a8be01b545f00da358806d1ac40367f6e01b3fb700d9c7d006ce3e8036641001b320800d9597006cacb0036487401b243a00d8ea6006c752c0361f1401b0f8a00d8448006c224003603be01b01df00d7d90806bec84035e84a01af42500d76a2006bb510035cca401ae65200d6fa2006b7d10035b08001ad84000d68bb006b45d8035953201aca9800d61d8806b0ec403579f401abcf900d5b1a006ad8d00355f0a01aaf8500d546d006aa36403543f801aa1fc00d4d9b806a6cd80351b4a01a8da500d4384806a1c1c035003801a801b00d39410069ca08034d77001a6bb800d32820069940c034bc8001a5e4000d2bc600695e30034943201a4a1900d21aa80690d54034794201a3ca100d178e0068bc70034356601a1ab300d0690006834800340d3201a069800cffe58067ff2c033f24c019f92500cf9410067ca08033d716019eb8b00cf26400679320033bc8a019de4500cebc480675e18033a1c8019d0e300ce537006729b80338762019c3b000cde748066f3a40335f52019afa800cd117806688bc03337640199bb200cca7b006653d80331c780198e3b00cc3c300661e18033023e019811f00cbd360065e9ac032da540196d2a00cb33480659998032b2b6019595a00ca96e00654b700328ba401945d200c9f8b0064fc54032639801931cc00c925c006492e0032214401910a200c85290064294803207b601903db00c7ea78063f538031edb2018f6d900c780a0063c050031d322018e98f00c718780638c3c031b922018dc9100c6b00806358040319ebc018cf5d00c645b006322d8031849a018c24d00c5ab68062d5b40315de4018aef200c54418062a204031298c01894c600c47338062399c0310ffc01887fd00c40af8062057c030f5700187ab800c3a2a0061d150030db9e0186dcf00c306c80618360030a7aa01853d400c233e806119f40308014018400900c16400060b2000303f9e0181fcf00c0cbf806065f803025fe01812fd00c065d806032ec0300cc0018066000c00040060002002ff2ee017f97700bf997805fccb802fd9a0017ecd000bf333005f999402fbffe017dfff00be9aa805f4d5402f99c0017cce000be335005f19a802f8016017c00b00bdcdb805ee6d802f6690017b34800bd6a0805eb50402f4d86017a6c300bc9ce805e4e7402f1aae0178d5600bc04f805e027c02ee81c017740d00bb6d9005db6c802ece70017673800bb08f805d847c02eb5460175aa300baa40005d51f802e9c640174e3100ba401805d200802e838601741c300b9db9005cedc802e6a04017350200b975a005cbad002e50e8017287400b911b805c88d802e37ec0171bf500b8ad8805c56c402e1ec00170f6000b8484805c242402e057c01702be00b7e4f005bf27402dec74016f63800b77f0005bbf8002dd398016e9cc00b71de005b8ef002dbad4016dd6a00b6b8f005b5c7402da1da016d0ed00b5f25005af92802d6fd2016b7e900b58ea805ac75002d56e4016ab7200b52b2005a959002d3e5a0169f2d00b4c88805a644402d25b601692da00b4648005a324002d00d4016806900b3a288059d14402cdbdc0166dee00b30a80059854002cb6300165b1600b2a7c005953e002c9dc60164ee300b245d805922dc02c858401642c100b1b1f8058d8fc02c603e016301f00b14f78058a7b802c47f001623f800b0efd005877e802c23ac01611d600b05c780582e3c02c0b04016058100affbd8057fde802be60e015f30700af65c8057b2e402bcd04015e68200af0470057823802bb54e015daa700aea500057527802b9cec015ce7600ae4430057221802b8516015c28b00ade518056f28c02b6cbc015b65e00ad8380056c1c002b54e2015aa7100ad236805691b002b3c800159e4000acc0f0056607802b17f80158bfc00ac32b0056195802b008c015804600abd1d8055e8e802ae83e015741e00ab7198055b8c402ab89c0155c4d00aab34805559a002a88d4015446900a9f3c8054f9e402a70c4015386000a991f8054c8fc02a588c0152c4600a933e805499f402a415601520ab00a8d4580546a2c02a294801514a400a8460005422fc02a05c201502e100a7e7b8053f3dc029e2b8014f15c00a75b80053adc0029caee014e57700a6fb080537d80029b2dc014d96e00a69c180534e080299b14014cd8a00a63d580531ea8029839c014c1ce00a5df58052efac0296c26014b61300a55190052a8c802948a8014a45400a4f4300527a14029314001498a000a494f80524a7c02919b80148cdc00a438200521c0c029025c014812e00a3db30051ed98028dfa60146fd200a35058051a828028c82c014641500a2f17005178b8028b094014584900a26478051323c0288d8601446c200a206a8051035402875d20143ae900a1a7b8050d3dc0285e760142f3a00a14cd8050a66c028478001423bf00a0ee1805077080282ff401417fa00a091d805048e80280d5401406aa009fd9d804fecec027eae4013f571009f7dd004fbee4027d412013ea09009f229804f914c027bd3a013de9d009e98d004f4c680279aa4013cd52009e0e9804f074c0277864013bc32009db34804ed9a40276116013b08b009d56a004eab500274a42013a521009cfb9004e7dc4027340001399ff009ca34004e51a00271d500138ea7009c481004e240802706a80138354009bc1f804de0fc026e5040137281009b666004db32c026c2f6013617b009adf8804d6fc4026acdc013566e009a853804d429c0268aae01345570099fc4004cfe1c02673dc01339ee0099a22804cd1140265d1c0132e8d009946e004ca370026464801323240098eac004c75600262fb201317d80098914804c489c02619080130c830098373804c1b9c026026201301300097da3804bed1c025eb68012f5b300977fa804bbfd4025d516012ea8a0097267004b9334025be78012df3b0096ce1804b6708025a884012d4400096747004b3a3402586d8012c36b0095ef7804af7b802570f6012b87b0095972004acb900254f9c012a7cd009511f004a88f802539780129cbc0094ba9004a5d4802523ca01291e40094622004a31100250dce01286e700940be804a05f0024f7b40127bda00938698049c34c024d6a40126b5200932d4804996a4024c07201260380092d5d00496adc024aa32012551900927cf80493e7c02494460124a230092258804912c40247ef40123f7a0091ce58048e72c02468860123443009175a8048bad40243c9e0121e4d0090c8000486400024273e012139f009070a0048384c02410ea0120874009019200480c8c023fb7a011fdbd008f6988047b4c4023cf3e011e79f008f10280478814023b946011dca2008eba700475d38023a3c8011d1e3008e636004731b00238398011c1cc008de238046f11c0236e36011b71b008d8e58046c72802358c8011ac63008d38780469c380234352011a1a8008cb7800465bbc02322cc0119164008c60a804630500230dae01186d7008c0b5004605a8022edd201176e9008b6090045b040022cd9001166c8008b0b8004585bc022b8540115c2a008ab5180455a8c022a2ac0115156008a5fe80452ff40228d5001146a8008a0a880450540022780a0113c050089b428044da1402262a2011315100895ec0044af580224d3a011269c00890c38044861c02238400111c1f0088b7800445bc0022238801111c4008862b804431580220e4a011072500880de804406f4021f8f6010fc7b0087b9f0043dcf8021e3a6010f1d3008765b8043b2dc021cec2010e760008710500438828021b99e010dccd0086bd000435e7c021a4c2010d2610086692804334940218fd0010c7e8008616280430b140217b12010bd890085c2f8042e17c021669c010b34d008571a0042b8d0021520a010a90500851ef80428f7c0213d3e0109e9f0084cb7804265bc02128640109432008478c00423c6002113e401089f1008426a00421350020ff940107fca0083d510041ea88020e0e2010707100835a60041ad2c020c1e801060f30082dda00416ed0020ad20010569000828b5004145a8020987a0104c3d008238f80411c7c02083e201041f00081e638040f31c0206f36010379b00819540040ca9c0205aec0102d7600814270040a138020466801023340080f0c804078640203212010190900809f700404fb80201d960100ecb00804e500402728020094001004a0007ffbe803ffdf401ff51000ffa88007fab4803fd5a401fe08000ff040007f5a0003fad0001fcc2800fe614007f077003f83b401fb7c400fdbe2007eb6d803f5b6c01fa34600fd1a3007e64e803f327401f8f4e00fc7a6007e138803f09c001f7ada00fbd6d007dc27803ee13c01f66c200fb360007d730803eb98001f529e00fa94d007d230003e918001f3e9a00f9f4d007cd27803e693c01f2aaa00f9555007c832003e419001f16a200f8b51007c333003e199801f02b000f8157007be2d803df16c01eeed400f7768007b926003dc93001edad600f6d6b007b42c003da16001ec6c600f6362007af48003d7a4001eb32600f5993007aa4f003d527401e9f7e00f4fbd007a561003d2b0801e8b8a00f45c4007a073003d039801e77da00f3bed00798fb003cc7d801e5a3200f2d190079411803ca08c01e468c00f23450078f25003c792801e32d600f196a0078a55803c52ac01e1f5e00f0fae007854e803c2a7401e0b4600f05a30078062003c030c01df80e00efc060077b90003bdc8001de43400ef2190077424003ba12001dc68600ee3410076f42003b7a1001db33400ed99a0076a59003b52c801d9f9800ecfcc0076569803b2b4c01d8bc400ec5e2007608d803b046c01d782c00ebc160075b9a003adcd001d64ba00eb25d00756dd803ab6ec01d51ac00ea8d500751fc803a8fe401d3e8e00e9f460074d2e003a697001d2b3e00e959e0074861003a430401d180c00e8c0500743a3003a1d1401d04f200e82790073eef8039f77801cf21200e79090073a1e8039d0f001cdf3c00e6f9e00735678039ab3c01ccc7800e663c00730be003985f001cb98e00e5cc70072bfe80395ff401ca65a00e532d007274c00393a6001c939e00e49cf007201f803900fc01c76fa00e3b7d0071b600038db0001c63f800e31fb00716968038b4b401c475000e23a80070f6a00387b5001c341000e1a080070a9e003854f001c20e000e107000705de00382ef001c0db600e06db00700f8003807bc01bfa6200dfd31006fc450037e22801be78800df3c4006f78e0037bc7001bd4c400dea62006f2cf0037967801bc1e800de0f4006ee15803770ac01baef800dd77c006e96400374b1c01b9c6800dce34006e4d5803726ac01b89d400dc4e9006e036003701b001b777800dbbbc006db8e8036dc7401b64f400db27a006d6f60036b7b001b52aa00da954006d2498036924c01b363400d9b19006cb3e803659f401b1a6400d8d32006c45a003622d001b081a00d840d006bfbf8035fdf801af5e400d7af2006bb2c8035d96401ae37e00d71bf006b69b0035b4d401ac80a00d6403006afb500357da401ab5e600d5af3006ab308035598001aa3b400d51da006a6a08035350001a914c00d48a5006a1f300350f9401a7f0000d3f800069d730034eb9801a6d0400d368100699100034c88001a5a9200d2d4900694538034a29c01a483600d241b0068fce80347e7401a369000d1b480068b6e00345b7001a24b800d125b00686d7003436b801a12c600d096300682608034130001a00ae00d00570067dea8033ef50019ee8a00cf74400679830033cc14019dcea00cee7500674f60033a7ac019cac800ce564006709200338490019b9a800cdcd40066c3b803361d8019a7dc00cd3ee00667df00333ef401996ea00ccb75006636e80331b7401984f600cc27b0065ef40032f7a001972f200cb9790065a820032d410019612e00cb096006560f0032b0780194f7200ca7b900651a480328d240193de000c9eef0064d3a803269d4019234000c91a00064695803234ac019116600c88b20064219003210c4018ffbe00c7fdf0063db98031edc4018ede800c76f400639530031ca98018dc5400c6e2a00634e90031a748018cb2000c659000630ad00318568018b9dc00c5ced0062c4e8031626c018a86a00c543400627e000313efc01896b600c4b59006238f80311c74018859000c42c80061f350030f9a8018742000c3a100061ad48030d6a4018629600c314900614440030a214018486c00c24360060ffb80307fdc018378400c1bc20060bb080305d84018262600c1313006076f80303b7801814e800c0a7400603238030191c01803bc00c01de005feda802ff6d0017eac200bf561005f88a802fc454017d99000becc7005f438002fa1c0017bfac00bdfd6005edc7002f6e34017ae8400bd742005e96e002f4b700179d6a00bceb5005e539002f29c40178c6e00bc637005e0fa802f07d40177b7a00bbdbd005dccb802ee65c0176ab400bb55a005d89e802ec4f00175a1400bad0a005d47f802ea3f8017496600ba4b3005d03c802e81e4017386400b9c32005cc0b002e605801727dc00b93ee005c7dc802e3ee4017174400b8ba2005c3be002e1df001706a600b8353005bf87002dfc34016f5bc00b7ade005bb54002ddaa0016e4c800b7264005b717802db8bc016d3dc00b69ee005b2ee802d9770016c34400b61a2005aecc802d7664016b29800b594c005aa8d002d5464016a1e800b50f3005a668002d333c016916400b48b2005a24e802d1274016810e00b40870059e3a802cf1d4016708c00b38460059a0d802cd0680165ffa00b2ffd00595f6802cafa80164fa000b27d000591c5002c8e280163f0400b1f820058dc7002c6e380162ed400b176a00589b3802c4d9c0161ed200b0f6900585be002c2df00160eae00b07570058193002c0c94015fe1600aff0b0057d8e802bec74015edc600af6e30057979802bcbc8015ddbe00aeedf0057574002baba0015cd9600ae6cb0057158002b8ac0015bd5800adeac0056d5b802b6ad8015ad4400ad6a20056957002b4ab80159d5000acea70056559002b2ac40158d7000ac6b80056163002b0b180157d6000abeb00055d66002aeb300156db000ab6d8005556f802aab780154daa00aa6d5005515b802a8adc0153d2c00a9e960054d48002a6a400152d5000a96a8005495d002a4ae40151d8200a8ec10054568802a2b3c0150db000a86d8005416c802a0b64014fd9600a7eca0053d780029ebc0014edf600a76fb00539750029cba8014ddf200a6ef8005358a8029ac54014ce4600a672300531a780298d3c014bec400a5f620052db780296dbc014aeb400a575a00529c380294e180149efe00a4f7f00525bd80292de80148f2400a479200521dc00290ee00147fd200a3fe90051dfd0028efe8014700800a380300519ff8028cffc014602400a3011005160d8028b06c014505600a282b005122700289134014410a00a20850050e4a80287254014314c00a18a60050a630028531801421cc00a10e60050677802833bc014121e00a090f00502b6802815ac014030a00a0184004fed20027f690013f3d2009f9e9004fb0c8027d860013e47c009f23d004f7428027ba14013d594009eaca004f38380279c1c013c64a009e325004efa480277d24013b6ec009db74004ebd700275eb8013a79a009d3cd004e801802740080139892009cc47004e43280272194013891a009c48d004e05e802702f401379ca009bce5004dc758026e3ac0136a36009b51b004d8928026c4940135abe009ad5e004d4ce8026a6700134bec009a5f6004d11c802688e40133d100099e88004cd6f80266b7c0132e280099714004c99e00264cf00131f0c0098f85004c5e580262f2c01310220098811004c222002611100130116009808a004be700025f37c012f20e0097907004b8dc0025c6dc012db980096dcc004b5200025a900012cd300096698004b16d00258b64012be6c0095f35004adcd80256e6c012afe200957f0004aa278025513c012a17e00950bf004a6818025340c01292b8009495c004a2d8002516c001283f600941fb0049f368024f9b401275480093aa40049b7d8024dbec0126694009334a00497d10024be8401257f60092bfa00494178024a0bc012495e00924ae0049084002484200123b0c0091d860048cf0002467800122c7e009163f004895080244a840121e0a0090f05004859300242c940120f36009079900481fa00240fcc012007a009003d0047e6a0023f34c011f26c008f9350047acb8023d65c011e3d8008f1ec00477188023b8c4011d50a008ea85004737f00239bf4011c6ec008e376004700700238038011b902008dc810046c8200236410011aaba008d55d00468db002346d80119c3e008ce1f004655c80232ae40118df6008c6fb00461bd80230de80117ff4008bffa0045e348022f1a401171d2008b8e90045aa50022d5280116368008b1b400457268022b93401155b2008aad800453be80229df4011481c008a40e00450330022819801139940089cca0044ca4802265240112b7e00895bf0044925002249240111d920088ec900445a400222d200110f7600887bb004422a0022115001101be00880df0043e9f8021f4fc010f3d800879ec0043b388021d9c4010e638008731c00437d20021be90010d8380086c1b00434570021a2b4010ca5e008652f00430e480218720010bc460085e230042d6580216b2c010aec8008576300429ed80214f64010a0d0008506800424cc002126600108c340084619004214300210a140107dd00083ee70041dbd8020edec010700c00838060041a4f0020d278010621e008310f00416e80020b73c01055040082a82004138680209c340104724008239200410208020810401039a80081cd40040ca8002065400102bcc00815e6004094080204a040101e140080f0a00405d280202e94010105e008082e004026a0020135001002f20080179003ff10001ff87800ff59e007facf003fbc2001fde1000fe874007f43a003f876001fc3b000fdb28007ed94003f525801fa92c00fce18007e70c003f1ec001f8f6000fc108007e084003ece4001f672000facd6007d66b003e990001f4c8000f9f8c007cfc6003e63e801f31f400f9288007c944003e306801f183400f8584007c2c2003dfc6001efe2c00f786a007bc35003dc70801ee38000f6b22007b591003d911001ec88800f5d90007aec8003d5c6801eae3000f50ce007a867003d281801e940c00f4360007a1b0003cf35801e79ac00f36580079b2c003cc00801e600400f299400794ca003c8c2801e461400f1c060078e03003c574801e2ba400f0f4e00787a7003c230001e118000f02520078129003beee801df77400ef56e0077ab7003bba0001ddcfc00ee8680077434003b871001dc38800edbc40076de2003b558001daac000eced6007676b003b220001d910000ec21c007610e003aedc001d76e000eb5440075aa2003abac801d5d6400ea88e0075446003a88a001d445000e9bda0074ded003a55f801d2afc00e8efe007477f003a228801d114400e7c380073e1c0039d7c801cebe400e6f9600737ca0039a51801cd28c00e630a0073185003972b801cb95c00e56640072b3200393fc801c9fe400e499800724cc00390e4801c871c00e3d0a0071e850038db9001c6dc800e306200718310038a97801c54bc00e23d400711ea003877a001c3bd000e18000070c00003846d801c236c00e0b8a00705c3003815a801c0acc00dff28006ff940037e25801bf12800df25e006f92f0037b17801bd8bc00de65e006f32e0037802801bc01000dd9d0006ece800374ef001ba77800dcd50006e6a800371ce001b8e6c00dc122006e0910036ed5001b76a800db54e006daa70036bd6001b5eac00da94a006d4a500368e4001b472000d9d0a006ce8500365b5801b2dac00d908e006c8470036297801b14bc00d8436006c21b0035f90801afc8000d786c006bc360035c92001ae49000d6c34006b61a0035995001acca800d6044006b0220035697001ab4b400d5458006aa2b003538f001a9c7800d4884006a441003509b001a84d800d3c7a0069e3d0034da2001a6d1000d30b8006985c0034ac2801a561400d254a00692a500347cb801a3e5800d194c0068ca600344cb001a265800d0d4e00686a700341dd801a0eec00d017800680bc0033ef18019f78c00cf5ca0067ae50033c030019e01800cea10006750700339110019c88400cde320066f18003361a0019b0d000cd2a00066950003334180199a0c00cc70e006638700330478019823c00cbb3a0065d9d0032d5980196acc00caf8200657c10032a7b001953d400ca4400065220003278b00193c5400c98220064c1100324928019249000c8c5e006462f003219b80190cdc00c80d400640680031ec88018f64400c75160063a8b0031be00018df0000c69da00634ed00319078018c83c00c5e840062f42003162c0018b16000c53300062998003135a80189ad000c47b800623db003107c001883e000c3c220061e100030d9e00186cec00c30e200618710030ac80018563c00c2506006128100307d880183ec400c19ea0060cf4003050b0018285800c0e8a00607450030239001811c000c034e00601a7002ff6c8017fb6400bf826005fc13002fca40017e52000becea005f675002f9da0017cecc00be1b6005f0db002f70b8017b85c00bd678005eb3c002f4290017a14800bcb12005e589002efff80177ffc00bba62005dd31002ed38001769b800baf56005d7aa002ea6a0017535000ba434005d21a002e7ab00173d5400b9936005cc9b002e4eb8017275400b8e28005c714002e2260017113000b82e2005c171002df560016fab000b77d6005bbeb002dc930016e49800b6cd2005b669002d9d08016ce8400b61e0005b0ef002d7068016b83400b5694005ab4a002d44f0016a27800b4bbc005a5dd002d18900168c4800b40c8005a064002ced30016769800b36220059b11002cc240016612000b2b020059581002c96f00164b7800b202a0059015002c6a08016350400b15080058a84002c3dc80161ee000b09f400584f9002c1288016094400aff4a0057fa5002be7b8015f3d800af4b80057a5b002bbd68015deb000ae9ec00574f6002b9218015c90c00adf0e0056f87002b6528015b29400ad3d600569ea002b3a780159d3c00ac91e005648f002b0e28015871400abe0e0055f07002ae37001571b800ab36c00559b6002ab8080155c0400aa8820055441002a8d9001546c800a9e2e0054f16002a62d8015316c00a936200549b1002a39400151c9c00a889c005444d002a0db001506d800a7e1e0053f0f0029e408014f20400a73f000539f80029ba58014dd2c00a696200534b100298fe8014c7f400a5eb40052f5a002965f8014b2f800a54440052a2200293cc00149e6000a4a120052508002912b8014895c00a3f460051fa20028e860014742c00a35220051a910028bfd80145fec00a2a8a0051545002895980144acc00a2068005103300286c70014363800a16160050b0a0028438001421c000a0bae00505d700281ae80140d7400a018c00500c60027f1b0013f8d8009f740004fb9f0027c878013e43c009ecf6004f67b00279fb0013cfd4009e296004f14b00277698013bb4c009d870004ec3800274d60013a6b0009ce62004e731002725a001392cc009c484004e2420026fdf00137ef4009ba46004dd230026d4400136a20009afda004d7ed0026ac480135624009a5f2004d2f90026846001342300099c10004ce0800265ca00132e500099224004c912002635900131ac80098862004c43100260c7001306300097e26004bf130025e518012f28c009744a004ba250025bd98012dec40096aa8004b55400259620012cb1000960aa004b05500256f20012b790009569e004ab4f00254658012a3280094cc8004a66400250c3001286180093e080049f040024e3c001271e000933ea00499f50024bd080125e800092a5e004952f002496d00124b6800920c6004906300246fd001237e800916e00048b70002447c801223e40090d0c0048686002421100121084009036a00481b50023fa48011fd24008f9a40047cd20023d418011ea0c008f040004781f0023adb0011d6d8008e6ce004736700238730011c398008dd200046e90002360e0011b070008d32a0046995002339700119cb4008c9aa00464d50023135801189ac008c01e004600e0022ece00117670008b63c0045b1e0022c5c001162e0008ac4a004562300229df80114efc008a28e0045146002277980113bcc008996e0044cb7002252c8011295c008901e004480f00222d280111694008865c004432e002205e801102f00087cca0043e650021df30010ef9800872ee00439770021b9a0010dccc00869be00434df00219458010ca2c0086046004302300216e48010b72400856f20042b7800214958010a4ac0084db600426da002124400109220008445e004222f0020fe100107f080083ae20041d710020d9300106c98008319400418ca0020b3a001059c80082836004141a00208ef8010477c0081f2c0040f9500206b6001035b000816740040b3a0020475001023a80080d12004068900202230010111400804120040209001ffe3800fff1c007fae0003fd6f001fd88000fec40007f176003f8bb001fb42000fda10007e85c003f42d001f8f3000fc798007df34003ef9a001f6ad800fb56c007d650003eb28001f46d000fa368007cd40003e69f001f235000f91a0007c460003e230001effa000f7fd0007bb7e003ddbf001edc2000f6e0c007b296003d94b001eb8d800f5c68007a9ee003d4f7001e953000f4a98007a0ac003d056001e70d800f386c00797d8003cbec001e4df800f26fc0078eb0003c758001e28d800f146c00785fe003c2ff001e066800f03300077d50003bea8001de38000ef1c0007747a003ba3d001dc10000ee0800076bc8003b5e4001d9d1800ece8800762e2003b171001d7a4000ebd200075a68003ad34001d594800eaca40075204003a902001d368800e9b400074918003a48b001d12b800e895c0074036003a01b001cef1800e778c007376c0039bb6001ccd6800e66b40072f2e0039797001cab9800e55cc007269c003934e001c88c800e44640071dfa0038efd001c66c800e3364007153a0038a9d001c443800e22180070c9e003864f001c213000e1098007040e0038207001bfeb000dff58006fb880037dc4001bdd6000deeb0006f3260037993001bbbb800ddddc006ea8c0037545001b9a4000dcd20006e2320037119001b781000dbc08006d9c80036ce4001b566000dab30006d138003689c001b344800d9a24006c9060036483001b13b000d89d8006c0d20036069001af2c000d7960006b8980035c4c001ad1a000d68d0006b0120035809001aafe800d57f4006a7fe00353fe001a8f7800d47bc0069fb00034fd7001a6e7000d3734006978e0034bc7001a4e4800d27240068f5600347ab001a2d3000d16940068716003438b001a0cd000d06680067f380033f9c0019ec5000cf628006772a0033b950019cc1000ce6080066ece00337670019ab3000cd59800666aa003335500198b2800cc5940065ee60032f7300196c1800cb60c00656c00032b6000194a1800ca5080064e860032742001929d000c94e40064658003232c00190aa000c85500063ea40031f520018e9a800c74d400636300031b180018c83000c64180062df400316f90018a82000c540c006262c0031316001888b800c44580061e880030f4400186a3800c351c00616a00030b50001849d000c24e00060e74003073a00182a7800c153c00606a8003035300180ac800c0564005fed6002ff6b0017ebc800bf5e4005f70c002fb850017ccb800be65c005ef5c002f7ae0017ad7000bd6b8005e79e002f3cf00178e3800bc71c005dfae002efd700176f4800bb7a4005d7ec002ebf60017508800ba844005d03a002e81d001731a800b98d4005c896002e44a001712a800b8954005c0b4002e05a0016f3a000b79cc005b922002dc910016d5d000b6ae8005b1dc002d8ed0016b7d800b5bec005aa38002d51c00169a0000b4cfc005a29a002d14d00167b0800b3d840059b1a002cd8d00165ce800b2e740059380002c9c000163f1000b1f840058c0a002c6040016213800b109c00584a8002c2540016034800b01a40057d4e002bea70015e4c800af2640057586002bac30015c6f000ae3780056de0002b6ef0015a91000ad488005667e002b33f00158b7000ac5b80055f72002afb900156ea000ab74c00557f0002abf8001550d000aa8680055066002a8330015320000a98fc00548d8002a46b001513b800a89d40054152002a0a90014f65800a7b2c0053a0a0029d050014d8f800a6c7c005328000299400014bb0800a5d840052af6002957b00149d7800a4ebc00523b200291d90014804000a401c0051c8a0028e450014642000a321000515240028a920014473800a239c0050e3e002871e00142ad800a1560005071a002838d00140d9800a06cc004ffc80027fe20013f0c8009f860004f8a60027c530013d458009ea28004f1ae00278d70013b820009dc10004ea9e002754f00139c00009ce00004e36000271b000137ed8009bf68004dc0c0026e06001361e0009b0f0004d5300026a9800134668009a330004ce2e002671700132b100099588004c74a00263a500130f8000987c0004c07000260380012f3e000979f0004b9940025cca0012d8480096c24004b28e00259470012bd280095e94004abaa00255d50012a118009508c004a5080025283001286f8009437c0049e320024f1900126ba000935d000497460024ba300124f7000927b8004905000248280012340000919fc00489a800244d4001218380090c1c00482be002415e0011fdf0008fef80047c120023e090011e2e8008f17400475680023ab40011c800008e4000046eae00237560011ae08008d70400468240023412001192e8008c974004617a00230bd00117858008bc2c0045aa80022d5400115dc0008aee0004540a0022a0500114218008a10c0044d200022690001127c000893e000446c4002236100110d8800886c4004401a002200d0010f35000879a8004397a0021cbd0010d8b80086c5c004330400219820010bf800085fc00042ca000216500010a58800852c400425f800212fc00108ac800845640041f660020fb300107098008384c00418d60020c6b001056180082b0c0041258002092c00103c680081e280040bfe00205fe001023e800811f400405ba00202dd00100a38008051c003ff4e001ffa6000ff018007f80c003f91a001fc8d000fd8c0007ec60003f318001f98c000fbf58007dfac003ecdc001f66d000fa768007d3b4003e69a001f34d000f8e78007c738003e084001f042000f7598007bacc003da3a001ed1d000f5c40007ae20003d3d4001e9e9000f4340007a1a0003cd92001e6c9000f29b000794d8003c74e001e3a5000f10d8007886c003c116001e087000ef8500077c28003bb1c001dd8e000ee0b00077058003b532001da99000ec818007640c003af18001d78b000eb098007584c003a974001d4ba000e98f00074c78003a34a001d1a5000e808000740400039d12001ce88000e6870007343800396d8001cb6b000e4f10007278400390d8001c86b000e37b00071bd40038b1c001c58e000e20d8007106c0038540001c2a0000e08f8007047c0037f66001bfb3000df110006f884003795c001bcae000dd9b0006ecd80037360001b9b0000dc1d8006e0ec0036d98001b6cc000daab8006d55c003679a001b3cd000d9338006c99800361ee001b0f7000d7cb8006be5c0035c76001ae3b000d6688006b34400356d0001ab68000d4fd0006a7e80035116001a88b000d38f00069c700034b4a001a5a5000d2228006911000345c2001a2e1000d0b8800685c40033fe20019ff1000cf4b80067a5c0033a4c0019d26000cde480066f2400334d00019a68000cc7e800663f40032f4e00197a6000cb1000065880003295a00194ad000c99480064ca4003237a00191bd000c82e800641740031df60018efa000c6c700063638003184e0018c27000c55980062acc00312a60018953000c3fc80061fe00030d18001868b000c2928006149400307b400183da000c136000609ac0030236001811a000bfec8005ff64002fcfe0017e7f000be8e8005f474002f78c0017bc6000bd340005e9a0002f2220017911000bbce0005de70002ec700017638000ba6f0005d378002e6f8001737c000b9150005c8a4002e1d800170eb000b7c88005be44002dc420016e20000b6670005b338002d7180016b8c000b5218005a908002d1ba00168dd000b3d180059e8c002cca20016651000b278800593c4002c74e00163a7000b12900058944002c214001610a000afdc00057ee0002bce00015e70000ae9300057498002b7ca0015be3000ad4c80056a64002b28e0015947000abfe80055ff4002ad6c00156b6000aabd000555e8002a8620015430000a96d00054b5c002a32a0015194000a829000541440029e0a0014f04000a6dd800536e800298f20014c79000a59e80052cf4002940000149ff000a46d000523640028efe001477f000a31a000518cc00289c600144e3000a1da00050ecc0028518001428c000a0a5000505280028058001402c0009f830004fc180027b760013dba0009e388004f1c400276500013b280009cf70004e7b8002715200138a90009bc48004de1c0026c7a001363c0009a7f0004d3f400267a200133d000099530004ca9000262bc001315d00098098004c04c0025dce0012ee600096db0004b6d800259160012c8b00095b08004ad8000254420012a2100094740004a3a00024f5400127a9000934600049a300024ae80012573000921b800490dc002463a001231d00090f9000487c8002418800120c20008fce00047e700023cd60011e6b0008e9f800474fc002382a0011c150008d7280046b94002339000119c80008c4e800462740022eee00117770008b2e800459740022a9200115490008a130004509800225fe00112ff00088fe000447f0002219c00110ce00087c400043e200021cdc0010e6e00086aa00043550002185e0010c2f000858c00042c6000213ec00109f50008471000423880020f7e00107bf000834b00041a580020b2e0010597000823f000411f800206e40010372000813200040990002028200101410008017800400bc001fe10000ff080007ef38003f79c001f990000fcc80007dd40003eea0001f51e000fa8f0007cb28003e594001f0b2000f8580007ba38003dd1c001ec6a000f6350007a9b8003d4dc001e848000f424000798a0003cc50001e3d4000f1ea000786f0003c378001df6a000efb500077500003ba80001db48000eda4000764d8003b26c001d70c000eb86000753a0003a9d0001d2d8000e96b00074318003a18c001cede000e76f000734100039a08001caec000e576000723000039180001c6b8000e35c000712280038914001c282000e1410007015000380a8001be36000df1a0006f0b00037858001ba12000dd090006e0000037000001b5f2000daf80006cfc800367e0001b1d0000d8e80006bf100035f88001add0000d6e50006aed00035768001a9c6000d4e300069f300034f98001a5d8000d2eb00068f6000347b0001a1d2000d0e900067f400033fa00019dd4000ceea00066f30003379800199d8000ccec00065fd80032fec0019604000cb0200065040003282000191f8000c8fc00064098003204c0018e42000c72000063140003189c0018a5c000c52e000621f000310f800186bc000c35e00061328003099400182ee000c1770006044800302240017f4a000bfa50005f5c8002fae40017bb0000bdd70005e720002f38c00177da000bbed0005d7d8002ebec0017424000ba120005c9a8002e4d00017078000b83c0005ba28002dd140016cd2000b6690005ac48002d6240016920000b49000059db8002cedc00165aa000b2d300058f20002c79000161f0000b0f800058058002c02c0015e4e000af2700057238002b91c0015aa8000ad54000563a0002b1cc001572a000ab9500055650002ab2400153d8000a9ec00054878002a43c0015044000a820000539a00029ccc0014c9e000a64f00052b3000295980014916000a48b00051d280028e94001459c000a2ce00050f30002879400141fa000a0fc000500e000280700013e800009f400004f35800279a80013b220009d900004e620002731000137d60009beb0004d8980026c4c00134740009a3a0004cb280026594001310000098800004bd780025ebc0012d9c00096ce0004b03000258180012a5200095290004a2b0002515800127060009383000495680024ab400123ca00091e400048898002444c0012084000904200047c200023e0c0011d680008eb400046f18002378c0011a2c0008d1600046220002311000116f00008b77000455080022a8400113c200089e1000448e8002247400110b6000885b00043ce00021e6c0010d8e00086c600042fe000217f00010a8400085420004238000211c0001074600083a2000417180020b8c0010432000821700040aa80020554001014400080a10003fe80001ff3c000fe280007f140003f268001f930000fb380007d9c0003e708001f384000f8400007c200003dae0001ed70000f5240007a920003cee0001e770000f23c000791e0003c350001e1a8000ef6800077b40003b728001db94000ec56000762b0003ab58001d5ac000e98c00074c60003a090001d044000e6c60007363000395b0001cad8000e3f600071fb00038a10001c508000e11e000708e00037f18001bf8c000de7a0006f3d00037488001ba44000dbba0006ddd00036900001b480000d8e60006c7200035de8001aef4000d61c0006b0e000352d8001a968000d36a00069b500034870001a434000d0bc000685c00033dc80019ee4000ce18000670c000332c00019960000cb6600065b3000328280019414000c8b2000645800031da80018ed0000c61c000630e0003134800189a0000c37200061b9000308480018420000c0a400060520002fd780017ebc000be280005f140002f340001799c000bb7c0005dbe0002e8a00017450000b8d80005c6c0002deb00016f58000b6680005b330002d3d800169e8000b3aa00059d50002ca0000164fc000b118000588c0002bf700015fb0000aebe000575f0002b5c00015ae0000ac3c000561e0002ac900015648000a9e000054f00002a2880015144000a77400053ba000298d80014c6c000a4fc000527e00028f100014788000a29a000514d0002857800142b8000a03a000501d00027c400013e200009dda0004eed000272a000139500009b7e0004dbf00026908001348400099140004c8a00025ff00012ff800096c20004b60000256880012b4000094960004a4b00024df000126f8000926200049310002457000122b80009036000481800023bc80011de40008dd400046ea000232f000119780008ba600045d300022a280011510000894c00044a6000220e800110740008736000439b000218480010c24000850a000428500020ff000107f800082fa000417d000207f800103fc0008100000407f0001ffd8000ffec0007ed80003f6c0001f710000fb840007cd40003e690001ef28000f7940007aae0003d570001e6a8000f35400078a20003c510001de90000ef4800076b00003b580001d690000eb4800074ae0003a570001cf08000e78400072d4000396a0001c738000e39400070c600038630001bed8000df6c0006ec400037620001b720000db900006cf8000367c0001b020000d8100006afa000357d0001a7e8000d3f400068fc000347e0001a030000d018000672e000339700019930000cc98000655c00032ae000191d0000c8e8000637e00031bf00018a38000c51c00061a800030d400018340000c19c0005fe40002ff200017b78000bdb80005e020002f01000174a8000ba540005c4c0002e2600016de8000b6f40005a9a0002d4d00016720000b38c00058d00002c6700016028000b014000572c0002b9600015948000aca4000556e0002ab700015208000a90000053b000029d800014af0000a57800052120002909000144f0000a2780005062000283000013e200009f0c0004ea60002753000137880009bc00004d1a000268d000130f000098740004b6400025b200012a60000953000049cc00024e60001245000092280004852000242800011df00008ef800046b6000235b000117b00008bd800045240002292000111d000088e800043c400021e200010ba800085d4000421a000210d0001056000082b000040b4000205a0001001000080040003f540001faa0000fa180007d0c0003dd20001ee90000f4580007a2c0003c5e0001e2f0000eec000077600003b000001d7f0000e900000748000039920001cc90000e330000719800038220001c100000de380006f1c00036e40001b720000d8c00006c60000358e0001ac70000d34800069a000034320001a180000ce20000671000032ce00019670000c8b00006458000319a00018cd0000c3e000061ec0003060000182f0000bec80005f640002f1000017880000ba000005cfc0002dda00016ed0000b5400005a9c0002cba000165b0000b04800058200002b7e00015be0000abb800055dc0002a4200015210000a698000534c000290600014830000a1b800050dc00027e000013f000009d300004e9800026b4000135a000098c00004c60000259200012c9000094100004a080002470000123800008fb000047d8000236200011b100008b5000045a4000225e000112f0000878800043c4000215c00010ae0000836000041b00002060000103000007f800003fbc0001f5a0000fad00007b580003dac0001e5c0000f2e000077a80003bd40001d720000eb8000073d000039e80001c800000e4000006ff800037f80001b900000dc800006c7800036380001ab00000d5800006900000348000019d40000cea000065b000032d400018fc0000c7e00006240000312000018240000c1200005eb00002f5800017480000ba400005b680002db000016640000b31000057f00002bf400015920000ac9000054d00002a6800014c80000a640000515800028ac00013e800009f400004e4000027200001328000099400004b18000258c0001258000092c00004828000241400011a200008d100004500000228000010e000008700000424800021240001032000081900003f500001fa80000f7c00007be00003c780001e3c0000ec60000763000039b80001cdc0000e200000710000037380001b9c0000d7c00006bd000034b00001a580000cde000066f0000324000019200000c3e000061e00002fc800017e40000b9e00005cf00002d4800016a40000b10000058800002af8000157c0000a6e000053700002878000143c00009e000004f0000026700001338000095400004aa00002448000122000008ce000046700002258000112c0000858000042c00002058000102c00007de00003ef00001e880000f44000077000003b800001cd00000e680000700000038000001b480000da0000069c000034e000019480000ca400006080000304000017480000ba4000059e00002cf000015c80000ae4000054200002a1000014300000a1800004de000026f000012d000009640000484000024200001138000089c0000426000021200000fe800007f400003d400001e900000ef00000778000038600001c300000d8000006c00000332000019900000c38000061c00002ee000017600000b38000059c00002a4000015200000a10000050800002620000130000008f000004780000220000011000000810000040800001e200000f1000007000000380000019c00000ce00000618000030c000016c00000b60000054800002a40000138000009c00000490000024800001120000089000003f000001f800000ec00000760000035800001ac00000bc000005e000002a0000015000000920000049000002100000108000007000000380000018000000c0000004c0000026000000f00000078000002c00000160000007000000380000010000000700000010000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+88)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf837c003dccaac0f62d9303d4a3800f423fb03cc79ec0f21a0303c4564c0f010f703bc2dd40ee065703b403bc0ebfc6f03abdefc0e9f36103a3b9300e7e98d039b92ec0e5e1080393721c0e3d7c5038b4f4c0e1cf3803832d8c0dfc62c037b08200ddbe190372e6bc0dbb45d036abe380d9ab24036299ac0d7a223035a76300d5994e035253480d39096034a30600d188b1034210e00cf80050339eca40cd77200331c9140cb6f200329aa440c966f503218c500c75e96031969940c556aa031149ec0c34d890309251c0c144e7030104dc0bf3d3202f8e3200bd354302f0c3dc0bb2cf502e8a56c0b925a102e086ac0b71e3b02d86ab80b5172202d04ad00b30eda02c82c180b1077702c0115c0af01ba02b7fa580acfae602afddb80aaf3f302a7c0800a8ec39029fa4f00a6e5c00297896c0a4dedf028f6ca80a2d729028752d00a0d181027f39e009ecb61027721a409cc49d026f051809abf250266f294098b98b025edcc4096b3c60256c2a8094ad3f024ea5e8092a6e302469054090a1c3023e7b1008e9bde023664a808c9737022e534808a922e02263c100888c53021e291808687ba0216156808482a6020e005c0827e6b0205f0bc0807a2e01fddf3c07e75c701f5cd8c07c70fb01edbc8407a6ddb01e5ae7007869d501dd9d9c07665aa01d59368074635701cd85a80725f2501c5758c0705bb601bd660c06e57f901b55bc006c559301ad4f9006a52c601a548980685025019d3a780664db201952ee40644b9f018d2ab4062495d018523a4060484b017d1e0405e46ef01751a9805c45b7016d12a805a445901650d5c05842e7015d0aac05641e5015508c4054423e014d09b8052436201450af005042a4013d0b6804e431601350d7004c43ff012d128804a45d1012519e8048474a011d1f800464898011524700444a2e010d2a780424c6e010532dc0404dc800fd3d7403e504500f5465803c535700ed55fc03a574300e5626c0385b0300dd757c0365fa200d58950034646700cd9ccc032694600c5b1f00306f3200bdc81002e757500b5e52402c7c9700ae001402a83e100a620380288ba6009e3fd0026943f0096635c0249d29008e88ec022a75e0086b008020b0b9007ed92001ebd1000770c3801cc976006f3dfc01ad55b0067735c018e4d9005fb0b8016f4da0057f5dc015066700503e48013196000488d340112d480040e0d000f434f00393d3800d5ab40031a08400b769f002a152800994ca00229704007b72c001b2754005de310013bf4c003ff9f000c31c400213fe000453300000000 30
private def pos := unpack 0x15d4ae9574aba55d2ae9574aba55d2ae9574aba55d2ae9574aba15d0ae85742ba15d0ae85742ba15d0ae85742ba15d0ae85742ba15d0ae8573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab9d5ceae7573ab995caae5572ab955caae55722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c8ae45722b915c6ae3571ab8d5c6ae25712b895c4ae25712b895c4ae25712b855c2adf56fab7d5beade56f2b795bcade56dab6d5b6adb56d2b695b2ad856c2b615aead556a2b515a2ad05672b35598acb565ab21588ac35602af556cab5559aac1556aa8553aa99542a9b54b2a4d51aa8954229f14eaa6e534a9914b8a55527a90d474a30515a87542aa0b50127d93d09d74e226cd34298f4bd259d2a893f49424491f68e3464a2c112087242b20e102c7f53e99eb4f1276139d1c34db86ac33e191cc225d82cd1564a2a4cb23d908877e34d1618828000 13

private def fits (j : ℕ) :=
  let e := edge j
  let t := pos j
  let b := pos (j+1)
  decide (t ≤ b ∧ boundary (j+1) = boundary j + window e 400000) &&
    (List.range (b-t)).all fun u =>
      let i := t+u
      let x := arg i
      decide (e ≤ x ∧ x ≤ edge (j+1) ∧ val i = boundary j + window e (x-e))

private def Result (j : ℕ) := count (edge j) = boundary j ∧
    ∀ i < pos j, count (arg i) = val i

private theorem start : Result 0 := by
  refine ⟨by decide +kernel, ?_⟩
  intro i hi
  have e : pos 0 = 0 := by decide +kernel
  omega

private lemma advance {j : ℕ} (h : Result j) (ok : fits j = true) : Result (j+1) := by
  have inc : edge (j+1)-edge j = 400000 := by unfold edge; omega
  have rhs : edge j ≤ edge (j+1) := by unfold edge; omega
  have slice (x : ℕ) (l : edge j ≤ x) (u : x ≤ edge (j+1)) :
      count x = boundary j + window (edge j) (x-edge j) := by
    have ht := shift (a:=edge j) (n:=x-edge j) (by omega)
    rw [Nat.add_sub_of_le l,h.1] at ht
    exact ht
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨⟨hl,hs⟩,hv⟩ := ok
  constructor
  · have f := slice _ rhs le_rfl
    rw [inc] at f
    exact f.trans hs.symm
  intro i hi
  by_cases li : i < pos j
  · exact h.2 i li
  have h1 := hv (i-pos j) (List.mem_range.mpr (by clear * - hi li; omega))
  rw [Nat.add_sub_of_le (le_of_not_gt li)] at h1
  obtain ⟨lx,ux,heq⟩ := h1
  exact (slice (arg i) lx ux).trans heq.symm

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem compiled : Result 248 := by
  have h := start
  have h : Result 1 := advance h (by decide +kernel)
  have h : Result 2 := advance h (by decide +kernel)
  have h : Result 3 := advance h (by decide +kernel)
  have h : Result 4 := advance h (by decide +kernel)
  have h : Result 5 := advance h (by decide +kernel)
  have h : Result 6 := advance h (by decide +kernel)
  have h : Result 7 := advance h (by decide +kernel)
  have h : Result 8 := advance h (by decide +kernel)
  have h : Result 9 := advance h (by decide +kernel)
  have h : Result 10 := advance h (by decide +kernel)
  have h : Result 11 := advance h (by decide +kernel)
  have h : Result 12 := advance h (by decide +kernel)
  have h : Result 13 := advance h (by decide +kernel)
  have h : Result 14 := advance h (by decide +kernel)
  have h : Result 15 := advance h (by decide +kernel)
  have h : Result 16 := advance h (by decide +kernel)
  have h : Result 17 := advance h (by decide +kernel)
  have h : Result 18 := advance h (by decide +kernel)
  have h : Result 19 := advance h (by decide +kernel)
  have h : Result 20 := advance h (by decide +kernel)
  have h : Result 21 := advance h (by decide +kernel)
  have h : Result 22 := advance h (by decide +kernel)
  have h : Result 23 := advance h (by decide +kernel)
  have h : Result 24 := advance h (by decide +kernel)
  have h : Result 25 := advance h (by decide +kernel)
  have h : Result 26 := advance h (by decide +kernel)
  have h : Result 27 := advance h (by decide +kernel)
  have h : Result 28 := advance h (by decide +kernel)
  have h : Result 29 := advance h (by decide +kernel)
  have h : Result 30 := advance h (by decide +kernel)
  have h : Result 31 := advance h (by decide +kernel)
  have h : Result 32 := advance h (by decide +kernel)
  have h : Result 33 := advance h (by decide +kernel)
  have h : Result 34 := advance h (by decide +kernel)
  have h : Result 35 := advance h (by decide +kernel)
  have h : Result 36 := advance h (by decide +kernel)
  have h : Result 37 := advance h (by decide +kernel)
  have h : Result 38 := advance h (by decide +kernel)
  have h : Result 39 := advance h (by decide +kernel)
  have h : Result 40 := advance h (by decide +kernel)
  have h : Result 41 := advance h (by decide +kernel)
  have h : Result 42 := advance h (by decide +kernel)
  have h : Result 43 := advance h (by decide +kernel)
  have h : Result 44 := advance h (by decide +kernel)
  have h : Result 45 := advance h (by decide +kernel)
  have h : Result 46 := advance h (by decide +kernel)
  have h : Result 47 := advance h (by decide +kernel)
  have h : Result 48 := advance h (by decide +kernel)
  have h : Result 49 := advance h (by decide +kernel)
  have h : Result 50 := advance h (by decide +kernel)
  have h : Result 51 := advance h (by decide +kernel)
  have h : Result 52 := advance h (by decide +kernel)
  have h : Result 53 := advance h (by decide +kernel)
  have h : Result 54 := advance h (by decide +kernel)
  have h : Result 55 := advance h (by decide +kernel)
  have h : Result 56 := advance h (by decide +kernel)
  have h : Result 57 := advance h (by decide +kernel)
  have h : Result 58 := advance h (by decide +kernel)
  have h : Result 59 := advance h (by decide +kernel)
  have h : Result 60 := advance h (by decide +kernel)
  have h : Result 61 := advance h (by decide +kernel)
  have h : Result 62 := advance h (by decide +kernel)
  have h : Result 63 := advance h (by decide +kernel)
  have h : Result 64 := advance h (by decide +kernel)
  have h : Result 65 := advance h (by decide +kernel)
  have h : Result 66 := advance h (by decide +kernel)
  have h : Result 67 := advance h (by decide +kernel)
  have h : Result 68 := advance h (by decide +kernel)
  have h : Result 69 := advance h (by decide +kernel)
  have h : Result 70 := advance h (by decide +kernel)
  have h : Result 71 := advance h (by decide +kernel)
  have h : Result 72 := advance h (by decide +kernel)
  have h : Result 73 := advance h (by decide +kernel)
  have h : Result 74 := advance h (by decide +kernel)
  have h : Result 75 := advance h (by decide +kernel)
  have h : Result 76 := advance h (by decide +kernel)
  have h : Result 77 := advance h (by decide +kernel)
  have h : Result 78 := advance h (by decide +kernel)
  have h : Result 79 := advance h (by decide +kernel)
  have h : Result 80 := advance h (by decide +kernel)
  have h : Result 81 := advance h (by decide +kernel)
  have h : Result 82 := advance h (by decide +kernel)
  have h : Result 83 := advance h (by decide +kernel)
  have h : Result 84 := advance h (by decide +kernel)
  have h : Result 85 := advance h (by decide +kernel)
  have h : Result 86 := advance h (by decide +kernel)
  have h : Result 87 := advance h (by decide +kernel)
  have h : Result 88 := advance h (by decide +kernel)
  have h : Result 89 := advance h (by decide +kernel)
  have h : Result 90 := advance h (by decide +kernel)
  have h : Result 91 := advance h (by decide +kernel)
  have h : Result 92 := advance h (by decide +kernel)
  have h : Result 93 := advance h (by decide +kernel)
  have h : Result 94 := advance h (by decide +kernel)
  have h : Result 95 := advance h (by decide +kernel)
  have h : Result 96 := advance h (by decide +kernel)
  have h : Result 97 := advance h (by decide +kernel)
  have h : Result 98 := advance h (by decide +kernel)
  have h : Result 99 := advance h (by decide +kernel)
  have h : Result 100 := advance h (by decide +kernel)
  have h : Result 101 := advance h (by decide +kernel)
  have h : Result 102 := advance h (by decide +kernel)
  have h : Result 103 := advance h (by decide +kernel)
  have h : Result 104 := advance h (by decide +kernel)
  have h : Result 105 := advance h (by decide +kernel)
  have h : Result 106 := advance h (by decide +kernel)
  have h : Result 107 := advance h (by decide +kernel)
  have h : Result 108 := advance h (by decide +kernel)
  have h : Result 109 := advance h (by decide +kernel)
  have h : Result 110 := advance h (by decide +kernel)
  have h : Result 111 := advance h (by decide +kernel)
  have h : Result 112 := advance h (by decide +kernel)
  have h : Result 113 := advance h (by decide +kernel)
  have h : Result 114 := advance h (by decide +kernel)
  have h : Result 115 := advance h (by decide +kernel)
  have h : Result 116 := advance h (by decide +kernel)
  have h : Result 117 := advance h (by decide +kernel)
  have h : Result 118 := advance h (by decide +kernel)
  have h : Result 119 := advance h (by decide +kernel)
  have h : Result 120 := advance h (by decide +kernel)
  have h : Result 121 := advance h (by decide +kernel)
  have h : Result 122 := advance h (by decide +kernel)
  have h : Result 123 := advance h (by decide +kernel)
  have h : Result 124 := advance h (by decide +kernel)
  have h : Result 125 := advance h (by decide +kernel)
  have h : Result 126 := advance h (by decide +kernel)
  have h : Result 127 := advance h (by decide +kernel)
  have h : Result 128 := advance h (by decide +kernel)
  have h : Result 129 := advance h (by decide +kernel)
  have h : Result 130 := advance h (by decide +kernel)
  have h : Result 131 := advance h (by decide +kernel)
  have h : Result 132 := advance h (by decide +kernel)
  have h : Result 133 := advance h (by decide +kernel)
  have h : Result 134 := advance h (by decide +kernel)
  have h : Result 135 := advance h (by decide +kernel)
  have h : Result 136 := advance h (by decide +kernel)
  have h : Result 137 := advance h (by decide +kernel)
  have h : Result 138 := advance h (by decide +kernel)
  have h : Result 139 := advance h (by decide +kernel)
  have h : Result 140 := advance h (by decide +kernel)
  have h : Result 141 := advance h (by decide +kernel)
  have h : Result 142 := advance h (by decide +kernel)
  have h : Result 143 := advance h (by decide +kernel)
  have h : Result 144 := advance h (by decide +kernel)
  have h : Result 145 := advance h (by decide +kernel)
  have h : Result 146 := advance h (by decide +kernel)
  have h : Result 147 := advance h (by decide +kernel)
  have h : Result 148 := advance h (by decide +kernel)
  have h : Result 149 := advance h (by decide +kernel)
  have h : Result 150 := advance h (by decide +kernel)
  have h : Result 151 := advance h (by decide +kernel)
  have h : Result 152 := advance h (by decide +kernel)
  have h : Result 153 := advance h (by decide +kernel)
  have h : Result 154 := advance h (by decide +kernel)
  have h : Result 155 := advance h (by decide +kernel)
  have h : Result 156 := advance h (by decide +kernel)
  have h : Result 157 := advance h (by decide +kernel)
  have h : Result 158 := advance h (by decide +kernel)
  have h : Result 159 := advance h (by decide +kernel)
  have h : Result 160 := advance h (by decide +kernel)
  have h : Result 161 := advance h (by decide +kernel)
  have h : Result 162 := advance h (by decide +kernel)
  have h : Result 163 := advance h (by decide +kernel)
  have h : Result 164 := advance h (by decide +kernel)
  have h : Result 165 := advance h (by decide +kernel)
  have h : Result 166 := advance h (by decide +kernel)
  have h : Result 167 := advance h (by decide +kernel)
  have h : Result 168 := advance h (by decide +kernel)
  have h : Result 169 := advance h (by decide +kernel)
  have h : Result 170 := advance h (by decide +kernel)
  have h : Result 171 := advance h (by decide +kernel)
  have h : Result 172 := advance h (by decide +kernel)
  have h : Result 173 := advance h (by decide +kernel)
  have h : Result 174 := advance h (by decide +kernel)
  have h : Result 175 := advance h (by decide +kernel)
  have h : Result 176 := advance h (by decide +kernel)
  have h : Result 177 := advance h (by decide +kernel)
  have h : Result 178 := advance h (by decide +kernel)
  have h : Result 179 := advance h (by decide +kernel)
  have h : Result 180 := advance h (by decide +kernel)
  have h : Result 181 := advance h (by decide +kernel)
  have h : Result 182 := advance h (by decide +kernel)
  have h : Result 183 := advance h (by decide +kernel)
  have h : Result 184 := advance h (by decide +kernel)
  have h : Result 185 := advance h (by decide +kernel)
  have h : Result 186 := advance h (by decide +kernel)
  have h : Result 187 := advance h (by decide +kernel)
  have h : Result 188 := advance h (by decide +kernel)
  have h : Result 189 := advance h (by decide +kernel)
  have h : Result 190 := advance h (by decide +kernel)
  have h : Result 191 := advance h (by decide +kernel)
  have h : Result 192 := advance h (by decide +kernel)
  have h : Result 193 := advance h (by decide +kernel)
  have h : Result 194 := advance h (by decide +kernel)
  have h : Result 195 := advance h (by decide +kernel)
  have h : Result 196 := advance h (by decide +kernel)
  have h : Result 197 := advance h (by decide +kernel)
  have h : Result 198 := advance h (by decide +kernel)
  have h : Result 199 := advance h (by decide +kernel)
  have h : Result 200 := advance h (by decide +kernel)
  have h : Result 201 := advance h (by decide +kernel)
  have h : Result 202 := advance h (by decide +kernel)
  have h : Result 203 := advance h (by decide +kernel)
  have h : Result 204 := advance h (by decide +kernel)
  have h : Result 205 := advance h (by decide +kernel)
  have h : Result 206 := advance h (by decide +kernel)
  have h : Result 207 := advance h (by decide +kernel)
  have h : Result 208 := advance h (by decide +kernel)
  have h : Result 209 := advance h (by decide +kernel)
  have h : Result 210 := advance h (by decide +kernel)
  have h : Result 211 := advance h (by decide +kernel)
  have h : Result 212 := advance h (by decide +kernel)
  have h : Result 213 := advance h (by decide +kernel)
  have h : Result 214 := advance h (by decide +kernel)
  have h : Result 215 := advance h (by decide +kernel)
  have h : Result 216 := advance h (by decide +kernel)
  have h : Result 217 := advance h (by decide +kernel)
  have h : Result 218 := advance h (by decide +kernel)
  have h : Result 219 := advance h (by decide +kernel)
  have h : Result 220 := advance h (by decide +kernel)
  have h : Result 221 := advance h (by decide +kernel)
  have h : Result 222 := advance h (by decide +kernel)
  have h : Result 223 := advance h (by decide +kernel)
  have h : Result 224 := advance h (by decide +kernel)
  have h : Result 225 := advance h (by decide +kernel)
  have h : Result 226 := advance h (by decide +kernel)
  have h : Result 227 := advance h (by decide +kernel)
  have h : Result 228 := advance h (by decide +kernel)
  have h : Result 229 := advance h (by decide +kernel)
  have h : Result 230 := advance h (by decide +kernel)
  have h : Result 231 := advance h (by decide +kernel)
  have h : Result 232 := advance h (by decide +kernel)
  have h : Result 233 := advance h (by decide +kernel)
  have h : Result 234 := advance h (by decide +kernel)
  have h : Result 235 := advance h (by decide +kernel)
  have h : Result 236 := advance h (by decide +kernel)
  have h : Result 237 := advance h (by decide +kernel)
  have h : Result 238 := advance h (by decide +kernel)
  have h : Result 239 := advance h (by decide +kernel)
  have h : Result 240 := advance h (by decide +kernel)
  have h : Result 241 := advance h (by decide +kernel)
  have h : Result 242 := advance h (by decide +kernel)
  have h : Result 243 := advance h (by decide +kernel)
  have h : Result 244 := advance h (by decide +kernel)
  have h : Result 245 := advance h (by decide +kernel)
  have h : Result 246 := advance h (by decide +kernel)
  have h : Result 247 := advance h (by decide +kernel)
  have h : Result 248 := advance h (by decide +kernel)
  exact h

end LaneSieve

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.table73]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
