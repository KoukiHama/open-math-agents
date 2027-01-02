import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 19.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+19)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21019) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21019) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21019=21000+162*(a+i)+19 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf69003dfb47c1d32ff60e997fa06ad6ee8356b774168fd1e0b47e8f059980e02ccc06c15b43c00ada1df03f6ca101fb64fc0f328d40799469037e96a81bf4b500dc1bbe06e0ddf036d25d81b692e80d452ae06a2954032a2658195132c0c9873a064c39d0325a980192d4c00c1573a060ab9d02f84e4017c27200bc750405e3a8102d6f1f016b78f80b333bc05999de02caba401655d200b1bef6058df7a02b80cf015c06780ad7f56056bfab02b5949015aca440ab3fe20559ff102a61278153093c0a901cc05480e6029e5be814f2df40a62d9405316ca028deb30146f5900a0680a0503405027e78e813f3c7009ea35e04f51af0275dfd813aefe809d46a004ea34e0274b5e013a5af009d149804e8a4c026a38881351c4409a75c604d3ae302697440134ba18098d2d204c69680260fe201307f0c0977c2404bbe10025ba4e012dd26c096258004b12c00257d05812be82c095aaf004ad5770255270812a9384095193804a8c9a0254033812a019c094e8ce04a7467024ec1a012760d0092002604900120243e1e8121f0f009039be0481cde02402890120144008fc2d0047e1680235d31811ae98c08d2dda04696ec0233fb78119fdb008cd03004668170232e3d811971e808c899604644cb022e2018117100408b421a045a10b0224a8e8112547408746f6043a37a0218744010c3a1c085eef6042f7790215425010aa120084dfaa0426fd50212c77010963b8084404404220200210a6b8108535c083fcca041fe63020ee120107709008346be041a35d020b5838105ac1c0827c780413e3b02071f301038f940819a96040cd4b0203f910101fc88080bb000405d7e0200d4201006a0c07f820603fc10201fb46d80fda36807e633003f319601f82ca80fc165407ddf0a03eef8501f673f80fb39ec07d43ec03ea1f601f2fe780f97f3807c0ff403e07fa01ee2fc80f717dc07b60c403db06201ecd3480f669a407a5ba603d2dd301e7bde00f3def0079aed203cd76801e60dd80f306e4079013203c809801e2ac700f15638078803e03c401d01e1a9400f0d49c077ff7803bffbc01defa880ef7d44077a8fc03bd47e01dc9f100ee4f88077124c03b892601da9b580ed4dac07651d603b28ea01d846000ec22f8075fbe003afdf001d646d00eb2368074d27203a693801d2f3b80e979d8074152a03a0a9501d000180e8000c073d5a8039ead201ceb0c00e7586007358d2039ac6901cc65500e632a8072ef5e03977af01ca6db00e536d00728688039434401c5d9b00e2ecd80716130038b09701c2edb00e176d0070a684038534101c1f5080e0fa7c06febec037f5f601bf5e080dfaf0406f097a03784bc01ba35b80dd1ad806e6428037321401b93e280dc9f1406e2704037138001b755300dbaa9806d09a203684d001b3d6980d9eb4c06ccd2c036669501b2e5080d9728406c54100362a0601aec6b80d7635c06b9d36035ce9b01ae24600d7123006b7494035ba4901ab4e200d5a70c06abf940355fc801a87f680d43fb0069f7e6034fbf301a69e680d34f340697f72034bfb801a470700d23830068b87e0345c3d01a291580d148ac0684076034203901a0b4080d05a00068057c03402be019f26f80cf9378067b5b6033dada019d99400cecca00673ed00339f68019cab980ce55cc067038a03381c5019b6f780cdb7bc066c8880336444019ad2e80cd697406666860333343019949d80cca4e80660456033022a019688700cb4438065411e032a08d0194b5380ca5a98064f2c2032796001932d480c996a4064a480032523d01910e580c8872c0641ce80320e73019027080c81380063f65a031fb2c018ea0f80c750780636e7e031b73d018d6d080c6b684062e7020317381018a66d80c533680624c5e031262e018899000c44c80061ec86030f64301867ca00c33e50060e06203070310182e9780c174bc0606e96030374b01816d700c0b6b8060487a030243d0180d5c80c06ae406022000301100017fa3880bfd1c405fb06602fd832017e29d00bf14e805f649e02fb24e017cfbc80be7de405f193802f8c9b017bcf500bde7a805ece4802f6724017a55c80bd2adc05e82e202f4171017929a80bc94c805dd8e402eec7201750a900ba854805d1dac02e8ed601742c100ba160805cc0fe02e607e01718e300b8c71405c3e8402e1f41017062400b8312005be0ae02df057016f39700b79cb805ba95c02dd4ae016e14100b70a0805b4d8202da6c1016c5af80b62d7c05af24402d7922016b34880b59a3c05a71ea02d38f401697ee80b4bf6c05a4d5402d26aa0168eba00b475d005a037c02d01bd01660c580b306200595ee802caf730163c3900b1e1c8058dee402c6f700162ec700b17638058728a02c3943016180880b0c03c0583bfa02c1dfd0160a8c00b054600579aa402bcd50015e20380af1018057522402ba912015cb7a80ae5bd40571b4a02b8da5015bdd680adeeb4056d36c02b69b6015b03c00ad81dc0569d5c02b4eae015a2f700ad17b8056204e02b102701583ad00ac1d68055fcd602afe6b0157aa480abd524055a34002ad1a00155b7a80aadbd405549fc02aa4fd0154de980aa6f4c055259402a92ca015407000aa0380054f00202a780001537aa80a9bd54054cce002a66700152a3980a951cc054971002a4b88015216800a90b3805473d802a39eb015189400a8c4a00543f4e02a1fa70150b8800a85c40053f96c029fcb6014ecae00a76568053a0f0029d078014db1880a6d8c005326900299348014c54700a62a38052f1e802978f3014b80d80a5c068052cf020296781014ab0100a558080529ace0294d67014a25a80a512d405266c2029336101490f000a4877c0522110029108801483d180a41e8c051ca70028e5360146e4b80a3725c051a7ba028d3dd014613e80a309f40517402028ba0001458b580a2c5a80515120028a8900144fea80a27f540511d180288e8b01442ed80a2176c050fa740287d390143a5680a1d2b4050c68a02863440142d6e80a16b70050937002849b80141c5280a0e2900504f02028277f0140f5d00a07ae80502c700281638014028780a0143c04ff8d6027fc6b013e47c809f23dc04f6fe4027b7f2013d7b0809ebd8404f4dc4027a6e1013cad0809e568404f1a280278d12013c26a009e135004ef89a0277c4c013b9e6809dcf3404e92d20274969013a082809d041404e711402738890139807809cc03c04e4f5402727aa0138f9c809c7ce404e2d7002716b70138709809c384804dfa56026fd2a0136542009b2a0804d846c026c2360135ce7809ae73c04d41a8026a0d30134c5d809a62ec04d0faa02687d40133fb48099fda404cdd1c0266e8e01333228099991404cbb2c0265d9401319cf8098ce7c04c55de0262aef013115280988a9004c34f80261a7c013092c8098496404c032c0260196012f8a68097c53004bd22a025e915012f05f809782fc04ba07e025d03e012e3f480971fa004b4d84025a6c2012cf5800967ac004b2d0c0259686012c7268096393004b0bd602585ea012becf0095f67804aea440257521012b2700095937804ab8fa0255c7d012aa280095514004a879a02543cb0129dd90094eec804a66dc025336d01295c18094ae0c04a46720252339012894780944a3c049f490024fa4701274e70093a730049c300024e180012646e809323740498146024c0a30125c5a0092e2d0049510a024a8840124bf580925fac0490faa02487d40123fe28091ff10048ef7002477b60122f7d80917be80488cfe024467f0121f268090f9340485bf80242dfc01212f8809097c40481b160240d8b011fece008ff670047da50023ed27011ea8d008f54600479a62023cd31011e299008f14c404779d8023bcec011da7d008ed3e804759e2023acf1011d270008e938004729320239499011c658808e32c404709a602384d3011be66008df32c046e9ac02374d6011b66b808db35c0469a1e0234d0f011a284008d14200467a680233d330118a87008c543404619f40230cf70118295008c14a8045fa46022fd2301176b8008bb5c0045cad0022e5680116eb0808b7584045aafa022d57d01162c4808b16200456ae6022b57101152da808a96d40452b4202295a101137420089ba08044cd34022669a0112b6980895b4c0447e100223f080111b970088dcb80445f180222f8c01113dc00889ee004440020222001011044f8088227c04401da02200ed010fc908087e484043e286021f142010f4b70087a5b4043c2ee021e177010ecc680876634043a386021d1c2010e4f380872794043748e021ba46010d9248086c92004354f8021aa7c010d15e00868aec043361e0219b0e010c5b500862da4042d95a0216cad010a71c008538e00428cd602146680109b898084dc4c0425ebe0212f5f01093db80849edc0423fea0211ff50108c120084608c04220a40211052010844d8084226c042019402100ca0107c9c0083e4dc041e308020f18401074fc0083a7e0041c4e4020e2700106d5d80836aec041877c020c3bd0105e158082f0ac04168e0020b46e01056768082b3b40413ad00209d650103f880081fc40040eee0020777001037d88081bec4040d03e020681e0102c56808162b0040a1fe02050fe01024b8808125c404083bc02041de0101d3d8080e9ec040656202032b1010157f0080abf80402900020147d0100681008034080400ae8020057400ffed0007ff67403fec1001ff60800ff75a807fbad403fbf4c01fdfa600fe846807f423003f73e201fb9f100fd937007ec9b403f45f401fa2fa00fcdbc007e6de003f27d001f93e800fc645007e322403f0a6c01f853400fbedb007df6d803eec8601f764300fb766007dbb3003ece8a01f674400f997c807ccbd803e578801f2bc400f921e807c90f003e39d601f1ceb00f8ac6807c562803e1c2201f0e0f00f8355007c1aa803dfe4c01eff2600f70c5807b862c03da5d601ed2ea00f65c2807b2e1003d882e01ec41600f5e4d007af26803d6a5401eb52900f56f1007ab78403d4d4c01ea6a500f44a0807a250403d041c01e820d00f3d760079ebac03ce6e401e737200f2b17007958b403c9da601e4ed300f23c300791e1803c80e201e407000f1c900078e48003c552201e2a9000f11ad80788d6c03c380c01e1c0500f0a36807851b403c0be401e05f100eff4a0077fa4c03bee9a01df74c00ef4590077a2c403bc2f201de17800eed088077684003ba5c801dd2e400ee2050077102403b799801dbccc00edac88076d64403b5cd201dae6900ecffb00767fd803b315001d98a800ec898807644c403b13cc01d89e500ebdbd8075edec03ae8d001d746800eb69d0075b4e003acc1c01d660d00eabd800755ec003aa11c01d508e00ea4ae8075257403a845801d422a00e9d778074ebb803a678801d33c400e92b9007495c003a3cc001d1e5e00e8ba200745d1003a1fec01d0ff600e847200742388039f4ba01cfa5a00e75f58073afac039c9cc01ce4e600e6ee18073770c039903c01cc81e00e55c80072ae400393ab801c9d5c00e4b24007259200391ea001c8f4f00e4434807221a4038e6b401c735900e36190071b0c8038ca1e01c650f00e2ef100717788038adb201c56d900e24688071234403875ea01c3af300e19f90070cfc803859de01c2ced00e12e0007097000383d2401c1e9200e0be680705f34038138c01c09c500e015980700acc037f77a01bfbbc00df6d7006fb6b4037bf5a01bdfad00dec62006f6310037a3b801bd1db00de577006f2bb8037877a01bc3bd00dde62806ef3100376b9801bb5cc00dd776006ebbb00374fba01ba7dc00dcd05806e6828037262601b931200dc297006e14b8036fcec01b7e7600dbbbc806ddde0036e13c01b709d00db4d2806da694036c56201b62b100daddf806d6efc036a9cc01b54e600da387006d1c34036804201b402100d9c9b806ce4dc03664fe01b327f00d95bf006cadf4036494001b249f00d8ee1006c7704036207c01b103d00d8494806c24a403604d801b026b00d7dd1806bee8c035e94c01af4a500d7701006bb808035ce4401ae72100d7017806b80bc035b28801ad94400d691e006b48f003596e401acb7100d6261806b130c0357bdc01abdee00d5ba2006add0803560b401ab05a00d54c0806aa604035457201aa2b900d4e03806a701c0351cfa01a8e7c00d4405806a2028035025601a812a00d39c38069ce18034d9ae01a6cd700d330f00699878034bed401a5f6a00d2c680069633c034966801a4b3400d2232806911940347b3401a3d9900d181d8068c0e803437e201a1bf100d0729806839440340f3e01a079f00d00698068034c033f40a019fa0400cf99e8067ccf4033d91a019ec8c00cf2e080679704033bdf8019defc00cec3d006761e0033a3de019d1ef00ce59880672cbc03388d6019c46b00cdedb0066f6d803360fc019b07e00cd18600668c3003338bc0199c5e00ccad5806656ac0331d700198eb800cc41d806620ec033034801981a400cbd8b8065ec5c032db460196da300cb36c00659b54032b31a019598d00ca97580654ba80328bc601945e300c9fa28064fd1403263b001931d800c923c006491e003221d801910eb00c85308064298403207fe01903ff00c7ec10063f604031edfc018f6fe00c78290063c144031d344018e9a100c719e80638cf4031b98e018dcc600c6b1a006358d00319f34018cf9a00c64890063244803184bc018c25e00c5aa98062d54c0315e0c018af0600c54368062a1b00312ac0018956000c476e00623b7003110fc018887c00c40ff806207f8030f64c0187b2500c3a598061d2cc030dc560186e2b00c30878061843c030a7f201853f900c237580611bac0308102018408000c166a8060b3500303fd00181fe800c0cc78060663c030261c018130c00c0677006033b80300d2e018069700c000f0060007402ff31e017f98f00bf9ac005fcd5c02fda1a017ed0d00bf35b005f9ad802fc060017e03000be9a4805f4d2402f99c8017cce400be33f805f19fc02f8074017c03a00bdcee805ee77402f6734017b39a00bd691805eb48c02f4da0017a6d000bc9d9005e4ec802f1a760178d3b00bc05f805e02fc02ee808017740200bb6e4805db72402ecef6017677a00bb093005d849402eb5580175aab00baa42805d521402e9cac0174e5600ba409805d204c02e83a801741d400b9db3805ced9c02e6a4a017352500b976e805cbb7402e511a017288c00b9130805c898402e382c0171c1600b8af7005c57a802e1f400170fa000b849e005c24f002e0612017030800b7e7a805bf3d402ded3c016f69d00b782b005bc15802dd42c016ea1600b71d8805b8ec402dbb46016dda300b6ba4005b5d2002da25a016d12d00b5f30005af98002d70d6016b86b00b5918005ac8bc02d57ae016abd700b52da005a96d002d3e920169f4900b4c7d805a63ec02d258801692c300b4649805a324c02d00aa016805500b39ee0059cf7002cdb680166db400b30a38059851c02cb6560165b2b00b2a9c805954e402c9e180164f0c00b24728059238c02c856e01642b700b1b1b8058d8d802c602e016301700b15080058a84002c47ea01623f400b0f030058781402c23dc01611ee00b05d900582ec402c0ac2016056100affa80057fd4002be632015f31800af66b8057b35c02bcd6a015e6b500af0490057824002bb4fa015da7b00aea488057524402b9cd6015ce6a00ae437805721bc02b84ba015c25d00ade240056f11c02b6c42015b62000ad8128056c09402b5438015aa1c00ad2010056900802b3be80159df400acbfc00565fd802b18340158c1a00ac31d805618ec02b0022015801100abd140055e89c02ae7d401573ea00ab6f98055b7cc02ab7e40155bf200aab060055582402a8844015442200a9f228054f91402a70a6015385200a99188054c8c402a583e0152c1f00a9315805498ac02a4052015202900a8d17005468b802a28b6015145900a841e005420f002a0466015023300a7e260053f12c029e0a4014f05200a752b8053a95c029c8e8014e47400a6f6500537b20029b1aa014d8d500a696a00534b5002999fc014ccfe00a63ab80531d5c0298350014c1a700a5de20052ef100296b9c014b5ce00a55188052a8c402948b0014a45800a4f330052799802930a2014985100a491a805248d402918ce0148c6700a434d80521a6c02901d201480e900a3d7d0051ebe8028dec40146f6200a34bd0051a5e4028c732014639900a2ec900517648028afc801457e300a2612005130900288d06014468300a2059005102c8028758c0143ac500a1a728050d3900285e100142f0800a14ab8050a55c02846a8014235400a0ecd005076680282f00014178000a08e0805047040280cb20140659009fd69004feb48027ea18013f50c009f794804fbca0027d2ca013e964009f1cc004f8e60027bbae013ddd6009e941004f4a080279994013ccca009e0bf004f05f802777b2013bbd9009daf5804ed7ac027603e013b01f009d52c804ea95c02748fe013a47e009cf5a004e7acc02731bc01398dd009c987804e4c380271aae0138d57009c3da004e1ed0027043e013821e009bb51004dda88026e2040137102009b5bb004dadd0026c078013603c009ad41804d6a0c026a9dc01354ee009a7b1004d3d8002687a401343d10099f0f004cf87802670e401338720099970804ccb800265a540132d2900993cf804c9e7c02643d801321ec0098e16804c70b40262d0a01316850098860804c430402616820130b4100982c4804c1624025ffe4012fff20097d2f804be978025e970012f4b80097792004bbc8c025d328012e994009720e804b9074025bd28012de930096c7f804b63fc025a6ca012d36300966f3004b37940258584012c2c10095e8c804af4640256f24012b7920095902804ac8100254dae012a6d7009508e004a846802536f20129b790094af1004a578802520bc012905e009455b804a2ad80250a8c01285450093fe48049ff24024f49a0127a4d00937a08049bd04024d37e01269bf0093218804990c4024bd940125eca0092ca300496510024a7bc01253de009271e804938ec024919601248cb00921a180490d0c0247bce0123de70091c498048e24802465ec01232f600916ca8048b6500243a920121d490090be980485f4c02424b6012125b009067b004833d40240ef0012077800901018048080c023f936011fc9b008f6220047b110023cdd0011e6e8008f0b080478584023b7c8011dbe2008eb338047599c023a206011d102008e5ca00472e480238260011c130008dde60046ef300236d0c011b686008d8808046c3fc0235744011ab9f008d30e8046987002341a2011a0d1008cb0c80465860023217c01190be008c5ba00462dcc0230bf801185fc008c038804601c4022eba801175d4008b5908045ac84022cbb401165da008b034804581a0022b5e00115af0008aabe804555f4022a0240115012008a56f00452b780228b4001145a0008a0260045013002275ce0113ae70089acb0044d658022603c011301d008955b0044aad40224b38011259c00890480044823c02236580111b2b0088afa804457d4022219e01110cf00885cf00442e740220c880110644008809000440480021f7b4010fbd90087b3e8043d9f0021e27a010f13d008761b0043b0d8021cda8010e6d400870ca00438650021b8f8010dc7c0086b9480435ca4021a3d8010d1eb008664d8043326c0218ec8010c764008610f8043087c02179d4010bcea0085bdd8042deec0216520010b29000856b48042b5a4021505c010a82e008519e00428cec0213bf80109dfc0084c7c004263e0021276201093b1008474180423a0402112c40108962008421a004210cc020fe1e0107f0f0083cf50041e7a8020df100106f8800835170041a8b4020c02201060110082d6780416b3c020ab6a01055b5008284b0041425802096d20104b690082334004119a0020828a01041450081e150040f0a80206e20010370f00819038040c8180205a260102d1100813f880409fc4020452801022940080ec90040764802030fa010187d00809c200404e100201cf60100e7b00804b4804025a40200874010043a007ffa4803ffd2001ff47e00ffa3f007faa5003fd52801fe02400ff012007f578003fabbc01fcbaa00fe5d5007f064003f832001fb77a00fdbbd007eb5e003f5af001fa36e00fd1b7007e647003f323801f8f7400fc7ba007e158003f0ac001f7b5000fbda8007dc53003ee29801f672a00fb395007d746003eba2c01f533e00fa99f007d267003e933801f3f9000f9fc7007cd6c803e6b6001f2bba00f95dd007c871803e438c01f178a00f8bc5007c370803e1b8401f03f200f81f9007be57003df2b801eefcc00f77e6007b96f003dcb7401edb9600f6dcb007b46e003da37001ec7f400f63f9007af82803d7c1401eb42a00f5a15007aa75003d53a801e9ff800f4ffb007a57f803d2bfc01e8c3a00f461d007a0a4003d052001e78ac00f3c56007993c803cc9e401e5b5c00f2dae007944f803ca27c01e470000f23800078f4d003c7a6801e330200f19810078a50003c528001e1f9600f0fcb0078567803c2b3c01e0c0600f060300780a0803c050401df8f800efc7b0077bcd003bde6801de5aa00ef2d50077497803ba4b801dc82c00ee4160076fb6803b7db401db54600edaa20076aeb803b575c01da23200ed1190076623803b311801d8ec400ec7620076140803b0a0401d7b4e00ebda70075c66003ae32c01d67fe00eb3fe007579b803abcdc01d54e200eaa7100752d1003a968801d419400ea0c90074e01803a700c01d2e2a00e97150074916003a48ac01d1b3600e8d9b0074462803a230c01d07de00e83ee0073f9f0039fcf801cf4ea00e7a750073acf8039d67401ce1e600e70f1007361b0039b0d801ccec600e6763007315880398ac401cbc0200e5e010072c97803964bc01ca8f800e547c00727d780393ebc01c961c00e4b0d00720df803906f801c79e600e3cf30071c200038e10001c66e400e337200717510038ba8801c4a0800e2504007102d0038816801c375a00e1bac0070b8300385c1801c246000e123000706c88038364401c11c200e08e1007021f803810fc01bfefe00dff7f006fd720037eb9001bec4e00df626006f8c38037c61001bd99000decc7006f4050037a02801bc6a600de352006ef4d80377a6c01bb3cc00dd9e5006ea938037549401ba13a00dd09d006e5ef00372f7801b8e2400dc712006e138003709bc01b7b7400dbdba006dc718036e38801b687600db43b006d7c78036be3401b55cc00daae5006d3290036994401b3a0800d9d04006cc308036618401b1dfe00d8eff006c54880362a4001b0c1e00d860f006c0b6803605ac01af98e00d7cc7006bc1d8035e0ec01ae77800d73bc006b7a18035bd0c01acc8200d6640006b0cf0035867801aba4200d5d21006ac35003561a801aa7a600d53d3006a7a080353cfc01a956000d4ab0006a3010035180801a82ec00d41760069e7c0034f3dc01a710e00d38850069a128034d09401a5ef200d2f7900695848034ac2401a4d1200d268900690f38034879c01a3a8200d1d410068c5f803462fc01a28a800d145400687e480343f2001a16a000d0b50006838080341c0001a04f200d02790067f098033f84c019f31800cf98c0067a8c0033d458019e12600cf09300675fd0033afe8019cf3400ce79a006718700338c38019bd1400cde8a0066d0d8033686c019ab4000cd59e0066897803344bc019999200cccc9006641200332090019875c00cc3ad0065f9c0032fcdc01975a400cbad20065b2f0032d97401963b800cb1dc00656b50032b5a801951fe00ca8fe0065246803292300193ffe00c9ffe0064db780326dbc019257400c92b900647298032394c01913c800c89e200642bb003215d8019025800c812a0063e638031f31c018f0ec00c78760063a0d0031d068018df5600c6fab00635ac0031ad60018ce3400c671a006315f00318af4018bc7200c5e390062ce300316714018aaae00c5557006288280314414018992c00c4c9500624210031210401887c800c43e40061fc40030fe20018763a00c3b1d0061b5b8030dad801864d400c326900614ed8030a7680184b3400c259a00610a1003085040183a2a00c1d150060c698030634c018292c00c14960060834003041a0018183a00c0c1c00603d580301eac01806ec00c0376005ff91802ffc88017ecf800bf67b005f90d802fc86c017db5c00bedae005f49f802fa4fc017c1dc00be0ee005ee57802f72bc017b0b000bd858005ea09002f50480179fc800bcfe4005e5ce802f2e700178eba00bc75d005e191802f0c8c0177de200bbef1005dd5b002eead80176cb800bb65c005d911002ec8880175bae00badd6005d4eb802ea7540174b4e00ba5a7005d0cc002e865c0173a9a00b9d4d005cc7e002e63ec017299e00b94ce005c841802e4208017187000b8c38005c422002e210c017081200b8409005bffb802dffdc016f77400b7bba005bbcd002dde68016e6c800b7364005b798802dbcc4016d62a00b6b15005b36b002d9b58016c54200b62a1005af2b002d7958016b44000b5a20005aaff002d57f8016a3d600b51ea005a6dc002d36dc016933a00b499d005a2b2802d1594016824600b41220059ea0802cf504016724600b39230059a81002cd40401661ac00b30d60059654802cb2a001650fe00b287f0059242802c9214016410e00b20870058e35802c71ac01630c400b18620058a1f802c50fc016207600b103b005860e002c30700160ff400b07fa00581f6002c0fb0015ffda00affec0057de8802bef44015efc600af7e300579dd802bcee8015df6800aefb400575e5802baf2c015cf7e00ae7bf00571ea002b8f4c015bf1600adf8b0056db9802b6dcc015aec400ad76200569a0802b4d000159e3400acf1a005658a802b2c540158e2000ac70f0056187802b0c380157e2000abf100055d93002aec980156e6400ab73200555a0802aad040154e6200aa730005519c002a8ce00153e5200a9f290054d9a802a6cd40152ee600a977300549b7802a4dbc0151f1a00a8f8900545ce002a2e700150f4400a87a200541bd802a0dec014fefa00a7f7d0053db50029eda8014eed200a776900539bc8029cde4014df2e00a6f9600535d70029aeb4014cf6400a67b000531e680298f34014bfb400a5fda0052e018029700c014b01600a580a0052a0d8029506c014a02800a501400526258029312c014908600a4842005222c0029116001480d000a40680051e3c0028f1e0014711000a38860051a500028d28001461c000a30df005167f8028b3fc014522200a2911005128800289440014426400a21310050ea18028750c01432c600a19630050ac280285614014237800a11bc005070680283834014146600a0a33005032c0028196001404f800a027c004ff488027fa40013f57e009fabf004fb560027dab0013e5d8009f2ec004f7920027bc90013d680009eb40004f3b080279d80013c728009e393004efd880277ec4013b758009dbac004ebec80275f64013a84a009d425004e82e802741740139904009cc82004e44f0027227801389b2009c4d8004e06c802703640137a32009bd18004dca08026e5000136ad6009b56b004d8de8026c6f40135bd2009ade9004d50e8026a8700134c90009a648004d14600268a2c0133dfc0099efe004cd9580266ca80132f0e0099787004c9e800264f400131ffc0098ffd004c618802630c4013112c0098896004c26a80261354013020a0098105004be9b0025f4d8012f314009798a004b9110025c884012dc860096e43004b5450025aa28012cd8e00966c7004b17d00258be8012bea00095f4f004adca00256e4c012b0060095803004aa2f00255178012a14600950a2004a66480253320012925c009492e004a2c90025164801283ba00941dd0049f248024f92401275800093ac00049b8e8024dc7001266cc009336600497d98024bec801258080092c0300494328024a194012496a00924b40049088802484440123ac60091d620048cde802466f40122c400091620004894900244a480121dcc0090ee600485b080242d840120f9000907c80048215002410a8012010000900800047e7b0023f3d8011f2c6008f9630047ae30023d718011e470008f23800477568023bab4011d5d8008eaec00473a600239d30011c7cc008e3e6004702700238138011b998008dccc0046c98002364c0011ab30008d598004690c802348640119cc8008ce64004655e00232af00118e1a008c70d00461bd00230de80117fda008bfed0045e1e8022f0f4011713e008b89e0045a8f0022d47801162fa008b17d00456fb8022b7dc01154ec008aa76004537100229b88011467c008a33e0044fdd80227eec011387e0089c3f0044c5e802262f40112a94008954a00448e9002247480111ca80088e54004456c80222b640110ed2008876900441ff00220ff8011014600880a30043e8c0021f45c010f34400879a20043b148021d8a4010e51e008728f004378c8021bc64010d7060086b8300434168021a0b4010c95800864ac00430b080218584010bbd40085dea0042d3a002169d0010ae0e008570700429bc00214dd80109fb40084fda00424898021244c0108b260084593004211f802108fc0107daa0083ed50041dba0020edd0010700e00838070041a538020d29c010625a008312d00416e40020b72001054c80082a64004138080209c04010472400823920041016802080b4010395a0081cad0040caa002065500102bc800815e3004094180204a0c0101e800080f4000405ed00202f64010112c0080895004029a802014d401003e400801f2003ff46001ffa3000ff68a007fb45003fbe4001fdf1c00fe8ce007f465003f888001fc44000fdb4c007eda6003f522001fa91000fcdfa007e6fd003f1e1001f8f0800fc0c2007e061003eccd001f666800facce007d667003e984001f4c2000f9f64007cfb2003e63f001f31f800f928a007c945003e304001f182000f8590007c2c8003dfc4001efe1c00f788e007bc47003dc92001ee48000f6bae007b5d7003d949801eca4c00f5e6a007af35003d5fc001eafdc00f5178007a8bc003d2b9801e95c800f4472007a239003cf7b001e7bd800f376a0079bb5003cc38001e61c000f2a54007952a003c8e2001e471000f1ce80078e73003c599801e2ccc00f0fd000787e8003c262001e131000f034c00781a6003bf43001dfa1800ef6ac0077b56003bbfe001ddfe800ee9ce00774e7003b8d2801dc69000edca40076e51003b584801dac2400ecfd800767ec003b24e801d927400ec2ca0076165003af20801d790400eb6420075b21003abf0801d5f8400ea97000754b8003a8c4001d461c00e9ce40074e72003a597001d2cb400e8ff600747fb003a264001d132000e7d000073e800039d98001cecbc00e701000738080039a6f001cd37800e638000731c00039753801cba9c00e570c0072b860039432801ca19400e4aa0007254f0039115001c88a800e3df40071efa0038ddf001c6ef800e312600718930038ab0801c558400e245e007122f0038794001c3c9c00e18600070c2f003847f801c23fc00e0be000705f00038171001c0b8400dff90006ffc80037e4a801bf24800df314006f98a0037b4b001bda5800de70a006f3850037828801bc13c00dda68006ed34003751b001ba8d800dce40006e7200037201001b900800dc1ba006e0dd0036ed9801b76c800db562006dab00036bca001b5e5000da8ea006d47500368ad001b456800d9cb2006ce59003659f801b2cfc00d9098006c84c00362a1001b150400d8486006c2430035fa5801afd2c00d78c4006bc610035c9b001ae4d400d6c38006b61c0035984001acc2000d6016006b00b0035691001ab48800d546e006aa3700353a0001a9d0000d4866006a433003509d801a84ec00d3c700069e370034d8e801a6c7000d3034006981a0034a84001a542000d241e006920f0034791001a3c8800d186c0068c3600344a2001a251000d0cac006865600341c2801a0e1400d011000680880033ed58019f6ac00cf55e0067aaf0033bd18019de8c00ce95000674a800338df8019c6fc00cdd6e0066eb700335d90019aec800cd1a400668d200332fc801997dc00cc60c0066306003300c0019806000cba660065d330032d218019690c00cae8e00657470032a208019510000ca2a2006515100327330019399400c96f20064b7900324420019220c00c8b1e006458f003214c00190a6000c7f6a0063fb50031e6c8018f36000c73e800639f40031b938018dc9800c686c006343600318b78018c5bc00c5d7a0062ebd00315ee0018af6c00c5238006291c0031314801898a400c469e006234e0031036801881b400c3b180061d8b0030d5280186a9400c2fc000617df0030a7b801853dc00c2402006120000307a080183d0400c18ea0060c7300304d6001826ac00c0d9200606c900301fd80180fec00c0258006012c002ff2a8017f95400bf6ca005fb64002fc3d8017e1ec00beb78005f5bc002f9740017cb9800be092005f048002f6af8017b57c00bd51e005ea8f002f3cd80179e6c00bc9a6005e4d2002ef9780177cbc00bb8cc005dc66002ece38017671800bae18005d70c002ea240017511c00ba310005d188002e76300173b1400b97e0005cbf0002e4b08017258000b8d14005c68a002e1cf80170e7c00b81aa005c0d4002df020016f81000b764c005bb26002dc2a0016e15000b6b5e005b5af002d97a8016cbd400b608e005b047002d6c38016b61c00b5574005aaba002d3f800169fbc00b4a60005a52f002d12a8016895400b3f260059f93002ce6e8016737400b34340059a1a002cb9d80165cec00b29260059493002c8e50016472400b1e160058f0b002c6290016314800b1318005898c002c37180161b8c00b08540058429002c0ac0016056000afd580057eac002be0b0015f05800af2b4005795a002bb498015da4c00ae7e000573f0002b8a88015c54400add440056ea2002b6020015b00c00ad2ba005695d002b35700159ab800ac8040056402002b09d801584ec00abd540055eaa002ae068015703000ab2c00055960002ab6300155b1400aa8320055419002a8c08015460400a9dc20054ee1002a619001530c400a935000549a8002a37f80151bf800a88a00054450002a0cf0015067800a7dd40053ee90029e2e8014f17400a7338005399c0029b798014dbcc00a6888005344400298e18014c70800a5e7e0052f3f00296400014b20000a53e400529f200293ae00149d7000a499a00524cc0029114001488a000a3f020051f800028e7b001473d800a34dc0051a6e0028be600145f3000a2a78005153c002895b80144ad800a2066005103300286d00014367c00a16380050b1c0028435801421ac00a0bc800505e400281b280140d9400a019600500cb0027f198013f8cc009f728004fb940027c6f8013e37c009ec50004f62800279d68013ceb4009e232004f11900277590013bac8009d884004ec4200274ec0013a760009ce92004e7490027260801392fc009c4ae004e2570026ff200137f8c009bab4004dd580026d6180136b08009b044004d8220026abf801355fc009a5ae004d2d70026826801341340099b7a004cdbd002659c80132ce0009918e004c8c700263298013194c00987d4004c3ea00260b20013058c0097dd4004beea0025e378012f1bc009741a004ba0c0025bd18012de880096a1a004b50c00259520012ca90009603e004b01f00256d78012b6bc009562e004ab17002544b0012a2580094c90004a64800250a6801285340093dbc0049edd0024e1f001270f800933a200499d10024ba700125d3400929d600494eb002494400124a200092006004900300246c78012363c00916440048b220024458001222bc0090ca4004865200241f180120f8c00902e600481730023f8b8011fc4c008f9300047c980023d118011e88c008ef9600477ca0023aa70011d538008e5ce00472e700238420011c20c008dc2e0046e1700235e78011af38008d2800046940002337380119b9c008c8e00046470002310300118818008bf320045f990022ea700117538008b5ba0045add0022c40001161fc008ac1e004560e00229d380114e9c008a2cc0045166002276900113b4800898d00044c680022500001128000088f3a004479d00222a30011151800885e600442f30022054001102a00087c8e0043e460021ded0010ef68008730c00439860021b978010dcbc008699600434cb002193e8010c9f400860ae004305700217000010b80000857a40042bd200214ab0010a5580084e1a004270d0021255801092a800844fc004227e002100b8010805c0083b980041dcc0020dbb80106ddc0083258004192b0020b7100105b84008294000414a0002091a801048d40081fd20040fe800206d9001036c800816a80040b54002048a801024500080d9800406cb00202460010123000804860040243001fff1800fff8c007fb2e003fd97001fda1000fed04007f1ea003f8f5001fb5f000fdaf8007e8ee003f477001f90d800fc868007dfa4003efd2001f6d4800fb6a4007d6e8003eb73001f494800fa4a4007cdd2003e6e9001f254800f92a4007c4e6003e273001f00a800f8054007bbea003ddf5001edd9000f6ec8007b2f0003d977001eb94800f5ca4007a9e0003d4f0001e94f000f4a74007a106003d083001e72b000f39580079820003cc10001e4f6800f27b40078f52003c7a9001e2af800f157c0078674003c337001e076000f03ac0077d60003beaf001de3e000ef1ec00774a6003ba53001dc08000ee0400076bca003b5e5001d9db000eced800762f6003b179001d7a8000ebd400075a34003ad1a001d57a000eabd00075186003a8c3001d34d800e9a6c00748c2003a461001d11d800e88ec0074054003a02a001cf0a800e785400737d20039be9001cce5800e672c0072f4e00397a6001cab5000e55a400726500039328001c890800e44840071dfe0038eff001c65d000e32e800714f00038a78001c42d800e216c0070c9c003864e001c210000e107c00703d600381ea001bff2800dff94006fbb60037ddb001bddf800deefc006f334003799a001bbae000ddd70006ea8a0037545001b999000dccc8006e256003712b001b786800dbc34006d9f80036cfb001b569800dab4c006d14200368a1001b345000d9a28006c8c00036460001b11f000d88f8006c02a0036015001af0c800d7860006b7fa0035bfd001ad01000d6808006af8200357c0001aacc800d5660006a71a003538c001a8b2800d45940069ed20034f69001a6b1000d358800696800034b40001a495800d24ac0068e9c003474e001a296800d14b000686520034329001a093800d049c0067e400033f200019e99000cf4c800676660033b330019c95800ce4ac0066e34003371a0019a7d800cd3ec006661a003330d0019879800cc3c80065dc20032ee10019665800cb32c006555e0032aaf0019459000ca2c40064d8a00326c5001925b000c92d40064516003228b0019057800c82bc0063d340031e9a0018e52000c729000635340031a9a0018c57000c62b80062d34003169a0018a40800c52040062538003129c0018849800c424c0061d340030e9a0018658800c32c4006157e0030abf0018455000c22a80060d9a00306cc001827b000c13d4006061c003030e0018090800c0484005fe2c002ff160017e86800bf434005f630002fb180017c84800be424005ee34002f71a0017a99800bd4cc005e676002f33b00178a4000bc520005dec2002ef6000176a9000bb548005d6d2002eb6900174cd800ba66c005cf4c002e7a600172e5000b9728005c7b0002e3d800170f9800b87c8005bfb2002dfd80016f00000b7800005b846002dc230016d16000b68b0005b092002d8490016b29000b5948005a8e0002d4700016943800b4a1c005a122002d091001674a800b3a540059952002cca90016567800b2b3c00591b6002c8db001636b800b1b5c00589fa002c4fd001618d000b0c68005824c002c1250015fa3800afd1c0057af4002bd7a0015dd4000aeea0005739a002b9cd0015bf4000adfa00056c04002b6020015a1f800ad0fc00564c4002b261001584e000ac2700055d66002aeb30015671000ab38800555ce002aae7001548b000aa4580054e8e002a74700152b9800a95cc0054748002a3a400150f3000a87940053ff40029ff90014f0c800a786400538a40029c520014d3c800a69e4005315800298ac0014b76000a5bac0052a300029518001499c000a4ce00052278002913c00147c0800a3e040051b440028da200145ee800a2f7400514000028a000014424800a21240050d0400286820014259800a12cc00505da00282ed001409b000a04d4004fec20027f600013ec88009f644004f76e0027bb60013cfc8009e7e4004f06e00278370013b390009d9c8004e97400274ba00139858009cc2c004e276002713a00137c88009be44004dbc00026de000136158009b0ac004d4e40026a71001345b0009a2d8004ce00002670000132a600099530004c706002638300130dd800986ec004bfec0025ff50012f1000097880004b8da0025c6d0012d6400096b1c004b20600259010012ba400095d1c004aaf6002557b00129e580094f2c004a41e002520e0012842800942140049d9e0024ecf001269b800934dc004970c0024b8600124df000926f8004900c0024806001232c0009195c004894c00244a6001217680090bb40048276002413b0011fc68008fe340047bb00023dd80011dfd0008efe800474940023a4a0011c570008e2b40046df800236fb0011aa58008d528004673c002339d00118f38008c7980046096002304b001174d8008ba6c00459de0022cee00115a60008ad2c004534c00229a500114120008a0900044d18002268b001127300089398004465c002232e00110c18008860c0043fea0021ff50010f2b0008795400439640021cb20010d8700086c3800432d200219680010be680085f340042c6800216340010a51000852880042610002130700108aa000845500041f520020fa900107040008382000418fc0020c7e001057900082bc80041298002094c00103da80081ed00040c50002062800102498008124c00405be00202df00100ab00080558003ff5e001ffae000ff080007f840003f908001fc84000fd838007ec1c003f2ec001f976000fbf38007df98003ecba001f65d000fa5d0007d2e8003e64e001f325000f8cb8007c65c003e002001f001000f73c8007b9e0003d9e0001ecef000f5b10007ad84003d3c2001e9e1000f4200007a100003cd7e001e6bf000f29f000794f8003c768001e3b4000f11c800788e4003c154001e0aa000ef8780077c3c003baf4001dd7a000edff00076ff8003b522001da91000ec820007640c003af08001d784000eaff800757fc003a8fe001d47f000e97600074bb0003a2c8001d164000e7f300073f940039cd2001ce69000e677000733b800396c4001cb62000e4eb00072758003909c001c84d000e37500071ba80038af0001c578000e20c800710640038564001c2b2000e098000704bc0037f48001bfa4000df0e0006f86c0037944001bca2000dd9b0006ecd8003737a001b9bd000dc2b0006e1580036daa001b6d3000daae8006d5700036788001b3c4000d92b0006c95800361cc001b0e6000d7bb8006bddc0035bd6001adeb000d6478006b23c0035636001ab1a000d4cd8006a66c003506e001a837000d35a80069ad40034a96001a54b000d1e600068f2c00344cc001a266000d076000683b00033efa0019f7d000cf0c0006786000339560019cab000cdaa80066d5400333ee00199f7000cc39000661c80032dfe00196ff000cad200065690003286c0019436000c96b00064b5400322f4001917a000c802000640100031d2c0018e96000c6a20006351000317f00018bf8000c54a00062a50003125a001892d000c3e280061f140030cac0018656000c28080061404003079c00183cc000c13100060988003023a001811d000bfdd8005feec002fcc20017e61000be818005f40c002f7540017baa000bd2d8005e96c002f2140017909000bbd08005de84002ecb20017659000ba808005d404002e74400173a1000b92a0005c950002e20a0017105000b7dd0005bee4002dcda0016e6c000b6898005b448002d7600016baf000b52a8005a954002d1f000168f8000b3cd80059e6c002cc8c0016644000b27b800593dc002c76800163b2000b1298005894c002c1f000160f8000afe380057f1c002bd060015e82000aeaa00057550002b81a0015c0d000ad6600056b30002b2ce0015967000ac0e80056074002adb600156db000aacb00055654002a8880015444000a98b80054c54002a3aa00151d5000a849000542480029e7a0014f3d000a6f7800537bc00299740014cba000a5b800052dc000294480014a24000a47a800523d00028f5400147aa000a3280005194000289fe00144ff000a1e700050f380028534001429a000a0b7000505b8002807200140390009f7d0004fbe80027b620013db10009e310004f18800276420013b210009cee0004e768002716200138b10009bbd8004dde40026c78001363c0009a860004d43000267b200133d900099508004ca8400262ee001317700098248004c1240025e180012f0c00096e48004b724002592c0012c9600095b30004ad98002546c0012a3600094808004a4040024fb600127db000935600049ab00024b0a0012584000922a000491500024656001232a000910a0004885000241e000120f00008fd880047ec40023d0e0011e860008ea50004752800238440011c220008d7e00046bf000233aa00119d50008c62800463100022f2200117900008b30000459800022a76001153b0008a090004504800225d400112ea00088de000446f00022120001109000087b480043da40021c8a0010e450008696000434b000218400010c1f000858400042c2000213cc00109e5000846c000423600020f6800107b4000834800041a400020acc0010566000822a80041154002068400103420008108000408400020218001010c0007ff70003ffb8001fd9a000fecd0007ed90003f6c8001f940000fca00007dca8003ee54001f4e2000fa710007ca10003e508001f064000f8320007b8a0003dc50001ec1c000f60e0007a860003d42c001e7dc000f3ed000796a8003cb54001e362000f1b100078510003c288001df48000efa300077548003baa4001db24000ed9200076508003b284001d71a000eb8d00075420003aa0c001d2ec000e976000742c0003a160001ceaa000e75500073218003990c001ca90000e547000722600039130001c692000e349000711c800388dc001c26c000e1350007015800380ac001be40000df200006f0b00037858001ba2e000dd170006e0b00037058001b632000db190006d0a00036850001b23c000d91e0006c16800360b4001ae66000d7330006b2100035908001aa48000d5240006a0d00035060001a626000d31300069038003481c001a21e000d10e0006804000340200019de6000cef300066fd000337e800199f6000ccfb0006603000330140019624000cb120006510000328800019242000c92100064118003208c0018e6a000c7350006323800319180018aa0000c54f00062238003111c00186ca000c363000614080030a040018310000c1870006047000302380017f1a000bf8d0005f4f8002fa7c0017b80000bdc00005e5f0002f2f800177ae000bbd70005d708002eb8400173fe000b9ff0005c8b0002e458001706c000b8360005b9d0002dce80016c98000b64c0005ab18002d58c0016912000b48900059d18002ce880016586000b2c300058f10002c78800161f8000b0fc00058120002c0900015e5e000af2f00057288002b9440015aca000ad65000563a0002b1d00015740000ab9f00055600002ab0000153c4000a9e2000547a8002a3d40015014000a809000539400029ca00014c82000a64100052b38002959c00148f6000a47b00051d880028ec400145a6000a2d300050fd800287ec001423a000a11d0005020800281040013ece0009f670004f3e000279f00013b2a0009d940004e5e800272f400137ba0009bdc0004d8100026c08001346e0009a370004cb300026594001312a00098930004bd880025ec00012dfc00096fe0004b138002589c0012aa000095500004a4300025214001274a00093a5000496a00024b50001240600092030004899800244cc00120c4000906200047d600023eb00011dba0008edd0004705000238280011a4c0008d2600046320002319000117360008b9a000456980022b4c00114260008a1300044a20002251000110e6000887300043d780021ebc0010dd400086e90004310800218840010abc000855e00042520002129000107ec00083f6000419380020c9800104b4000825700040c78002063c001018000080c0000400080020004000fe920007f490003f438001fa18000fb920007dc70003e870001f434000f8980007c4c0003dc38001ee1c000f5840007ac10003d0a0001e850000f29c000794e0003c4d0001e268000efae00077d70003b8d8001dc6c000ecc200076610003ad40001d6a0000e9de00074ef0003a190001d0c8000e6fc000737e00039650001cb28000e40000071ff00038aa0001c550000e116000708b00037f48001bfa4000de7c0006f3e000373f0001b9f8000db7e0006dbe00036800001b400000d8aa0006c5400035d28001ae94000d5ec0006af600035210001a904000d32e000699600034760001a3b0000d064000683100033bf80019dfc000cdce00066e60003315000198a8000cb200006590000326f8001937c000c86e000643600031ca00018e50000c5ce00062e7000311b800188dc000c3220006190000306e80018370000c076000603b0002fc780017e3c000bddc0005eee0002f2880017944000bb660005db30002e8a00017450000b8ec0005c760002deb00016f58000b6560005b2b0002d4e80016a74000b3f200059f90002ca480016524000b15600058ab0002bfd80015fec000aed400057690002b6380015b1c000ac5a000562d0002ac880015644000a9dc00054ee0002a2880015140000a76400053b2000298c00014c60000a506000528300028f7000147b8000a2cc00051660002860000142fc000a048000502400027c980013e4c0009df00004ef80002737800139bc0009ba20004dd100026a68001353400099820004cc1000260d00013068000972a0004b95000257c80012be0000950e0004a8600024f5000127a800092b000049580002462800123140009070000483700023d400011ea00008e38000471c000233d000119e80008bd800045ec00022ae00011568000899c00044ce000221e800110f0000876a00043b5000219700010cb8000855c00042ae000211300010898000833e000419f00020840001042000080f6000407a0001ffc0000ffe00007efc0003f7e0001f770000fbb40007ce40003e720001ef30000f7980007ac60003d630001e6e0000f37000078be0003c5f0001de88000ef4400076960003b4b0001d628000eb1400074800003a400001cdd0000e6e4000728200039400001c5e8000e2f0000708a00038440001be88000df440006e9a000374d0001b638000db1c0006c9e000364f0001ae50000d7280006ab200035590001a748000d3a400068cc000346600019f88000cfc400066ee0003376000197f0000cbf8000650e000328700019040000c8200006316000318b000188b8000c45c0006138000309c00018168000c0b40005f8c0002fc600017a88000bd400005dc60002ee300017388000b9c40005bee0002df600016bf0000b5f80005a180002d0c000164f0000b27400058660002c3200015e40000af2000056ba0002b5c00015788000abc400055020002a80000150c8000a864000535000029a8000149a8000a4d000051ae00028d700014370000a1b8000500000027ff00013c880009e440004e4e0002727000136200009b0c0004cb6000265b00012f5800097ac0004b16000258a0001297000094b8000499600024cb0001237800091b800047f800023fc00011ca80008e5400046680002334000116c80008b5c00044c60002263000110700008838000434600021a300010a48000852000041dc00020ee0001044000082200004056000202b0000fe480007f200003ee40001f710000f8c80007c640003d8a0001ec50000f32800079940003c1a0001e0c0000eda800076d40003aaa0001d550000e8400007420000395a0001cad0000e2d8000716c00038180001c0c0000dd980006ecc00036b80001b5b0000d7e00006bf0000354c0001aa60000d228000691000033f200019f90000cd08000668400032b4000195a0000c838000641c000317200018b90000c340000619c000302600018130000bde80005ef00002efa000177d0000b9580005cac0002db200016d90000b4f80005a7c0002cb000016570000b02800058140002b7e00015bf0000abd800055e80002a6400015320000a718000538c000293200014990000a220000511000027fe00013ff00009d800004ec000026c00001360000099380004c9c00025ca00012e5000094b80004a5800024ae000125700009078000483c000239a00011cd00008c4000046200002294000114a00008840000441c000217400010ba000083b800041dc000207a000103d00007fc80003fe00001f6a0000fb500007b900003dc80001e680000f34000077900003bc40001d780000eb9000073f000039f80001c980000e4c00007098000384c0001b920000dc900006c6800036300001a9c0000d4e000068b0000345800019b20000cd90000657000032b800018d80000c6c000061c000030e0000180a0000c0500005ea00002f5000017380000b9c00005af80002d7c00016520000b29000057780002bbc00015860000ac3000054600002a3000014bc0000a5d00005110000288800013e000009f000004db000026d80001316000098b00004ac00002560000124600009230000479000023c8000118800008c4000044b8000225c00010cc0000866000041d000020e8000101a000080c00003ef00001f780000f6200007b100003c500001e280000ebc000075d000039980001ccc0000e16000070b000037080001b840000d6400006b2000034700001a380000cde000066f0000324800019200000c38000061c00002fd800017ec0000bae00005d700002d4800016a40000b0a000058500002b3000015980000a8a000054500002908000148400009fe00004ff000026f8000137c000097e00004bf000024d0000126800008f6000047b000022e80001174000087a000043d0000211000010880000806000040200001f080000f84000077a00003bc00001cd00000e6400006fe000037f00001b100000d8800006800000340000019400000c9c00006100000308000017680000bb000005a400002d2000015c80000ae4000053a000029d000014300000a1800004de000026e000012b00000958000048200002410000117000008b40000432000021900001018000080c00003d000001e800000ea00000750000038200001c100000d4800006a40000326000019300000c00000060000002d2000016800000ad00000568000028e0000147000009c000004e0000024a0000125000008b80000458000020000001000000078800003c400001ca00000e5000006d00000368000019600000cb000005e800002f0000016200000b0000005300000298000012e000009700000450000022800000fc000007e000003b000001d800000d4000006a000002e0000017000000a2000005100000250000012400000820000041000001c000000e0000005c000002e0000014000000a000000440000022000000e80000070000002c00000160000007800000380000010000000800000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+142)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8356d03dcc1240f62b8003d496b00f4216d03cc702c0f2178e03c449880f00dea03bc29a80ee061103b4060c0ebfc9203abdeec0e9f33903a3bd500e7ea82039b96c00e5e12a039374200e3d84d038b4fd80e1cef10383277c0dfc53c037b06480ddbd540372e2280dbb3fa036abef80d9abb403629e8c0d7a350035a7a840d59a3b0352589c0d391db034a37180d1890a034215c40cf80e40339f1b80cd782c0331d0d40cb6fd70329ad340c967f7032190340c7601503196e100c557b9031152640c3508a0309352c0c148db030112180bf40b502f8f3e40bd396d02f0d5f00bb31c302e8b6480b92a1302e095340b721b602d876940b51afc02d05aac0b3134b02c83fec0b10c9a02c021f80af04bd02b805680acfd6f02afe4bc0aaf64402a7ca000a8ef26029fb06c0a6e834029793e40a4e17f028f78780a2db3902875fc00a0d4ca027f457c09ece8a02772cc009cc88a026f10fc09ac14e0266fb80098bc09025ee36c096b5ef0256cd2c094b0df024eb774092aae70246a000090a5a8023e8afc08e9fa80236730408c99f1022e5fd008a953002264bf808890e3021e37e40868bc1021629b40848840020e182408283d5020603e40807f7701fdf6d807e7bb401f5e44807c76e601edd58407a731501e5c2b80786e3401ddb3580766b8301d5a3f407467ca01cd96dc072646601c58b20070614701bd7c4406e5d0d01b5717006c5b4e01ad695406a580d01a55c2406855ae019d521406652a8019544980644fba018d38ec0624cc101852f780604ab9017d28e005e494a017523ac05c47e9016d1bb005a46a4016516a405845d4015d16d005645c7015519380544597014d15dc05245990145162005045d8013d17bc04e46a901351b1004c471a012d18b004a471801251fdc0484881011d25480464a02011529900444ba6010d31a40424e7801053d80040501600fd45a003e52b300f54eb003c55d200ed5c1403a583400e56b040385cc700dd798c036610d00d58d60034664900cda16c0326b3700c5b8e4030708300bdceec02e769c00b5e88802c7cf500ae016c02a835100a61c5c0288b65009e3c8802694010096610c0249d08008e86c0022a69b0086adc4020b178007edb5401ebc4600770bdc01cc885006f3d3401ad657006776b8018e4e6005fb1d8016f5300057f4f401505e900503ccc013182c004888e40112c230040dea000f43a5003941ac00d5cd80031a6c400b7790002a18540099549002294c8007b76b001b26ec005dd660013be6c003ffbf000c2fc000213fb000452e00000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H2
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.table19]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
