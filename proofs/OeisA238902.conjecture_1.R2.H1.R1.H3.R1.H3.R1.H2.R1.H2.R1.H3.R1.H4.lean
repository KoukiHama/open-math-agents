import OMAReductions.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1

/-!
A direct segmented sieve on the progression 21000 + 162*i + 127.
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

private abbrev pred (i : ℕ) := rough (21000+162*i+127)
private def count := Nat.count pred

private lemma append (a n : ℕ) :
    count (a+n) = count a + Nat.count (fun i => pred (a+i)) n := by
  unfold count
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc, Nat.count_succ pred (a+n), ih,
      Nat.count_succ (fun i => pred (a+i)) n, Nat.add_assoc]

private def window (a n : ℕ) := pop (primeBits ds a 400000 21127) n

private lemma shift {a n : ℕ} (h : n ≤ 400000) :
    count (a+n) = count a + window a n := by
  rw [append,window]
  congr 1
  symm
  apply pop_spec (S:=400000) (by decide) h
  intro i hi
  have e := bits_spec (a:=a) (r:=21127) correct_ds (by decide) (by decide) hi
  rw [show 162*(a+i)+21127=21000+162*(a+i)+127 by omega] at e
  exact e

private def windows : ℕ := 0x713ef3378e0520f86706f25305ceb5b26244f6bca223c7395adea1dbd4c06a28198d36b77bf24ada57cddb9c06af1ab6d8b9555d1ddaf63d81157f6b73e967584da06e10a53916368d3a1ca1d8bb4e12952d62df677745157bf7d6e90355d6c1128471d72915ec522759678c67433d60bfe9c517957ef808d4ddd5deec41f05155ae788344a555bb8cd777f55622384d7655160d35f29153823559c4e54d0e64291a15294a1aecdd54799688f4395098982fcf153c72b8e91314ebb72b947f53908147192d4db140c7de9d3664a4c32754d8d2075c8ed36038d372f54c489b02caa530f310e93ef4c30e39f590d2dca02e51fd4b2b6922c9bd2b3387752af4a862541d48d28a00e573514a10288c4f2d27b334791eb49bde4fe52c526994799091499a93e4cb3d263b728332b48f718274f7d2097af391f547a67099cb9d1d28900d3b94733021245f51c41747f21d45f2c338516d1742bd1123345b9ea4dc2f5168cba0918f4597b11bc15d1603e53d25945041951cf3d1388fea75cb43df25fec59d0bd2bbf723942642c3448850937891953f42009ec3c8a50725ecf34a141b379464ed505f0c0e91f5417149c8d605056d6157119413a65aa4c05040ede971df40cd0e8d42ad02852f2b52d404a2eea50dd00d1ab252733fe873a04f24ff1f4e3f54b3f86e33ad8b4fcc1ae5d3273eda730a4854fa92eb1b1f13e79b5d3c96cf9918bfb5013e444e3b42ccf8652adf36b3dd92bbfc54cf60ef4eb5953d43fc5f41bcf4bc0c7f2b33d19c231c8b4f2c165f30593c7bb128c55cf17080c129f3c47253dc2c4f01f36032753bddbab7e19cef22fb3530d3bbe2ecf45b4ee281fd92bb3b6aaa4acbbced80ee3b0773b21cd50c6e4ec5d42b31133ae36cbcca9ceae78e076473a9af0084734ea42589704f3a5ce85ec674e800a33b72f39f5b75544e4e68f9fd90e93999b269607ce614c2670c53970dbbbcd34e51f7b7d207392902eacf24e451d34517538eb9a97c63ce385c169213385ce4c3c8b4e14b12c137338021d014fa4dfdfef7f30737e3e4dc4034de757ccd0d7379364c6ce2cdcbcd1b132336f3371445ccdb7c79872bb36d5195acc7cdb05a77918536998c4949ecd8d7cec71c1362c1c5d4becd8613bf52bb360e76154f8cd774091f07d358df3b7d1acd61085f11a5357a439b43f4d5c20afb3e93521e5efd3a4d4609ae514334ca0528c4acd2d9f487059348f7b70477cd1eff367549344b54b7c82cd06b17db06b34112515c6eccf82cabd27933d70d2ec69ccf0f29dd2f333a6c38d553cce74097b17933764a97c29ccd8c035f12133595268d294cd1835fb0ef3332dd69515ccca50fcb097331f9c634b64cbe4ddc31db32efab8ed604cb2635770733299bf24519cc9a806b322d326065714f3cc90edd0f25d3230945e57b4c875f82b2ed31ee1d1fcc3cc76cbc1332331d1c988cabcc721272d28131a28422cd4cc618ac7f1db317cb0784584c51064312e1311e5de44b7cc3e3047925930e61053c704c327abb336530a4622740bcc11d643d3b93034a863483cc03db07d26730061fdec74cbff3bb0d2572ff3a6c7468cbfa96df702b2fce6e11ce1cbecb03490fb2fa04f85c41cbe371b2d0832f7b5f364af4bda3a9211172f5695574714bd1065971ab2f285599428cbc7c894528d2f0386ebd1fcbb31d49f1532e8349f9c74cb9c3f9631392e67ee8244b4b90dc72523b2e15dca5c4bcb80f17731d52df18e92441cb759687f1a32dcd564f41a4b6ece1f918b2da92e8f48acb63836871512d731c7ec634b58495a12dd2d4f13f6c094b48969272c32d196040c764b441a4c70b92d07653ac80cb3b1cdbf42d2cadb9fecc14b26f8e8f1eb2c6680fb5384b1769e952b72c4bfb7750dcb0a21df94c72c1faddec7dcb037984506f2c05146c4a4caefa6f2749d2bb5b1f142acae6d8ff11792b89b18a4bacae02e0631852b6f33dcc3b4ad75f1491a92b54b0d84f34ad0c6a0b1532b3a72f2c27cac17f4870bd2afd4032c3a4abd1d5452392aebb427ccd4ab235e1d0b32aaead5e445caa74cc6f3932a946360c35caa2ea90d0b32a7a39ee47a4a9c659fd1cf2a690edd48eca981784f1192a4efe974344a91930231752a3d9fe8c45ca8d36cc91bd2a2c3114c174a86c6ea12e52a1292f1470ca7e299293dd29d6133c466ca73543ef10729b38243409ca6450efd2bd2988c1eacbdca5dde1f536f296eed27c40ca599944324b29555ebec6eca5337343211294441194794a4cc74f33352921e2de4524a443cfdd0ef29083f115154a3990a5303328ddb7c349bca354a79112b28c43026cfa4a2eedc8932f28b34423ca2ca2aac5ff1ef28a22cfc444ca2448ae91792888c2114ae4a200ef750852877c77fccd4a19b78971d3285e724ac9d4a1367fb51d9283cdab44754a0b0200f2b3282392e1c1aca06cadfd1b5280a43d54854a00769a543527cf5ebdc3549efae80928f27b648e4c88c9eb7accb191279d4173d2d49e53e5211ad278caf76c3449e117e2d271277c06e8c1449d48fe672352749efac53149d06b70f10927393b95459c9cc3e2872072728a1b5c7a49c81201d24f2717e7cecc449c1de78925526d5b81b47049b35d30917f26c5325847c49ab1ff7350526a45221c4cc9a4f50af1f3268b8f59437499ec34b902f2672f1e0c72c99aa994d1132641a39cc37c98e58ab961b2631313847c498a4393313f2620f41bdbdc984242a52ab26004544c2f497e0cf4331525f0049d488c977ec68b13125d786f44aac96dbc8450ed25aeec6c482c969b6bbb42b259ec49348fc965a43b5221258e5a1449c49618a67f26f2575e5e0458c95b76e5b1f32565c5fe4a3c9556a05715f254d7276d0549515765f0eb253d56f654bc94d502170712524fc8454049433c5a369b24fca63cc4a493d27b5b0d524dc52cec53c935124df0cf24cc6138419492f2015d09524ac5eaa45ec9271863b2f324945dbf4d1c9231953b179247438634c84917085f11112454279944f49110e49504d243c3996450490915e291552414812c413c90122ea342323ecbb3147048f934bdb3e323dcefb5473c8f54020d0fb23cd202f41ac8f14c30f10d23bd31e5c5f48eb5649732323a5738e46fc8e7686872b52395c2ae43748e374a1f1a12385fa42c1dc8d9accc71cf235ecec9c7948d5bd70121d232fb3a350648c9f3ecf14923200408c97c8c60ab9f0af23088b53456c8c02826b24d22f8abc742fc8bc3de6709522e16960c7248b46ebf508722c2138ac4548ac972fb231228b98cfc2548a0f3a5b0772274553f444c897484fd26b22554887c92c893680cf0a12245d365493c88f8b38304122271b79c3ec887dcbad12d2217c46648e488400a49051220842154bdc88021c7529321f8c94648cc87c4564145f21e95df5c7f4876864c748b21d26f98c844872b2e2122321c330b0c88486eda81111d21ac192fc0948635afcf05d216f072067dc859dbea70d1215838bec4c485429e65059214921ebc36c8505e45529b2139d504417c84c8b93108b212ab168c09c848c1ec50d9211b6c6bc56c844fba310f9210c73abc51c8413dc1740b20fd73234bfc839a9d931d120df1b31ce24835e41c90ef20d00eaad6ec830396a71df20a30916c38c826df7cb03b2093f36cccf48231ed5d18b207d56dfc46481d770dd099206e647ac884819bb8a30a1205f7e22cb14815fcfcf0dd20506655d84c80e7d5f90c520328949488480ac280328d202388ef474c80700a211112014a15142b48016d3f138f1ff6d4c5c2547f8241331b71fd9155dc4bc7f28e9272811fc2dae4c3147eed654d3391fb4075558447eb2a1250cb1fa55c8846c47e7811510fb1f969aabd16c7e3cc8692291f5b84ef46a47d51001142b1f4cdb33c41c7d1634674f91f3e27524d9c7cdb36eb31f1f2f7ec5c4f47ca09b9d1251f0afb9648a47bf1ce1723f1ef5362c4c2c7bb782070e71ee688d8483c7b7cba731571ed7e9cac7547b427c4f2071eb39524c5247ab15faf11d1ea519e64b4c7a771fd713f1e80a953d6a479e556212631e7215b4432c79ab96c917b1e63abe844b4795504dd7371e4e11234ed4791b374b2271e3f80404f2c78c51ddf15d1e29fd4c441c788b1efd1371e1438abc6fc78348e1105d1e05e6f9c33477faca734311df02b35c50477a3f67921b1de1e2c04d34776b02d71bf1dcc889f45547715538d0ef1dbe193cca5c76db74b51f91da8b02bc4dc768629173df1d9a632fc72c764d34a50951d8534da43ac75f8592b5571d76e590499475bef33128d1d68afc8425c75867ec31291d535fa8553c753134291d31d454e99c06c74f8a68f6fd1d371bbfd8d474a39ae111f1d1aae5d41e4744eac830ad1d0ca6a3c2bc73ddcce30e71cdb57fcc38c7335228b1911cc63085c9dc72fd172918b1cb8563346ec728d9a272f31c9c5eefcc0c72558c430cf1c8e5200445c721d53c905d1c79603bc62c71ae112b0851c64945fd764717674e32bd1c568a7ac6a4713e3b311551c4899eec86c70eb24dd2351c33bd3ace4470b35c6f0d71c1ed848c20c704405c51b51c0a1512ccec700cdcdb3051bfc40f5451c6fd57cc31b71bee77ecc65c6f9dfe4d2a91be095ef486c6f668cff0d11bcbf2e4c69c6f13fced0811bb7320a47146ec15f471fd1ba969c9c7146e8a34e51df1b9ba69d43246e5348ed1111b8e113ac3146e1ca3a31a91b797a6ec1fc6dca68c12851b6bd79546846d9402ff4f71b5e1ab9c0ec6d5ce64132d1b50737848cc6d0b68bd0bb1b3c136045fc6cd52be506d1b2e900f4d446c9ed25f2b11b20f5abc8c46c6855550951b1331eccd546c3158032ed1b05801d477c6bfab43d0431af7db08c7146bc443db23f1aea5cdfc4346b8e76ff0dd1adcc4f4ca346b5838e72611acf5a4645ec6b077c312531abb3938c3ec6ad150772d71aa6c4ff43546a8071e33551a99783544b46a4abb431791a8c0a594c2c69fad0c324f1a77fbcdc5dc69c4ec5b0e11a63dc0f45b4693ea5d11851a42468cd4e468ee93951611a34f1acc78c68b9337b1491a27a195444c6883b9e902d1a1a4c02c39c684e818f6a11a0d0d6c49a4681990192e319ffcb13482467e4504702f19f26604426c6794a86b05719d7e94f414c67453a5317119cab0e7cc7c670ff0c711919bd62e8c6bc66db9fb50cd19b055b8c1c4668c76e3803199c8994ce7c663d109b17f1988a0dfc89465edfca13351974e6bc431c659f3879421195aad135064651b609520b194069ad43dc64e7d20d1671933646a42ec64b3c6290e519265f7a5104647f5c4b43d19195599448c644b44a914f190c4f6143bc6416e21f0f518ff2c8842ec63e2888710318eb9fc043b46395185950718debe8641dc632d80e713318c4eac95acc62f9e09306f18b7ee414d8462c53f8b11f18aae748c0dc62921c2d18b1897a181447c622ae1d11dd187dcb39c65c61dd744514918641cf9c54c615d74f129f18511d89da24612ac81916d18445ffdc31460f846f70b31837a327c52460c4d411527182ad015c7246091e989125181e191744f4605f22d1075180b06e243646012d4b106b17fe3ce746ec5fdf8f3311717f1837646d45faca97312717e4d323c0ac5f79e5df26517cb7ed0c7c45f147edf07117b87c28cda45eaf699b06b17a58202c59c5e7cc30b48f1798e472cb845e4a4795261178c5a7442fc5e1834571ad177fba6ac28c5de5bc9507d17731648c3345db3168f08d1766816bc7845d80ff15123175a031044d45d4f15213b3174d770bcaac5d1cfd7b1d51740eaac41145ceaa8d122b173465e6cb4c5cb864151011727df05c0d45c8682ed13f171b7482c1dc5c54eaab293170f07fbc4445c2353613bf16f621de44945bbfa8d13b716e9bed1442c5b8daf4d09516dd4870c6dc5b5c1c7905d16d0c0a64e8c5b2a4fe107d16c461eb45dc5ae05ec10f116abe6bcc0dc5a96b5f70c9169954b4cb3c5a4cc82f1af168d1e3e42745a1c097f6fb1680e035426c59eb1bb5115166e7e6bc1a459a16b1314f16623c6bc47c5970ab0731b16561132c2245927405b2751643a39ac95458f64fad221163787ffc97458ad33c711d162535924bfc587bff5d37d1618eaa0c8c4584b9f2d1d9160cd01f465c581ae1071471600ba86443457eac26523b15f4ac2349bc57ba10c10a715e881c643e45789dc610d115dc5d08441c57590e0d26d15d03b18444c5710e7a31e315be4c77c1e456e0a56d33915b23542461456b04c453e515a62166474c56506f6f1eb158e308f427c55f13eab1d315765909552455c181c527b156a472a4304559121db063155e502a41cc556176bf3a11552695a48bc55324edd0f51540a105c3cc54eaa7cb0a11534c483440454a387b51131522f712cc145474092334d15170b75c5ac5444539312f150b1f1844a45414bccf08714ff57c144f453e5ee3f2e114f394cf41d453b6a07105114e1dd8642ec536fce971e514d6079e435c5340591107714ca2e7e43d4531164e919714be862942ac52e2bc8d21114b2ddb042d4529d045358114a16813460c526dc43112b1495955bc72c523efba10d114840b05458c51f8e4bd23b147850a2437451c9e96b0fb146ca84441cc519b40e905d146110654a94516cc5990a1145550864814513e2fd334d1449bdcf41c450f863af13114329148c6d450b3510d2e7142706f248ec50851e7725d141b76cc4a7c5056d9db105140a3fd847f4501205e707d13f9269f41744fcd3b0f0ef13ed8d2ac31c4f9f468d12713e210bfc5744f7145e32c313d696b94b844f43755310d13cb3266c6844f15b10908313bfb7c4c3c44ee81c5d08513aeb089c5fc4ea44e1d24113a34f56c1044e6012b90ad1392534eca9c4e32c3033391386f7b1c3b44dee4c5d2031375db8a422c4dc12615077136ab2b84d1c4d93e1f3067135f57dac3bc4d6694bb0591353f3e3c6644d39259b1dd1348a86243e44d0c3b210ad133d61374b844cded0f52d513320d40c4ac4cb17f651851326ac03c6f44c8422451d1131b70af4ca44c5733370fb1310432d52f44c2a9a51255130505854e744be73b5708b12f4394e497c4bbac0fb13712e93435c2dc4b783b7d15112d87e1640a44b4b9bdd1b312cd6497465c4b1f816316712c2417bc3544af2f48f10f12b7302b475c4ac698c30b912a67b2f4c144a83ef2b115129b728f4f6c4a57d4b748112907f25c8a44a2bdd332d51285558dc3ec49ff32970dd127a3b5ad53449d353bb24f126f4a4f4d8449a6fbd312b12644bf256b4494f5d7b041124e673ac25449238c831f112435f3943d448f785dd1f312385e56c3b448cb8c330c512227387c73c487415ff05f121775a756644847df650b5120c8c9b4714481c6b7322f1201a312c40447dbd29f0e911f17ea0471c47b094cf33b11e6adc3601c4785125b1c311dbdbe049844759de8d3fb11cbae624894471929b315311c0e2124e8446ee080119311b60e3ec67446ad5b8517911a08b5bc874466cd91b1031195d957c3244641e24b065118b1043c3bc4616cbb10df11805da6c7e445ebd58b15b11759514408c45c0f01104d116ae81244ec4595faaf4d9116025c2c2ac456bc5c913b1155a747ca3c454136d5139114b095dc1ac45171b3b2ab11406af6405c44ec40471531135cdf2c38c44c23013129112b3bf144944497b0cb0411120af7ac644446d703f01111160e0a4e6c4443437f163110b824146444418ad751171100e12e424c43ee3c5906710f653ac442c43c42da106510ebbf5ac9c4439a0de909710e15790416443704b8f0f510d6e1a3485c434676e909310cc62274764431c7d991df10c1d758cabc42f2887f3bb10b776b4c56442c975fd39310ad2e06c284428b26592db109d79974f34424c338b0ff108dcb2140fc4222c24f0ad10839be3cefc41f9b09d07d10793e8747d441d0168d0a7106ee267c8fc41a7032b29f1064a6ff45c4417e1b5304d105a55e541c441548e9d0e7105001da48e4412b68ef0d71045b72bc62441023a17051103b6b86c08c40d8e39759d103134bbc46440b077a71bd10270be541944087581d13b101cbd6bc5bc405e55f56bd101273b8494c4035ae651ff10085c9cc2dc400cb19f0290ffe085341dc3fe3dbe11510ff3df49c6b43fbaf0df22d0fe99cf3d1843f9229f12ed0fdf774e552c3f69bac70a50fd56f16c1f43f414a971150fcb3ad643a43f18ae610710fc12d38423c3ef039b733f0fb6f61f43ec3ec7808907d0facc11bd0a43e9f2d651930fa2c371c02c3e76e4b51710f98b3c3c8cc3e4eec5d11b0f8eb3ca453c3e2696b708d0f84ab9353c43dfe7faf0870f7aa6e5c86c3dd6ac310710f70b8bdc1743daee0310cf0f61aded4a643d72fdb90cd0f57b49743f43d4af91d0b30f4db8cbca3c3d22e70f1e50f43ce3c45cc3cfb3b330730f39dd5044dc3cd386796a50f300481cf343cac637f0690f261d45c2ec3c84951b1850f175f57c7ec3c4966ab0db0f0d8b2fca643c2255cf1750f03abeb43843bfb041d1e30ef9de0446a43bd3b37508b0eeff930445c3bac19f30710ee618e2c4d43b84d7031730edc64eec3643b5df9b70950ed28daacabc3b36d8ef07d0ec8db4fc51c3b100eb925f0ebf13c3c39c3ae908c53cb0eb562b7ce6c3ac1f3451010eabac19c8343a9b40814fd0ea1ea804a543a74480b0cb0e983f2ec2a43a4da1690d10e8e9a45426c3a26f7c30250e84e1c6c35c3a007d7d0470e7b4d44468439da06051130e6cfb23419439a0957d07d0e636088441c397a2cab1670e59bc01c2a43940895324f0e4b5abe46cc391a47750590e41dc79468c38f3f18507f0e383862c3a438cddacb0f90e2ea1b2424c38a7c8972930e251ab3c83c388159273590e1ba4afc83c385b55c90590e1210e241943835718b11f0e0884274cb4380f05216c50dfef7f7c2f437e9214915b0df59602c35437c338670ff0dec1ba6c49c379d54ab1950de29886456c3777a1e92e10dd9302c4bbc3751ddb32250dcfb7d44214371969b113b0dc1ac93410c36e109f505b0db393d4c0e436bba50342b0daa38534404369657190cb0da0e32040a4367114071c70d97a7cf483c3639775913b0d89b49dc18436145a931750d807337c8c435ef209d2930d771d99c32435c9e8370b30d6dc91d417c35a4ce6703f0d6486235154357fe2010d10d5b64a7c204355a9d7f0390d5213f644b43535f9bb1970d48e361c6d4351118eb09f0d3fb44eca8c34eccb230f70d368f4640dc34c853ed1510d2d85bf461434a3eeb32150d2459e74f6c347f0d4f22d0d1b40a44464345ac4832450d1227f6c09434364f030950d08f7f3c53c3411c98f23b0cfff5aa489c33ed7f071250cf6e844501c33c98a791ef0cedd483c69c33a540631430ce4c0334cbc338116510ef0cdbbd9f49cc335cfcb30230cd2ac9246ac333897dd0790cc999b0c83c3314df310e10cc0a0fcc07c32dec0570d10cb327a5d42432ba59934370caa07f64b24329688dd1370ca12f9fc2cc3272e80b0270c9841fe414c324f3d2b0b50c8f4d16d004322b77870590c866b4849cc32080f0f2870c7d8735436c31e4144326f0c7494b8e0f431c035e51a30c6ba82f4614319cd2850db0c62c206c1c431796daf1bb0c59e5bd5b3c3155d60129b0c4c9fc6438c3120fe8109b0c43e0f4c21c30fe11f308f0c3b2355c31430db03cb05d0c325f18c3bc30b7e55d1470c2988d0c6e4309460275070c20bccfc24c30601eaf1850c13b2014364303d0dbd1fb0c0ada3f45243008a6b93cb0bfdc687409c2fe5d7110710bf51197c3a42fc2c7d116d0bec5620c4dc2fa006bf0350be3b668c0342f7d9eef08f0bdb196d41042f5a9c590ef0bd2626cc5d42f3858d51d10bc9dc4e42942f1646030c30bc1407441642ef37fed3230bb896b846d42ed133053910baffcb842a42eaedda711b0ba78590c2f42e8d18ed1310b9ef77ec1642e6ad1fd0470b96710b434c2e48ab852410b8ddc4c417c2e2643071350b854a3d444c2e03f9bd2a10b7cc4b2c3cc2de1eaa318b0b744a0d4bb42dc06e512450b6be43ac0dc2d9e9c030810b6372dc47042d7ca91503b0b5b024dc8942d5b6e0d1fd0b52a7cec0a42d39e18b3dd0b4a43adc3fc2d18143b0910b41ca93c3442cf6911d04d0b3969abc2642cd4f7471070b3118acc49c2cb3f1d50710b28ce74459c2c925d5122d0b20650ac1342c70d2a717f0b18028ac6042c4f63832150b0fa5c2c1b42c2e485f0230b07731cc1ac2c0d61451c50aff3891c2d42bec5e8b0650af6fae7c0ec2bcb511d0b10aeeae9ec47c2ba9fefd1970ae659f846142b88ea4b1510ade193cc56c2b67db1d0770ad5e37845242b46e5e31210ac572c8c02c2b057ecb0d10abd43b7c0bc2ae4655f0db0ab5040ac23c2ac3ef3519f0aacf55ec8242aa387b511b0aa4d7cb44f42a82e74b08f0a9c9cd7430c2a6215fb0b30a94844bc2bc2a4196ab0c90a8c4f29477c2a20d30119d0a84303f44142a0084df0e90a7c205341e429e016c304f0a740a39455c29c02d0915b0a6c1299c16429a008812ad0a63f1c2422c297fc79d0150a5bed704884295fdabb05f0a53f575cb6c293f7a0116d0a4bdd3a4b7c291f89350470a43ed84c2b428ffa5811310a3bf34c4cb428dfc3b30d50a33fad3453c28bff57d14f0a2c0689c74c28a02ced14f0a24193148bc2880788f30b0a1c38274464286101f108f0a1447c54654284125150ab0a0c4c35cad42821528f0fb0a047196c50c280218a31db09fc9937452427e28aa903b09f4b1db462c27c2ab1d05709ecc0d4c1d427a349ad05f09e4ec89d33c2784272f14709dd25d0c72c2764b7e707b09d53cb2c7dc274562e906109cd660943942725da2303b09c5931ac3942706890f14509bdb9d5c25426e711d32c309b5e3cac40c26c802351a709ae30a0c3d426a96e5103b09a6823e46d4268a8d650d7099ebde3428c266bc39d1cd0996ff9bc53c264cac0f0d1098f5774c234262e2adf4130983ebb8cf4c260056f706f097c440dc79425e1e94318b09749d244be425c319b306b096cfcbcc41c25a4d92d00b096562d0c6dc2586337d0af095dbbe2c0a42567d9070d109562561c1a4254975bf129094e9568c3ac252b46fb3ab09471b5b40cc250d281f40f093f8a47c58424ef17e11310938040449b424d1088d01f09306b2dc64424b2f1cf07d0928fcd4426c2494b29f02b0921725fc1dc2476e2330590919f127cd14245907310e309128e69c1ac243afaf92ed090b0f23c5dc241d622d05909039bd4c44c23ff9f3b11908fc2a75c40c23e1af530a708f4b33b437423c415431d508ed531cc1dc23a6730308108e5f0c647f42388c70909508de85f8c9ac236b051103d08d71d1dc25c234d58db1cd08cfac77c09c233041e718308c868d8421c2312e3ab04108c106dfc68422f58cf50ef08b9c800484c22d8aa3d07b08b28bd2c08422bba44510708ab2bf043ec229e31f305308a3eec243ec228162b9323089cb09e417c22645ed7021089579dc4194224757f51ed088e4505c1e4222ac3b510908871aba4164220e3dd90e5087fff98c04421f1c5110490878ce09468c21d49f1d0b908719a77407c21b821a904d086a796942fc219b7b2d10708634b62c58c217ee495313085c1594c32c216232e70e70851800544f4213794174e5084a5052cee4211b0a2114b08433599c0d420fe88c3043083c1ec5406c20e2221509708350522414c20c61a3d06d082df764420c20a99f7f05f0826e703467c208d65e5149081fdf3245b4207166690710818d18440742055712906b0811dab4540420394fa9023080ac697c04c201d6fd92210803dbabc6742001d02126107fce51f465c1fe5bce102d07f5fb97438c1fc9e6fb1a907ef0128c5541fae39690a507e82159c1441f92a4fb0ef07ddad6cc7b41f69461b0d507d6d80ec5841f4d633703d07cffddbc10c1f323d791cb07c92001c1b41f16bdbd4af07c24bdb40f41efb5fa359707bb6932c3d41edfdcb905b07b48b62479c1ec4634f16107adba31c1c41ea9755b05907a6ef85c50c1e8e291d04d07a02c42415c1e7326790830799689c40941e58253321d0792a814c2641e3cb20f02f078bd4aa42dc1e21d51f07d078511ab4b441e06df7f187077e616fc2241dec4d0b2690777a52bc0a41dd17d351d30770fefc410c1db6b1c118b076a420bc58c1d9bc6010df076394d741f41d811bd509f075ced40c2e41d667d2d2c107564bed43ac1d4bddc11ab074fa42a41f41d3159b30810749142341fc1d17038b10b07427ab1409c1cef8ce328907388fc3c1ec1cd51bff0190731fff0c1941cbaea1506f072b7214c54c1ca0b4e90e10724da0344fc1c866f2914d071e58d7c59c1c6c0c690bf0717bc29c1941c51ab45183071132e540d41c37a2ef219070aa7ffcae41c1dcb2713f070427fcd04c1c03bdcf26b06fda1fec2941be9ab2345d06f72725c7c41bcfe8bb05306f0d08642841bb64dc331506ea592e4d9c1b9c9a1310306e3fa7340f41b82c5c514906dd800844641b694cc103b06d71a1e44bc1b4fde5160506d0ca47c5241b36525104506ca7ab141341b1d140f02f06c4110441a41b037f8135106bdc150412c1aea346d1e906b76a00c5cc1ad109ed34706b1105442ec1ab79afb0bd06aabf7447141a9e3c9f1f306a46fa445b41a8524fd1b9069e201a46941a6c06270730697d94142bc1a531d9b09306919dd642041a39eefd121068b57fac0741a21228b1fd06853057c3241a08187b07d067ef34f42fc19ef45fd0990678b277457419d666f30f506728b54420c19bdb907123066c54a9c56419a514fd1b706663b5f43dc198c65570ab066002a0430c1973d77b1f90659eef8c734195b6a7f0af0653c7a6444c19430f7714f064dbe17c5e4192ac2e937706479d37c084191223313230641768cc4c418f9c61f0a7063b5e3d494418e1293903b06353a95c31c18c8c0e7093062f25bec52418b00a2b125062912ef46dc189833c302906230f30c01c18804d732b3061d171b420c18686ac10bd06171d8c474c1850797910706112006ca0c18389ee50f7060b2772c53c1820ce33357060534f7caac1808b70925105ff3833450c17f12df51cf05f950f0443c17d95f7516105f360b1c1cc17c1daf310305ed85c7454c17aa26af1e905e789e342b4179259591c105e19e834434177abdd905705dbca09453c1763705321505d5ec0f45b4174bec430a305cd1874c4cc17289fb33ad05c73d1fc86417119bdf1f505c181b142a416fa57632f505bbb588c5cc16e32c353bd05b5ef55410c16cc222704305b0178548cc16b4bf9b00f05aa543fc134169dc2791b705a48b9cc2f41686bb8d123059ebdbdc624166fc9e105705990a1b41341658b3a51c10593598dc49c16420cc106b058dadad42ec162b67dd047058801b441a41614b56308705824ee7418415fdfd09083057cb16ec20415e776ed0e305770a32c2e415d0e4af26105716a4f46ec15ba1081063056bab48c34415a3531d05305660a43431c158cf9b11ab05607c02c1dc1576c0f3095055ae35ac1bc15607f0f05f055546cb4b4c1549f837039054fbb90c2dc1533a24f205054a2053c184151d65a321b05449e21444c150738e3077053f1d2ac28c14f10cfb05b05398a11423414db2519233053404a0c59c14c54ab5081052e8e42c46414af06af04705290c7247cc14997dfd04d0523a1a1c3a41483a1eb071051e1fd1c1cc146da4f91fd0518b00fc1e41457d02919305132f3e420c14421adb1b3050dd900c704142cc70522505087449c30c1416e4f7037050306aa41641401509910d04fd9707465413eb7bb328704f83775c61413d66fe929504f2eff5479413c1242102904ed90f94d3c13ab8d730a104e840ae417413961fb312b04e2e53ec20c1380a2af01b04dd8b7bc114136b89ef02d04d843a640c4135677d501104d30d2741dc1341996502b04cdcea84704132c9c9d47304c8845fca241317f74940504c35e4dc2fc1303059105504be1c4ac13412edc62304304b8c8d3c2e412d8bc3b02d04b39919c04412c3f47f16d04ae6c11455412af97b914704a94c91c25c129ad5012f304a41ab34044128629ab24f049efb8e486c1271aa974610499deb043a4125d2f950290494befec11c1248caaf10d048fa67e45ac123449d70e9048a7db3cb041220000b0a70482e2194a0c120160070c7047dc175492411ece06d0b90478b16fc49411d8b6070ed0473b3d8c33c11c47d231c3046e9aea42ac11b052891c704698fa641f4119c3665135046482ab4394118815b94a3045f87d7c11c1173fc9b23f045a8ade48f4116078a1047045598c9c1a4114c59b31f70450932bc0d411387d59203044bac86c6241124ac4f1fd0446bcc844b411111c630950441d74041d410fda55f01d043cf417c1cc10e9d28f14d0437fbe94d4c10d5ec29085043305a1c66c10c2630703b042e2dc7412410af17a33eb042953d7426c109b904d01104247233c1c410880f9b293041f95b2c44c1074b3cf041041ac3f5c1f4106136770ad0415f1b9c0b4104dfed714f041111a042ac103abf45053040c4b0ac4cc1027a31517f0407856ec4e4101495032810402c086c0e4100171810c503fdeeef42f40fee666303703f93875c89c0fdb56a12bf03f47993c4ac0fc86a6508103efb939c9440fb57c3f0bd03eb112a44240fa2d76f07b03e66049476c0f904af921303e1bea14a4c0f7d82e328b03dd0014c2b40f6ac26d47303d85d7cc1c40f583b5f17f03d3b51ac3ac0f4586db0c903cf073e42040f32b93f07703ca5e5646c40f2071e514d03c5d29bc7ec0f0e05630f503c13e51423c0efbb29f02b03bca157415c0ee95c9d0f103b815d846840ed755050cf03b38c5f42a40ec52fbf0ff03aeffa244f40eb2d2652e303aa6d19441c0ea076072e703a5de45428c0e8e5f3f48d03a15b47d16c0e7c4e2f2ef039cd741417c0e6a636130d03985142c0840e58608b0150393e3af43d40e468eff171038f66ca44d40e3488c9151038ae2e448240e2298390a9038677a243a40e10daa50710381fa6f49cc0dfef8ad01b037d825743e40ded353d05b037919fb404c0ddb9aed0a50374b5dcc32c0dca4de710903705fdc40ec0db8c58703f036c054ac1bc0da75ec30830367af9bc2240d95ec4710d03635104cc540d8460030df035eea6641c40d7302210bf035a9b65429c0d61efb10cb035652f4c0bc0d50ccd9065035214f1cb940d3fa2ab0d7034dcc4dc77c0d2e9f4b09703497f4ec20c0d1d774713503454000c09c0d0c44190ad0340f874c1940cfb64a3011033cb425c1240cea595718303387ddd424c0cd98e532090334497a42240cc8c07703503300e56c4a40cb811fd035032be26e46dc0ca721bd0690327af0241fc0c9659f30f303238000c0d40c85d50f16d031f6681cb540c75448117b031b4eddc1d40c64d4f702903172493c2cc0c54773f013031307e045e40c43e1871cb030ee43ec1a40c335e81045030ac54840ac0c22e9f51fd0306b126c2840c1281371a5030293b946540c02571121d02fe9130c2440bf2031f22102fa860bc1c40be20cb304102f68108c69c0bd1dc1701b02f26ea6c3140bc1b5db09502ee6c5745e40bb1be4909b02ea661f404c0ba1c60d03b02e67440c7640b91c99736902e26895c1c40b81af2b1b702de783cc73c0b7222d108102da8d27c1940b62545b08702d6979fc59c0b5290a90f102d2a791c4bc0b42cd3d0c502cebe90c2240b333a9508902cadac0c9ec0b23c8f116702c701fb430c0b14293d03f02c32183c1e40b04a6df0f102bf4351cd7c0af543f104102bb64c1c2ac0ae5c34d0a102b77802c4540ad63c9f03b02b3a65f44d40ac6f27f08d02afcf21454c0ab7b82922702ac0859c1e40aa85a971a702a8290fc13c0a9928810ad02a46029431c0a89cf7d07702a08c5c423c0a7aa77d08f029cceb1c3340a6ba8a7053029903a0457c0a5ca74113b0295426cc6240a4da44711702918917c8ac0a3eb07717b028ddb444b7c0a30197707b028a2936ca340a214c5307d02867374c0cc0a126ce71bb0282bffcc20c0a039723063027f0aad43bc09f4e4511cb027b6731c7f409e656c703b0277bfcf427c09d7bdb318b02741d14c3e409c93f31185027083a043ec09baca1b047026ce846c35409ac5ac90c702694bbf40a4099dec5f1990265aa3141d4098f5bcd0510262142d4d1c0981111b331025e8021cbd40972d7ff06f025af1f649140964954902902575d8c47f4095644691310253ce22433c0948494508b02504f8dc20c093a47a117b024cd28b4234092c49cd155024951cdc24c091e54490450245d57947dc091068c705302426233424c0902b5a9255023ef689405c08f4e665053023b7993c7a408e6f3c305f0237fde942bc08d92105129023493e5c59c08cb63491d902312619423c08bddd3705f022db8efcd1408b0249905d022a5e43c5b408a2a8b906b0226ffa0c19c089514e30dd02239cdfc56c088794892a102203a054454087a2b33035021cdc90c52c086cb92b04502198488c0cc085f6087101021629dc41040851ff9f18f0212ded94ffc0844e2a7165020f9704c45c0837caf90c7020c43074924082a7e4d08f0208f4b9ca64081d4f8d09b0205b19641540810354519102026f0546dc08033c5112901ff3a7c42c407f6512704501fbf3a9c23c07e96dbd1fb01f8ba21467407dc53610b701f57786c95c07cf77f10b301f24b01c0dc07c2acaf04f01ef1145c80c07b5fb070e901ebdd07c0d407a923992ad01e8b376c254079c90f901501e5939145e4078ff6f55d301e2699d46f40783589106d01df45a8c1240776ba1b1db01dc1fd7cb9c076a43ad1bb01d90084c1fc075deacd0a701d5f729c4740751a98314f01d2db1d47dc07454f8913501cfcd0150540739132715301ccbb4dc474072cde8520701c9b960428c0720c0cb06301c6b26a413c0714920915b01c39e26c0cc070871d110d01c09d27c94406fc8daf00d01bd9c515a3406f0541f04d01ba9513440c06e456e702301b79783c07406d884e322f01b4a392445c06cca60302d01b1aa49c08c06c0cd6d36501aeb40c480406b4fd8105101abc021c60c06a92a930ad01a8cae248f4069d2b4d19101a5d480c914069178ff10701a2f31a47240686003f02d01a01856c224067a922713d019d2de342cc066f0755263019a48dbc31406637d510b10197712f40ec065803570ef019497e446a4064cb1272330191bf7a411c06410c5d2b1018ee151c5240635e033053018c10b041a4062a83b308f01893cc4cbe4061f7cc301101867c0b41b4061484c93370183b864c1ec06095a0d1550180ed50c40405fe3b37081017e285fc1d405f301e5141017b5eddc1f405e809e303b0178a485414405dd1b7b12d0175e62542fc05d20bb7089017327aa402405c72b4b12501706bfe423c05bc5e4d031016db3d3ca1c05b163ff057016b01f6c1ac05a6b76d03b0168517f40c4059be74317f0165aa6b4884059150f31b90162f9a3c91c0586ad290a30160561f4854057c2633031015db1a0c22405719d3b1ef015b138144340567117508901587d9cc164055ccee50f10155e748c0d4055259c50a70153491442fc0547f23b1fd0150b39444c4053dabdd1a1014e20b8cd140533686f1b5014b92cdc3fc05291a8b065014902fac13c051ed7f705f01467c0347340514e53510d0143f9a8cc54050ad6811a70141701d413c0500e85f13b013efbf4420c04f6faf907f013c82ccc80c04ed0da70af013a07ecc5ec04e31727099013786dbc09404d918511c301350fee4b8c04cf64b171101329ddbc57404c5bba92b701303465c32404bbe1bf15b012dbf02c1f404b23255047012b5717423c04a8808b3030128f2a8c034049ee7d110101268435c24c049538e308101241ef0c33c048bc1d905f0121c179408c0482658d029011f74c4c31404791de5087011d197d407c046fb58d175011abc1742e404663d87389011865c144cc045ceb6702101160d21461404537a812ab0113b8284384044a4009061011167a6c1fc04411cbb17b010f289fc27c04380c37141010ce136c42c042ee951161010a8e874b9c0425bac904d0108524d434c041cd1010e50106120c411c0413f43103d0103e0a1c4cc040b16f103501019e44414c0402129509f00ff61aa420c03f926930b100fd3423c2ec03f06fef1a100fb0ad6c61403e7ae3116100f8d4fc408c03defba702f00f6a83a410c03d653d109b00f483ecc1f403cdbd9f00b00f253d8c19403c50ea512500f03179c13403bca53912500ee1476c56c03b4160901700ebffa5ca9403abb8d302900e9d709c1b403a3368506d00e7cb62417c039b0f1708300e5b78743fc0392b3e102b00e3a3ac44ac038a5c9901b00e184acc1bc0381f24d0df00df6e8fc2a40379847304300dd539042e403714e3b02f00db528d404403693f8f06700d951eec19403613c6107300d758e841dc03591e5906500d549a4440c0351224f08900d34e2444340349221b04100d14d13c17c0341391b0b900cf523dc27c03395b1b03500cd5b8fc08c03318cb504500cb721dc6e40329e08116500c9823b41f403223c5520900c790f6c1c4031a773103b00c5aac046ac0312cdaf01f00c3c34640fc030b490700900c1dbf9c36403039b5d0bd00bff4a6c32402fbff6f08f00be14ebc7b402f496c502900bc367a40a402ed209714f00ba5834c86c02e59d0f04700b87b3943b402de3b6f09500b6a15c420c02d6ba590a700b4c5aac12c02cf668922700b2f5b0c55c02c841a706f00b13376c04402c127eb1c700af6285c34c02ba048916100ad9a4246a402b2d27900b00abcb9b441402abb60902d00aa0dc7c67402a4bd0905900a84aca4074029db23120500a68ed7437c0296d2e706d00a4d086c09c028fd13709900a3137ac97c0288e6870dd00a1621cc1f402822e49119009fa96642d4027b42c9041009df95ac80402748b652a7009c47a146e4026dca510d1009a99d741440267195701d0098f458432c02606545259009745cac05c0259c63f0670095a131c18c0253459915d0093fdb140ec024cc7ed09b00925e4545240246326f0b90090bbc644d4023fa8a1019008f1d5ec03c02392fc313f008d841dc12c02330149157008bf349c80c022c99cf183008a604e427402264a7d1790088c70741d4022001e907700873823c2040219b87b03b0085acd742f40213aa530b5008425e447bc020d8a490db00829d1dc30402076395215008113f04144020147e9045007f9362456c01fb43cf045007e0e20c11401f547dd12d007c96b7404c01ef705b125007b2542c18c01e9a7e91a30079a4be46bc01e3977305900782d83c39c01ddceb30270076bd44479c01d811ef0bb00754d1a452401d254031490073e036468c01cc9ac303b00727792c2c401c7208109f0071133f41ac01c17ac3229006fac094f1c01bbf21f00d006e4c0742ac01b65ce30f1006ceb88c37c01b0f1cd0f9006b84ddce6c01ab6ba929d006a2c7b40d401a5ef6104f0068cc29405c01a080df0e7006777124264019b1c6300500661fa141240195e0d50390064d1b2c56c0190a29318700637d1a4044018b66ef4d1006231b2c33c01863f8503d0060e6d2c4dc0180fc7303f005f98f3c47c017bc741105005e50c341140176b8d3233005d08c6c31c017199e305b005bc3eec7f4016caa1d05d005a8ba440cc0167b417251005950ea46140162c3411b1005816e7daf4015defaf0410056e036428c01592cf90610055add1c3f40154459109b005474ef428c014f77eb02d00534586c054014ac5d722500521a844bbc014613c51370050eb8741a401415d9d0e3004fc094c2cc013cbcdf1af004e9a5d4314013818af011004d727940a4013389df04f004c5007420c012f0d91093004b38bcc0fc012a9f750d1004a1a8bc1c4012617f50f90048f68447440121b72d0650047da564194011d39890930046c5ba47ac0118fd270530045b591c2740114c2632930044a80d44940110857f03b00439719462c010c4c390790042892c424c01081c6f109004185a642440104020114500407f5c443c00fff551035003f7a2cc1ec00fbe05707b003e74d1481c00f7ba3f095003d6e1b45ec00f3b2f111f003c6cdb41ac00efc3e3021003b769c4cbc00ebeea51ad003a7e7ec0ec00e8063102b00397e83c63400e41aed2ff00388be8c03c00e03a4f08f00379224417c00dc67ef1050036a10bc1bc00d8b30b04d0035b57dc0ec00d4f5911290034c8c1c19400d146d90d70033ddf8421c00cda7b51030032f383461400ca150d0cb0032133f459c00c67c0911100312b11c2cc00c2e7810fb003049b2c15400bf784b023002f6d90431400bbfced065002e9050424c00b894ef1e5002db90e468c00b539a5053002ce139c0a400b1d6c90bd002c0fa0456c00ae989b183002b3cb6419c00ab3185229002a6512c13400a7f7b30c5002999c8c3ec00a4bd0b03f0028cbc3407400a1a56b0330028026c4134009e76fd04900273a43c074009b5fd91e500267628c244009852890bd0025b187c19c009540ef07f0024ee5444fc009233a50bf00242c2341dc008f2baf1cd00236ac4c9d4008c368f01b0022b1ec44ac00894f9d0330021f955c41400866fe30b900214393c9840083a6790590020908f40ec0080e9931e3001fdf83c58c007e1a270b9001f2da44314007b525d185001e7bf045840078982f07b001dce90c32c0075e8810b3001d27b9456400734fe3187001c8053c4840070aa0513b001bd91bc44c006e25bf2bb001b3886c5c4006b961d07d001a971b40c40069281f1530019fcb040740066aaf503500195c0f433400643a030f10018bd7940c40061cb11177001825534164005f7e7b02f00179118428c005d1edd0290016fea0c164005ad32b04d00166ce1432c00587ccf0c10015d5aac2e400564a1f11100154a8cc0ec00540f170b30014bce044dc0051e51b1bd00142e5e4484004fb4f70530013a6b3411c004d8bcb06f0013208a44e4004b7a5720700129eb547240049728b0d100121a74432c00476bcd0ad00119d0ac13400457ac508500112262caec004393090290010a50dc41c0041a9cd0a700102df2420c003fbdc7037000fb11f417c003dd3830a5000f39e442fc003bfdf703d000ec6d74574003a2dd3095000e554c42540038777f1eb000de46c40940036b2d9017000d755ac1ec0034f885097000d08f5c0dc003358430c1000ca0fc40ac0031a9330d1000c33c5c1f400300d430b3000bcfaf42f4002e77850cf000b6cf5c2cc002ce7bd0df000b0803476c002b609d0bb000aa90840e40029e30f08f000a49b3491c0028661910f0009eb8a414c0026f9e10630009926d41dc002590b10cb00093a564134002436cb0cf0008e348c0cc0022e01303500088c4a41cc002186f90dd00083774c14c002037470c50007e346c16c001ef2f9059000796ec432c001dbced037000746dbc1dc001c83170350006fac3c084001b5c710590006b1514144001a30cb0c90006681dc0cc0019141302b0006212241940017fe430830005dd7442440016eacd053000598d5c2840015dea303f0005565642bc0014da8507d0005155ac2fc0013de0d03d0004d7e243140012e43700500049bb4414c0011fbbd0ab00046312c764001115f905f00042950c41c00102fa10230003f115c064000f5b1f0470003bc3d4284000e8483011000386bcc514000dbaf7017000355e1417c000cf1c109b00032440428c000c2d230ef0002f485c0bc000b749d1190002c6284204000ac2eb0f500029c45c56c000a1abb0410002719b414c0009721305900024925c0cc0008d6bb1bb000221d040ec0008392f0950001fa4bc15c0007a5ed0470001d782c4dc000719b90590001b4bd41ac000692c510f0001936640dc00060e570c5000174c44204000595cf05f000156bcc21400051c7d03b00013a14c3a40004af4b01700011e3ac26c000441c506b000103ea45b40003ddef0650000ec4f40ac000380ab0390000d545437c0003248f0b30000bed241e40002d2c304f0000aa66c184000284db077000097fac24c000239ef0a50000859b44740001f6ab06b00007567c07c0001b5e105f0000658dc0a400017b0f02b00005816c11c000146a103500004b3dc0a4000113dd06100003f5540740000e819019000034fac10c0000bff300b00002b9340e400009c9d0af000022f6409400007e0505500001ba4c134000060cd01d00001537c2040000496306f00000fc3403c0000357d01100000ba14134000025bd02f000007d2c01c000018d104d000004d3c07c00000f4700b000002d440440000080f00d0000016640a40000036d0250000007f408c000000f101900000014c0340000001100100000000c00400000001
private def counts : ℕ := 0x7bf65e03dfb2f01d330580e9982b06ad77a8356bbcc168fdce0b47ee7059986082ccc30415b43c80ada1e203f6b0701fb58340f32318079918a037e85101bf42840dc17ec06e0bf6036d15201b68a840d44a8406a2542032a18101950c040c98712064c3890325a880192d4340c15754060aba902f84de017c26f00bc756a05e3ab502d6f53816b7a9c0b336040599b0102cabf101655f880b1bf28058df9202b8083815c041c0ad7df4056bef902b58c7015ac6380ab3a540559d2a02a5f7f0152fbf40a8fcac0547e56029e4b2014f258c0a628e40531472028dd558146eaac0a0641e050320e027e6e7013f373809e9ff804f4ffc0275d29013ae93409d429204ea1460274a7c813a53e009d10a604e8853026a2710135138809a717a04d38bc02696368134b1b0098ce2604c67120260edc813076e4097770a04bbb84025b922812dc91409621e804b10f20257c2a012be14c095a79e04ad3cd02551b2812a8d94095167e04a8b3e0253f870129fc38094e61004a7307024eb35012759a0091fb5a048fdac0243c9f0121e4f8090341e0481a0e02401110120088408fbd10047de880235bf4811adfa008d28f204694780233e938119f49c08ccb00046657f0232ce70119673808c84e20464271022e0c88117064408b3dd80459eeb022497581124ba808741d0043a0e802185ed810c2f68085e9c2042f4e102152d9010a96c8084d8ec0426c750212ab7810955b808439380421c9c02108b081084580083f5f2041faf8020ec630107631408341a0041a0d0020b4500105a27808277280413b940207099810384cc081964c040cb240203e830101f418080b6f20405b780200c3d010061dc07f7f5403fbfa701fb37700fd9bb407e600803f300401f81ee80fc0f7007ddbb203eedd801f667e00fb33f007d40f403ea07a01f2f6900f97b4007c0d1e03e068f01ee25c80f712dc07b5e2803daf1401ecc8500f6642407a593003d2c9701e7b0e00f3d870079aac603cd56301e5fd180f2fe8c078fd4a03c7ea401e296700f14b380787a7403c3d3601e194080f0c9fc077fa0403bfd0201dee6180ef730c077a3d603bd1eb01dc8f780ee47bc0770e3c03b871e01da90480ed48240764eb603b275a01d83d680ec1eb0075f9c203afce001d63eb00eb1f58074d02a03a681501d2eaf00e97568074120a03a090501cff3a00e7f9cc073d2aa039e95401cea2700e75138073543c039aa1d01cc50b80e6285c072e9aa03974d501ca57380e52b9807280da039406c01c5c4880e2e2400715c70038ae3701c2db680e16db0070a1e803850f401c1e5080e0f28006fe8f4037f47a01bf4f680dfa7b006f0610037830801ba28880dd144006e60d8037306b01b932a00dc994806e23de03711ee01b747200dba38c06d0448036822301b3c0e80d9e07406cc76e03663b601b2cea80d9675406c4dae03626d501aeaee00d7577006b97dc035cbed01ae0ed00d7076806b6f88035b7c301ab36600d59b2c06ab9c00355ce001a867680d433b4069f16e034f8b601a687680d343b406979ce034bce601a456b00d22b54068b230034591701a279e80d13cf40683b1c0341d8e01a09bb00d04dd8067ffec033fff6019f13280cf8994067b0a8033d852019d82400cec11c06739240339c92019c96d80ce4b6c066febc0337f5e019b5c500cdae28066c36003361ae019abfd00cd5fe806661000333080019936700cc9b38065ff58032ffaa019678e00cb3c700653cf80329e7c0194a4e80ca526c064ee26032771201931ad80c98d6c0649f980324fca0190f9400c87c9806417660320bb3019010180c8080c063f080031f840018e8eb00c747540636996031b4cb018d59300c6ac94062e22a0317115018a56500c52b24062487a031243c018887e80c443f4061e886030f44201866e680c33730060dd3e0306e9f0182d9a00c16cd00606a52030352901815c780c0ae3c06044c403022610180c7200c063900601f040300f81017f95b80bfcadc05fad5002fd6a6017e1e500bf0f2805f618602fb0c3017cf0900be784805f164402f8b22017bc4100bde20805ecb6402f65b1017a4be00bd25f005e7fee02f3ff701791db00bc8ed805dd69a02eeb4b017506a00ba835005d1c1602e8e0a017426900ba134805cbe7602e5f3a017184300b8c21405c3c1202e1e0901705cb80b82e5c05bdf7402defba016f35400b79aa005ba81c02dd40e016e0b200b7058c05b4b6002da5b0016c4f680b627b405aef4602d77a3016b28d00b5946805a6ea402d3752016970000b4b7fc05a49dc02d24ee0168dc100b46e0405a007802d003c016603900b301c40595c9c02cae4d0163bf480b1dfa4058dd7802c6ebb0162e5500b172a8058702c02c3816016179480b0bc9c05839b802c1cdc01609e880b04f4405797b202bcbd9015e15980af0ac40574fcc02ba7e5015caec80ae5760057198002b8cc0015bd7600adebac056d1ba02b68dd015afee80ad7f740569b9c02b4dce015a27780ad13bc0561e0202b0f01015830f00ac1878055fa2e02afd170157a1700abd0b8055a19602ad0cb0155b0300aad81805548be02aa45f0154db380aa6d98055253402a9299015405980aa02c8054efe002a77f001537a180a9bd0c054cd3402a669a0152a6e00a95370054981a02a4c0d015219080a90c84054747402a3a3a01518be00a8c5f0054403e02a201f0150ba680a85d34053f966029fcb2014eca180a76508053a082029d041014daf300a6d7980532674029933a014c54f80a62a74052f1ec02978f6014b82780a5c134052cf260296793014ab0e80a558740529aee0294d77014a26380a51318052661c029330d01490c280a48610052201a029100d01483a080a41d00051c970028e4b80146e1900a370c8051a714028d38a014610b00a3085405172aa028b954014586980a2c34c0515022028a8100144fba80a27dd40511c440288e2201442e400a21720050fa2a0287d150143a3080a1d184050c6c802863640142d6780a16b3c050935e02849ae0141c4b80a0e25c0504ede028276e0140f4700a07a340502b8202815c1014025980a012cc04ff832027fc19013e445009f222404f6f00027b780013d770809ebb8004f4c52027a629013caae809e557004f1a000278cfe013c23e809e11f004ef7de0277bee013b9ca809dce4804e92c20274961013a061009d030804e70a6027385301397dd809cbee804e4e6602727330138f5e809c7af404e2c7a027163c01386db809c36dc04dfaba026fd5d0136580009b2bfc04d8526026c2920135d04809ae82404d418c026a0c50134c36009a61ac04d0f8a02687c40133fb28099fd8c04cdd100266e8801333280099994004cbbc80265de30131a028098d01404c574a0262ba501311b300988d9004c36180261b0b013098080984c0404c04c80260262012f8e88097c74404bd346025e9a3012f0a28097851004ba190025d0c7012e4330097219804b4e2c025a716012cf7e00967bf004b2d8402596c2012c75480963a9c04b0ca40258652012bf0c8095f86404aebda02575ec012b29d009594e404aba3e0255d1f012aa79009553c404a898402544c10129e2c0094f15c04a684a025342501296038094b01c04a47ca02523e5012899a00944cd0049f57c024fabc01275110093a884049c3b0024e1d801264b18093258c0498262024c1310125c878092e43c049513a024a89d0124c17809260bc049104e02488270123ff48091ff98048ef9e02477ce0122f9480917ca40488d7c02446be0121f3f0090f9f80485c840242e4101213138090989c0481b3e0240d9f011fea4808ff520047da52023ed29011ea8c008f546004799f2023ccf8011e28b008f145004779ce023bce7011da7d008ed3e80475a0a023ad05011d270008e938004729b002394d7011c659808e32cc0470940023849f011be61808df30c046e9200237490011b64a008db2500469a000234d00011a269008d134804679ec0233cf40118a8a008c54500461a580230d2b01182a6808c1534045fab0022fd5701176d2808bb694045cb20022e5900116ebe008b75f0045ab34022d59a01162fc008b17dc0456c58022b62b01152fd808a97ec0452c72022963801137690089bb44044ce0c02267060112bad80895d6c0447ff80223ffc0111c0a8088e05404460e2022307001114418088a20c044417802220bc011048200882410044027a022013d010fcba0087e5d0043e2a6021f153010f4cb0087a658043c372021e1b8010ecef80876778043a40e021d206010e51a808728d0043760c021bb06010d9a78086cd3404356dc021ab6e010d1d300868e9404337680219bb3010c61200863090042d9a80216cd4010a701008538080428c7802146390109b728084db940425e6a0212f3301093bf00849df40423fee0211ff60108c250084612804220ec021107601084618084230c04201ca02100e50107c9d8083e4ec041e33c020f19d010750e0083a870041c4fa020e27c0106d6500836b280418754020c3aa0105df48082efa00416850020b428010565a8082b2d40413aaa0209d540103f680081fb40040ee6c020773601037ba0081bdd0040d00c02068060102c6600816330040a2d4020516901024ff008127f804084ba020425d0101d6a0080eb500406696020334a01015ce0080ae70040295a02014ab01006ad008035680400b8202005c000fff15807ff8ac03fecec01ff67500ff794007fbc9c03fbff201fdff800fe875007f43a403f74d801fba6c00fd97a807ecbd003f485e01fa42f00fce57007e72b003f2a6a01f953500fc6d6007e36b003f0c7a01f863c00fbf54007dfaa003eeeb401f775a00fb7ed007dbf6803ed0a401f685000f9a04007cd02003e59ca01f2ce500f92b5807c95a403e3c0a01f1e0500f8b44807c5a2403e1dea01f0ef300f83b8007c1dbc03e001a01f000d00f7149807b8a4803da7b401ed3d900f6640007b320003d8a2e01ec51700f5ec8007af64003d6cac01eb65500f5788007abc3c03d4f7801ea7bc00f4539007a29c803d069001e834700f3e040079f02003ce93401e749a00f2b8100795c0803c9f0801e4f8300f24300079217c03c826a01e413500f1ce70078e73803c560001e2b0000f11e580788f2403c38a401e1c5200f0a7c007853e003c0ce401e067000eff840077fc2003befa001df7d000ef4888077a44403bc3d601de1eb00eed6100776b0803ba6b601dd35a00ee27b007713d403b7b8201dbdc100edb5d0076dae403b5edc01daf6e00ed07b807683dc03b334201d99a100ec94700764a3803b164c01d8b2400ebe700075f37803aeb7801d75bc00eb7430075ba1403acea601d675300eacb5007565a803aa45e01d522f00ea56380752b1403a874a01d43a400e9e340074f19c03a6a9c01d354e00e937780749bbc03a3fd201d1fe600e8c6b8074635c03a23a801d11d400e854600742a24039f8b201cfc5500e76ed8073b768039cd6801ce6b400e6fcf80737e7c039946a01cca3500e572e0072b9700393fd801c9fec00e4c77007263b803923b801c91da00e456d00722b68038eb4001c759f00e37370071b9b4038ceb201c675900e30298071814c038b28201c594000e259300712c980387a4601c3d2300e1b1e8070d8f00385e9401c2f4800e141b0070a0d4038425c01c212e00e0d1f807068f8038189601c0c4b00e028d00701460037fc3401bfe1a00df7e0806fbf04037c42201be21100ded80806f6c00037a83e01bd41f00de670806f33840378bb601bc5da00ddf7a806efbd4037704801bb82300dd885806ec42c037544e01baa2700dce36006e71b00372aac01b955600dc3af806e1d7c03700c801b806400dbca7006de534036e49c01b724e00db5be006dadf0036c90801b648400daec5006d7628036ad3c01b569e00da46d006d236803683ea01b41f500d9d95006ceca403668b001b345800d96a2806cb5100364d0e01b268700d8fd4806c7ea403623c401b11e200d8592006c2c9003608a201b045100d7eb4006bf5a0035ed3001af69800d77d8806bbec4035d18601ae8c200d70eb806b875c035b5b001adad700d6a07806b503c0359aa001acd5000d6334806b19a40357f5401abfaa00d5c6e006ae37003563de01ab1ef00d5581806aac0c035485a01aa42c00d4ec4806a76240351faa01a8fd500d446f006a237803503c401a81e200d3a268069d12c034db8001a6dc000d336f80699b7c034bfd801a5fec00d2c8700696434034977c01a4bbe00d2282806914100347cee01a3e7600d18848068c42403439dc01a1ced00d079e80683cf4034111801a088b00d00f5806807ac033f63c019fb1c00cfa460067d230033dbac019edd500cf39d00679ce8033c0f8019e07c00cecf10067677c033a64a019d32300ce62e006731640338b14019c58a00cdf6b0066fb58033634a019b1a500cd228006691400333b3e0199d9f00ccb8080665bf803320c8019906200cc4e78066273c033069e019834f00cbe560065f2b0032de760196f3b00cb45a0065a2c8032b63a0195b1c00caa3c006551e00328e04019470000ca02b0065015803265da01932ec00c92cd00649660032235201911a900c859a00642cd003209c801904e400c7f2c8063f960031efa6018f7d300c78938063c49c031d4e0018ea6f00c71f380638f98031ba7c018dd3e00c6b5b80635ad8031a00e018d00700c64be806325f40318614018c30a00c5ad48062d6a00315e4c018af2600c544a8062a24c03129d001894e800c4737806239bc0311048018882100c40b8806205c4030f5c00187ae000c3a3a0061d1cc030dc360186e1b00c3097806184bc030a898018544b00c23d000611e800308240018412000c16e40060b72003041f001820f800c0d5780606abc03028a8018145200c06f7006037b80300f4201807a100c00a08060050402ff57e017fabe00bfa2b005fd15402fdb96017edcb00bf3ab805f9d5802fc1bc017e0dd00bea0a005f505002f9b72017cdb900be394805f1ca402f81cc017c0e600bdd47805eea3802f6862017b43100bd6f5805eb7ac02f4f02017a78100bca40005e520002f1c0c0178e0500bc0bc005e05e002ee96a01774b400bb738005db9bc02ed03e017681f00bb0ee005d876802eb6ec0175b7400baa96005d54ac02e9e040174f0100ba43c005d21e002e8456017422b00b9df6005cefb002e6b3a017359d00b97b3005cbd9802e5224017291100b9181005c8c0802e399c0171ccd00b8b40005c5a0002e20ba017105c00b84ff805c27fc02e0738017039c00b7ea2005bf51002dede4016f6f200b784e805bc27002dd4e2016ea7100b721d005b90e802dbbec016ddf600b6be7805b5f3802da314016d18a00b5f69005afb4402d7120016b89000b5930805ac98402d5804016ac0200b52ee805a977402d3f5e0169fae00b4cb3805a659c02d26ae016935600b46a5805a352c02d01e601680f300b3a5d8059d2ec02cdd0c0166e8600b31108059888402cb8380165c1a00b2b140059589802ca018016500c00b24ed8059276402c879c01643ce00b1bbd0058dde802c6280016314000b159e0058acec02c4a1a016250d00b0f8280587c1002c255601612ab00b06408058320002c0cf2016067900b00300058018002be83c015f41d00af70f8057b87802bcfba015e7dc00af0dd805786e802bb768015dbb400aeac68057563402b9ebc015cf5e00ae4a08057250402b8676015c33b00ade8d8056f46c02b6dce015b6e600ad8720056c39002b55dc015aaed00ad2880056944002b3dec0159ef600acc6a0056635002b1a1c0158d0e00ac38380561c1802b01c201580e100abd780055ebb802ae99e01574cf00ab7740055bb9c02ab9700155cb800aab7700555bb802a8a16015450b00a9f8d0054fc6402a722a015391500a99748054cb9c02a59b40152cda00a939000549c8002a4252015212900a8d9e00546cec02a2aaa015155400a84cd8054266c02a075601503ab00a7ed48053f6a4029e3c8014f1e400a76058053b02c029cc54014e62900a7017805380bc029b470014da3800a6a1e805350f40299c7e014ce3f00a642d0053216802984ee014c27500a5e308052f1840296cea014b67500a554c0052aa60029493e014a49f00a4f5e80527af0029318401498c200a497700524bb802919c40148ce200a438e00521c7002902b2014815900a3dca8051ee50028e01a014700d00a35170051a8b4028c8c0014645f00a2f4800517a40028b14201458a000a2684805134240288e48014472300a20a70051053802876e00143b7000a1ae98050d7480285ffe0142ffe00a15378050a9bc0284904014248200a0f4a80507a5402831b001418d500a098800504c380280efa014077d009fdfd804fefec027ec84013f642009f847804fc238027d5a4013ead1009f279004f93c8027be6c013df36009e9d9004f4ec80279bce013cde6009e12c804f09640277914013bc8a009db5c804edae00276216013b10b009d5a3804ead1c0274b5a013a5ac009d004804e802402734980139a4c009ca44804e52240271da40138ed2009c48d804e246802706fe013837f009bc11804de088026e4da013726c009b65d004db2e8026c2fe013617f009add7804d6eb8026ac1a013560d009a833004d419802689fa01344fd0099f9d004cfce8026735201339a90099a0d004cd0680265cd20132e68009946c004ca360026466e01323370098ec0804c76040262fb801317dc0098938004c49b802619d20130ce900983a9004c1d44026039401301ca0097df9004befc0025ec6e012f637009784b804bc25c025d5e2012eaf100972a8004b9540025bf78012dfbc0096d1f004b68f4025a988012d4c30096797804b3cbc0258870012c4370095f53804afa980257282012b94100959e6804acf3002550b6012a85b009517a004a8bcc0253b020129d810094c05004a602802525140129289009466e004a33700250e8a012874500940f8004a07c0024f8a80127c5400938ab8049c558024d7dc0126bee009334900499a48024c220012610f0092dd480496e9c024ac0e012560700928248049412002495900124ac70092288804914440247f620123faf0091d158048e8a80246936012349b009179f8048bcfc0243d840121ec00090ca58048652c024274c01213a50090716804838b4024119c01208ce009019080480c84023fb98011fdcc008f6b90047b5c8023cfde011e7ee008f13f004789f8023b9e2011dcee008ebcb80475e5c023a494011d24a008e67f804733f802384b4011c25a008de658046f3280236f20011b790008d91a0046c8cc02359f0011acf6008d3c580469e2c0234480011a23f008cbc680465e300232438011921a008c65d004632e80230f1c011878d008c10c00460860022ee820117741008b6488045b244022ce200116710008b0ea00458750022b9060115c82008ab9f00455cf8022a3b801151dc008a64a804532500228e8e0114746008a0ea0045075002278e60113c730089b9d0044dce8022638e01131c7008964d0044b2680224ec4011276200891028044881402239460111ca30088ba600445d2c02223e601111f3008864b004432580220ea801107540088116004408ac021fa36010fd1a0087bdf8043defc021e530010f29800876c28043b614021d00e010e806008716e80438b74021bb6c010ddb60086c34004361a0021a614010d30800866e28043371402190c2010c861008618100430c080217b7c010bdbe0085c510042e2880216704010b38100857410042ba08021528c010a9450085200004290000213dc20109ee10084cd38042669c0212908010948200847ac00423d6002114620108a31008427d004213e4020ffd20107fe70083d778041ebb8020e14601070a300835ac8041ad60020c24001061200082e0280417014020adc801056e400828f38041479c02099700104cb700823c080411e040208474010423a0081e8f8040f47c020703e010381e00819898040cc4c0205c520102e2900814748040a3a4020476a01023b50080f5e00407af0020332001019900080a45004052280201f6e0100fb7008054180402a0c0200aa2010055100800340040019801ff6d000ffb68007fb30003fd98001fe28000ff140007f612803fb09401fce3400fe719007f10b803f885801fba2600fdd13007ec14803f60a401fa60e00fd307007e6f5803f37ac01f91cc00fc8e6007e1df003f0ef801f7d8800fbec4007dccd003ee66401f696200fb4b1007d7c9803ebe4c01f550800faa81007d2be003e95f001f40e000fa070007cdab003e6d5801f2cc000f9660007c8b2003e459001f18a600f8c53007c3a5803e1d2801f045a00f822d007be85803df42c01ef00e00f7807007b995803dccac01edca200f6e51007b4b6803da5b001ec8d800f646c007afba803d7dd401eb4e000f5a70007aac9003d564801ea0fc00f507d007a5c5803d2e2c01e8d5400f46aa007a0f2003d079001e79fa00f3cfd0079983003ccc1801e5c6400f2e320079493803ca49c01e48dc00f246e0078fc8003c7e3c01e352000f1a8f0078ad5003c56a401e214400f10a200785e7003c2f3801e0d7200f06b900780ec803c075801df9c400efce10077c06803be03401de62a00ef31500774bd803ba5ec01dc8ba00ee45d0076fcf803b7e7801db58800edac40076afb803b57dc01da23600ed11b0076627003b313801d8ed200ec7680076133803b099c01d7b0400ebd810075c56803ae2b401d680600eb40300757a1003abd0801d54da00eaa6d00752c7003a963801d41ca00ea0e50074e06803a703401d2eac00e97560074938803a49c401d1b1400e8d8a007446a803a235001d083400e84190073fa00039fd0001cf49c00e7a4e0073abc8039d5e001ce16e00e70b700735e18039af0c01cce0400e6702007311d803988ec01cbada00e5d6d0072c468039623401ca80e00e5407007279b80393cdc01c951e00e4a8f007209d003904e801c78e800e3c740071bec8038df6401c663000e331800717450038ba2801c4a0c00e250600710338038819401c372c00e1b960070b8080385c0401c248000e124000706c40038362001c11f600e08fb00702230038111801bff3000dff98006fd5c8037eae001bebf400df5fa006f8ba0037c5d001bd9ea00decf4006f4158037a0ac01bc74800de3a4006ef6480377b2401bb45e00dda2c006eab9803755c801ba1ae00dd0d6006e616003730ac01b8f0600dc783006e15300370a9801b7c6000dbe30006dcc10036e60801b69e200db4f1006d81b0036c0d801b577400dabba006d37580369ba801b3b2200d9d91006cc6e8036637401b1ef400d8f7a006c57200362b9001b0c8e00d8647006c0e00036070001afa2600d7d13006bc3c0035e1dc01ae7bc00d73dd006b7a98035bd4801acc1e00d660f006b0b20035859001ab99400d5cca006ac1a803560d001aa74800d53a4006a77d80353bec01a950200d4a81006a2e38035171c01a822e00d41170069e340034f1a001a6ff200d37f800699c68034ce3401a5db800d2edc00695240034a92001a4b9e00d25cf00690a48034852401a394e00d1ca70068c138034609c01a279600d13ca006879880343cc001a155400d0aaa0068318003418c001a03a000d01ce0067e9e8033f4f4019f16400cf8b20067a200033d100019df6c00cefb600675ae8033ad70019cdb200ce6d9006711d803388e8019bbd200cdde90066ccd80336668019aa2800cd514006685c003342e0019987800ccc3c00663de80331ef4019867400cc33a0065f628032fb1401974bc00cba5d0065ae98032d74c019630600cb18300656850032b428019515200ca8a90065217803290bc019401400ca00a0064dac00326d60019250200c928100646f9003237c8019131e00c898d006428880321440019019400c80ca0063e400031f200018f04a00c782500639ea8031cf50018def600c6f7b00635710031ab88018cce600c6672006310680318834018bb4a00c5da50062cb300316598018aa0a00c550500628520031428c01898a000c4c4e00623ff80311ff8018874600c43a20061f960030fcb001875ce00c3ae70061b3b0030d9d4018646a00c323400614b98030a5cc0184a7a00c253d006107d803083ec018397c00c1cbe0060c318030618c018282a00c141400607d000303e80018169600c0b4b006036a80301b5001804ea00c0274005ff10002ff880017eb0600bf583005f89d802fc4ec017d96400becb2005f423802fa11c017bf8e00bdfc7005edd0802f6e84017aec800bd764005e991802f4c8c0179dcc00bcee5005e555002f2aa80178d3600bc69b005e129802f094c0177c3800bbe1c005dce2002ee7100176af400bb57a005d8a1802ec50c0175a5e00bad2f005d47e002ea3f001749bc00ba4dd005d04b802e825c01738f800b9c7c005cc24002e6114017280c00b9406005c7f5002e3fa401717a800b8bd4005c3da802e1ed0017070600b8383005bf97002dfcb8016f60200b7b01005bb64002ddb20016e50c00b7286005b738002db9c0016d47800b6a3c005b30a802d9850016c37400b61ba005aed6002d76b0016b2ea00b5975005aaa3002d5518016a28a00b5143005a695002d34a4016924000b4920005a293802d149c016821200b41090059e7e002cf3f001671ea00b38f40059a72802cd39001661ac00b30d6005965d002cb2dc01650fa00b287d005921e002c90f0016404e00b20270058e0a802c70540162fb400b17da00589de002c4ef00161f7c00b0fbd00585e0002c2f000160f9e00b07cf00581dd002c0ee0015ff6000affb00057dcb002bee58015ef3800af79c00579bb802bcddc015dee600aef7300575a2002bad10015ce5000ae7280057194002b8ca0015be0000adf000056d7a802b6bd4015adde00ad6ef0056965002b4b280159d5200acea9005655a002b2ad00158d8400ac6c1005615c002b0adc0157da400abed10055d4d002aea680156d2000ab6900055540802aaa040154d0200aa6810055141002a8a040153cea00a9e750054d4b002a6a580152d3e00a969f005494a802a4a540151d3a00a8e9d0054558002a2ac00150d5400a86aa0054153002a0a98014fd4400a7ea20053d5d0029eae8014ed8000a76bf00539718029cb8c014dda400a6ed2005356d0029ab64014cdd600a66eb005317e00298bec014bdda00a5eed0052d9800296cbc014aed600a576b00529cb80294e5c0149f0600a4f8300525bf80292dfc0148f7600a47bb00521ee00290f70014800200a40000051e158028f0ac014704e00a38260051a220028d110014609000a3048005163e8028b1f4014516c00a28b6005126c0028935c014420600a21020050e8f8028747c014327800a193c0050ab9002855c8014233600a119b00506de802836f001413f400a09fa005032b80281958014050200a0281004ff548027faa4013f598009facc004fb6a0027db50013e5ac009f2d5004f7820027bc10013d68c009eb46004f3bd80279dec013c716009e38b004efdf80277efc013b7aa009dbd5004ec19002760c8013a8ca009d465004e85c802742e401399ec009ccf6004e49a002724d00138acc009c566004e0c38027061c0137b60009bdb0004dd058026e82c0136c46009b621004d9208026c9040135cfe009ae7f004d5598026aacc0134dce009a6e7004d19780268cb40133efa0099f7d004cde200266f100132fee00997f7004ca1e802650f401321320099099004c66b8026335c0131296009894b004c2b00026157c013038200981c1004befb8025f7dc012f43c0097a1d004b9578025cabc012de240096f12004b5be8025adf4012cf9c00967cc004b2258025912c012c0e20096071004ae6880257344012b2420095921004aaa080255504012a2f00095177004a6df802536fc012942e0094a17004a32e00251970012856800942b30049f8b0024fc5801276f20093b790049be98024df480126832009341900498488024c24401259d00092ce8004949b8024a4dc0124ada009256d00490d5002486a80123c440091e220048d37802469b80122d7600916bb004899300244c980121ee80090f7400485ed00242f68012109e009084e004827000241380012024800901240047eca0023f64c011f3fe008f9ff0047b2b8023d95c011e564008f2b200477a08023bd04011d72e008eb97004740a0023a050011c910008e488004708d80238468011bb1a008dd8d0046d098023684c011ace6008d672004696c80234b640119e88008cf4300465e880232f440119028008c8140046243002312180118216008c10b0045ed90022f6c40117478008ba3c0045b4a0022da50011660e008b30700457b48022bda001157fa008abfc00454478022a23c01149dc008a4ee00450b9802285cc0113bf80089dfb0044d35802269ac0112e06008970300449bc00224dd8011201a008900d004464f00223278011123a008891d00442cf00221678011041e008820f0043f4f0021fa78010f67e0087b3f0043bed0021df64010e8f0008747700438800021c400010dae80086d7300434fc0021a7dc010cd100086688004318000218c00010bf7a0085fbd0042e318021718c010b1cc00858e50042aaf00215570010a3bc00851de004258400212c200108ef20084779004220980211044010815600840aa0041e8e8020f474010738200839c10041b248020d92401065aa00832d500417ca8020be54010585c0082c2e00414648020a3240104abc008255d0041102002088100103d740081eba0040db280206d940102fb400817da0040a318020518c0102224008111200406c60020363001014240080a12004036380201b1c01006fc008037e003fffb001fffd000ff97c007fcbd003fca0001fe50000febf6007f5fb003f94e001fca7000fde98007ef4c003f5f1801faf8c00fd0e0007e86f003f29a001f94d000fc410007e208003edc6001f6e3000fb078007d83c003ea7f801f53f800fa33a007d19d003e732801f399400f9632007cb19003e3d9801f1ecc00f88c6007c463003e085001f042400f7b8c007bdc6003dd37801ee9b800f6e16007b70b003d9e9001ecf4800f60ee007b077003d69b001eb4d800f53fc007a9fe003d362801e9b1400f4726007a393003d033801e819c00f3a620079d31003ccf3801e679c00f2d260079693003c9b0001e4d8000f2018007900c003c668001e334000f131a007898d003c32a001e195000f064e0078327003bff1801dff8c00ef9780077cbc003bcc0801de60000eec7c007763e003b981801dcc0c00edf960076fcb003b630801db18400ed2720076939003b302001d981000ec5c000762e0003afdd001d7ee400eb9660075cb3003acc8001d664000eacc20075661003a999801d4ccc00e9fe60074ff2003a664001d332000e936400749b2003a33c801d19e000e8058007402c0039e7c801cf3e000e73e200739f10039b6e001cdb7000e675200733a9003983f801cc1fc00e5a460072d230039508001ca84000e4e0e007270700391fc801c8fe400e41a400720d10038edd801c76ec00e353a0071a9d0038bc9801c5e4c00e28c60071463003889b801c44d800e1c2a0070e15003857d801c2bec00e0fd600707e90038259801c12c800e034e00701a60037f57801bfab400df718006fb8c0037c47001be23800dea9e006f54f0037922801bc91400dde64006ef320037615801bb0ac00dd1c8006e8e400372de801b96f400dc560006e2b00036fba001b7dd000db8d0006dc680036cb0801b658000dacb4006d65a0036995801b4cac00da020006d010003667c001b33e000d93d0006c9e8003637f001b1bf400d87cc006c3e60036073001b039800d7bbc006bdde0035d6b001aeb5800d6fa4006b7d20035a6c801ad36400d63c4006b1e20035766801abb3400d5798006abcc003545e001aa2f000d4bb0006a5d80035173801a8b9800d3fb80069fdc0034e79801a73c800d33a800699d40034b66801a5b3000d27de00693ef003487b001a43d400d1c080068e03003458f001a2c7800d10420068821003428d801a146800d043c006821e0033f8e8019fc7400cf8360067c1b0033c968019e4b000cec80006764000339ac8019cd6400ce0d8006706c00336c80019b64000cd5a40066ad2003340b0019a05400cca12006650900330fc801987e400cbe200065f0f0032e18001970c000cb25e006592f0032b0c8019586000ca5e400652f2003280b0019405400c9a540064d2a00325228019291000c8ebe006475d00322410019120800c834800641a40031f4b8018fa5800c77540063ba90031c600018e2fc00c6bb000635d800319830018cc1800c6064006303100316a80018b54000c54840062a4100313c580189e2c00c494c00624a600310e0801886fc00c3d920061ec90030df400186fa000c31fe00618ff0030b16001858b000c26c2006136100308448018422400c1b920060dc9003056d00182b6800c0ff400607fa00302840018142000c04520060229002ffc58017fe2c00bf97c005fcbe002fcf40017e7a000bee32005f719002fa208017d10000be2a0005f150002f74f8017ba7800bd7e2005ebf1002f49a8017a4d400bcc80005e640002f0480017824000bbb80005ddc0002ed7a00176bd000bb0b0005d858002ead8001756c000ba5a6005d2d3002e7fc80173fd800b9a1e005cd0f002e536801729ac00b8f02005c781002e24e0017127000b836e005c1b7002df738016fb9c00b7854005bc2a002dcac8016e56400b6d0e005b687002d9db0016ced800b61f8005b0fb002d71c8016b8e400b5708005ab84002d4680016a34000b4c40005a620002d1bc00168de000b41a0005a0d0002cf0c0016786000b36b00059b57002cc490016624800b2b8000595c0002c99200164c9000b20be005905e002c6d40016369c00b15d60058aea002c4330016219400b0b4400585a2002c17880160bc400b00500058028002bec98015f64c00af5aa0057ad5002bc188015e0c400aeb0e0057587002b97c8015cbe400ae0ac0057056002b6c50015b62800ad5c60056ae3002b4130015a09800acaea0056574002b16800158b3c00ac00c0056006002aeaf0015757800ab56c0055ab6002ac100015608000aaad8005556c002a96900154b4800aa0420055021002a6b5801535a800a95940054aca002a414801520a400a8ac40054561002a15e80150af400a805200540290029ec00014f60000a75e80053af40029c260014e13000a6b6600535b300299800014cbfc00a60b8005305c00296e90014b74800a56860052b43002945b8014a2dc00a4c34005261a00291c480148e2400a41aa00520d50028f270014793800a37220051b910028c7f801463fc00a2cc8005166400289ec80144f6400a22ae0051157002876600143b2c00a184e0050c2700284c20014261000a0dc800506e30028235001411a800a036600501b30027f980013fcbc009f8e6004fc730027cfe0013e7f0009eece004f7670027a6c0013d360009e4a0004f25000277e68013bf34009da82004ed4100275608013ab04009d052004e82900272c580139628009c632004e31900270420013820c009bc26004de130026dcd00136e68009b20e004d9070026b3c001359e0009a808004d40400268c6001346300099e52004cf29002664e00133270009945a004ca2c00263bb80131ddc00989e6004c4f3002613e801309f40098010004c0080025ec18012f60c009761a004bb0d0025c480012e23c0096bee004b5f700259c18012ce0c009622a004b11500257508012ba800095806004ac0300254c18012a60c0094df2004a6f800251058012882c0093f340049f9a0024e7d001273e800934f60049a7a0024c04001260200092b3e004959f002498700124c380092114004908900247130012389800917180048b8c002448e001224700090d38004869c00242238012111c00903a800481d40023fbd0011fde8008fa160047d0b0023d4a8011ea54008f06e00478370023ae48011d724008e698004734c00238768011c3b0008dd0e0046e87002361a8011b0d4008d36c00469b600233a280119d14008c9cc00464e6002314580118a28008c05200460290022ee700117734008b6d40045b6a0022c840011641c008ad2400456910022a140011509c008a3a000451cf00227ba80113dd40089a440044d22002256480112b2000890e00044870002230a80111854008877200443b900220b1001105880087e0c0043f060021e4f0010f27800874540043a2a0021be40010df200086a9e004354f002197c0010cbe0008613e004309f00217290010b94800857e20042bf100214c98010a6480084e860042743002127b801093d800844f4004227a002100e001080700083ba80041dd40020dc680106e34008327c004193e0020b7a80105bd4008294800414a4002094580104a2c0082062004103100206fa001037cc00817500040ba800204b1001025880080e3a004071c002027280101390008050a004028500200148010009c007fbda003fded001fdcf800fee78007f2b8003f95c001fb86000fdc2c007e94e003f4a7001f92e000fc970007e032003f019001f6ee000fb770007d754003eba9001f4b2000fa590007ce36003e71a001f272000f938c007c512003e289001f022800f8114007bbe4003ddf2001ede1000f6f08007b308003d984001eba1800f5d0c007a9fe003d4ff001e96c000f4b60007a124003d092001e72c800f39600079820003cc0f001e4fb000f27d80078f92003c7c9001e2c6800f162c0078670003c336001e077000f03b40077d54003beaa001de36000ef1a800774b2003ba59001dc18800ee0c40076c0c003b606001d9de800ecef40076302003b181001d7a0000ebd000075a2a003ad14001d573000eab980075138003a89c001d342000e9a1000748aa003a453001d10f000e88780073fe20039ff0001cee3800e771c00737000039b80001ccac800e65640072e660039733001ca8a800e545400725ee00392f7001c86e000e43700071d500038ea8001c64e800e327400714c20038a61001c419000e20c80070c3c003861c001c1ff800e0ffc00703c200381e1001bfd9800dfecc006fb4e0037da7001bdba000dedd0006f29e003794f001bb8d800ddc6c006e9f600374fb001b977000dcbb8006e18200370c1001b757000dbab4006d8fc0036c7e001b531000da984006d0660036833001b315800d98a8006c816003640b001b0e7800d873c006bf400035fa0001aecd800d7668006b72c0035b96001acc0000d65fc006aee40035772001aaa4800d5524006a68a0035345001a892800d44940069e3a0034f1d001a68f800d347c006963c0034b1d001a47d000d23e80068e220034711001a28c800d146400685e600342f3001a080000d04000067e0c0033f060019e7e800cf3f400675d80033aec0019c6b800ce35c0066d8400336c20019a5b000cd2d4006656000332b00019855000cc2a80065d440032ea20019664800cb32000655940032aca0019461000ca3080064db200326d90019267800c933c006457000322b80019068000c83400063d7c0031ebe0018e69800c734c006357a0031abd0018c5c000c62e00062d8000316c00018a63800c531c00625d400312e90018878800c43c40061db00030ed8001866d000c3368006158c0030ac5001845a800c22d40060d7000306b8001825a000c12cc006058800302c30018065000c0328005fd8c002fec60017e6d000bf364005f5ea002faf40017c7c800be3e4005ee12002f7090017a91800bd48c005e67c002f33e00178a4800bc524005ded2002ef6800176ba800bb5d4005d714002eb8900174d4000ba69c005cf56002e7ab00172ed800b9768005c7b0002e3d800170ed800b876c005bfa2002dfd10016eea800b7754005b7e0002dbf00016d16800b68b4005b06e002d8370016b2d800b596c005a90e002d4870016953800b4a9c005a150002d0a70016765800b3b2c00599d0002cce8001657d000b2be8005920a002c904001639b800b1cdc0058ac2002c56000161c0800b0e040058304002c1820015fc5800afe2c0057b4e002bda70015dea800aef540057414002ba0a0015c1a800ae0d40056cc6002b6630015a45800ad22c0056562002b2b00015869000ac3480055dcc002aee60015685000ab4280055688002ab4400154bf800aa5f80054f40002a7a000152e0800a970400547ca002a3e5001510b000a8858005409c002a04e0014f3f000a79f800539500029ca80014d6b000a6b58005323c002991e0014bb3800a5d980052b0e002958600149d7800a4ebc00523be00291df001480f800a407c0051c600028e300014637000a31b8005154a0028aa5001446d800a236c0050e0a0028705001429b000a14d40050712002838800140db800a06dc004ffc20027fe10013f098009f84c004f8840027c420013d510009ea88004f1c400278e20013b950009dca8004eabe002755f00139bc0009cde0004e39800271cc00138028009c014004dcbc0026e5e001364d0009b268004d5c40026ae200134990009a4c8004ceea002677500132d4000996a0004c7be00263df001310880098844004c09000260470012f5080097a84004b9a20025cd10012d8780096c3c004b29e002594f0012bd200095e90004abe400255f20012a14000950a0004a4e800252740012858000942c00049e160024f0a00126ad00093568004971c0024b8e00124f8800927c4004906e0024837001233d000919e8004899000244c8001219180090c8c00482ea00241750011fe70008ff380047c560023e2b0011e398008f1cc00475a60023ad30011c9c0008e4d80046ede002376c0011ae68008d7340046842002342100119300008c980004617800230bb00117938008bc980045b0a0022d8500115ea8008af5400454540022a2a001143b0008a1d80044dc000226e000112ab000895580044728002239400111028008881400440c600220630010f5f00087af40043a100021d080010db600086db000433bc00219de0010c1a800860d40042d1200216890010a7b000853d800426ea002137500108e500084728004206e0021037001074c80083a600041a020020d0100105b880082dc4004138600209c30010412800820940040d080020684001027e000813f000406b0002035800100eb000807580040096002004a000ff5c8007fae4003fa26001fd13000fdc40007ee20003f40e001fa06000fc400007e200003edb6001f6da000faa60007d52c003e7a0001f3cf000f9128007c894003e166001f0b3000f78d8007bc68003db0c001ed86000f60e0007b070003d4fa001ea7d000f4888007a444003cee8001e774000f2fc800797e4003c8da001e46c000f16e80078b74003c28e001e146000efd300077e98003bc60001de2f000ee5e800772f4003b684001db42000ecda000766d0003b04c001d826000eb4380075a1c003aa4e001d527000e9cb00074e54003a430001d217000e84c800742640039e64001cf32000e6d3800736980039858001cc2c000e55e80072af40039298001c94c000e3ed00071f680038ca2001c651000e266800713340038698001c34c000e0e0800707040038090001c048000df660006fb300037ac4001bd62000ddf20006ef9000374d0001ba68000dc7e0006e3f00036f26001b793000db0d0006d864003693c001b49e000d9958006cca80036362001b1b1000d81e8006c0f40035d64001aeb2000d69f8006b4fc00357b4001abda000d53b8006a9dc003521e001a90f000d3cb80069e540034c68001a634000d2690006934800346be001a35f000d1000006880000340e6001a073000cf8780067c380033b440019da2000ce130006709800335860019ac3000cca98006654c0032fd800197ec000cb4200065a100032a600019530000c9e100064f0800324aa0019255000c870800643840031efa0018f7c000c70d8006386c00319800018cc0000c5a880062d4400313d800189ec000c447000622380030e56001872a000c2e30006171800308da001846d000c17f80060bfc003034e00181a7000c02480060124002fdec0017ef6000bec98005f64c002f8720017c38000bd720005eb90002f32a0017995000bc1e8005e0f4002eda600176d3000bac38005d61c002e84e0017427000b9628005cb14002e2f4001717a000b8158005c0a8002dd940016ec8000b6b98005b5c4002d8540016c2a000b56a0005ab50002d31c001698e000b4230005a118002cdc400166e1000b2d38005969c002c8ae0016457000b18280058c14002c37200161b9000b02d8005816c002be680015f34000aef5800577ac002b9440015ca2000adab00056d54002b4220015a10000ac58800562c4002aee40015772000ab0c80055864002a9be00154de000a9c500054e18002a494001524a000a886000544300029fa60014fd3000a74f00053a740029a9a0014d4d000a5fe80052ff400295840014ac2000a4bd000525e000290720014838000a37b80051bdc0028b8e00145c7000a23d800511ec00286600014330000a0ff800507fc002818a00140c50009fcf8004fe7c0027cce0013e670009e950004f4a800278100013c080009d570004eab8002730a00139850009c220004e1100026e18001370c0009aee8004d7740026926001349300099b10004cd880026470001323700098910004c4880025ff80012ffc000976f0004bb780025b400012da000096318004b18c00256400012b2000094ee8004a774002514400128a000093b280049d940024c500012628000927a000493d0002478200123c1000915280048a94002431e001218f000902e000481700023e3a0011f1d0008ef5800477ac002398e0011cc70008dcd00046e6800234fc0011a7e0008cab80046558002304200118210008b7880045bc40022b9a00115cd0008a50800452840022716001138b00089300004498000222840011142000880c800440640021dfe0010eff00086f00004378000219a60010cd300085df00042ef8002155c0010aad00084d5000426a80021134001089900083bf00041df80020cc4001066200082ac000415600020860001042f000818300040c1800203e600101f3000806c80040364001ff6e000ffb70007f520003fa90001fb32000fd990007e3e0003f1f0001f688000fb440007d0e8003e874001f1e6000f8f30007bee0003df70001eda4000f6d20007ad80003d6c0001e922000f49100079c70003ce38001e4f8000f27c00078b20003c590001e0b0000f05800077af0003bd78001dc78000ee3c00076960003b4b0001d828000ec1400075800003ac00001d3de000e9ef00074740003a3a0001cf9c000e7ce000737100039b88001cbae000e5d700072658003932c001c78e000e3c7000716000038b00001c38c000e1c6000706700038338001bf74000dfba0006f5900037ac8001bb50000dda80006e4f00037278001b73a000db9d0006d4c00036a5c001b32a000d9940006c478003623c001af22000d7900006b4700035a38001ab2a000d5950006a4c80035260001a714000d389000694100034a08001a300000d180000683f800341fc0019ef2000cf79000674780033a3c0019b2e000cd97000664f000332780019744000cba2000655a00032ad0001937a000c9bd0006460000322fc0018f92000c7c9000636600031b300018b9a000c5cd000626a0003135000187de000c3ef000617f80030bfc0018406000c203000608f8003047c0018044000c0220005f998002fcc80017c96000be4a0005ea60002f53000178b2000bc590005db40002eda00017508000ba840005cc90002e648001712e000b8970005bd40002dea00016d58000b6ac0005ade8002d6f400169c2000b4e000059f98002cfc4001660c000b305000590a0002c84c0016274000b13a00058280002c1400015ebe000af5f000573c0002b9dc0015b36000ad9b00056590002b2c800157ac000abd5000556f8002ab780015412000aa0900054990002a4c800150a2000a85100053b500029da80014d3a000a69c00052d6800296b400149ba000a4dd00051f980028fcc0014638000a31c000511b000288d400142ba000a15c0005040800282040013f4c0009fa60004f6600027b300013c000009e000004e930002749800138800009c3f0004db000026d8000135260009a930004cde000266f000131bc00098dd0004c05000260280012e6c00097350004b2e800259740012b2600095930004a658002532c00127ce00093e6000498300024c180012470000923800048be000245ec001214a00090a500047ee00023f700011e200008f0f000471f800238f40011ad80008d6c000464c80023264001179e0008bcf000458080022c0400114560008a2b00044b18002258c001114800088a400043ef00021f780010e0800087040004321000219080010afe000857f000425d000212e400107dc00083ee000418f00020c7800104d2000826900040d30002069800101de00080ef0004019800200cc000fed60007f6b0003f4b8001fa5c000fbc60007de10003e930001f494000f8ca0007c650003dd58001eeac000f5ca0007ae50003d168001e8b4000f2d8000796c0003c530001e298000efde00077ef0003b9c0001dce0000ecf6000767b0003ada0001d6d0000e9fe00074ff0003a200001d0fc000e70c0007385000396a0001cb50000e444000722200038ae0001c56c000e130000709700037f00001bf80000de500006f2800037378001b9b8000db620006db100036800001b400000d8940006c4a00035cf0001ae74000d5dc0006aee00035230001a914000d328000699300034778001a3b8000d09e000684c00033cd00019e68000cdea00066f5000332600019930000cb2c0006596000327300019398000c876000643b00031ca00018e50000c5e600062f30003120000188f8000c31c000618d000306e80018374000c07200060390002fcb00017e58000bdcc0005ee60002f15800178ac000bb140005d890002e738001739c000b86a0005c350002dc280016e14000b5ee0005af70002d3100016988000b36600059b30002c898001644c000b0cc00058660002be580015f2c000ae7200057380002b4a00015a4c000abd200055e90002aa200015510000a96200054b10002a0f00015078000a7060005383000297500014ba4000a4aa000525400028dc000146e0000a22e0005117000283a000141d00009fd40004fea00027ac80013d640009d7c0004ebe0002713000138980009b220004d9000026858001342c00098d80004c6c00025f180012f8800096b00004b57000256080012b0400094400004a2000024cc800126640009216000490b000243c000121e00008fd400047e900023b080011d800008daa00046d50002322000119100008b8000045bf0002298800114c0000893a000449d00022090001104800086f6000437b000217500010ba800084d6000426b00020f5000107a800082ac000415600020658001032c000806600040330001fd58000feac0007e600003f2f0001f4e8000fa700007c280003e140001ec38000f61c0007a060003d010001e3b8000f1dc00077f80003bfc0001dbf0000edf800076000003b000001d3b8000e9dc00073fa00039fc0001cb90000e5c8000721a000390d0001c498000e2480007036000381b0001bc68000de340006e18000370c0001b4a8000da540006c2a00036150001acd0000d6600006a2c00035160001a478000d23c0006840000342000019d70000ceb80006678000333c00019668000cb3400064a8000325400018f00000c77c00062e60003173000187c0000c3e000060f2000307900018028000c0100005f1e0002f8e00017908000bc840005d600002eb0000171f8000b8f80005b8c0002dc600016a88000b54400059bc0002cde00016388000b1bc00058140002c0900015cb0000ae5800056640002b3200015678000ab3c00054c60002a6300014fe0000a7f00005326000299100014918000a48c000518800028c4000142f0000a1740005008000280400013ce00009e700004e5c000272e000135b80009adc0004caa000265500012fa000097d00004b2a000259500012938000949c000497600024bb000122c0000916000047ea00023f500011ca00008e50000465e000232e000116300008b1400044d20002268000110000008800000434800021a400010a80000854000041d400020ea000104900008244000405a000202c0000fe480007f240003eee0001f770000f8d00007c600003d960001ecb0000f37000079b80003c340001e190000ee6000077300003ae80001d740000e8f8000747800039720001cb80000e2a80007154000381c0001c0d0000dd880006ec400036b00001b580000d8680006c34000357c0001abe0000d330000699800034240001a120000cdf000066f800032d000019680000c8b8000645c000318a00018c50000c40000061fc000304c00018250000bec80005f640002f2c00017950000b9f80005cf80002dee00016f70000b5400005a9c0002cba000165d0000b078000583c0002b8800015c40000ac1000056080002a5c000152e0000a7200005390000293000014980000a2b8000515c000280e000140700009e100004f0800026e60001372000099180004c8c00025c800012e4000095000004a8000024ac0001256000090b8000485c00023ba00011dd00008ca00004650000229a000114d000088900004448000219600010cb0000841800042080002088000104400007ff80003ffc0001f900000fc800007c100003e080001e880000f43000077f00003bf40001d860000ec2000074400003a1c0001c880000e430000702800038100001b7e0000dbf00006c18000360c0001a860000d43000068500003428000199c0000cce000064b0000325800018b00000c5800006100000308000017cc0000be600005d580002ea800016e00000b70000059f00002cf8000160e0000b07000056800002b40000152e0000a970000534800029a400014600000a2f00004fc000027dc000139000009c800004ce0000267000012da000096d000049d800024ec0001220000090f000047300002394000117200008b900004460000223000010bc000085e0000419000020c80001020000081000003ed00001f680000f6400007b200003c200001e100000ea80000754000039300001c980000e020000700000036b80001b5c0000d7000006b8000034980001a4c0000cde000066f0000322800019140000c36000061b00002f9800017cc0000b9c00005ce00002d4000016a00000b12000058900002b18000158c0000a7e000053f0000290800014840000a0c0000505000026f8000137c000096a00004b5000024d8000126c00008e0000046f00002278000113c0000852000042900002048000102400007d400003ea00001e700000f38000076400003b100001c880000e4400006e6000037300001ab80000d5c00006700000338000019000000c8000006120000309000017780000bb800005a400002d2000015d00000ae8000054a00002a5000014200000a1000004ca000026500001238000091800004680000234000010d800008680000400000020000000f4800007a4000039e00001cf00000dc800006e4000034c00001a600000cc00000660000030a000018500000bb000005d800002d0000016800000a900000548000027a000013d0000097800004bc0000240000012000000878000043c000020000000ff0000078800003c400001d000000e8000006d8000036c000019800000cc000005e800002f4000016400000b10000052800002940000132000009900000468000023400001060000083000003b800001dc00000d4000006a00000330000019800000ae000005700000268000013400000880000044000001c800000e4000005c000002e0000012800000940000036000001b000000b0000005400000200000010000000500000028000000e000000700000008000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private def arg (i : ℕ) :=
  let w := (windows >>> (46*(i/2))) % 70368744177664
  let x := w % 17179869184 + i%2 * (w / 17179869184)
  (x+1-21000+34)/162
private def val (i : ℕ) := (counts >>> (29*i)) % 536870912
private def edge (j : ℕ) := j*400000
private def boundary := unpack 0xf8346a03dcbe940f62b8003d49c380f421df03cc733c0f217ab03c44c740f00e7d03bc27000ee050303b402240ebfc1903abe0e80e9f41303a3bd640e7eb0c039b9a4c0e5e1e0039374a00e3d885038b4e300e1cf1e03832d400dfc72f037b0a0c0ddbd760372e6a80dbb52a036ac3f40d9acb20362a1f40d7a443035a7ea80d59bb603525c800d392fb034a3b480d18a8d034217940cf81550339f2c80cd78500331d1700cb6fac0329b12c0c9682903218d4c0c75f4803196ba00c556f403114a780c34fc403092f840c147f5030110e80bf402c02f8f0b40bd385202f0d3b40bb30e202e8b2880b929a002e099940b7228302d87a180b51b3102d05d9c0b313da02c83f1c0b10c1002c021380af04c602b802a80acfcf502afe5600aaf5ad02a7c7640a8edca029fa9140a6e6ca02978c600a4df94028f74e40a2da1202875a4c0a0d36e027f446c09ece4002772cb409cc830026f14fc09ac15f0266fb00098bbb1025ee3a0096b5d40256cd68094b0ca024eb4c0092aabd02469e2c090a509023e8e5008ea0b8023676b808c9a29022e5f8808a95b102264be408890f2021e39f00868b6a02161fe40848644020e0e6c08280b90205f9740807bad01fde8e807e782e01f5d63007c739001edc96007a6faa01e5b8440786c6901ddacec076697f01d59cf8074652001cd8e5c072621301c582d80705e7e01bd764406e5b7501b5686806c57be01ad56ec06a549d01a54d7006851ad019d41e40664ff901953e080644f58018d38340624d1001852ffc0604aea017d26d405e4969017523bc05c4854016d1f5c05a46a60165194405845ac015d13e005643df01550d280544360014d0d6c05242db01450cbc050438f013d111404e448e0135121004c44e5012d128004a457f01251814048457e011d19a40464775011522e404448ed010d289c0424ae9010533a40404dfd00fd3e3003e518100f5495403c531300ed563403a570e00e560640385a9200dd73080365e4500d58208034630800cd9740032690000c5af780306ef800bdc95002e759f00b5e26802c7c6300adfe3402a831b00a61c2c0288b10009e3bc802693cc009662000249d51008e8738022a6e20086b1b0020b124007edd7c01ebd4200770f3401ccaa6006f460801ad7f400677c34018e5a5005fb4d0016f56d0057f9400150758005041d8013197f00488eac0112df10040e2cc00f443f00393f5c00d5c830031a48c00b76b9002a147c00995ab00229b84007b8a8001b2d7c005deca0013c3240040004000c2fe4002144e0004554c0000000 30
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

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4 := by
  unfold OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.H4
  rw [Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1.windows,
      Classical.choose_spec OMA.R_OeisA238902_conjecture_1_R2_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1.table127]
  intro i hi e he
  have f : LaneSieve.pos 248 = 5588 := by decide +kernel
  have h := LaneSieve.compiled.2 (2*i+e) (by omega)
  simp only [LaneSieve.arg, show (2*i+e)/2=i by omega,show (2*i+e)%2=e by omega] at h
  exact h
