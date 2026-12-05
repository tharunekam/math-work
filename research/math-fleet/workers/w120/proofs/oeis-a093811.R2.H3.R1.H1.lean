import OMAReductions.R_oeis_a093811_R2_H3_R1

/-!
At the five-digit index 99998 the digit-product sum is 78735. To compare the
earlier positive indices, the checker reconstructs their finite divisor sets
from verified prime factorizations and evaluates the five decimal digits.
The record and indexing conventions are from the statement by @DhruRules;
the offset-two seed case was isolated by @josephabickel.
-/
namespace OMA.A093811FiveDigitRecord
private def smallPrimeBits : ℕ := 21120004936653797289958996836891782508097199337656493839345182062015381233175407211930446342316

private def smallPrimorial : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210

private def primeFlag (p : ℕ) : Bool :=
  if p < 317 then Nat.testBit smallPrimeBits p else decide (p.gcd smallPrimorial = 1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem smallPrimeBit_sound :
    ∀ q : Fin 317, Nat.testBit smallPrimeBits q.val = true → q.val.Prime := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem smallPrime_dvd_primorial :
    ∀ q : Fin 317, q.val.Prime → q.val ∣ smallPrimorial := by
  decide +kernel

private theorem primeFlag_sound {p : ℕ} (hp : p < 100000) (h : primeFlag p = true) :
    p.Prime := by
  by_cases hs : p < 317
  · exact smallPrimeBit_sound ⟨p, hs⟩ (by simpa [primeFlag, hs] using h)
  · have hcop : Nat.Coprime p smallPrimorial := by
      simpa [primeFlag, hs, Nat.Coprime] using h
    by_contra notprime
    have hsq := Nat.minFac_sq_le_self (n := p) (by omega) notprime
    have hq : p.minFac < 317 := by
      by_contra! hge
      have := Nat.mul_self_le_mul_self hge
      rw [pow_two] at hsq
      omega
    have qprime : p.minFac.Prime := Nat.minFac_prime (by omega)
    exact qprime.ne_one (Nat.eq_one_of_dvd_coprimes hcop (Nat.minFac_dvd p)
      (smallPrime_dvd_primorial ⟨p.minFac, hq⟩ qprime))

open Finset
open scoped Pointwise

/-- Expand the prime factorization as a pointwise product of two-element divisor sets. -/
private def factoredDivisors (fs : List ℕ) : Finset ℕ :=
  (fs.map (fun p => ({1, p} : Finset ℕ))).prod

private theorem factoredDivisors_eq (fs : List ℕ) (hf : ∀ p ∈ fs, Nat.Prime p) :
    fs.prod.divisors = factoredDivisors fs := by
  rw [List.nat_divisors_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hp
  exact (hf p hp).divisors

/-- The five-digit evaluator agrees with the product of the actual decimal digits. -/
private def digitP : ℕ → ℕ → ℕ
  | 0, _ => 1
  | fuel + 1, n => if n = 0 then 1 else n % 10 * digitP fuel (n / 10)

private theorem digitP_eq (k n : ℕ) (hn : n < 10^k) : digitP k n = (Nat.digits 10 n).prod := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, digitP]
  | succ k ih =>
    by_cases h : n = 0
    · simp [h, digitP]
    · rw [digitP, if_neg h, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.prod_cons]
      rw [ih (n / 10) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).mpr (by simpa [pow_succ] using hn))]

private def sumFor (fs : List ℕ) : ℕ := ∑ d ∈ factoredDivisors fs, digitP 5 d

private theorem sumFor_eq (n : ℕ) (hn : n < 100000) (fs : List ℕ)
    (hp : fs.prod = n) (hf : ∀ p ∈ fs, Nat.Prime p) :
    sumFor fs = OMA.S_oeis_a093811.digitProductSum n := by
  unfold sumFor OMA.S_oeis_a093811.digitProductSum
  rw [← factoredDivisors_eq fs hf, hp]
  apply Finset.sum_congr rfl
  intro d hd
  exact digitP_eq 5 d ((Nat.divisor_le hd).trans_lt hn)

/-- Find candidate factors by small-prime division, using gcd to skip whole intervals. -/
private def candidateFactor (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else
  if n % 3 = 0 then 3 else
  if n % 5 = 0 then 5 else
  if n % 7 = 0 then 7 else
  if n.gcd 290842521266348552853709254233323119763600685182087483279359507499098878922286873653251424594316969650105625291109332135863001 = 1 then n else
  (if n.gcd 47688793574281857464329681579285428844601593586668729 = 1 then (if n.gcd 8318936456916302777426315509726979 = 1 then (if n.gcd 14025592611505743547 = 1 then (if n.gcd 5969553041 = 1 then (if n.gcd 89951 = 1 then (if n.gcd 311 = 1 then 313 else 311) else (if n.gcd 293 = 1 then 307 else 293)) else (if n.gcd 75067 = 1 then (if n.gcd 281 = 1 then 283 else 281) else (if n.gcd 271 = 1 then 277 else 271))) else (if n.gcd 3073309843 = 1 then (if n.gcd 64507 = 1 then (if n.gcd 263 = 1 then 269 else 263) else (if n.gcd 251 = 1 then 257 else 251)) else (if n.gcd 53357 = 1 then (if n.gcd 239 = 1 then 241 else 239) else (if n.gcd 229 = 1 then 233 else 229)))) else (if n.gcd 2977598093902501 = 1 then (if n.gcd 1314423991 = 1 then (if n.gcd 41989 = 1 then (if n.gcd 223 = 1 then 227 else 223) else (if n.gcd 199 = 1 then 211 else 199)) else (if n.gcd 34571 = 1 then (if n.gcd 193 = 1 then 197 else 193) else (if n.gcd 181 = 1 then 191 else 181))) else (if n.gcd 3532343 = 1 then (if n.gcd 27221 = 1 then (if n.gcd 173 = 1 then 179 else 173) else (if n.gcd 163 = 1 then 167 else 163)) else (if n.gcd 149 = 1 then (if n.gcd 151 = 1 then 157 else 151) else 149)))) else (if n.gcd 37420578814667938361329 = 1 then (if n.gcd 29632582841623 = 1 then (if n.gcd 135745657 = 1 then (if n.gcd 16637 = 1 then (if n.gcd 137 = 1 then 139 else 137) else (if n.gcd 127 = 1 then 131 else 127)) else (if n.gcd 11021 = 1 then (if n.gcd 109 = 1 then 113 else 109) else (if n.gcd 103 = 1 then 107 else 103))) else (if n.gcd 409457 = 1 then (if n.gcd 7387 = 1 then (if n.gcd 97 = 1 then 101 else 97) else (if n.gcd 83 = 1 then 89 else 83)) else (if n.gcd 71 = 1 then (if n.gcd 73 = 1 then 79 else 73) else 71))) else (if n.gcd 955049953 = 1 then (if n.gcd 3065857 = 1 then (if n.gcd 3127 = 1 then (if n.gcd 61 = 1 then 67 else 61) else (if n.gcd 53 = 1 then 59 else 53)) else (if n.gcd 1517 = 1 then (if n.gcd 43 = 1 then 47 else 43) else (if n.gcd 37 = 1 then 41 else 37))) else (if n.gcd 2431 = 1 then (if n.gcd 437 = 1 then (if n.gcd 29 = 1 then 31 else 29) else (if n.gcd 19 = 1 then 23 else 19)) else (if n.gcd 11 = 1 then (if n.gcd 13 = 1 then 17 else 13) else 11)))))

private def factors : ℕ → ℕ → List ℕ
  | 0, n => [n]
  | fuel + 1, n =>
    if n < 2 then [] else
      let p := candidateFactor n
      if p = n then [p] else p :: factors fuel (n / p)

/-- A complete factorization, individually verified primality flags, and the strict digit-sum bound. -/
private def checked (n : ℕ) : Bool :=
  let fs := factors 17 n
  decide (fs.prod = n) && fs.all (fun p => decide (p < 100000) && primeFlag p) && decide (sumFor fs < 78735)

private theorem checked_sound {n : ℕ} (hn : n < 100000) (h : checked n = true) :
    OMA.S_oeis_a093811.digitProductSum n < 78735 := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hm, hp⟩, hs⟩ := h
  rw [← sumFor_eq n hn (factors 17 n) hm (fun p hmem => primeFlag_sound (hp p hmem).1 (hp p hmem).2)]
  exact hs

/-- Check the contiguous interval beginning at a fixed positive index. -/
private def block (start : ℕ) : ℕ → Bool
  | 0 => true
  | width + 1 => checked (start + width) && block start width

private theorem block_sound (start width : ℕ) (h : block start width = true) :
    ∀ j < width, checked (start + j) = true := by
  induction width with
  | zero => simp
  | succ width ih =>
    obtain ⟨hl, hb⟩ := Bool.and_eq_true.mp h
    intro j hj
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · exact hl
    · exact ih hb j hj'

private def valid (start width : ℕ) : Prop :=
  ∀ j < width, checked (start + j) = true

private theorem join {start a b : ℕ} (hl : valid start a) (hr : valid (start+a) b) :
    valid start (a+b) := by
  intro j hj
  by_cases h : j < a
  · exact hl j h
  · have hit := hr (j-a) (by omega)
    simpa only [show start+a+(j-a) = start+j by omega] using hit

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len195 : valid 1 195 :=
  block_sound 1 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from196_len195 : valid 196 195 :=
  block_sound 196 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len390 : valid 1 390 :=
  join (a := 195) (b := 195) from1_len195 from196_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from391_len195 : valid 391 195 :=
  block_sound 391 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from586_len196 : valid 586 196 :=
  block_sound 586 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from391_len391 : valid 391 391 :=
  join (a := 195) (b := 196) from391_len195 from586_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len781 : valid 1 781 :=
  join (a := 390) (b := 391) from1_len390 from391_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from782_len195 : valid 782 195 :=
  block_sound 782 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from977_len195 : valid 977 195 :=
  block_sound 977 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from782_len390 : valid 782 390 :=
  join (a := 195) (b := 195) from782_len195 from977_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1172_len195 : valid 1172 195 :=
  block_sound 1172 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1367_len196 : valid 1367 196 :=
  block_sound 1367 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1172_len391 : valid 1172 391 :=
  join (a := 195) (b := 196) from1172_len195 from1367_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from782_len781 : valid 782 781 :=
  join (a := 390) (b := 391) from782_len390 from1172_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len1562 : valid 1 1562 :=
  join (a := 781) (b := 781) from1_len781 from782_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1563_len195 : valid 1563 195 :=
  block_sound 1563 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1758_len195 : valid 1758 195 :=
  block_sound 1758 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1563_len390 : valid 1563 390 :=
  join (a := 195) (b := 195) from1563_len195 from1758_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1953_len195 : valid 1953 195 :=
  block_sound 1953 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from2148_len196 : valid 2148 196 :=
  block_sound 2148 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1953_len391 : valid 1953 391 :=
  join (a := 195) (b := 196) from1953_len195 from2148_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1563_len781 : valid 1563 781 :=
  join (a := 390) (b := 391) from1563_len390 from1953_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from2344_len195 : valid 2344 195 :=
  block_sound 2344 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from2539_len195 : valid 2539 195 :=
  block_sound 2539 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from2344_len390 : valid 2344 390 :=
  join (a := 195) (b := 195) from2344_len195 from2539_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from2734_len195 : valid 2734 195 :=
  block_sound 2734 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from2929_len196 : valid 2929 196 :=
  block_sound 2929 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from2734_len391 : valid 2734 391 :=
  join (a := 195) (b := 196) from2734_len195 from2929_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from2344_len781 : valid 2344 781 :=
  join (a := 390) (b := 391) from2344_len390 from2734_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1563_len1562 : valid 1563 1562 :=
  join (a := 781) (b := 781) from1563_len781 from2344_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len3124 : valid 1 3124 :=
  join (a := 1562) (b := 1562) from1_len1562 from1563_len1562

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3125_len195 : valid 3125 195 :=
  block_sound 3125 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3320_len195 : valid 3320 195 :=
  block_sound 3320 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3125_len390 : valid 3125 390 :=
  join (a := 195) (b := 195) from3125_len195 from3320_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3515_len195 : valid 3515 195 :=
  block_sound 3515 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3710_len196 : valid 3710 196 :=
  block_sound 3710 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3515_len391 : valid 3515 391 :=
  join (a := 195) (b := 196) from3515_len195 from3710_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3125_len781 : valid 3125 781 :=
  join (a := 390) (b := 391) from3125_len390 from3515_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3906_len195 : valid 3906 195 :=
  block_sound 3906 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4101_len195 : valid 4101 195 :=
  block_sound 4101 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3906_len390 : valid 3906 390 :=
  join (a := 195) (b := 195) from3906_len195 from4101_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4296_len195 : valid 4296 195 :=
  block_sound 4296 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4491_len196 : valid 4491 196 :=
  block_sound 4491 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4296_len391 : valid 4296 391 :=
  join (a := 195) (b := 196) from4296_len195 from4491_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3906_len781 : valid 3906 781 :=
  join (a := 390) (b := 391) from3906_len390 from4296_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3125_len1562 : valid 3125 1562 :=
  join (a := 781) (b := 781) from3125_len781 from3906_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4687_len195 : valid 4687 195 :=
  block_sound 4687 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4882_len195 : valid 4882 195 :=
  block_sound 4882 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4687_len390 : valid 4687 390 :=
  join (a := 195) (b := 195) from4687_len195 from4882_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5077_len195 : valid 5077 195 :=
  block_sound 5077 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5272_len196 : valid 5272 196 :=
  block_sound 5272 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5077_len391 : valid 5077 391 :=
  join (a := 195) (b := 196) from5077_len195 from5272_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4687_len781 : valid 4687 781 :=
  join (a := 390) (b := 391) from4687_len390 from5077_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5468_len195 : valid 5468 195 :=
  block_sound 5468 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5663_len196 : valid 5663 196 :=
  block_sound 5663 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5468_len391 : valid 5468 391 :=
  join (a := 195) (b := 196) from5468_len195 from5663_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5859_len195 : valid 5859 195 :=
  block_sound 5859 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6054_len196 : valid 6054 196 :=
  block_sound 6054 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5859_len391 : valid 5859 391 :=
  join (a := 195) (b := 196) from5859_len195 from6054_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from5468_len782 : valid 5468 782 :=
  join (a := 391) (b := 391) from5468_len391 from5859_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from4687_len1563 : valid 4687 1563 :=
  join (a := 781) (b := 782) from4687_len781 from5468_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from3125_len3125 : valid 3125 3125 :=
  join (a := 1562) (b := 1563) from3125_len1562 from4687_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len6249 : valid 1 6249 :=
  join (a := 3124) (b := 3125) from1_len3124 from3125_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6250_len195 : valid 6250 195 :=
  block_sound 6250 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6445_len195 : valid 6445 195 :=
  block_sound 6445 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6250_len390 : valid 6250 390 :=
  join (a := 195) (b := 195) from6250_len195 from6445_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6640_len195 : valid 6640 195 :=
  block_sound 6640 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6835_len196 : valid 6835 196 :=
  block_sound 6835 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6640_len391 : valid 6640 391 :=
  join (a := 195) (b := 196) from6640_len195 from6835_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6250_len781 : valid 6250 781 :=
  join (a := 390) (b := 391) from6250_len390 from6640_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7031_len195 : valid 7031 195 :=
  block_sound 7031 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7226_len195 : valid 7226 195 :=
  block_sound 7226 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7031_len390 : valid 7031 390 :=
  join (a := 195) (b := 195) from7031_len195 from7226_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7421_len195 : valid 7421 195 :=
  block_sound 7421 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7616_len196 : valid 7616 196 :=
  block_sound 7616 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7421_len391 : valid 7421 391 :=
  join (a := 195) (b := 196) from7421_len195 from7616_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7031_len781 : valid 7031 781 :=
  join (a := 390) (b := 391) from7031_len390 from7421_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6250_len1562 : valid 6250 1562 :=
  join (a := 781) (b := 781) from6250_len781 from7031_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7812_len195 : valid 7812 195 :=
  block_sound 7812 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8007_len195 : valid 8007 195 :=
  block_sound 8007 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7812_len390 : valid 7812 390 :=
  join (a := 195) (b := 195) from7812_len195 from8007_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8202_len195 : valid 8202 195 :=
  block_sound 8202 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8397_len196 : valid 8397 196 :=
  block_sound 8397 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8202_len391 : valid 8202 391 :=
  join (a := 195) (b := 196) from8202_len195 from8397_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7812_len781 : valid 7812 781 :=
  join (a := 390) (b := 391) from7812_len390 from8202_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8593_len195 : valid 8593 195 :=
  block_sound 8593 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8788_len196 : valid 8788 196 :=
  block_sound 8788 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8593_len391 : valid 8593 391 :=
  join (a := 195) (b := 196) from8593_len195 from8788_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8984_len195 : valid 8984 195 :=
  block_sound 8984 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9179_len196 : valid 9179 196 :=
  block_sound 9179 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8984_len391 : valid 8984 391 :=
  join (a := 195) (b := 196) from8984_len195 from9179_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from8593_len782 : valid 8593 782 :=
  join (a := 391) (b := 391) from8593_len391 from8984_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from7812_len1563 : valid 7812 1563 :=
  join (a := 781) (b := 782) from7812_len781 from8593_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6250_len3125 : valid 6250 3125 :=
  join (a := 1562) (b := 1563) from6250_len1562 from7812_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9375_len195 : valid 9375 195 :=
  block_sound 9375 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9570_len195 : valid 9570 195 :=
  block_sound 9570 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9375_len390 : valid 9375 390 :=
  join (a := 195) (b := 195) from9375_len195 from9570_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9765_len195 : valid 9765 195 :=
  block_sound 9765 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9960_len196 : valid 9960 196 :=
  block_sound 9960 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9765_len391 : valid 9765 391 :=
  join (a := 195) (b := 196) from9765_len195 from9960_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9375_len781 : valid 9375 781 :=
  join (a := 390) (b := 391) from9375_len390 from9765_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10156_len195 : valid 10156 195 :=
  block_sound 10156 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10351_len195 : valid 10351 195 :=
  block_sound 10351 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10156_len390 : valid 10156 390 :=
  join (a := 195) (b := 195) from10156_len195 from10351_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10546_len195 : valid 10546 195 :=
  block_sound 10546 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10741_len196 : valid 10741 196 :=
  block_sound 10741 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10546_len391 : valid 10546 391 :=
  join (a := 195) (b := 196) from10546_len195 from10741_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10156_len781 : valid 10156 781 :=
  join (a := 390) (b := 391) from10156_len390 from10546_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9375_len1562 : valid 9375 1562 :=
  join (a := 781) (b := 781) from9375_len781 from10156_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10937_len195 : valid 10937 195 :=
  block_sound 10937 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from11132_len195 : valid 11132 195 :=
  block_sound 11132 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10937_len390 : valid 10937 390 :=
  join (a := 195) (b := 195) from10937_len195 from11132_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from11327_len195 : valid 11327 195 :=
  block_sound 11327 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from11522_len196 : valid 11522 196 :=
  block_sound 11522 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from11327_len391 : valid 11327 391 :=
  join (a := 195) (b := 196) from11327_len195 from11522_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10937_len781 : valid 10937 781 :=
  join (a := 390) (b := 391) from10937_len390 from11327_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from11718_len195 : valid 11718 195 :=
  block_sound 11718 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from11913_len196 : valid 11913 196 :=
  block_sound 11913 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from11718_len391 : valid 11718 391 :=
  join (a := 195) (b := 196) from11718_len195 from11913_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12109_len195 : valid 12109 195 :=
  block_sound 12109 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12304_len196 : valid 12304 196 :=
  block_sound 12304 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12109_len391 : valid 12109 391 :=
  join (a := 195) (b := 196) from12109_len195 from12304_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from11718_len782 : valid 11718 782 :=
  join (a := 391) (b := 391) from11718_len391 from12109_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from10937_len1563 : valid 10937 1563 :=
  join (a := 781) (b := 782) from10937_len781 from11718_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from9375_len3125 : valid 9375 3125 :=
  join (a := 1562) (b := 1563) from9375_len1562 from10937_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from6250_len6250 : valid 6250 6250 :=
  join (a := 3125) (b := 3125) from6250_len3125 from9375_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len12499 : valid 1 12499 :=
  join (a := 6249) (b := 6250) from1_len6249 from6250_len6250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12500_len195 : valid 12500 195 :=
  block_sound 12500 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12695_len195 : valid 12695 195 :=
  block_sound 12695 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12500_len390 : valid 12500 390 :=
  join (a := 195) (b := 195) from12500_len195 from12695_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12890_len195 : valid 12890 195 :=
  block_sound 12890 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from13085_len196 : valid 13085 196 :=
  block_sound 13085 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12890_len391 : valid 12890 391 :=
  join (a := 195) (b := 196) from12890_len195 from13085_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12500_len781 : valid 12500 781 :=
  join (a := 390) (b := 391) from12500_len390 from12890_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from13281_len195 : valid 13281 195 :=
  block_sound 13281 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from13476_len195 : valid 13476 195 :=
  block_sound 13476 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from13281_len390 : valid 13281 390 :=
  join (a := 195) (b := 195) from13281_len195 from13476_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from13671_len195 : valid 13671 195 :=
  block_sound 13671 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from13866_len196 : valid 13866 196 :=
  block_sound 13866 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from13671_len391 : valid 13671 391 :=
  join (a := 195) (b := 196) from13671_len195 from13866_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from13281_len781 : valid 13281 781 :=
  join (a := 390) (b := 391) from13281_len390 from13671_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12500_len1562 : valid 12500 1562 :=
  join (a := 781) (b := 781) from12500_len781 from13281_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14062_len195 : valid 14062 195 :=
  block_sound 14062 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14257_len195 : valid 14257 195 :=
  block_sound 14257 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14062_len390 : valid 14062 390 :=
  join (a := 195) (b := 195) from14062_len195 from14257_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14452_len195 : valid 14452 195 :=
  block_sound 14452 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14647_len196 : valid 14647 196 :=
  block_sound 14647 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14452_len391 : valid 14452 391 :=
  join (a := 195) (b := 196) from14452_len195 from14647_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14062_len781 : valid 14062 781 :=
  join (a := 390) (b := 391) from14062_len390 from14452_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14843_len195 : valid 14843 195 :=
  block_sound 14843 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15038_len196 : valid 15038 196 :=
  block_sound 15038 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14843_len391 : valid 14843 391 :=
  join (a := 195) (b := 196) from14843_len195 from15038_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15234_len195 : valid 15234 195 :=
  block_sound 15234 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15429_len196 : valid 15429 196 :=
  block_sound 15429 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15234_len391 : valid 15234 391 :=
  join (a := 195) (b := 196) from15234_len195 from15429_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14843_len782 : valid 14843 782 :=
  join (a := 391) (b := 391) from14843_len391 from15234_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from14062_len1563 : valid 14062 1563 :=
  join (a := 781) (b := 782) from14062_len781 from14843_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12500_len3125 : valid 12500 3125 :=
  join (a := 1562) (b := 1563) from12500_len1562 from14062_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15625_len195 : valid 15625 195 :=
  block_sound 15625 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15820_len195 : valid 15820 195 :=
  block_sound 15820 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15625_len390 : valid 15625 390 :=
  join (a := 195) (b := 195) from15625_len195 from15820_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16015_len195 : valid 16015 195 :=
  block_sound 16015 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16210_len196 : valid 16210 196 :=
  block_sound 16210 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16015_len391 : valid 16015 391 :=
  join (a := 195) (b := 196) from16015_len195 from16210_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15625_len781 : valid 15625 781 :=
  join (a := 390) (b := 391) from15625_len390 from16015_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16406_len195 : valid 16406 195 :=
  block_sound 16406 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16601_len195 : valid 16601 195 :=
  block_sound 16601 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16406_len390 : valid 16406 390 :=
  join (a := 195) (b := 195) from16406_len195 from16601_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16796_len195 : valid 16796 195 :=
  block_sound 16796 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16991_len196 : valid 16991 196 :=
  block_sound 16991 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16796_len391 : valid 16796 391 :=
  join (a := 195) (b := 196) from16796_len195 from16991_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from16406_len781 : valid 16406 781 :=
  join (a := 390) (b := 391) from16406_len390 from16796_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15625_len1562 : valid 15625 1562 :=
  join (a := 781) (b := 781) from15625_len781 from16406_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17187_len195 : valid 17187 195 :=
  block_sound 17187 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17382_len195 : valid 17382 195 :=
  block_sound 17382 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17187_len390 : valid 17187 390 :=
  join (a := 195) (b := 195) from17187_len195 from17382_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17577_len195 : valid 17577 195 :=
  block_sound 17577 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17772_len196 : valid 17772 196 :=
  block_sound 17772 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17577_len391 : valid 17577 391 :=
  join (a := 195) (b := 196) from17577_len195 from17772_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17187_len781 : valid 17187 781 :=
  join (a := 390) (b := 391) from17187_len390 from17577_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17968_len195 : valid 17968 195 :=
  block_sound 17968 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18163_len196 : valid 18163 196 :=
  block_sound 18163 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17968_len391 : valid 17968 391 :=
  join (a := 195) (b := 196) from17968_len195 from18163_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18359_len195 : valid 18359 195 :=
  block_sound 18359 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18554_len196 : valid 18554 196 :=
  block_sound 18554 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18359_len391 : valid 18359 391 :=
  join (a := 195) (b := 196) from18359_len195 from18554_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17968_len782 : valid 17968 782 :=
  join (a := 391) (b := 391) from17968_len391 from18359_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from17187_len1563 : valid 17187 1563 :=
  join (a := 781) (b := 782) from17187_len781 from17968_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from15625_len3125 : valid 15625 3125 :=
  join (a := 1562) (b := 1563) from15625_len1562 from17187_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12500_len6250 : valid 12500 6250 :=
  join (a := 3125) (b := 3125) from12500_len3125 from15625_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18750_len195 : valid 18750 195 :=
  block_sound 18750 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18945_len195 : valid 18945 195 :=
  block_sound 18945 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18750_len390 : valid 18750 390 :=
  join (a := 195) (b := 195) from18750_len195 from18945_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19140_len195 : valid 19140 195 :=
  block_sound 19140 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19335_len196 : valid 19335 196 :=
  block_sound 19335 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19140_len391 : valid 19140 391 :=
  join (a := 195) (b := 196) from19140_len195 from19335_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18750_len781 : valid 18750 781 :=
  join (a := 390) (b := 391) from18750_len390 from19140_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19531_len195 : valid 19531 195 :=
  block_sound 19531 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19726_len195 : valid 19726 195 :=
  block_sound 19726 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19531_len390 : valid 19531 390 :=
  join (a := 195) (b := 195) from19531_len195 from19726_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19921_len195 : valid 19921 195 :=
  block_sound 19921 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20116_len196 : valid 20116 196 :=
  block_sound 20116 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19921_len391 : valid 19921 391 :=
  join (a := 195) (b := 196) from19921_len195 from20116_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from19531_len781 : valid 19531 781 :=
  join (a := 390) (b := 391) from19531_len390 from19921_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18750_len1562 : valid 18750 1562 :=
  join (a := 781) (b := 781) from18750_len781 from19531_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20312_len195 : valid 20312 195 :=
  block_sound 20312 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20507_len195 : valid 20507 195 :=
  block_sound 20507 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20312_len390 : valid 20312 390 :=
  join (a := 195) (b := 195) from20312_len195 from20507_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20702_len195 : valid 20702 195 :=
  block_sound 20702 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20897_len196 : valid 20897 196 :=
  block_sound 20897 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20702_len391 : valid 20702 391 :=
  join (a := 195) (b := 196) from20702_len195 from20897_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20312_len781 : valid 20312 781 :=
  join (a := 390) (b := 391) from20312_len390 from20702_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21093_len195 : valid 21093 195 :=
  block_sound 21093 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21288_len196 : valid 21288 196 :=
  block_sound 21288 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21093_len391 : valid 21093 391 :=
  join (a := 195) (b := 196) from21093_len195 from21288_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21484_len195 : valid 21484 195 :=
  block_sound 21484 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21679_len196 : valid 21679 196 :=
  block_sound 21679 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21484_len391 : valid 21484 391 :=
  join (a := 195) (b := 196) from21484_len195 from21679_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21093_len782 : valid 21093 782 :=
  join (a := 391) (b := 391) from21093_len391 from21484_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from20312_len1563 : valid 20312 1563 :=
  join (a := 781) (b := 782) from20312_len781 from21093_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18750_len3125 : valid 18750 3125 :=
  join (a := 1562) (b := 1563) from18750_len1562 from20312_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21875_len195 : valid 21875 195 :=
  block_sound 21875 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from22070_len195 : valid 22070 195 :=
  block_sound 22070 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21875_len390 : valid 21875 390 :=
  join (a := 195) (b := 195) from21875_len195 from22070_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from22265_len195 : valid 22265 195 :=
  block_sound 22265 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from22460_len196 : valid 22460 196 :=
  block_sound 22460 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from22265_len391 : valid 22265 391 :=
  join (a := 195) (b := 196) from22265_len195 from22460_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21875_len781 : valid 21875 781 :=
  join (a := 390) (b := 391) from21875_len390 from22265_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from22656_len195 : valid 22656 195 :=
  block_sound 22656 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from22851_len195 : valid 22851 195 :=
  block_sound 22851 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from22656_len390 : valid 22656 390 :=
  join (a := 195) (b := 195) from22656_len195 from22851_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23046_len195 : valid 23046 195 :=
  block_sound 23046 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23241_len196 : valid 23241 196 :=
  block_sound 23241 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23046_len391 : valid 23046 391 :=
  join (a := 195) (b := 196) from23046_len195 from23241_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from22656_len781 : valid 22656 781 :=
  join (a := 390) (b := 391) from22656_len390 from23046_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21875_len1562 : valid 21875 1562 :=
  join (a := 781) (b := 781) from21875_len781 from22656_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23437_len195 : valid 23437 195 :=
  block_sound 23437 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23632_len195 : valid 23632 195 :=
  block_sound 23632 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23437_len390 : valid 23437 390 :=
  join (a := 195) (b := 195) from23437_len195 from23632_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23827_len195 : valid 23827 195 :=
  block_sound 23827 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from24022_len196 : valid 24022 196 :=
  block_sound 24022 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23827_len391 : valid 23827 391 :=
  join (a := 195) (b := 196) from23827_len195 from24022_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23437_len781 : valid 23437 781 :=
  join (a := 390) (b := 391) from23437_len390 from23827_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from24218_len195 : valid 24218 195 :=
  block_sound 24218 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from24413_len196 : valid 24413 196 :=
  block_sound 24413 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from24218_len391 : valid 24218 391 :=
  join (a := 195) (b := 196) from24218_len195 from24413_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from24609_len195 : valid 24609 195 :=
  block_sound 24609 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from24804_len196 : valid 24804 196 :=
  block_sound 24804 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from24609_len391 : valid 24609 391 :=
  join (a := 195) (b := 196) from24609_len195 from24804_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from24218_len782 : valid 24218 782 :=
  join (a := 391) (b := 391) from24218_len391 from24609_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from23437_len1563 : valid 23437 1563 :=
  join (a := 781) (b := 782) from23437_len781 from24218_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from21875_len3125 : valid 21875 3125 :=
  join (a := 1562) (b := 1563) from21875_len1562 from23437_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from18750_len6250 : valid 18750 6250 :=
  join (a := 3125) (b := 3125) from18750_len3125 from21875_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from12500_len12500 : valid 12500 12500 :=
  join (a := 6250) (b := 6250) from12500_len6250 from18750_len6250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len24999 : valid 1 24999 :=
  join (a := 12499) (b := 12500) from1_len12499 from12500_len12500

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25000_len195 : valid 25000 195 :=
  block_sound 25000 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25195_len195 : valid 25195 195 :=
  block_sound 25195 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25000_len390 : valid 25000 390 :=
  join (a := 195) (b := 195) from25000_len195 from25195_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25390_len195 : valid 25390 195 :=
  block_sound 25390 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25585_len196 : valid 25585 196 :=
  block_sound 25585 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25390_len391 : valid 25390 391 :=
  join (a := 195) (b := 196) from25390_len195 from25585_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25000_len781 : valid 25000 781 :=
  join (a := 390) (b := 391) from25000_len390 from25390_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25781_len195 : valid 25781 195 :=
  block_sound 25781 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25976_len195 : valid 25976 195 :=
  block_sound 25976 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25781_len390 : valid 25781 390 :=
  join (a := 195) (b := 195) from25781_len195 from25976_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26171_len195 : valid 26171 195 :=
  block_sound 26171 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26366_len196 : valid 26366 196 :=
  block_sound 26366 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26171_len391 : valid 26171 391 :=
  join (a := 195) (b := 196) from26171_len195 from26366_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25781_len781 : valid 25781 781 :=
  join (a := 390) (b := 391) from25781_len390 from26171_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25000_len1562 : valid 25000 1562 :=
  join (a := 781) (b := 781) from25000_len781 from25781_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26562_len195 : valid 26562 195 :=
  block_sound 26562 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26757_len195 : valid 26757 195 :=
  block_sound 26757 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26562_len390 : valid 26562 390 :=
  join (a := 195) (b := 195) from26562_len195 from26757_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26952_len195 : valid 26952 195 :=
  block_sound 26952 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from27147_len196 : valid 27147 196 :=
  block_sound 27147 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26952_len391 : valid 26952 391 :=
  join (a := 195) (b := 196) from26952_len195 from27147_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26562_len781 : valid 26562 781 :=
  join (a := 390) (b := 391) from26562_len390 from26952_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from27343_len195 : valid 27343 195 :=
  block_sound 27343 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from27538_len195 : valid 27538 195 :=
  block_sound 27538 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from27343_len390 : valid 27343 390 :=
  join (a := 195) (b := 195) from27343_len195 from27538_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from27733_len195 : valid 27733 195 :=
  block_sound 27733 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from27928_len196 : valid 27928 196 :=
  block_sound 27928 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from27733_len391 : valid 27733 391 :=
  join (a := 195) (b := 196) from27733_len195 from27928_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from27343_len781 : valid 27343 781 :=
  join (a := 390) (b := 391) from27343_len390 from27733_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from26562_len1562 : valid 26562 1562 :=
  join (a := 781) (b := 781) from26562_len781 from27343_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25000_len3124 : valid 25000 3124 :=
  join (a := 1562) (b := 1562) from25000_len1562 from26562_len1562

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28124_len195 : valid 28124 195 :=
  block_sound 28124 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28319_len195 : valid 28319 195 :=
  block_sound 28319 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28124_len390 : valid 28124 390 :=
  join (a := 195) (b := 195) from28124_len195 from28319_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28514_len195 : valid 28514 195 :=
  block_sound 28514 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28709_len196 : valid 28709 196 :=
  block_sound 28709 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28514_len391 : valid 28514 391 :=
  join (a := 195) (b := 196) from28514_len195 from28709_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28124_len781 : valid 28124 781 :=
  join (a := 390) (b := 391) from28124_len390 from28514_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28905_len195 : valid 28905 195 :=
  block_sound 28905 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29100_len195 : valid 29100 195 :=
  block_sound 29100 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28905_len390 : valid 28905 390 :=
  join (a := 195) (b := 195) from28905_len195 from29100_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29295_len195 : valid 29295 195 :=
  block_sound 29295 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29490_len196 : valid 29490 196 :=
  block_sound 29490 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29295_len391 : valid 29295 391 :=
  join (a := 195) (b := 196) from29295_len195 from29490_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28905_len781 : valid 28905 781 :=
  join (a := 390) (b := 391) from28905_len390 from29295_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28124_len1562 : valid 28124 1562 :=
  join (a := 781) (b := 781) from28124_len781 from28905_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29686_len195 : valid 29686 195 :=
  block_sound 29686 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29881_len195 : valid 29881 195 :=
  block_sound 29881 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29686_len390 : valid 29686 390 :=
  join (a := 195) (b := 195) from29686_len195 from29881_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30076_len195 : valid 30076 195 :=
  block_sound 30076 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30271_len196 : valid 30271 196 :=
  block_sound 30271 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30076_len391 : valid 30076 391 :=
  join (a := 195) (b := 196) from30076_len195 from30271_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29686_len781 : valid 29686 781 :=
  join (a := 390) (b := 391) from29686_len390 from30076_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30467_len195 : valid 30467 195 :=
  block_sound 30467 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30662_len196 : valid 30662 196 :=
  block_sound 30662 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30467_len391 : valid 30467 391 :=
  join (a := 195) (b := 196) from30467_len195 from30662_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30858_len195 : valid 30858 195 :=
  block_sound 30858 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31053_len196 : valid 31053 196 :=
  block_sound 31053 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30858_len391 : valid 30858 391 :=
  join (a := 195) (b := 196) from30858_len195 from31053_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from30467_len782 : valid 30467 782 :=
  join (a := 391) (b := 391) from30467_len391 from30858_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from29686_len1563 : valid 29686 1563 :=
  join (a := 781) (b := 782) from29686_len781 from30467_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from28124_len3125 : valid 28124 3125 :=
  join (a := 1562) (b := 1563) from28124_len1562 from29686_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25000_len6249 : valid 25000 6249 :=
  join (a := 3124) (b := 3125) from25000_len3124 from28124_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31249_len195 : valid 31249 195 :=
  block_sound 31249 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31444_len195 : valid 31444 195 :=
  block_sound 31444 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31249_len390 : valid 31249 390 :=
  join (a := 195) (b := 195) from31249_len195 from31444_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31639_len195 : valid 31639 195 :=
  block_sound 31639 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31834_len196 : valid 31834 196 :=
  block_sound 31834 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31639_len391 : valid 31639 391 :=
  join (a := 195) (b := 196) from31639_len195 from31834_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31249_len781 : valid 31249 781 :=
  join (a := 390) (b := 391) from31249_len390 from31639_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32030_len195 : valid 32030 195 :=
  block_sound 32030 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32225_len195 : valid 32225 195 :=
  block_sound 32225 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32030_len390 : valid 32030 390 :=
  join (a := 195) (b := 195) from32030_len195 from32225_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32420_len195 : valid 32420 195 :=
  block_sound 32420 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32615_len196 : valid 32615 196 :=
  block_sound 32615 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32420_len391 : valid 32420 391 :=
  join (a := 195) (b := 196) from32420_len195 from32615_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32030_len781 : valid 32030 781 :=
  join (a := 390) (b := 391) from32030_len390 from32420_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31249_len1562 : valid 31249 1562 :=
  join (a := 781) (b := 781) from31249_len781 from32030_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32811_len195 : valid 32811 195 :=
  block_sound 32811 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33006_len195 : valid 33006 195 :=
  block_sound 33006 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32811_len390 : valid 32811 390 :=
  join (a := 195) (b := 195) from32811_len195 from33006_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33201_len195 : valid 33201 195 :=
  block_sound 33201 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33396_len196 : valid 33396 196 :=
  block_sound 33396 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33201_len391 : valid 33201 391 :=
  join (a := 195) (b := 196) from33201_len195 from33396_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32811_len781 : valid 32811 781 :=
  join (a := 390) (b := 391) from32811_len390 from33201_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33592_len195 : valid 33592 195 :=
  block_sound 33592 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33787_len196 : valid 33787 196 :=
  block_sound 33787 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33592_len391 : valid 33592 391 :=
  join (a := 195) (b := 196) from33592_len195 from33787_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33983_len195 : valid 33983 195 :=
  block_sound 33983 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34178_len196 : valid 34178 196 :=
  block_sound 34178 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33983_len391 : valid 33983 391 :=
  join (a := 195) (b := 196) from33983_len195 from34178_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from33592_len782 : valid 33592 782 :=
  join (a := 391) (b := 391) from33592_len391 from33983_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from32811_len1563 : valid 32811 1563 :=
  join (a := 781) (b := 782) from32811_len781 from33592_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31249_len3125 : valid 31249 3125 :=
  join (a := 1562) (b := 1563) from31249_len1562 from32811_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34374_len195 : valid 34374 195 :=
  block_sound 34374 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34569_len195 : valid 34569 195 :=
  block_sound 34569 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34374_len390 : valid 34374 390 :=
  join (a := 195) (b := 195) from34374_len195 from34569_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34764_len195 : valid 34764 195 :=
  block_sound 34764 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34959_len196 : valid 34959 196 :=
  block_sound 34959 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34764_len391 : valid 34764 391 :=
  join (a := 195) (b := 196) from34764_len195 from34959_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34374_len781 : valid 34374 781 :=
  join (a := 390) (b := 391) from34374_len390 from34764_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35155_len195 : valid 35155 195 :=
  block_sound 35155 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35350_len195 : valid 35350 195 :=
  block_sound 35350 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35155_len390 : valid 35155 390 :=
  join (a := 195) (b := 195) from35155_len195 from35350_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35545_len195 : valid 35545 195 :=
  block_sound 35545 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35740_len196 : valid 35740 196 :=
  block_sound 35740 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35545_len391 : valid 35545 391 :=
  join (a := 195) (b := 196) from35545_len195 from35740_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35155_len781 : valid 35155 781 :=
  join (a := 390) (b := 391) from35155_len390 from35545_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34374_len1562 : valid 34374 1562 :=
  join (a := 781) (b := 781) from34374_len781 from35155_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35936_len195 : valid 35936 195 :=
  block_sound 35936 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from36131_len195 : valid 36131 195 :=
  block_sound 36131 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35936_len390 : valid 35936 390 :=
  join (a := 195) (b := 195) from35936_len195 from36131_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from36326_len195 : valid 36326 195 :=
  block_sound 36326 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from36521_len196 : valid 36521 196 :=
  block_sound 36521 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from36326_len391 : valid 36326 391 :=
  join (a := 195) (b := 196) from36326_len195 from36521_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35936_len781 : valid 35936 781 :=
  join (a := 390) (b := 391) from35936_len390 from36326_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from36717_len195 : valid 36717 195 :=
  block_sound 36717 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from36912_len196 : valid 36912 196 :=
  block_sound 36912 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from36717_len391 : valid 36717 391 :=
  join (a := 195) (b := 196) from36717_len195 from36912_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37108_len195 : valid 37108 195 :=
  block_sound 37108 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37303_len196 : valid 37303 196 :=
  block_sound 37303 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37108_len391 : valid 37108 391 :=
  join (a := 195) (b := 196) from37108_len195 from37303_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from36717_len782 : valid 36717 782 :=
  join (a := 391) (b := 391) from36717_len391 from37108_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from35936_len1563 : valid 35936 1563 :=
  join (a := 781) (b := 782) from35936_len781 from36717_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from34374_len3125 : valid 34374 3125 :=
  join (a := 1562) (b := 1563) from34374_len1562 from35936_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from31249_len6250 : valid 31249 6250 :=
  join (a := 3125) (b := 3125) from31249_len3125 from34374_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25000_len12499 : valid 25000 12499 :=
  join (a := 6249) (b := 6250) from25000_len6249 from31249_len6250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37499_len195 : valid 37499 195 :=
  block_sound 37499 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37694_len195 : valid 37694 195 :=
  block_sound 37694 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37499_len390 : valid 37499 390 :=
  join (a := 195) (b := 195) from37499_len195 from37694_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37889_len195 : valid 37889 195 :=
  block_sound 37889 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from38084_len196 : valid 38084 196 :=
  block_sound 38084 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37889_len391 : valid 37889 391 :=
  join (a := 195) (b := 196) from37889_len195 from38084_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37499_len781 : valid 37499 781 :=
  join (a := 390) (b := 391) from37499_len390 from37889_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from38280_len195 : valid 38280 195 :=
  block_sound 38280 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from38475_len195 : valid 38475 195 :=
  block_sound 38475 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from38280_len390 : valid 38280 390 :=
  join (a := 195) (b := 195) from38280_len195 from38475_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from38670_len195 : valid 38670 195 :=
  block_sound 38670 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from38865_len196 : valid 38865 196 :=
  block_sound 38865 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from38670_len391 : valid 38670 391 :=
  join (a := 195) (b := 196) from38670_len195 from38865_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from38280_len781 : valid 38280 781 :=
  join (a := 390) (b := 391) from38280_len390 from38670_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37499_len1562 : valid 37499 1562 :=
  join (a := 781) (b := 781) from37499_len781 from38280_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39061_len195 : valid 39061 195 :=
  block_sound 39061 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39256_len195 : valid 39256 195 :=
  block_sound 39256 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39061_len390 : valid 39061 390 :=
  join (a := 195) (b := 195) from39061_len195 from39256_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39451_len195 : valid 39451 195 :=
  block_sound 39451 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39646_len196 : valid 39646 196 :=
  block_sound 39646 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39451_len391 : valid 39451 391 :=
  join (a := 195) (b := 196) from39451_len195 from39646_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39061_len781 : valid 39061 781 :=
  join (a := 390) (b := 391) from39061_len390 from39451_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39842_len195 : valid 39842 195 :=
  block_sound 39842 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40037_len196 : valid 40037 196 :=
  block_sound 40037 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39842_len391 : valid 39842 391 :=
  join (a := 195) (b := 196) from39842_len195 from40037_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40233_len195 : valid 40233 195 :=
  block_sound 40233 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40428_len196 : valid 40428 196 :=
  block_sound 40428 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40233_len391 : valid 40233 391 :=
  join (a := 195) (b := 196) from40233_len195 from40428_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39842_len782 : valid 39842 782 :=
  join (a := 391) (b := 391) from39842_len391 from40233_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from39061_len1563 : valid 39061 1563 :=
  join (a := 781) (b := 782) from39061_len781 from39842_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37499_len3125 : valid 37499 3125 :=
  join (a := 1562) (b := 1563) from37499_len1562 from39061_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40624_len195 : valid 40624 195 :=
  block_sound 40624 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40819_len195 : valid 40819 195 :=
  block_sound 40819 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40624_len390 : valid 40624 390 :=
  join (a := 195) (b := 195) from40624_len195 from40819_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41014_len195 : valid 41014 195 :=
  block_sound 41014 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41209_len196 : valid 41209 196 :=
  block_sound 41209 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41014_len391 : valid 41014 391 :=
  join (a := 195) (b := 196) from41014_len195 from41209_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40624_len781 : valid 40624 781 :=
  join (a := 390) (b := 391) from40624_len390 from41014_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41405_len195 : valid 41405 195 :=
  block_sound 41405 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41600_len195 : valid 41600 195 :=
  block_sound 41600 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41405_len390 : valid 41405 390 :=
  join (a := 195) (b := 195) from41405_len195 from41600_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41795_len195 : valid 41795 195 :=
  block_sound 41795 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41990_len196 : valid 41990 196 :=
  block_sound 41990 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41795_len391 : valid 41795 391 :=
  join (a := 195) (b := 196) from41795_len195 from41990_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from41405_len781 : valid 41405 781 :=
  join (a := 390) (b := 391) from41405_len390 from41795_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40624_len1562 : valid 40624 1562 :=
  join (a := 781) (b := 781) from40624_len781 from41405_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42186_len195 : valid 42186 195 :=
  block_sound 42186 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42381_len195 : valid 42381 195 :=
  block_sound 42381 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42186_len390 : valid 42186 390 :=
  join (a := 195) (b := 195) from42186_len195 from42381_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42576_len195 : valid 42576 195 :=
  block_sound 42576 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42771_len196 : valid 42771 196 :=
  block_sound 42771 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42576_len391 : valid 42576 391 :=
  join (a := 195) (b := 196) from42576_len195 from42771_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42186_len781 : valid 42186 781 :=
  join (a := 390) (b := 391) from42186_len390 from42576_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42967_len195 : valid 42967 195 :=
  block_sound 42967 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43162_len196 : valid 43162 196 :=
  block_sound 43162 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42967_len391 : valid 42967 391 :=
  join (a := 195) (b := 196) from42967_len195 from43162_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43358_len195 : valid 43358 195 :=
  block_sound 43358 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43553_len196 : valid 43553 196 :=
  block_sound 43553 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43358_len391 : valid 43358 391 :=
  join (a := 195) (b := 196) from43358_len195 from43553_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42967_len782 : valid 42967 782 :=
  join (a := 391) (b := 391) from42967_len391 from43358_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from42186_len1563 : valid 42186 1563 :=
  join (a := 781) (b := 782) from42186_len781 from42967_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from40624_len3125 : valid 40624 3125 :=
  join (a := 1562) (b := 1563) from40624_len1562 from42186_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37499_len6250 : valid 37499 6250 :=
  join (a := 3125) (b := 3125) from37499_len3125 from40624_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43749_len195 : valid 43749 195 :=
  block_sound 43749 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43944_len195 : valid 43944 195 :=
  block_sound 43944 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43749_len390 : valid 43749 390 :=
  join (a := 195) (b := 195) from43749_len195 from43944_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44139_len195 : valid 44139 195 :=
  block_sound 44139 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44334_len196 : valid 44334 196 :=
  block_sound 44334 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44139_len391 : valid 44139 391 :=
  join (a := 195) (b := 196) from44139_len195 from44334_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43749_len781 : valid 43749 781 :=
  join (a := 390) (b := 391) from43749_len390 from44139_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44530_len195 : valid 44530 195 :=
  block_sound 44530 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44725_len195 : valid 44725 195 :=
  block_sound 44725 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44530_len390 : valid 44530 390 :=
  join (a := 195) (b := 195) from44530_len195 from44725_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44920_len195 : valid 44920 195 :=
  block_sound 44920 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45115_len196 : valid 45115 196 :=
  block_sound 45115 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44920_len391 : valid 44920 391 :=
  join (a := 195) (b := 196) from44920_len195 from45115_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from44530_len781 : valid 44530 781 :=
  join (a := 390) (b := 391) from44530_len390 from44920_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43749_len1562 : valid 43749 1562 :=
  join (a := 781) (b := 781) from43749_len781 from44530_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45311_len195 : valid 45311 195 :=
  block_sound 45311 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45506_len195 : valid 45506 195 :=
  block_sound 45506 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45311_len390 : valid 45311 390 :=
  join (a := 195) (b := 195) from45311_len195 from45506_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45701_len195 : valid 45701 195 :=
  block_sound 45701 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45896_len196 : valid 45896 196 :=
  block_sound 45896 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45701_len391 : valid 45701 391 :=
  join (a := 195) (b := 196) from45701_len195 from45896_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45311_len781 : valid 45311 781 :=
  join (a := 390) (b := 391) from45311_len390 from45701_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46092_len195 : valid 46092 195 :=
  block_sound 46092 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46287_len196 : valid 46287 196 :=
  block_sound 46287 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46092_len391 : valid 46092 391 :=
  join (a := 195) (b := 196) from46092_len195 from46287_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46483_len195 : valid 46483 195 :=
  block_sound 46483 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46678_len196 : valid 46678 196 :=
  block_sound 46678 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46483_len391 : valid 46483 391 :=
  join (a := 195) (b := 196) from46483_len195 from46678_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46092_len782 : valid 46092 782 :=
  join (a := 391) (b := 391) from46092_len391 from46483_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from45311_len1563 : valid 45311 1563 :=
  join (a := 781) (b := 782) from45311_len781 from46092_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43749_len3125 : valid 43749 3125 :=
  join (a := 1562) (b := 1563) from43749_len1562 from45311_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46874_len195 : valid 46874 195 :=
  block_sound 46874 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from47069_len195 : valid 47069 195 :=
  block_sound 47069 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46874_len390 : valid 46874 390 :=
  join (a := 195) (b := 195) from46874_len195 from47069_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from47264_len195 : valid 47264 195 :=
  block_sound 47264 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from47459_len196 : valid 47459 196 :=
  block_sound 47459 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from47264_len391 : valid 47264 391 :=
  join (a := 195) (b := 196) from47264_len195 from47459_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46874_len781 : valid 46874 781 :=
  join (a := 390) (b := 391) from46874_len390 from47264_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from47655_len195 : valid 47655 195 :=
  block_sound 47655 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from47850_len195 : valid 47850 195 :=
  block_sound 47850 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from47655_len390 : valid 47655 390 :=
  join (a := 195) (b := 195) from47655_len195 from47850_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48045_len195 : valid 48045 195 :=
  block_sound 48045 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48240_len196 : valid 48240 196 :=
  block_sound 48240 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48045_len391 : valid 48045 391 :=
  join (a := 195) (b := 196) from48045_len195 from48240_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from47655_len781 : valid 47655 781 :=
  join (a := 390) (b := 391) from47655_len390 from48045_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46874_len1562 : valid 46874 1562 :=
  join (a := 781) (b := 781) from46874_len781 from47655_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48436_len195 : valid 48436 195 :=
  block_sound 48436 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48631_len195 : valid 48631 195 :=
  block_sound 48631 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48436_len390 : valid 48436 390 :=
  join (a := 195) (b := 195) from48436_len195 from48631_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48826_len195 : valid 48826 195 :=
  block_sound 48826 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49021_len196 : valid 49021 196 :=
  block_sound 49021 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48826_len391 : valid 48826 391 :=
  join (a := 195) (b := 196) from48826_len195 from49021_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48436_len781 : valid 48436 781 :=
  join (a := 390) (b := 391) from48436_len390 from48826_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49217_len195 : valid 49217 195 :=
  block_sound 49217 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49412_len196 : valid 49412 196 :=
  block_sound 49412 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49217_len391 : valid 49217 391 :=
  join (a := 195) (b := 196) from49217_len195 from49412_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49608_len195 : valid 49608 195 :=
  block_sound 49608 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49803_len196 : valid 49803 196 :=
  block_sound 49803 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49608_len391 : valid 49608 391 :=
  join (a := 195) (b := 196) from49608_len195 from49803_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49217_len782 : valid 49217 782 :=
  join (a := 391) (b := 391) from49217_len391 from49608_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from48436_len1563 : valid 48436 1563 :=
  join (a := 781) (b := 782) from48436_len781 from49217_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from46874_len3125 : valid 46874 3125 :=
  join (a := 1562) (b := 1563) from46874_len1562 from48436_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from43749_len6250 : valid 43749 6250 :=
  join (a := 3125) (b := 3125) from43749_len3125 from46874_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from37499_len12500 : valid 37499 12500 :=
  join (a := 6250) (b := 6250) from37499_len6250 from43749_len6250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from25000_len24999 : valid 25000 24999 :=
  join (a := 12499) (b := 12500) from25000_len12499 from37499_len12500

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len49998 : valid 1 49998 :=
  join (a := 24999) (b := 24999) from1_len24999 from25000_len24999

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len195 : valid 49999 195 :=
  block_sound 49999 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from50194_len195 : valid 50194 195 :=
  block_sound 50194 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len390 : valid 49999 390 :=
  join (a := 195) (b := 195) from49999_len195 from50194_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from50389_len195 : valid 50389 195 :=
  block_sound 50389 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from50584_len196 : valid 50584 196 :=
  block_sound 50584 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from50389_len391 : valid 50389 391 :=
  join (a := 195) (b := 196) from50389_len195 from50584_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len781 : valid 49999 781 :=
  join (a := 390) (b := 391) from49999_len390 from50389_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from50780_len195 : valid 50780 195 :=
  block_sound 50780 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from50975_len195 : valid 50975 195 :=
  block_sound 50975 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from50780_len390 : valid 50780 390 :=
  join (a := 195) (b := 195) from50780_len195 from50975_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51170_len195 : valid 51170 195 :=
  block_sound 51170 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51365_len196 : valid 51365 196 :=
  block_sound 51365 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51170_len391 : valid 51170 391 :=
  join (a := 195) (b := 196) from51170_len195 from51365_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from50780_len781 : valid 50780 781 :=
  join (a := 390) (b := 391) from50780_len390 from51170_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len1562 : valid 49999 1562 :=
  join (a := 781) (b := 781) from49999_len781 from50780_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51561_len195 : valid 51561 195 :=
  block_sound 51561 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51756_len195 : valid 51756 195 :=
  block_sound 51756 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51561_len390 : valid 51561 390 :=
  join (a := 195) (b := 195) from51561_len195 from51756_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51951_len195 : valid 51951 195 :=
  block_sound 51951 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from52146_len196 : valid 52146 196 :=
  block_sound 52146 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51951_len391 : valid 51951 391 :=
  join (a := 195) (b := 196) from51951_len195 from52146_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51561_len781 : valid 51561 781 :=
  join (a := 390) (b := 391) from51561_len390 from51951_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from52342_len195 : valid 52342 195 :=
  block_sound 52342 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from52537_len195 : valid 52537 195 :=
  block_sound 52537 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from52342_len390 : valid 52342 390 :=
  join (a := 195) (b := 195) from52342_len195 from52537_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from52732_len195 : valid 52732 195 :=
  block_sound 52732 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from52927_len196 : valid 52927 196 :=
  block_sound 52927 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from52732_len391 : valid 52732 391 :=
  join (a := 195) (b := 196) from52732_len195 from52927_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from52342_len781 : valid 52342 781 :=
  join (a := 390) (b := 391) from52342_len390 from52732_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from51561_len1562 : valid 51561 1562 :=
  join (a := 781) (b := 781) from51561_len781 from52342_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len3124 : valid 49999 3124 :=
  join (a := 1562) (b := 1562) from49999_len1562 from51561_len1562

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53123_len195 : valid 53123 195 :=
  block_sound 53123 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53318_len195 : valid 53318 195 :=
  block_sound 53318 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53123_len390 : valid 53123 390 :=
  join (a := 195) (b := 195) from53123_len195 from53318_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53513_len195 : valid 53513 195 :=
  block_sound 53513 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53708_len196 : valid 53708 196 :=
  block_sound 53708 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53513_len391 : valid 53513 391 :=
  join (a := 195) (b := 196) from53513_len195 from53708_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53123_len781 : valid 53123 781 :=
  join (a := 390) (b := 391) from53123_len390 from53513_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53904_len195 : valid 53904 195 :=
  block_sound 53904 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54099_len195 : valid 54099 195 :=
  block_sound 54099 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53904_len390 : valid 53904 390 :=
  join (a := 195) (b := 195) from53904_len195 from54099_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54294_len195 : valid 54294 195 :=
  block_sound 54294 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54489_len196 : valid 54489 196 :=
  block_sound 54489 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54294_len391 : valid 54294 391 :=
  join (a := 195) (b := 196) from54294_len195 from54489_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53904_len781 : valid 53904 781 :=
  join (a := 390) (b := 391) from53904_len390 from54294_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53123_len1562 : valid 53123 1562 :=
  join (a := 781) (b := 781) from53123_len781 from53904_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54685_len195 : valid 54685 195 :=
  block_sound 54685 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54880_len195 : valid 54880 195 :=
  block_sound 54880 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54685_len390 : valid 54685 390 :=
  join (a := 195) (b := 195) from54685_len195 from54880_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55075_len195 : valid 55075 195 :=
  block_sound 55075 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55270_len196 : valid 55270 196 :=
  block_sound 55270 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55075_len391 : valid 55075 391 :=
  join (a := 195) (b := 196) from55075_len195 from55270_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54685_len781 : valid 54685 781 :=
  join (a := 390) (b := 391) from54685_len390 from55075_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55466_len195 : valid 55466 195 :=
  block_sound 55466 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55661_len196 : valid 55661 196 :=
  block_sound 55661 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55466_len391 : valid 55466 391 :=
  join (a := 195) (b := 196) from55466_len195 from55661_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55857_len195 : valid 55857 195 :=
  block_sound 55857 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56052_len196 : valid 56052 196 :=
  block_sound 56052 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55857_len391 : valid 55857 391 :=
  join (a := 195) (b := 196) from55857_len195 from56052_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from55466_len782 : valid 55466 782 :=
  join (a := 391) (b := 391) from55466_len391 from55857_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from54685_len1563 : valid 54685 1563 :=
  join (a := 781) (b := 782) from54685_len781 from55466_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from53123_len3125 : valid 53123 3125 :=
  join (a := 1562) (b := 1563) from53123_len1562 from54685_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len6249 : valid 49999 6249 :=
  join (a := 3124) (b := 3125) from49999_len3124 from53123_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56248_len195 : valid 56248 195 :=
  block_sound 56248 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56443_len195 : valid 56443 195 :=
  block_sound 56443 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56248_len390 : valid 56248 390 :=
  join (a := 195) (b := 195) from56248_len195 from56443_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56638_len195 : valid 56638 195 :=
  block_sound 56638 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56833_len196 : valid 56833 196 :=
  block_sound 56833 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56638_len391 : valid 56638 391 :=
  join (a := 195) (b := 196) from56638_len195 from56833_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56248_len781 : valid 56248 781 :=
  join (a := 390) (b := 391) from56248_len390 from56638_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57029_len195 : valid 57029 195 :=
  block_sound 57029 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57224_len195 : valid 57224 195 :=
  block_sound 57224 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57029_len390 : valid 57029 390 :=
  join (a := 195) (b := 195) from57029_len195 from57224_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57419_len195 : valid 57419 195 :=
  block_sound 57419 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57614_len196 : valid 57614 196 :=
  block_sound 57614 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57419_len391 : valid 57419 391 :=
  join (a := 195) (b := 196) from57419_len195 from57614_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57029_len781 : valid 57029 781 :=
  join (a := 390) (b := 391) from57029_len390 from57419_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56248_len1562 : valid 56248 1562 :=
  join (a := 781) (b := 781) from56248_len781 from57029_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57810_len195 : valid 57810 195 :=
  block_sound 57810 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58005_len195 : valid 58005 195 :=
  block_sound 58005 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57810_len390 : valid 57810 390 :=
  join (a := 195) (b := 195) from57810_len195 from58005_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58200_len195 : valid 58200 195 :=
  block_sound 58200 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58395_len196 : valid 58395 196 :=
  block_sound 58395 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58200_len391 : valid 58200 391 :=
  join (a := 195) (b := 196) from58200_len195 from58395_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57810_len781 : valid 57810 781 :=
  join (a := 390) (b := 391) from57810_len390 from58200_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58591_len195 : valid 58591 195 :=
  block_sound 58591 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58786_len196 : valid 58786 196 :=
  block_sound 58786 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58591_len391 : valid 58591 391 :=
  join (a := 195) (b := 196) from58591_len195 from58786_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58982_len195 : valid 58982 195 :=
  block_sound 58982 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59177_len196 : valid 59177 196 :=
  block_sound 59177 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58982_len391 : valid 58982 391 :=
  join (a := 195) (b := 196) from58982_len195 from59177_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from58591_len782 : valid 58591 782 :=
  join (a := 391) (b := 391) from58591_len391 from58982_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from57810_len1563 : valid 57810 1563 :=
  join (a := 781) (b := 782) from57810_len781 from58591_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56248_len3125 : valid 56248 3125 :=
  join (a := 1562) (b := 1563) from56248_len1562 from57810_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59373_len195 : valid 59373 195 :=
  block_sound 59373 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59568_len195 : valid 59568 195 :=
  block_sound 59568 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59373_len390 : valid 59373 390 :=
  join (a := 195) (b := 195) from59373_len195 from59568_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59763_len195 : valid 59763 195 :=
  block_sound 59763 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59958_len196 : valid 59958 196 :=
  block_sound 59958 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59763_len391 : valid 59763 391 :=
  join (a := 195) (b := 196) from59763_len195 from59958_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59373_len781 : valid 59373 781 :=
  join (a := 390) (b := 391) from59373_len390 from59763_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60154_len195 : valid 60154 195 :=
  block_sound 60154 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60349_len195 : valid 60349 195 :=
  block_sound 60349 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60154_len390 : valid 60154 390 :=
  join (a := 195) (b := 195) from60154_len195 from60349_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60544_len195 : valid 60544 195 :=
  block_sound 60544 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60739_len196 : valid 60739 196 :=
  block_sound 60739 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60544_len391 : valid 60544 391 :=
  join (a := 195) (b := 196) from60544_len195 from60739_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60154_len781 : valid 60154 781 :=
  join (a := 390) (b := 391) from60154_len390 from60544_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59373_len1562 : valid 59373 1562 :=
  join (a := 781) (b := 781) from59373_len781 from60154_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60935_len195 : valid 60935 195 :=
  block_sound 60935 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from61130_len195 : valid 61130 195 :=
  block_sound 61130 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60935_len390 : valid 60935 390 :=
  join (a := 195) (b := 195) from60935_len195 from61130_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from61325_len195 : valid 61325 195 :=
  block_sound 61325 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from61520_len196 : valid 61520 196 :=
  block_sound 61520 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from61325_len391 : valid 61325 391 :=
  join (a := 195) (b := 196) from61325_len195 from61520_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60935_len781 : valid 60935 781 :=
  join (a := 390) (b := 391) from60935_len390 from61325_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from61716_len195 : valid 61716 195 :=
  block_sound 61716 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from61911_len196 : valid 61911 196 :=
  block_sound 61911 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from61716_len391 : valid 61716 391 :=
  join (a := 195) (b := 196) from61716_len195 from61911_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62107_len195 : valid 62107 195 :=
  block_sound 62107 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62302_len196 : valid 62302 196 :=
  block_sound 62302 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62107_len391 : valid 62107 391 :=
  join (a := 195) (b := 196) from62107_len195 from62302_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from61716_len782 : valid 61716 782 :=
  join (a := 391) (b := 391) from61716_len391 from62107_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from60935_len1563 : valid 60935 1563 :=
  join (a := 781) (b := 782) from60935_len781 from61716_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from59373_len3125 : valid 59373 3125 :=
  join (a := 1562) (b := 1563) from59373_len1562 from60935_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from56248_len6250 : valid 56248 6250 :=
  join (a := 3125) (b := 3125) from56248_len3125 from59373_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len12499 : valid 49999 12499 :=
  join (a := 6249) (b := 6250) from49999_len6249 from56248_len6250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62498_len195 : valid 62498 195 :=
  block_sound 62498 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62693_len195 : valid 62693 195 :=
  block_sound 62693 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62498_len390 : valid 62498 390 :=
  join (a := 195) (b := 195) from62498_len195 from62693_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62888_len195 : valid 62888 195 :=
  block_sound 62888 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from63083_len196 : valid 63083 196 :=
  block_sound 63083 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62888_len391 : valid 62888 391 :=
  join (a := 195) (b := 196) from62888_len195 from63083_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62498_len781 : valid 62498 781 :=
  join (a := 390) (b := 391) from62498_len390 from62888_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from63279_len195 : valid 63279 195 :=
  block_sound 63279 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from63474_len195 : valid 63474 195 :=
  block_sound 63474 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from63279_len390 : valid 63279 390 :=
  join (a := 195) (b := 195) from63279_len195 from63474_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from63669_len195 : valid 63669 195 :=
  block_sound 63669 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from63864_len196 : valid 63864 196 :=
  block_sound 63864 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from63669_len391 : valid 63669 391 :=
  join (a := 195) (b := 196) from63669_len195 from63864_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from63279_len781 : valid 63279 781 :=
  join (a := 390) (b := 391) from63279_len390 from63669_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62498_len1562 : valid 62498 1562 :=
  join (a := 781) (b := 781) from62498_len781 from63279_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64060_len195 : valid 64060 195 :=
  block_sound 64060 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64255_len195 : valid 64255 195 :=
  block_sound 64255 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64060_len390 : valid 64060 390 :=
  join (a := 195) (b := 195) from64060_len195 from64255_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64450_len195 : valid 64450 195 :=
  block_sound 64450 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64645_len196 : valid 64645 196 :=
  block_sound 64645 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64450_len391 : valid 64450 391 :=
  join (a := 195) (b := 196) from64450_len195 from64645_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64060_len781 : valid 64060 781 :=
  join (a := 390) (b := 391) from64060_len390 from64450_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64841_len195 : valid 64841 195 :=
  block_sound 64841 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65036_len196 : valid 65036 196 :=
  block_sound 65036 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64841_len391 : valid 64841 391 :=
  join (a := 195) (b := 196) from64841_len195 from65036_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65232_len195 : valid 65232 195 :=
  block_sound 65232 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65427_len196 : valid 65427 196 :=
  block_sound 65427 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65232_len391 : valid 65232 391 :=
  join (a := 195) (b := 196) from65232_len195 from65427_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64841_len782 : valid 64841 782 :=
  join (a := 391) (b := 391) from64841_len391 from65232_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from64060_len1563 : valid 64060 1563 :=
  join (a := 781) (b := 782) from64060_len781 from64841_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62498_len3125 : valid 62498 3125 :=
  join (a := 1562) (b := 1563) from62498_len1562 from64060_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65623_len195 : valid 65623 195 :=
  block_sound 65623 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65818_len195 : valid 65818 195 :=
  block_sound 65818 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65623_len390 : valid 65623 390 :=
  join (a := 195) (b := 195) from65623_len195 from65818_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66013_len195 : valid 66013 195 :=
  block_sound 66013 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66208_len196 : valid 66208 196 :=
  block_sound 66208 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66013_len391 : valid 66013 391 :=
  join (a := 195) (b := 196) from66013_len195 from66208_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65623_len781 : valid 65623 781 :=
  join (a := 390) (b := 391) from65623_len390 from66013_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66404_len195 : valid 66404 195 :=
  block_sound 66404 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66599_len195 : valid 66599 195 :=
  block_sound 66599 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66404_len390 : valid 66404 390 :=
  join (a := 195) (b := 195) from66404_len195 from66599_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66794_len195 : valid 66794 195 :=
  block_sound 66794 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66989_len196 : valid 66989 196 :=
  block_sound 66989 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66794_len391 : valid 66794 391 :=
  join (a := 195) (b := 196) from66794_len195 from66989_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from66404_len781 : valid 66404 781 :=
  join (a := 390) (b := 391) from66404_len390 from66794_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65623_len1562 : valid 65623 1562 :=
  join (a := 781) (b := 781) from65623_len781 from66404_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67185_len195 : valid 67185 195 :=
  block_sound 67185 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67380_len195 : valid 67380 195 :=
  block_sound 67380 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67185_len390 : valid 67185 390 :=
  join (a := 195) (b := 195) from67185_len195 from67380_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67575_len195 : valid 67575 195 :=
  block_sound 67575 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67770_len196 : valid 67770 196 :=
  block_sound 67770 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67575_len391 : valid 67575 391 :=
  join (a := 195) (b := 196) from67575_len195 from67770_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67185_len781 : valid 67185 781 :=
  join (a := 390) (b := 391) from67185_len390 from67575_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67966_len195 : valid 67966 195 :=
  block_sound 67966 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68161_len196 : valid 68161 196 :=
  block_sound 68161 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67966_len391 : valid 67966 391 :=
  join (a := 195) (b := 196) from67966_len195 from68161_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68357_len195 : valid 68357 195 :=
  block_sound 68357 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68552_len196 : valid 68552 196 :=
  block_sound 68552 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68357_len391 : valid 68357 391 :=
  join (a := 195) (b := 196) from68357_len195 from68552_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67966_len782 : valid 67966 782 :=
  join (a := 391) (b := 391) from67966_len391 from68357_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from67185_len1563 : valid 67185 1563 :=
  join (a := 781) (b := 782) from67185_len781 from67966_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from65623_len3125 : valid 65623 3125 :=
  join (a := 1562) (b := 1563) from65623_len1562 from67185_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62498_len6250 : valid 62498 6250 :=
  join (a := 3125) (b := 3125) from62498_len3125 from65623_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68748_len195 : valid 68748 195 :=
  block_sound 68748 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68943_len195 : valid 68943 195 :=
  block_sound 68943 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68748_len390 : valid 68748 390 :=
  join (a := 195) (b := 195) from68748_len195 from68943_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69138_len195 : valid 69138 195 :=
  block_sound 69138 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69333_len196 : valid 69333 196 :=
  block_sound 69333 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69138_len391 : valid 69138 391 :=
  join (a := 195) (b := 196) from69138_len195 from69333_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68748_len781 : valid 68748 781 :=
  join (a := 390) (b := 391) from68748_len390 from69138_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69529_len195 : valid 69529 195 :=
  block_sound 69529 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69724_len195 : valid 69724 195 :=
  block_sound 69724 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69529_len390 : valid 69529 390 :=
  join (a := 195) (b := 195) from69529_len195 from69724_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69919_len195 : valid 69919 195 :=
  block_sound 69919 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70114_len196 : valid 70114 196 :=
  block_sound 70114 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69919_len391 : valid 69919 391 :=
  join (a := 195) (b := 196) from69919_len195 from70114_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from69529_len781 : valid 69529 781 :=
  join (a := 390) (b := 391) from69529_len390 from69919_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68748_len1562 : valid 68748 1562 :=
  join (a := 781) (b := 781) from68748_len781 from69529_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70310_len195 : valid 70310 195 :=
  block_sound 70310 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70505_len195 : valid 70505 195 :=
  block_sound 70505 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70310_len390 : valid 70310 390 :=
  join (a := 195) (b := 195) from70310_len195 from70505_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70700_len195 : valid 70700 195 :=
  block_sound 70700 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70895_len196 : valid 70895 196 :=
  block_sound 70895 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70700_len391 : valid 70700 391 :=
  join (a := 195) (b := 196) from70700_len195 from70895_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70310_len781 : valid 70310 781 :=
  join (a := 390) (b := 391) from70310_len390 from70700_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71091_len195 : valid 71091 195 :=
  block_sound 71091 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71286_len196 : valid 71286 196 :=
  block_sound 71286 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71091_len391 : valid 71091 391 :=
  join (a := 195) (b := 196) from71091_len195 from71286_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71482_len195 : valid 71482 195 :=
  block_sound 71482 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71677_len196 : valid 71677 196 :=
  block_sound 71677 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71482_len391 : valid 71482 391 :=
  join (a := 195) (b := 196) from71482_len195 from71677_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71091_len782 : valid 71091 782 :=
  join (a := 391) (b := 391) from71091_len391 from71482_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from70310_len1563 : valid 70310 1563 :=
  join (a := 781) (b := 782) from70310_len781 from71091_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68748_len3125 : valid 68748 3125 :=
  join (a := 1562) (b := 1563) from68748_len1562 from70310_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71873_len195 : valid 71873 195 :=
  block_sound 71873 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from72068_len195 : valid 72068 195 :=
  block_sound 72068 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71873_len390 : valid 71873 390 :=
  join (a := 195) (b := 195) from71873_len195 from72068_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from72263_len195 : valid 72263 195 :=
  block_sound 72263 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from72458_len196 : valid 72458 196 :=
  block_sound 72458 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from72263_len391 : valid 72263 391 :=
  join (a := 195) (b := 196) from72263_len195 from72458_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71873_len781 : valid 71873 781 :=
  join (a := 390) (b := 391) from71873_len390 from72263_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from72654_len195 : valid 72654 195 :=
  block_sound 72654 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from72849_len195 : valid 72849 195 :=
  block_sound 72849 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from72654_len390 : valid 72654 390 :=
  join (a := 195) (b := 195) from72654_len195 from72849_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73044_len195 : valid 73044 195 :=
  block_sound 73044 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73239_len196 : valid 73239 196 :=
  block_sound 73239 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73044_len391 : valid 73044 391 :=
  join (a := 195) (b := 196) from73044_len195 from73239_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from72654_len781 : valid 72654 781 :=
  join (a := 390) (b := 391) from72654_len390 from73044_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71873_len1562 : valid 71873 1562 :=
  join (a := 781) (b := 781) from71873_len781 from72654_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73435_len195 : valid 73435 195 :=
  block_sound 73435 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73630_len195 : valid 73630 195 :=
  block_sound 73630 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73435_len390 : valid 73435 390 :=
  join (a := 195) (b := 195) from73435_len195 from73630_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73825_len195 : valid 73825 195 :=
  block_sound 73825 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74020_len196 : valid 74020 196 :=
  block_sound 74020 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73825_len391 : valid 73825 391 :=
  join (a := 195) (b := 196) from73825_len195 from74020_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73435_len781 : valid 73435 781 :=
  join (a := 390) (b := 391) from73435_len390 from73825_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74216_len195 : valid 74216 195 :=
  block_sound 74216 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74411_len196 : valid 74411 196 :=
  block_sound 74411 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74216_len391 : valid 74216 391 :=
  join (a := 195) (b := 196) from74216_len195 from74411_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74607_len195 : valid 74607 195 :=
  block_sound 74607 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74802_len196 : valid 74802 196 :=
  block_sound 74802 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74607_len391 : valid 74607 391 :=
  join (a := 195) (b := 196) from74607_len195 from74802_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74216_len782 : valid 74216 782 :=
  join (a := 391) (b := 391) from74216_len391 from74607_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from73435_len1563 : valid 73435 1563 :=
  join (a := 781) (b := 782) from73435_len781 from74216_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from71873_len3125 : valid 71873 3125 :=
  join (a := 1562) (b := 1563) from71873_len1562 from73435_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from68748_len6250 : valid 68748 6250 :=
  join (a := 3125) (b := 3125) from68748_len3125 from71873_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from62498_len12500 : valid 62498 12500 :=
  join (a := 6250) (b := 6250) from62498_len6250 from68748_len6250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len24999 : valid 49999 24999 :=
  join (a := 12499) (b := 12500) from49999_len12499 from62498_len12500

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74998_len195 : valid 74998 195 :=
  block_sound 74998 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from75193_len195 : valid 75193 195 :=
  block_sound 75193 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74998_len390 : valid 74998 390 :=
  join (a := 195) (b := 195) from74998_len195 from75193_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from75388_len195 : valid 75388 195 :=
  block_sound 75388 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from75583_len196 : valid 75583 196 :=
  block_sound 75583 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from75388_len391 : valid 75388 391 :=
  join (a := 195) (b := 196) from75388_len195 from75583_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74998_len781 : valid 74998 781 :=
  join (a := 390) (b := 391) from74998_len390 from75388_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from75779_len195 : valid 75779 195 :=
  block_sound 75779 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from75974_len195 : valid 75974 195 :=
  block_sound 75974 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from75779_len390 : valid 75779 390 :=
  join (a := 195) (b := 195) from75779_len195 from75974_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76169_len195 : valid 76169 195 :=
  block_sound 76169 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76364_len196 : valid 76364 196 :=
  block_sound 76364 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76169_len391 : valid 76169 391 :=
  join (a := 195) (b := 196) from76169_len195 from76364_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from75779_len781 : valid 75779 781 :=
  join (a := 390) (b := 391) from75779_len390 from76169_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74998_len1562 : valid 74998 1562 :=
  join (a := 781) (b := 781) from74998_len781 from75779_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76560_len195 : valid 76560 195 :=
  block_sound 76560 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76755_len195 : valid 76755 195 :=
  block_sound 76755 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76560_len390 : valid 76560 390 :=
  join (a := 195) (b := 195) from76560_len195 from76755_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76950_len195 : valid 76950 195 :=
  block_sound 76950 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from77145_len196 : valid 77145 196 :=
  block_sound 77145 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76950_len391 : valid 76950 391 :=
  join (a := 195) (b := 196) from76950_len195 from77145_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76560_len781 : valid 76560 781 :=
  join (a := 390) (b := 391) from76560_len390 from76950_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from77341_len195 : valid 77341 195 :=
  block_sound 77341 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from77536_len196 : valid 77536 196 :=
  block_sound 77536 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from77341_len391 : valid 77341 391 :=
  join (a := 195) (b := 196) from77341_len195 from77536_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from77732_len195 : valid 77732 195 :=
  block_sound 77732 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from77927_len196 : valid 77927 196 :=
  block_sound 77927 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from77732_len391 : valid 77732 391 :=
  join (a := 195) (b := 196) from77732_len195 from77927_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from77341_len782 : valid 77341 782 :=
  join (a := 391) (b := 391) from77341_len391 from77732_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from76560_len1563 : valid 76560 1563 :=
  join (a := 781) (b := 782) from76560_len781 from77341_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74998_len3125 : valid 74998 3125 :=
  join (a := 1562) (b := 1563) from74998_len1562 from76560_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78123_len195 : valid 78123 195 :=
  block_sound 78123 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78318_len195 : valid 78318 195 :=
  block_sound 78318 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78123_len390 : valid 78123 390 :=
  join (a := 195) (b := 195) from78123_len195 from78318_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78513_len195 : valid 78513 195 :=
  block_sound 78513 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78708_len196 : valid 78708 196 :=
  block_sound 78708 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78513_len391 : valid 78513 391 :=
  join (a := 195) (b := 196) from78513_len195 from78708_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78123_len781 : valid 78123 781 :=
  join (a := 390) (b := 391) from78123_len390 from78513_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78904_len195 : valid 78904 195 :=
  block_sound 78904 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79099_len195 : valid 79099 195 :=
  block_sound 79099 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78904_len390 : valid 78904 390 :=
  join (a := 195) (b := 195) from78904_len195 from79099_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79294_len195 : valid 79294 195 :=
  block_sound 79294 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79489_len196 : valid 79489 196 :=
  block_sound 79489 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79294_len391 : valid 79294 391 :=
  join (a := 195) (b := 196) from79294_len195 from79489_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78904_len781 : valid 78904 781 :=
  join (a := 390) (b := 391) from78904_len390 from79294_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78123_len1562 : valid 78123 1562 :=
  join (a := 781) (b := 781) from78123_len781 from78904_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79685_len195 : valid 79685 195 :=
  block_sound 79685 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79880_len195 : valid 79880 195 :=
  block_sound 79880 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79685_len390 : valid 79685 390 :=
  join (a := 195) (b := 195) from79685_len195 from79880_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80075_len195 : valid 80075 195 :=
  block_sound 80075 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80270_len196 : valid 80270 196 :=
  block_sound 80270 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80075_len391 : valid 80075 391 :=
  join (a := 195) (b := 196) from80075_len195 from80270_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79685_len781 : valid 79685 781 :=
  join (a := 390) (b := 391) from79685_len390 from80075_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80466_len195 : valid 80466 195 :=
  block_sound 80466 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80661_len196 : valid 80661 196 :=
  block_sound 80661 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80466_len391 : valid 80466 391 :=
  join (a := 195) (b := 196) from80466_len195 from80661_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80857_len195 : valid 80857 195 :=
  block_sound 80857 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81052_len196 : valid 81052 196 :=
  block_sound 81052 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80857_len391 : valid 80857 391 :=
  join (a := 195) (b := 196) from80857_len195 from81052_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from80466_len782 : valid 80466 782 :=
  join (a := 391) (b := 391) from80466_len391 from80857_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from79685_len1563 : valid 79685 1563 :=
  join (a := 781) (b := 782) from79685_len781 from80466_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from78123_len3125 : valid 78123 3125 :=
  join (a := 1562) (b := 1563) from78123_len1562 from79685_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74998_len6250 : valid 74998 6250 :=
  join (a := 3125) (b := 3125) from74998_len3125 from78123_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81248_len195 : valid 81248 195 :=
  block_sound 81248 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81443_len195 : valid 81443 195 :=
  block_sound 81443 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81248_len390 : valid 81248 390 :=
  join (a := 195) (b := 195) from81248_len195 from81443_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81638_len195 : valid 81638 195 :=
  block_sound 81638 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81833_len196 : valid 81833 196 :=
  block_sound 81833 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81638_len391 : valid 81638 391 :=
  join (a := 195) (b := 196) from81638_len195 from81833_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81248_len781 : valid 81248 781 :=
  join (a := 390) (b := 391) from81248_len390 from81638_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82029_len195 : valid 82029 195 :=
  block_sound 82029 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82224_len195 : valid 82224 195 :=
  block_sound 82224 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82029_len390 : valid 82029 390 :=
  join (a := 195) (b := 195) from82029_len195 from82224_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82419_len195 : valid 82419 195 :=
  block_sound 82419 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82614_len196 : valid 82614 196 :=
  block_sound 82614 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82419_len391 : valid 82419 391 :=
  join (a := 195) (b := 196) from82419_len195 from82614_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82029_len781 : valid 82029 781 :=
  join (a := 390) (b := 391) from82029_len390 from82419_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81248_len1562 : valid 81248 1562 :=
  join (a := 781) (b := 781) from81248_len781 from82029_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82810_len195 : valid 82810 195 :=
  block_sound 82810 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83005_len195 : valid 83005 195 :=
  block_sound 83005 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82810_len390 : valid 82810 390 :=
  join (a := 195) (b := 195) from82810_len195 from83005_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83200_len195 : valid 83200 195 :=
  block_sound 83200 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83395_len196 : valid 83395 196 :=
  block_sound 83395 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83200_len391 : valid 83200 391 :=
  join (a := 195) (b := 196) from83200_len195 from83395_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82810_len781 : valid 82810 781 :=
  join (a := 390) (b := 391) from82810_len390 from83200_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83591_len195 : valid 83591 195 :=
  block_sound 83591 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83786_len196 : valid 83786 196 :=
  block_sound 83786 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83591_len391 : valid 83591 391 :=
  join (a := 195) (b := 196) from83591_len195 from83786_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83982_len195 : valid 83982 195 :=
  block_sound 83982 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84177_len196 : valid 84177 196 :=
  block_sound 84177 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83982_len391 : valid 83982 391 :=
  join (a := 195) (b := 196) from83982_len195 from84177_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from83591_len782 : valid 83591 782 :=
  join (a := 391) (b := 391) from83591_len391 from83982_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from82810_len1563 : valid 82810 1563 :=
  join (a := 781) (b := 782) from82810_len781 from83591_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81248_len3125 : valid 81248 3125 :=
  join (a := 1562) (b := 1563) from81248_len1562 from82810_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84373_len195 : valid 84373 195 :=
  block_sound 84373 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84568_len195 : valid 84568 195 :=
  block_sound 84568 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84373_len390 : valid 84373 390 :=
  join (a := 195) (b := 195) from84373_len195 from84568_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84763_len195 : valid 84763 195 :=
  block_sound 84763 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84958_len196 : valid 84958 196 :=
  block_sound 84958 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84763_len391 : valid 84763 391 :=
  join (a := 195) (b := 196) from84763_len195 from84958_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84373_len781 : valid 84373 781 :=
  join (a := 390) (b := 391) from84373_len390 from84763_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85154_len195 : valid 85154 195 :=
  block_sound 85154 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85349_len195 : valid 85349 195 :=
  block_sound 85349 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85154_len390 : valid 85154 390 :=
  join (a := 195) (b := 195) from85154_len195 from85349_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85544_len195 : valid 85544 195 :=
  block_sound 85544 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85739_len196 : valid 85739 196 :=
  block_sound 85739 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85544_len391 : valid 85544 391 :=
  join (a := 195) (b := 196) from85544_len195 from85739_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85154_len781 : valid 85154 781 :=
  join (a := 390) (b := 391) from85154_len390 from85544_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84373_len1562 : valid 84373 1562 :=
  join (a := 781) (b := 781) from84373_len781 from85154_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85935_len195 : valid 85935 195 :=
  block_sound 85935 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from86130_len195 : valid 86130 195 :=
  block_sound 86130 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85935_len390 : valid 85935 390 :=
  join (a := 195) (b := 195) from85935_len195 from86130_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from86325_len195 : valid 86325 195 :=
  block_sound 86325 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from86520_len196 : valid 86520 196 :=
  block_sound 86520 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from86325_len391 : valid 86325 391 :=
  join (a := 195) (b := 196) from86325_len195 from86520_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85935_len781 : valid 85935 781 :=
  join (a := 390) (b := 391) from85935_len390 from86325_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from86716_len195 : valid 86716 195 :=
  block_sound 86716 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from86911_len196 : valid 86911 196 :=
  block_sound 86911 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from86716_len391 : valid 86716 391 :=
  join (a := 195) (b := 196) from86716_len195 from86911_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87107_len195 : valid 87107 195 :=
  block_sound 87107 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87302_len196 : valid 87302 196 :=
  block_sound 87302 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87107_len391 : valid 87107 391 :=
  join (a := 195) (b := 196) from87107_len195 from87302_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from86716_len782 : valid 86716 782 :=
  join (a := 391) (b := 391) from86716_len391 from87107_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from85935_len1563 : valid 85935 1563 :=
  join (a := 781) (b := 782) from85935_len781 from86716_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from84373_len3125 : valid 84373 3125 :=
  join (a := 1562) (b := 1563) from84373_len1562 from85935_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from81248_len6250 : valid 81248 6250 :=
  join (a := 3125) (b := 3125) from81248_len3125 from84373_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74998_len12500 : valid 74998 12500 :=
  join (a := 6250) (b := 6250) from74998_len6250 from81248_len6250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87498_len195 : valid 87498 195 :=
  block_sound 87498 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87693_len195 : valid 87693 195 :=
  block_sound 87693 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87498_len390 : valid 87498 390 :=
  join (a := 195) (b := 195) from87498_len195 from87693_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87888_len195 : valid 87888 195 :=
  block_sound 87888 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from88083_len196 : valid 88083 196 :=
  block_sound 88083 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87888_len391 : valid 87888 391 :=
  join (a := 195) (b := 196) from87888_len195 from88083_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87498_len781 : valid 87498 781 :=
  join (a := 390) (b := 391) from87498_len390 from87888_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from88279_len195 : valid 88279 195 :=
  block_sound 88279 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from88474_len195 : valid 88474 195 :=
  block_sound 88474 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from88279_len390 : valid 88279 390 :=
  join (a := 195) (b := 195) from88279_len195 from88474_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from88669_len195 : valid 88669 195 :=
  block_sound 88669 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from88864_len196 : valid 88864 196 :=
  block_sound 88864 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from88669_len391 : valid 88669 391 :=
  join (a := 195) (b := 196) from88669_len195 from88864_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from88279_len781 : valid 88279 781 :=
  join (a := 390) (b := 391) from88279_len390 from88669_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87498_len1562 : valid 87498 1562 :=
  join (a := 781) (b := 781) from87498_len781 from88279_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89060_len195 : valid 89060 195 :=
  block_sound 89060 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89255_len195 : valid 89255 195 :=
  block_sound 89255 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89060_len390 : valid 89060 390 :=
  join (a := 195) (b := 195) from89060_len195 from89255_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89450_len195 : valid 89450 195 :=
  block_sound 89450 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89645_len196 : valid 89645 196 :=
  block_sound 89645 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89450_len391 : valid 89450 391 :=
  join (a := 195) (b := 196) from89450_len195 from89645_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89060_len781 : valid 89060 781 :=
  join (a := 390) (b := 391) from89060_len390 from89450_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89841_len195 : valid 89841 195 :=
  block_sound 89841 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90036_len196 : valid 90036 196 :=
  block_sound 90036 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89841_len391 : valid 89841 391 :=
  join (a := 195) (b := 196) from89841_len195 from90036_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90232_len195 : valid 90232 195 :=
  block_sound 90232 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90427_len196 : valid 90427 196 :=
  block_sound 90427 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90232_len391 : valid 90232 391 :=
  join (a := 195) (b := 196) from90232_len195 from90427_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89841_len782 : valid 89841 782 :=
  join (a := 391) (b := 391) from89841_len391 from90232_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from89060_len1563 : valid 89060 1563 :=
  join (a := 781) (b := 782) from89060_len781 from89841_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87498_len3125 : valid 87498 3125 :=
  join (a := 1562) (b := 1563) from87498_len1562 from89060_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90623_len195 : valid 90623 195 :=
  block_sound 90623 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90818_len195 : valid 90818 195 :=
  block_sound 90818 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90623_len390 : valid 90623 390 :=
  join (a := 195) (b := 195) from90623_len195 from90818_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91013_len195 : valid 91013 195 :=
  block_sound 91013 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91208_len196 : valid 91208 196 :=
  block_sound 91208 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91013_len391 : valid 91013 391 :=
  join (a := 195) (b := 196) from91013_len195 from91208_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90623_len781 : valid 90623 781 :=
  join (a := 390) (b := 391) from90623_len390 from91013_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91404_len195 : valid 91404 195 :=
  block_sound 91404 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91599_len195 : valid 91599 195 :=
  block_sound 91599 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91404_len390 : valid 91404 390 :=
  join (a := 195) (b := 195) from91404_len195 from91599_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91794_len195 : valid 91794 195 :=
  block_sound 91794 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91989_len196 : valid 91989 196 :=
  block_sound 91989 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91794_len391 : valid 91794 391 :=
  join (a := 195) (b := 196) from91794_len195 from91989_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from91404_len781 : valid 91404 781 :=
  join (a := 390) (b := 391) from91404_len390 from91794_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90623_len1562 : valid 90623 1562 :=
  join (a := 781) (b := 781) from90623_len781 from91404_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92185_len195 : valid 92185 195 :=
  block_sound 92185 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92380_len195 : valid 92380 195 :=
  block_sound 92380 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92185_len390 : valid 92185 390 :=
  join (a := 195) (b := 195) from92185_len195 from92380_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92575_len195 : valid 92575 195 :=
  block_sound 92575 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92770_len196 : valid 92770 196 :=
  block_sound 92770 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92575_len391 : valid 92575 391 :=
  join (a := 195) (b := 196) from92575_len195 from92770_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92185_len781 : valid 92185 781 :=
  join (a := 390) (b := 391) from92185_len390 from92575_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92966_len195 : valid 92966 195 :=
  block_sound 92966 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93161_len196 : valid 93161 196 :=
  block_sound 93161 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92966_len391 : valid 92966 391 :=
  join (a := 195) (b := 196) from92966_len195 from93161_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93357_len195 : valid 93357 195 :=
  block_sound 93357 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93552_len196 : valid 93552 196 :=
  block_sound 93552 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93357_len391 : valid 93357 391 :=
  join (a := 195) (b := 196) from93357_len195 from93552_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92966_len782 : valid 92966 782 :=
  join (a := 391) (b := 391) from92966_len391 from93357_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from92185_len1563 : valid 92185 1563 :=
  join (a := 781) (b := 782) from92185_len781 from92966_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from90623_len3125 : valid 90623 3125 :=
  join (a := 1562) (b := 1563) from90623_len1562 from92185_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87498_len6250 : valid 87498 6250 :=
  join (a := 3125) (b := 3125) from87498_len3125 from90623_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93748_len195 : valid 93748 195 :=
  block_sound 93748 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93943_len195 : valid 93943 195 :=
  block_sound 93943 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93748_len390 : valid 93748 390 :=
  join (a := 195) (b := 195) from93748_len195 from93943_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94138_len195 : valid 94138 195 :=
  block_sound 94138 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94333_len196 : valid 94333 196 :=
  block_sound 94333 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94138_len391 : valid 94138 391 :=
  join (a := 195) (b := 196) from94138_len195 from94333_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93748_len781 : valid 93748 781 :=
  join (a := 390) (b := 391) from93748_len390 from94138_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94529_len195 : valid 94529 195 :=
  block_sound 94529 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94724_len195 : valid 94724 195 :=
  block_sound 94724 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94529_len390 : valid 94529 390 :=
  join (a := 195) (b := 195) from94529_len195 from94724_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94919_len195 : valid 94919 195 :=
  block_sound 94919 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95114_len196 : valid 95114 196 :=
  block_sound 95114 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94919_len391 : valid 94919 391 :=
  join (a := 195) (b := 196) from94919_len195 from95114_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from94529_len781 : valid 94529 781 :=
  join (a := 390) (b := 391) from94529_len390 from94919_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93748_len1562 : valid 93748 1562 :=
  join (a := 781) (b := 781) from93748_len781 from94529_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95310_len195 : valid 95310 195 :=
  block_sound 95310 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95505_len195 : valid 95505 195 :=
  block_sound 95505 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95310_len390 : valid 95310 390 :=
  join (a := 195) (b := 195) from95310_len195 from95505_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95700_len195 : valid 95700 195 :=
  block_sound 95700 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95895_len196 : valid 95895 196 :=
  block_sound 95895 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95700_len391 : valid 95700 391 :=
  join (a := 195) (b := 196) from95700_len195 from95895_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95310_len781 : valid 95310 781 :=
  join (a := 390) (b := 391) from95310_len390 from95700_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96091_len195 : valid 96091 195 :=
  block_sound 96091 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96286_len196 : valid 96286 196 :=
  block_sound 96286 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96091_len391 : valid 96091 391 :=
  join (a := 195) (b := 196) from96091_len195 from96286_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96482_len195 : valid 96482 195 :=
  block_sound 96482 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96677_len196 : valid 96677 196 :=
  block_sound 96677 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96482_len391 : valid 96482 391 :=
  join (a := 195) (b := 196) from96482_len195 from96677_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96091_len782 : valid 96091 782 :=
  join (a := 391) (b := 391) from96091_len391 from96482_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from95310_len1563 : valid 95310 1563 :=
  join (a := 781) (b := 782) from95310_len781 from96091_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93748_len3125 : valid 93748 3125 :=
  join (a := 1562) (b := 1563) from93748_len1562 from95310_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96873_len195 : valid 96873 195 :=
  block_sound 96873 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from97068_len195 : valid 97068 195 :=
  block_sound 97068 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96873_len390 : valid 96873 390 :=
  join (a := 195) (b := 195) from96873_len195 from97068_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from97263_len195 : valid 97263 195 :=
  block_sound 97263 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from97458_len196 : valid 97458 196 :=
  block_sound 97458 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from97263_len391 : valid 97263 391 :=
  join (a := 195) (b := 196) from97263_len195 from97458_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96873_len781 : valid 96873 781 :=
  join (a := 390) (b := 391) from96873_len390 from97263_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from97654_len195 : valid 97654 195 :=
  block_sound 97654 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from97849_len195 : valid 97849 195 :=
  block_sound 97849 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from97654_len390 : valid 97654 390 :=
  join (a := 195) (b := 195) from97654_len195 from97849_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98044_len195 : valid 98044 195 :=
  block_sound 98044 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98239_len196 : valid 98239 196 :=
  block_sound 98239 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98044_len391 : valid 98044 391 :=
  join (a := 195) (b := 196) from98044_len195 from98239_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from97654_len781 : valid 97654 781 :=
  join (a := 390) (b := 391) from97654_len390 from98044_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96873_len1562 : valid 96873 1562 :=
  join (a := 781) (b := 781) from96873_len781 from97654_len781

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98435_len195 : valid 98435 195 :=
  block_sound 98435 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98630_len195 : valid 98630 195 :=
  block_sound 98630 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98435_len390 : valid 98435 390 :=
  join (a := 195) (b := 195) from98435_len195 from98630_len195

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98825_len195 : valid 98825 195 :=
  block_sound 98825 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from99020_len196 : valid 99020 196 :=
  block_sound 99020 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98825_len391 : valid 98825 391 :=
  join (a := 195) (b := 196) from98825_len195 from99020_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98435_len781 : valid 98435 781 :=
  join (a := 390) (b := 391) from98435_len390 from98825_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from99216_len195 : valid 99216 195 :=
  block_sound 99216 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from99411_len196 : valid 99411 196 :=
  block_sound 99411 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from99216_len391 : valid 99216 391 :=
  join (a := 195) (b := 196) from99216_len195 from99411_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from99607_len195 : valid 99607 195 :=
  block_sound 99607 195 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from99802_len196 : valid 99802 196 :=
  block_sound 99802 196 (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from99607_len391 : valid 99607 391 :=
  join (a := 195) (b := 196) from99607_len195 from99802_len196

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from99216_len782 : valid 99216 782 :=
  join (a := 391) (b := 391) from99216_len391 from99607_len391

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from98435_len1563 : valid 98435 1563 :=
  join (a := 781) (b := 782) from98435_len781 from99216_len782

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from96873_len3125 : valid 96873 3125 :=
  join (a := 1562) (b := 1563) from96873_len1562 from98435_len1563

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from93748_len6250 : valid 93748 6250 :=
  join (a := 3125) (b := 3125) from93748_len3125 from96873_len3125

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from87498_len12500 : valid 87498 12500 :=
  join (a := 6250) (b := 6250) from87498_len6250 from93748_len6250

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from74998_len25000 : valid 74998 25000 :=
  join (a := 12500) (b := 12500) from74998_len12500 from87498_len12500

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from49999_len49999 : valid 49999 49999 :=
  join (a := 24999) (b := 25000) from49999_len24999 from74998_len25000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem from1_len99997 : valid 1 99997 :=
  join (a := 49998) (b := 49999) from1_len49998 from49999_len49999

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem record_value : OMA.S_oeis_a093811.digitProductSum 99998 = 78735 := by
  let fs := factors 17 99998
  have prod_ok : fs.prod = 99998 := by decide +kernel
  have prime_ok : fs.all (fun p => decide (p < 100000) && primeFlag p) = true := by decide +kernel
  have hp : ∀ p ∈ fs, Nat.Prime p := by
    intro p hm
    have hh := Bool.and_eq_true.mp ((List.all_eq_true.mp prime_ok) p hm)
    exact primeFlag_sound (of_decide_eq_true hh.1) hh.2
  rw [← sumFor_eq 99998 (by decide) fs prod_ok hp]
  decide +kernel

theorem result : OMA.S_oeis_a093811.recordAt 99998 := by
  refine ⟨by decide, ?_⟩
  intro m hm hh
  rw [record_value]
  have e := from1_len99997 (m-1) (by omega)
  rw [show 1 + (m-1) = m by omega] at e
  exact checked_sound (by omega) e

end OMA.A093811FiveDigitRecord

theorem OMA.solution : OMA.R_oeis_a093811_R2_H3_R1.H1 :=
  OMA.A093811FiveDigitRecord.result
