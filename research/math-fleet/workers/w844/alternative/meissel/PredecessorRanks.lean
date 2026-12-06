import BoundedMeissel
import SegmentDonor

/-!
# The two predecessor-rank sums in the Meissel balance

The prime at position i contributes exactly i - 1. Summing this over
a contiguous interval gives a difference of triangular numbers. The
rank certificates below extend the first quotient donor by the remaining
blocks of the second accepted quotient donor, Git blob
e117f5088d11e05d6ac2e71af441a50d09cb13ea. Credits for the original
segmented sieve appear in SegmentDonor.
-/

section
open Finset H2TargetOrd H2SegT H2Pop H2Primes H2Masks H2Phi
namespace H2TargetRank
set_option maxRecDepth 100000 in
def size31110 : (primes 31110).length = 3350 := by decide +kernel
set_option maxRecDepth 100000 in
theorem pi31110 : Nat.primeCounting 31110 = 3350 :=
  (primeCount_list (primes_ok (by decide) (by decide))).trans size31110 
set_option maxRecDepth 100000 in
def seg1703936 : (238579 + classSum (segTab 1665233 131072 (primes 2399) % 2^38703) 24 13 24) % 16777215 = 243713 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1703936 : Fc 2400 1703936 = 243713 :=
  step (t := 38703) fc1665233 (by decide) (by decide) (by decide) seg1703936
set_option maxRecDepth 100000 in
def seg1835008 : (243713 + classSum (segTab 1703936 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 261022 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1835008 : Fc 2400 1835008 = 261022 :=
  step (t := 131072) fc1703936 (by decide) (by decide) (by decide) seg1835008
set_option maxRecDepth 100000 in
def seg1966080 : (261022 + classSum (segTab 1835008 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 278381 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc1966080 : Fc 2400 1966080 = 278381 :=
  step (t := 131072) fc1835008 (by decide) (by decide) (by decide) seg1966080
set_option maxRecDepth 100000 in
def seg2097152 : (278381 + classSum (segTab 1966080 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 295591 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2097152 : Fc 2400 2097152 = 295591 :=
  step (t := 131072) fc1966080 (by decide) (by decide) (by decide) seg2097152
set_option maxRecDepth 100000 in
def seg2228224 : (295591 + classSum (segTab 2097152 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 312729 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2228224 : Fc 2400 2228224 = 312729 :=
  step (t := 131072) fc2097152 (by decide) (by decide) (by decide) seg2228224
set_option maxRecDepth 100000 in
def seg2359296 : (312729 + classSum (segTab 2228224 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 329821 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2359296 : Fc 2400 2359296 = 329821 :=
  step (t := 131072) fc2228224 (by decide) (by decide) (by decide) seg2359296
set_option maxRecDepth 100000 in
def seg2490368 : (329821 + classSum (segTab 2359296 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 346903 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2490368 : Fc 2400 2490368 = 346903 :=
  step (t := 131072) fc2359296 (by decide) (by decide) (by decide) seg2490368
set_option maxRecDepth 100000 in
def seg2621440 : (346903 + classSum (segTab 2490368 131072 (primes 2399) % 2^131072) 24 13 24) % 16777215 = 363839 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2621440 : Fc 2400 2621440 = 363839 :=
  step (t := 131072) fc2490368 (by decide) (by decide) (by decide) seg2621440
set_option maxRecDepth 100000 in
def seg2743635 : (363839 + classSum (segTab 2621440 131072 (primes 2399) % 2^122195) 24 13 24) % 16777215 = 379618 := by decide +kernel
set_option maxRecDepth 100000 in
theorem fc2743635 : Fc 2400 2743635 = 379618 :=
  step (t := 122195) fc2621440 (by decide) (by decide) (by decide) seg2743635
set_option maxRecDepth 100000 in
theorem pi_from_fc {z k a b c n : ℕ} (hk : 3 ≤ k) (hz : z < k^2)
    (hkz : k ≤ z+1) (ha : a = (z+1)/2) (hb : b = k-1)
    (hf : Fc k a = c) (hp : Nat.primeCounting b = n) :
    Nat.primeCounting z = c+n-1 := by
  have h := phi_easy (by omega : 2 ≤ k) hz hkz
  rw [phi_Fc hk, ← ha, ← hb, hf, hp] at h
  omega
set_option maxRecDepth 100000 in
theorem pi5487270 : Nat.primeCounting 5487270 = 379974 :=
  pi_from_fc (z := 5487270) (by decide) (by decide) (by decide) (by decide) (by decide)
    fc2743635 pi2399
end H2TargetRank
end

namespace W844.PredecessorRanks
open Finset

theorem primePrefix (z : ℕ) :
    (∑ p ∈ Nat.primesLE z, Nat.primeCounting (p - 1)) = (Nat.primeCounting z).choose 2 := by
  induction z with
  | zero => decide +kernel
  | succ z ih =>
    by_cases hp : (z + 1).Prime
    · have step : Nat.primesLE (z + 1) = insert (z + 1) (Nat.primesLE z) := by
        rw [Nat.primesLE_succ, if_pos hp]
      have count : Nat.primeCounting (z + 1) = Nat.primeCounting z + 1 := by
        rw [← Nat.primesLE_card_eq_primeCounting, step, card_insert_of_notMem (Nat.notMem_primesLE z),
          Nat.primesLE_card_eq_primeCounting]
      rw [step, sum_insert (Nat.notMem_primesLE z), count, ih]
      simpa only [Nat.add_sub_cancel, Nat.choose_one_right] using (Nat.choose_succ_succ' (Nat.primeCounting z) 1).symm
    · have step : Nat.primesLE (z + 1) = Nat.primesLE z := by rw [Nat.primesLE_succ, if_neg hp]
      have count : Nat.primeCounting (z + 1) = Nat.primeCounting z := by
        rw [← Nat.primesLE_card_eq_primeCounting, step, Nat.primesLE_card_eq_primeCounting]
      rw [step, count]
      exact ih

theorem predecessorSum {y z : ℕ} (hyz : y ≤ z) :
    (∑ p ∈ (Ico (y + 1) (z + 1)).filter Nat.Prime, Nat.primeCounting (p - 1)) =
      (Nat.primeCounting z).choose 2 - (Nat.primeCounting y).choose 2 := by
  have interval : (Ico (y + 1) (z + 1)).filter Nat.Prime = Nat.primesLE z \ Nat.primesLE y := by
    ext p
    simp only [mem_filter, mem_Ico, mem_sdiff, Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨lo, hi⟩, prime⟩
      exact ⟨⟨by omega, prime⟩, fun earlier => (by omega : ¬ p ≤ y) earlier.1⟩
    · rintro ⟨⟨hi, prime⟩, outside⟩
      have lo : y < p := by
        by_contra! wrong
        exact outside ⟨wrong, prime⟩
      exact ⟨⟨by omega, by omega⟩, prime⟩
  have addBack := Finset.sum_sdiff (f := fun p : ℕ => Nat.primeCounting (p - 1))
    (Nat.primesLE_mono hyz)
  rw [primePrefix, primePrefix] at addBack
  rw [interval]
  omega

theorem endpoint1_predecessors :
    (∑ p ∈ (Ico (22301 + 1) (3330466 + 1)).filter Nat.Prime, Nat.primeCounting (p - 1)) = 28541728892 := by
  rw [predecessorSum (by decide : 22301 ≤ 3330466), H2TargetRank.pi3330466, H2TargetRank.pi22301,
    Nat.choose_two_right, Nat.choose_two_right]
  decide +kernel

/-- The quotient equality is the checked W844 H1 contribution at this endpoint. -/
theorem endpoint1_of_rough
    (rough : ((Icc 1 11092009835083).filter (fun n => ∀ p ∈ Nat.primesLE 22301, ¬ p ∣ n)).card = 626147927074)
    (quotient : (∑ p ∈ (Ico (22301 + 1) (3330466 + 1)).filter Nat.Prime,
        (Nat.primeCounting (11092009835083 / p) : ℤ)) = 272207163267) :
    Nat.primeCounting 11092009835083 = 382482495196 := by
  have q : (∑ p ∈ (Ico (22301 + 1) (3330466 + 1)).filter Nat.Prime,
      Nat.primeCounting (11092009835083 / p)) = 272207163267 := by exact_mod_cast quotient
  have balance := BoundedMeissel.prime_count_balance (x := 11092009835083) (y := 22301) (z := 3330466)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [rough, H2TargetRank.pi22301, endpoint1_predecessors, q] at balance
  omega

theorem endpoint2_predecessors :
    (∑ p ∈ (Ico (31110 + 1) (5487270 + 1)).filter Nat.Prime, Nat.primeCounting (p - 1)) = 72184320776 := by
  rw [predecessorSum (by decide : 31110 ≤ 5487270), H2TargetRank.pi5487270, H2TargetRank.pi31110,
    Nat.choose_two_right, Nat.choose_two_right]
  decide +kernel

/-- The quotient equality is the checked W844 H1 contribution at this endpoint. -/
theorem endpoint2_of_rough
    (rough : ((Icc 1 30110134441897).filter (fun n => ∀ p ∈ Nat.primesLE 31110, ¬ p ∣ n)).card = 1645742691408)
    (quotient : (∑ p ∈ (Ico (31110 + 1) (5487270 + 1)).filter Nat.Prime,
        (Nat.primeCounting (30110134441897 / p) : ℤ)) = 714256494025) :
    Nat.primeCounting 30110134441897 = 1003670521508 := by
  have q : (∑ p ∈ (Ico (31110 + 1) (5487270 + 1)).filter Nat.Prime,
      Nat.primeCounting (30110134441897 / p)) = 714256494025 := by exact_mod_cast quotient
  have balance := BoundedMeissel.prime_count_balance (x := 30110134441897) (y := 31110) (z := 5487270)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [rough, H2TargetRank.pi31110, endpoint2_predecessors, q] at balance
  omega

#print axioms predecessorSum
#print axioms endpoint1_predecessors
#print axioms endpoint2_predecessors
#print axioms endpoint1_of_rough
#print axioms endpoint2_of_rough
end W844.PredecessorRanks
