import SegmentDonor

/-!
# Weighted counts from intersections of signed binary planes

If a prefix of length s has coefficient c, its contribution to entry i is
c precisely when i < s. Transposing the finite sums gives one weight per
entry. Encoding those weights by signed bit planes turns a whole weighted
prefix sum into integer multiples of intersection cardinalities.

The segmented sieve and its population-count primitive are credited to
@tushargupta-hy. The concrete weight blocks are derived from the W844
squarefree expansion in group_leaves.cjs.
-/

namespace W844.WeightedBlock

open Finset H2Seg H2SegT H2Masks H2Pop H2Count H1P2E

def weight : List (ℤ × ℕ) → ℕ → ℤ
  | [], _ => 0
  | (c, bits) :: tail, i => (if bits.testBit i then c else 0) + weight tail i

noncomputable def score (mask n : ℕ) : List (ℤ × ℕ) → ℤ
  | [] => 0
  | (c, bits) :: tail => c * (ecnt (mask &&& bits) n : ℤ) + score mask n tail

theorem transposePrefixes (sieve : Finset ℕ) (queries : Finset ℕ) (coefficient : ℕ → ℤ) :
    (∑ q ∈ queries, coefficient q * ((sieve.filter (· < q)).card : ℤ)) =
      ∑ i ∈ sieve, ∑ q ∈ queries, if i < q then coefficient q else 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [← Finset.sum_filter]
  simp [mul_comm]

theorem onePlane (mask bits n : ℕ) (c : ℤ) :
    (∑ i ∈ (range n).filter (fun i => mask.testBit i = true),
      if bits.testBit i then c else 0) = c * (cntBits (mask &&& bits) n : ℤ) := by
  have inter : ((range n).filter (fun i => mask.testBit i = true)).filter
      (fun i => bits.testBit i = true) = (range n).filter (fun i => (mask &&& bits).testBit i = true) := by
    ext i
    simp only [mem_filter, Nat.testBit_and, Bool.and_eq_true, and_assoc]
  rw [← Finset.sum_filter, inter]
  simp [cntBits, mul_comm]

theorem score_exact {mask n : ℕ} (bound : mask < 2^n) (size : n ≤ 524286)
    (planes : List (ℤ × ℕ)) :
    score mask n planes = ∑ i ∈ (range n).filter (fun i => mask.testBit i = true), weight planes i := by
  induction planes with
  | nil => simp [score, weight]
  | cons p rest ih =>
    rcases p with ⟨c, bits⟩
    simp only [score, weight, Finset.sum_add_distrib, onePlane]
    rw [ecnt_spec (N := n) (lt_of_le_of_lt Nat.and_le_left bound) size le_rfl, ih]

theorem survivors {k base n : ℕ} {primes : List ℕ}
    (valid : PrimeList (k-1) primes) (hk : 3 ≤ k) :
    (range n).filter (fun i => (segTab base n primes).testBit i = true) =
    (range n).filter (fun i => Surv k (2*(base+i)+1)) := by
  ext i
  simp only [mem_filter, mem_range]
  apply and_congr_right
  intro hi
  unfold segTab
  rw [testBit_sieveSeg hi _ _ primePats_valid]
  have fullMask : ((Nat.pow 2 n).sub 1).testBit i = true := by
    change (2 ^ n - 1 : ℕ).testBit i = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  have criterion := surv_iff (n := 2*(base+i)+1) (L := primePats n primes) hk (by omega)
    (primePats_complete (S := n) valid hk)
  exact ⟨fun both => criterion.mp both.2, fun h => ⟨fullMask, criterion.mpr h⟩⟩

theorem segmentScore {k base n : ℕ} {primes : List ℕ} (valid : PrimeList (k-1) primes)
    (hk : 3 ≤ k) (size : n ≤ 524286) (planes : List (ℤ × ℕ)) :
    (∑ i ∈ (range n).filter (fun i => Surv k (2*(base+i)+1)), weight planes i) =
      score (segTab base n primes) n planes := by
  rw [score_exact (H2P2.segTab_lt base n primes) size, survivors valid hk]

set_option maxRecDepth 24000
set_option maxHeartbeats 0

namespace Endpoint1
private def planes : List (ℤ × ℕ) :=
  [(-1, 0xffffffffffffff000000000000000000000000000000000007ffffff00000000),
   (-2, 0xffffffffffffff000000000000000000000000000000000000000000ffffffff),
   (-4, 0xffffffffffffff00000000000000000000000000000000000000000000000000),
   (-8, 0xffffffffffffff00000000000000000000000000000000000000000000000000),
   (-16, 0xffffffffffffff00000000000000000000000000000000000000000000000000),
   (-32, 0xffffffffffffff00000000000000000000000000000000000000000000000000),
   (-64, 0xffffffffffffff00000000000000000000000000000000000000000000000000),
   (-128, 0xffffffffffffffffffffffffffffffffffffffffffffffffff),
   (-512, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff),
   (-1024, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff),
   (-2048, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)]

private def sourceWeights : Array ℤ := #[-3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3714, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3713, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3712, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711, -3711]

theorem read_matches : ∀ j : Fin 256, weight planes j = sourceWeights[j.val]! := by decide +kernel

theorem signed_block :
    (∑ i ∈ (range 256).filter (fun i => Surv 62 (2*(603702+i)+1)), weight planes i) = -245004 := by
  rw [segmentScore (primes := H2WheelF.filt 62 H2FL.FL)
    (H2FL.okF (k := 62) (by decide) (by decide)) (by decide) (by decide)]
  decide +kernel

end Endpoint1

namespace Endpoint2
private def planes : List (ℤ × ℕ) :=
  [(2, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff),
   (8, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff),
   (16, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff),
   (64, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff),
   (128, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff),
   (256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)]

private def sourceWeights : Array ℤ := #[474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474, 474]

theorem read_matches : ∀ j : Fin 256, weight planes j = sourceWeights[j.val]! := by decide +kernel

theorem signed_block :
    (∑ i ∈ (range 256).filter (fun i => Surv 464 (2*(1990220+i)+1)), weight planes i) = 20856 := by
  rw [segmentScore (primes := H2WheelF.filt 464 H2FL.FL)
    (H2FL.okF (k := 464) (by decide) (by decide)) (by decide) (by decide)]
  decide +kernel

end Endpoint2

#print axioms transposePrefixes
#print axioms onePlane
#print axioms score_exact
#print axioms segmentScore
#print axioms Endpoint1.read_matches
#print axioms Endpoint1.signed_block
#print axioms Endpoint2.read_matches
#print axioms Endpoint2.signed_block

end W844.WeightedBlock
