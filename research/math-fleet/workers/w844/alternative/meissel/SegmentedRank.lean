import SegmentDonor

/-!
# Segmented prefix ranks for the bounded Legendre evaluator

The bit masks, population count and single-segment identity are from the
segmented sieve by @tushargupta-hy. The exact donor prefix is preserved in
SegmentDonor, from the checked W844 quotient contribution (Git blob
baacfd337d444d751496859f965d829c85869451). This module reuses a whole
segment count at each boundary and reads an arbitrary last partial segment.
-/

namespace W844.SegmentedRank

open Finset H2Masks H2SegT H2Phi H1P2E

noncomputable def part (A size used : ℕ) (primes : List ℕ) : ℕ :=
  ecnt (segTab A size primes % 2 ^ used) used

theorem advanceSegment {k A size used : ℕ} {primes : List ℕ}
    (valid : PrimeList (k - 1) primes) (hk : 3 ≤ k)
    (within : used ≤ size) (small : size ≤ 524286) :
    Fc k (A + used) = Fc k A + part A size used primes := by
  rw [Fc_exact (A := A) (S := size) (t := used) (k := k) (Y := k)
    valid hk (Or.inl rfl) within]
  unfold part
  rw [ecnt_spec (N := size) (Nat.mod_lt _ (Nat.two_pow_pos _)) (within.trans small) within]

noncomputable def boundaries (size : ℕ) (primes : List ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => boundaries size primes b + part (b * size) size size primes

theorem boundaryCount {k size : ℕ} {primes : List ℕ}
    (valid : PrimeList (k - 1) primes) (hk : 3 ≤ k) (small : size ≤ 524286) (b : ℕ) :
    Fc k (b * size) = boundaries size primes b := by
  induction b with
  | zero => simp [Fc, boundaries]
  | succ b ih =>
    change Fc k ((b + 1) * size) = boundaries size primes b + part (b * size) size size primes
    rw [Nat.succ_mul, advanceSegment valid hk (le_refl size) small, ih]

noncomputable def rank (size : ℕ) (primes : List ℕ) (n : ℕ) : ℕ :=
  let oddCount := (n + 1) / 2
  let b := oddCount / size
  boundaries size primes b + part (b * size) size (oddCount % size) primes

theorem roughPhi (p n : ℕ) :
    ((Icc 1 n).filter (fun v => ∀ q ∈ Nat.primesLE p, ¬ q ∣ v)).card = Φ n (p + 1) := by
  unfold Φ
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro primeOnly d hd dTwo divides
    have hprime := Nat.minFac_prime (show d ≠ 1 by omega)
    have hle := Nat.minFac_le (show 0 < d by omega)
    exact primeOnly d.minFac (Nat.mem_primesLE.mpr ⟨by omega, hprime⟩) ((Nat.minFac_dvd d).trans divides)
  · intro allDivisors q hq
    have hle := Nat.le_of_mem_primesLE hq
    exact allDivisors q (by omega) (Nat.prime_of_mem_primesLE hq).two_le

theorem roughRank {p size : ℕ} {primes : List ℕ}
    (valid : PrimeList p primes) (hp : 2 ≤ p) (pos : 0 < size) (small : size ≤ 524286)
    (n : ℕ) :
    ((Icc 1 n).filter (fun v => ∀ q ∈ Nat.primesLE p, ¬ q ∣ v)).card = rank size primes n := by
  have hs : PrimeList ((p + 1) - 1) primes := by simpa using valid
  have hk : 3 ≤ p + 1 := by omega
  rw [roughPhi, phi_Fc hk]
  let t := (n + 1) / 2
  have decomposition : t / size * size + t % size = t := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod t size
  change Fc (p + 1) t = _
  calc
    Fc (p + 1) t = Fc (p + 1) (t / size * size + t % size) := congrArg _ decomposition.symm
    _ = Fc (p + 1) (t / size * size) + part (t / size * size) size (t % size) primes :=
      advanceSegment hs hk (Nat.mod_lt _ pos).le small
    _ = rank size primes n := by
      change Fc (p + 1) (t / size * size) + part (t / size * size) size (t % size) primes =
        boundaries size primes (t / size) + part (t / size * size) size (t % size) primes
      rw [boundaryCount hs hk small]

set_option maxRecDepth 24000
set_option maxHeartbeats 0

/-- Quotient reached by dividing endpoint 1 by the primes 22291 and 331. -/
theorem endpoint1_bounded_leaf :
    ((Icc 1 ((11092009835083 / 22291 : ℕ) / 331)).filter
      (fun v => ∀ q ∈ Nat.primesLE 317, ¬ q ∣ v)).card = 141360 := by
  have valid : PrimeList 317 (H2WheelF.filt 318 H2FL.FL) :=
    H2FL.okF (k := 318) (by decide) (by decide)
  rw [roughRank (size := 65534) valid (by decide) (by decide) (by decide)]
  decide +kernel

/-- Quotient reached by dividing endpoint 2 by the primes 31091 and 337. -/
theorem endpoint2_bounded_leaf :
    ((Icc 1 ((30110134441897 / 31091 : ℕ) / 337)).filter
      (fun v => ∀ q ∈ Nat.primesLE 331, ¬ q ∣ v)).card = 272349 := by
  have valid : PrimeList 331 (H2WheelF.filt 332 H2FL.FL) :=
    H2FL.okF (k := 332) (by decide) (by decide)
  rw [roughRank (size := 65534) valid (by decide) (by decide) (by decide)]
  decide +kernel

#print axioms roughRank
#print axioms endpoint1_bounded_leaf
#print axioms endpoint2_bounded_leaf

end W844.SegmentedRank
