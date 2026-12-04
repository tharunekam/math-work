module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A boundary for logarithmically capped adaptive divisor-pair sieves

The finite test library may depend on both the endpoint and the shift. If
every tested divisor is at most `Nat.log 256 n`, infinitely many endpoints
above 24 pass every paired-divisor lower-bound test. The construction uses
`n = Nat.lcmUpto b`, Chebyshev's upper bound, and the exact common-multiple
boundary. It says nothing about the full divisor count or larger test caps.
-/

@[expose] public section

namespace Erdos647AdaptiveBoundary

/- The following elementary core is copied without changes from the checked
FiniteDivisorBoundary.lean (SHA256
4b02201ba16696fd4f0e59c18c607a0684c754e49215a12d26fadb64c1016f87).
Only the namespace is different. This standalone copy avoids requiring a
serialized local module for the new proof. -/
namespace Core

/-- Positive divisors selected from an arbitrary finite test set. -/
def testedDivisors (D : Finset ℕ) (m : ℕ) : Finset ℕ :=
  D.filter fun d => 0 < d ∧ d ∣ m

/-- Every proper divisor is at most half the positive integer. -/
theorem proper_divisor_le_half {d k : ℕ} (hd : d ∣ k) (hlt : d < k) :
    d ≤ k / 2 := by
  obtain ⟨q, rfl⟩ := hd
  have hq : 2 ≤ q := by
    by_contra h
    have hq' : q = 0 ∨ q = 1 := by omega
    rcases hq' with rfl | rfl <;> simp_all
  have hmul := Nat.mul_le_mul_left d hq
  omega

/-- A simple universal bound: twice the number of divisors is at most `k + 2`. -/
theorem twice_card_divisors_le {k : ℕ} (hk : 0 < k) :
    2 * k.divisors.card ≤ k + 2 := by
  have hs : k.properDivisors ⊆ Finset.Icc 1 (k / 2) := by
    intro d hd
    obtain ⟨hdk, hdlt⟩ := Nat.mem_properDivisors.mp hd
    exact Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_properDivisors hd, proper_divisor_le_half hdk hdlt⟩
  have hc := Finset.card_le_card hs
  have he : k.divisors.card = k.properDivisors.card + 1 := by
    rw [← Nat.insert_self_properDivisors (Nat.ne_of_gt hk)]
    simp
  simp only [Nat.card_Icc] at hc
  omega

theorem testedDivisors_subset_divisors (D : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    testedDivisors D k ⊆ k.divisors := by
  intro d hd
  exact Nat.mem_divisors.mpr
    ⟨(Finset.mem_filter.mp hd).2.2, Nat.ne_of_gt hk⟩

theorem twice_card_testedDivisors_le (D : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    2 * (testedDivisors D k).card ≤ k + 2 := by
  exact (Nat.mul_le_mul_left 2
    (Finset.card_le_card (testedDivisors_subset_divisors D hk))).trans
      (twice_card_divisors_le hk)

/-- On a multiple of every positive tested divisor, subtraction reproduces
the divisibility pattern of the shift itself. -/
theorem testedDivisors_sub_eq (D : Finset ℕ) {n k : ℕ} (hkn : k ≤ n)
    (hn : ∀ d ∈ D, 0 < d → d ∣ n) :
    testedDivisors D (n - k) = testedDivisors D k := by
  ext d
  simp only [testedDivisors, Finset.mem_filter]
  constructor
  · rintro ⟨hd, hdpos, hsub⟩
    exact ⟨hd, hdpos, (Nat.dvd_sub_iff_right hkn (hn d hd hdpos)).mp hsub⟩
  · rintro ⟨hd, hdpos, hdk⟩
    exact ⟨hd, hdpos, (Nat.dvd_sub_iff_right hkn (hn d hd hdpos)).mpr hdk⟩

/-- A common multiple survives every shift up to itself, not merely a fixed
finite prefix, when only the fixed tested divisors are counted. -/
theorem testedDivisors_all_shifts_of_dvd (D : Finset ℕ) (n : ℕ)
    (hn : ∀ d ∈ D, 0 < d → d ∣ n) :
    ∀ k : ℕ, 0 < k → k ≤ n →
      testedDivisors D (n - k) = testedDivisors D k ∧
        2 * (testedDivisors D (n - k)).card ≤ k + 2 := by
  intro k hk hkn
  have he := testedDivisors_sub_eq D hkn hn
  refine ⟨he, ?_⟩
  rw [he]
  exact twice_card_testedDivisors_le D hk

/-- The actual finite certificate that includes complementary divisors. -/
def pairedTestedDivisors (D : Finset ℕ) (m : ℕ) : Finset ℕ :=
  testedDivisors D m ∪ (testedDivisors D m).image (fun d => m / d)

theorem card_pairedTestedDivisors_le (D : Finset ℕ) (m : ℕ) :
    (pairedTestedDivisors D m).card ≤ 2 * (testedDivisors D m).card := by
  have hu := Finset.card_union_le (testedDivisors D m)
    ((testedDivisors D m).image (fun d => m / d))
  have hi := Finset.card_image_le (s := testedDivisors D m) (f := fun d => m / d)
  dsimp [pairedTestedDivisors]
  omega

/-- No paired test can reject a common multiple of the fixed test divisors. -/
theorem paired_sieve_cannot_reject_multiple (D : Finset ℕ) (n : ℕ)
    (hn : ∀ d ∈ D, 0 < d → d ∣ n) :
    ∀ k : ℕ, 0 < k → k ≤ n →
      (pairedTestedDivisors D (n - k)).card ≤ k + 2 := by
  intro k hk hkn
  exact (card_pairedTestedDivisors_le D (n - k)).trans
    ((testedDivisors_all_shifts_of_dvd D n hn k hk hkn).2)

end Core

open Core

/-- A conservative explicit exponential upper bound for the least common
multiple of the first `b` positive integers. -/
theorem lcmUpto_le_256_pow (b : ℕ) : Nat.lcmUpto b ≤ 256 ^ b := by
  have hfour : Real.log 4 = 2 * Real.log 2 := by
    simpa using Real.log_pow 2 2
  have hlarge : Real.log 256 = 8 * Real.log 2 := by
    simpa using Real.log_pow 2 8
  have hconst : Real.log 4 + 4 ≤ Real.log 256 := by
    rw [hfour, hlarge]
    linarith [Real.log_two_gt_d9]
  have hlog : Real.log (Nat.lcmUpto b : ℝ) ≤ Real.log ((256 ^ b : ℕ) : ℝ) := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    calc
      Chebyshev.psi (b : ℝ) ≤ (Real.log 4 + 4) * (b : ℝ) :=
        Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg b)
      _ ≤ Real.log 256 * (b : ℝ) :=
        mul_le_mul_of_nonneg_right hconst (Nat.cast_nonneg b)
      _ = (b : ℝ) * Real.log 256 := mul_comm _ _
  have hL : (0 : ℝ) < Nat.lcmUpto b := by
    exact_mod_cast Nat.lcmUpto_pos b
  have hpow : (0 : ℝ) < ((256 ^ b : ℕ) : ℝ) := by positivity
  exact_mod_cast (Real.log_le_log_iff hL hpow).mp hlog

/-- The direction needed by the sieve argument: at an LCM endpoint its
base-256 logarithm is no larger than the LCM index. -/
theorem log_lcmUpto_le (b : ℕ) : Nat.log 256 (Nat.lcmUpto b) ≤ b := by
  have h := Nat.log_mono_right (b := 256) (lcmUpto_le_256_pow b)
  simpa only [Nat.log_pow (by decide : 1 < 256)] using h

/-- The positive indices themselves divide their least common multiple,
so these endpoints are unbounded. -/
theorem le_lcmUpto {b : ℕ} (hb : 0 < b) : b ≤ Nat.lcmUpto b := by
  apply Nat.le_of_dvd (Nat.lcmUpto_pos b)
  exact Finset.dvd_lcm (f := id) (Finset.mem_Icc.mpr ⟨hb, le_rfl⟩)

/-- At an LCM endpoint, any finite test set below the endpoint logarithm
passes the paired-divisor budget at every positive valid shift. -/
theorem paired_sieve_passes_lcmUpto (b k : ℕ) (D : Finset ℕ)
    (hcap : ∀ d ∈ D, d ≤ Nat.log 256 (Nat.lcmUpto b))
    (hk : 0 < k) (hkn : k ≤ Nat.lcmUpto b) :
    (pairedTestedDivisors D (Nat.lcmUpto b - k)).card ≤ k + 2 := by
  apply paired_sieve_cannot_reject_multiple D (Nat.lcmUpto b) ?_ k hk hkn
  intro d hd hdpos
  exact Finset.dvd_lcm (f := id)
    (Finset.mem_Icc.mpr ⟨hdpos, (hcap d hd).trans (log_lcmUpto_le b)⟩)

/-- Even when its finite library depends arbitrarily on the endpoint and
shift, a paired-divisor sieve capped at `floor(log_256 n)` has infinitely
many endpoints above 24 that it cannot reject at any positive shift. -/
theorem logarithmic_adaptive_paired_sieve_survivors
    (D : ℕ → ℕ → Finset ℕ)
    (hcap : ∀ n k d : ℕ, d ∈ D n k → d ≤ Nat.log 256 n) :
    {n : ℕ | 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (pairedTestedDivisors (D n k) (n - k)).card ≤ k + 2}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro A
  let b := A + 25
  let n := Nat.lcmUpto b
  have hb : 0 < b := by dsimp [b]; omega
  have hbn : b ≤ n := le_lcmUpto hb
  refine ⟨n, ⟨by dsimp [b] at hbn; omega, ?_⟩, by dsimp [b] at hbn; omega⟩
  intro k hk hkn
  exact paired_sieve_passes_lcmUpto b k (D n k) (hcap n k) hk hkn.le

/-- The same result with a separate, endpoint-dependent cap. Neither the
cap nor the selected library is required to be monotone or computable. -/
theorem adaptive_cap_paired_sieve_survivors
    (B : ℕ → ℕ) (D : ℕ → ℕ → Finset ℕ)
    (hB : ∀ n : ℕ, B n ≤ Nat.log 256 n)
    (hD : ∀ n k d : ℕ, d ∈ D n k → d ≤ B n) :
    {n : ℕ | 24 < n ∧ ∀ k : ℕ, 0 < k → k < n →
      (pairedTestedDivisors (D n k) (n - k)).card ≤ k + 2}.Infinite := by
  apply logarithmic_adaptive_paired_sieve_survivors D
  intro n k d hd
  exact (hD n k d hd).trans (hB n)

#print axioms lcmUpto_le_256_pow
#print axioms log_lcmUpto_le
#print axioms paired_sieve_passes_lcmUpto
#print axioms logarithmic_adaptive_paired_sieve_survivors
#print axioms adaptive_cap_paired_sieve_survivors

end Erdos647AdaptiveBoundary
