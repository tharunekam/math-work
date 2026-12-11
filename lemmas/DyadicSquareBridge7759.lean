import DyadicShellIdentity7759
import FiniteSquareTelescoping7759

/-!
# Common-denominator dyadic square bounds

Session sess-20261211-2243-7759. This integrates the two finite modules from
the released session 6b31 dyadic regularity checkpoint, which builds on W96's
endpoint-weight criterion and the earlier session 3727 work. Their
mathematical attribution is preserved.

For a fixed horizon K, the weight at j is F(j) * 2^(K-j). The prefix before
n is therefore the numerator, with denominator 2^K, of the sum over j<n.
The bridge identifies it with the previously proved inclusive cumulative
recurrence and specializes finite square telescoping to the actual products
(2^(K-j))^2 * (F(j) * cumulative F j). Index zero, empty intervals, and zero
profiles are retained. All statements are finite natural-number identities
and inequalities. No rational cast, asymptotic conclusion, registered H2,
or impossibility of the critical Sidon profile is asserted.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DyadicSquareBridge7759

open DyadicShellIdentity7759
open FiniteSquareTelescoping7759

/-- Dyadic weight written over the common denominator 2^K. -/
def scaled (F : Nat → Nat) (K j : Nat) : Nat := F j * 2 ^ (K - j)

/-- Inclusive cumulative numerator through k, rescaled to denominator 2^K. -/
def through (F : Nat → Nat) (K k : Nat) : Nat :=
  2 ^ (K - k) * cumulative F k

/-- The numerator before n; n=0 is the empty prefix. -/
def before (F : Nat → Nat) (K : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => through F K k

/-- The actual new-weight times terminal-prefix product at index j. -/
def product (F : Nat → Nat) (K j : Nat) : Nat :=
  (2 ^ (K - j)) ^ 2 * (F j * cumulative F j)

theorem prefix_eq_sumThrough (a : Nat → Nat) (k : Nat) :
    prefixSum a (k + 1) = sumThrough a k := by
  induction k with
  | zero => simp [prefixSum, sumThrough_zero]
  | succ k ih =>
      rw [prefix_succ, sumThrough_succ, ih]

/-- Exact exponent decomposition, valid at every term of the finite prefix. -/
theorem scaled_term_factor (F : Nat → Nat) (K k j : Nat)
    (hk : k ≤ K) (hj : j ≤ k) :
    scaled F K j = 2 ^ (K - k) * (F j * 2 ^ (k - j)) := by
  have hexp : K - j = (K - k) + (k - j) := by omega
  simp [scaled, hexp, Nat.pow_add, Nat.mul_left_comm]

/-- The before-(k+1) prefix equals the inclusive cumulative numerator at k. -/
theorem scaled_prefix (F : Nat → Nat) (K k : Nat) (hk : k ≤ K) :
    prefixSum (scaled F K) (k + 1) = 2 ^ (K - k) * cumulative F k := by
  rw [prefix_eq_sumThrough]
  have hterms := sumThrough_congr (scaled F K)
    (fun j => 2 ^ (K - k) * (F j * 2 ^ (k - j))) k
    (fun j hj => scaled_term_factor F K k j hk hj)
  rw [hterms, sumThrough_mul, cumulative_eq_weightedPrefix]
  rfl

/-- At the common horizon no extra power-of-two factor remains. -/
theorem scaled_prefix_at_horizon (F : Nat → Nat) (K : Nat) :
    prefixSum (scaled F K) (K + 1) = cumulative F K := by
  simpa using scaled_prefix F K K (Nat.le_refl K)

/-- The explicit prefix-before convention, including its empty case. -/
theorem scaled_prefix_before (F : Nat → Nat) (K n : Nat) (hn : n ≤ K + 1) :
    prefixSum (scaled F K) n = before F K n := by
  cases n with
  | zero => rfl
  | succ k => exact scaled_prefix F K k (by omega)

theorem before_at_horizon (F : Nat → Nat) (K : Nat) :
    before F K (K + 1) = cumulative F K := by
  simp [before, through]

/-- The step product is expressed only in the original counting sequence. -/
theorem scaled_product (F : Nat → Nat) (K j : Nat) (hj : j ≤ K) :
    scaled F K j * prefixSum (scaled F K) (j + 1) = product F K j := by
  rw [scaled_prefix F K j hj]
  simp [scaled, product, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- Exact dyadic square increment, with an explicit prefix before j. -/
theorem square_step_exact (F : Nat → Nat) (K j : Nat) (hj : j ≤ K) :
    (through F K j) ^ 2 = (before F K j) ^ 2 +
      scaled F K j * (through F K j + before F K j) := by
  have h := square_step (scaled F K) j
  rw [scaled_prefix F K j hj,
    scaled_prefix_before F K j (by omega)] at h
  exact h

/-- One and two copies of the actual common-denominator product bound a step. -/
theorem square_step_bounds (F : Nat → Nat) (K j : Nat) (hj : j ≤ K) :
    product F K j ≤ (through F K j) ^ 2 - (before F K j) ^ 2 ∧
    (through F K j) ^ 2 - (before F K j) ^ 2 ≤ 2 * product F K j := by
  have h := FiniteSquareTelescoping7759.square_step_bounds (scaled F K) j
  rw [scaled_product F K j hj, scaled_prefix F K j hj,
    scaled_prefix_before F K j (by omega)] at h
  exact h

/-- Direct finite interval bound for the scaled counting products. The range
is [start,start+len), with the bound on its last included index encoded by
start+len ≤ K+1. No monotonicity of F or positive length is needed. -/
theorem interval_bounds (F : Nat → Nat) (K start len L U : Nat)
    (hrange : start + len ≤ K + 1)
    (h : ∀ i, i < len →
      L ≤ product F K (start + i) ∧ product F K (start + i) ≤ U) :
    (before F K start) ^ 2 + L * len ≤ (before F K (start + len)) ^ 2 ∧
    (before F K (start + len)) ^ 2 ≤ (before F K start) ^ 2 + 2 * U * len := by
  have hprod : ∀ i, i < len →
      L ≤ scaled F K (start + i) * prefixSum (scaled F K) (start + i + 1) ∧
      scaled F K (start + i) * prefixSum (scaled F K) (start + i + 1) ≤ U := by
    intro i hi
    rw [scaled_product F K (start + i) (by omega)]
    exact h i hi
  have hb := interval_square_bounds (scaled F K) start len L U hprod
  rw [scaled_prefix_before F K start (by omega),
    scaled_prefix_before F K (start + len) hrange] at hb
  exact hb

/-- Difference form of the same bound; natural subtraction is justified by
the additive inequalities above rather than assumed to be ring subtraction. -/
theorem interval_difference_bounds (F : Nat → Nat) (K start len L U : Nat)
    (hrange : start + len ≤ K + 1)
    (h : ∀ i, i < len →
      L ≤ product F K (start + i) ∧ product F K (start + i) ≤ U) :
    L * len ≤ (before F K (start + len)) ^ 2 - (before F K start) ^ 2 ∧
    (before F K (start + len)) ^ 2 - (before F K start) ^ 2 ≤ 2 * U * len := by
  have hb := interval_bounds F K start len L U hrange h
  omega

/-- A directly usable final-horizon version, stated with the original F and
cumulative recurrence in every per-step premise and the terminal square. -/
theorem horizon_difference_bounds (F : Nat → Nat) (K start L U : Nat)
    (hstart : start ≤ K + 1)
    (h : ∀ j, start ≤ j → j ≤ K →
      L ≤ (2 ^ (K - j)) ^ 2 * (F j * cumulative F j) ∧
      (2 ^ (K - j)) ^ 2 * (F j * cumulative F j) ≤ U) :
    L * (K + 1 - start) ≤ (cumulative F K) ^ 2 - (before F K start) ^ 2 ∧
    (cumulative F K) ^ 2 - (before F K start) ^ 2 ≤ 2 * U * (K + 1 - start) := by
  have hend : start + (K + 1 - start) = K + 1 := by omega
  have hp : ∀ i, i < K + 1 - start →
      L ≤ product F K (start + i) ∧ product F K (start + i) ≤ U := by
    intro i hi
    exact h (start + i) (by omega) (by omega)
  have hb := interval_difference_bounds F K start (K + 1 - start) L U (by omega) hp
  rw [hend, before_at_horizon] at hb
  exact hb

/-- The empty interval contributes exactly zero, at any starting index. -/
theorem empty_interval (F : Nat → Nat) (K start : Nat) :
    (before F K (start + 0)) ^ 2 - (before F K start) ^ 2 = 0 := by
  simp

/-- All common-denominator quantities vanish for the identically zero profile. -/
theorem zero_profile (K j n : Nat) :
    scaled (fun _ => 0) K j = 0 ∧ product (fun _ => 0) K j = 0 ∧
    before (fun _ => 0) K n = 0 := by
  constructor
  · simp [scaled]
  constructor
  · simp [product]
  cases n with
  | zero => rfl
  | succ k =>
      have hc := (DyadicShellIdentity7759.zero_profile k).1
      simp [before, through, hc]

end DyadicSquareBridge7759

#print axioms DyadicSquareBridge7759.prefix_eq_sumThrough
#print axioms DyadicSquareBridge7759.scaled_term_factor
#print axioms DyadicSquareBridge7759.scaled_prefix
#print axioms DyadicSquareBridge7759.scaled_prefix_at_horizon
#print axioms DyadicSquareBridge7759.scaled_prefix_before
#print axioms DyadicSquareBridge7759.before_at_horizon
#print axioms DyadicSquareBridge7759.scaled_product
#print axioms DyadicSquareBridge7759.square_step_exact
#print axioms DyadicSquareBridge7759.square_step_bounds
#print axioms DyadicSquareBridge7759.interval_bounds
#print axioms DyadicSquareBridge7759.interval_difference_bounds
#print axioms DyadicSquareBridge7759.horizon_difference_bounds
#print axioms DyadicSquareBridge7759.empty_interval
#print axioms DyadicSquareBridge7759.zero_profile
