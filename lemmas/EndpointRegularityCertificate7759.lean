import lemmas.EndpointFinsetBridge7759
import lemmas.EndpointProductBand7759
import DyadicSquareBridge7759

/-!
# Finite regularity certificate for the original endpoint code

Session sess-20261211-2243-7759. This assembles the exact W9061606 endpoint
statistics, the session's List/Finset transport and actual-code product bounds,
and the finite dyadic square bridge. The original W96, W9061606, session 3727,
and session 6b31 mathematical attribution is preserved.

Every mean hypothesis is on the original integer endpoint sum. The lower
certificate retains its denominator as a multiplier, without rational casts
or floors. An interval includes start through K, so its initial square is the
prefix before start. Empty intervals are allowed. This is a finite conditional
regularity estimate, not the open critical-profile contradiction or registered
H2 theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace EndpointRegularityCertificate7759

open FiniteSquareTelescoping7759 DyadicShellIdentity7759 DyadicSquareBridge7759

/-- A denominator-cleared lower product bound telescopes without division.
Zero multipliers and empty intervals are retained in the exact statement. -/
theorem fraction_free_interval_lower (a : Nat → Nat) (start len A c : Nat)
    (hl : ∀ i, i < len →
      A ≤ c * (a (start + i) * prefixSum a (start + i + 1))) :
    A * len ≤ c * (prefixSum a (start + len) ^ 2 - prefixSum a start ^ 2) := by
  have hadd : c * prefixSum a start ^ 2 + A * len ≤
      c * prefixSum a (start + len) ^ 2 := by
    induction len with
    | zero => simp
    | succ len ih =>
      have hprevious := ih (fun i hi => hl i (Nat.lt_trans hi (Nat.lt_succ_self len)))
      have hlast := hl len (Nat.lt_succ_self len)
      have hstep := Nat.mul_le_mul_left c
        (FiniteSquareTelescoping7759.square_step_add_bounds a (start + len)).1
      rw [Nat.mul_add] at hstep
      rw [Nat.mul_succ]
      simpa only [Nat.add_assoc] using
        (show c * prefixSum a start ^ 2 + (A * len + A) ≤
          c * prefixSum a (start + len + 1) ^ 2 by omega)
  rw [Nat.mul_sub_left_distrib]
  omega

/-- Multiplying each scale's exact product band to the final denominator
gives an integer certificate with its full initial-prefix square. -/
theorem dyadic_interval_certificate (F : Nat → Nat) (m M K start : Nat)
    (hstart : start ≤ K + 1)
    (hband : ∀ j, start ≤ j → j ≤ K →
      4 ^ j ≤ 2 * m * F j * cumulative F j ∧
      F j * cumulative F j ≤ 8 * M * 4 ^ j) :
    4 ^ K * (K + 1 - start) ≤
        2 * m * ((cumulative F K) ^ 2 - (before F K start) ^ 2) ∧
    (cumulative F K) ^ 2 - (before F K start) ^ 2 ≤
        16 * M * 4 ^ K * (K + 1 - start) := by
  have hpowers (j : Nat) (hj : j ≤ K) :
      (2 ^ (K - j)) ^ 2 * 4 ^ j = 4 ^ K := by
    have hs (n : Nat) : (2 ^ n) ^ 2 = (4 : Nat) ^ n := by
      rw [← Nat.pow_mul, Nat.mul_comm n 2, Nat.pow_mul]
    rw [hs, ← Nat.pow_add, Nat.sub_add_cancel hj]
  have hscaled (j : Nat) (hs : start ≤ j) (hj : j ≤ K) :
      4 ^ K ≤ 2 * m * product F K j ∧
      product F K j ≤ 8 * M * 4 ^ K := by
    obtain ⟨hlo, hhi⟩ := hband j hs hj
    constructor
    · calc
        4 ^ K = (2 ^ (K - j)) ^ 2 * 4 ^ j := (hpowers j hj).symm
        _ ≤ (2 ^ (K - j)) ^ 2 * (2 * m * F j * cumulative F j) :=
          Nat.mul_le_mul_left _ hlo
        _ = 2 * m * product F K j := by
          simp only [product, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · calc
        product F K j ≤ (2 ^ (K - j)) ^ 2 * (8 * M * 4 ^ j) :=
          Nat.mul_le_mul_left _ hhi
        _ = 8 * M * ((2 ^ (K - j)) ^ 2 * 4 ^ j) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 8 * M * 4 ^ K := by rw [hpowers j hj]
  have hend : start + (K + 1 - start) = K + 1 := by omega
  have hlo := fraction_free_interval_lower (scaled F K) start
    (K + 1 - start) (4 ^ K) (2 * m) (by
      intro i hi
      rw [scaled_product F K (start + i) (by omega)]
      exact (hscaled (start + i) (by omega) (by omega)).1)
  rw [hend, scaled_prefix_at_horizon,
    scaled_prefix_before F K start hstart] at hlo
  have hhi := (horizon_difference_bounds F K start 0 (8 * M * 4 ^ K) hstart
    (fun j hs hj => ⟨Nat.zero_le _, (hscaled j hs hj).2⟩)).2
  refine ⟨hlo, ?_⟩
  simpa only [← Nat.mul_assoc] using hhi

-- ACTUAL_CODE_ASSEMBLY

/-- Original endpoint mean bounds on every included scale give the exact
finite regularity certificate. The lower mean at index j-1 supplies the
product at j; no additional product or two-mark hypothesis is assumed. -/
theorem interval_certificate (b : Nat → Nat)
    (code : Erdos1191.EndpointTriangle.Consistent b) (m M K start : Nat)
    (hpositive : 1 ≤ start) (hstart : start ≤ K + 1)
    (lo : ∀ j, start ≤ j → j ≤ K →
      4 ^ (j - 1) ≤ m * Erdos1191.EndpointTriangle.value b (4 ^ (j - 1)))
    (hi : ∀ j, start ≤ j → j ≤ K →
      Erdos1191.EndpointTriangle.value b (4 ^ j) ≤ M * 4 ^ j) :
    4 ^ K * (K + 1 - start) ≤
        2 * m * ((Erdos1191.EndpointScale.aggregate b K) ^ 2 -
          (before (fun j => Erdos1191.EndpointScale.count b j) K start) ^ 2) ∧
    (Erdos1191.EndpointScale.aggregate b K) ^ 2 -
        (before (fun j => Erdos1191.EndpointScale.count b j) K start) ^ 2 ≤
          16 * M * 4 ^ K * (K + 1 - start) := by
  have hband : ∀ j, start ≤ j → j ≤ K →
      4 ^ j ≤ 2 * m * Erdos1191.EndpointScale.count b j *
        cumulative (fun j => Erdos1191.EndpointScale.count b j) j ∧
      Erdos1191.EndpointScale.count b j *
        cumulative (fun j => Erdos1191.EndpointScale.count b j) j ≤
          8 * M * 4 ^ j := by
    intro j hs hj
    rw [EndpointFinsetBridge7759.cumulative_eq_aggregate b j]
    exact EndpointProductBand7759.product_band b code m M j (by omega)
      (lo j hs hj) (hi j hs hj)
  have h := dyadic_interval_certificate
    (fun j => Erdos1191.EndpointScale.count b j) m M K start hstart hband
  rw [EndpointFinsetBridge7759.cumulative_eq_aggregate b K] at h
  exact h

end EndpointRegularityCertificate7759

#print axioms EndpointRegularityCertificate7759.fraction_free_interval_lower
#print axioms EndpointRegularityCertificate7759.dyadic_interval_certificate
#print axioms EndpointRegularityCertificate7759.interval_certificate
