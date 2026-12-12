import Mathlib
import LowAnnularWeightBridge0366
import UniformCounts

/-!
Actual shell proxy mass from the original late critical count bound.

Session `sess-20261211-2239-0366` applies finite Cauchy to the unchanged
marked shell and natural proxy. The pointwise estimate is due to cca8,
and the actual-code critical count theorem is W9061606's. Preserve the
W96/W9061606, 3727, 6b31, 19c7, b52e, e7c4, polarized-9c42, cca8,
c022, 7759, l8f5 and prior mathematical and formalization attribution.
The proxy scale may be any natural number, including zero. These finite
upper estimates do not assert isolation or a registered H2/root result.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AnnularUpperShell0366

open Finset Erdos1191.EndpointTriangle Erdos1191.EndpointScale
open LowAnnularWeightBridge0366 AssignedProxyWeightCCA8

/-- Finite Cauchy and the original pointwise proxy bound on the literal
physical shell. No consistency or mean hypothesis is needed. -/
theorem shell_mass_sq_le_count (b : ℕ → ℕ) (t D : ℕ) :
    4 ^ t * (∑ a ∈ annulus b t (t + 1), proxyWeight D a) ^ 2 ≤
      (count b (t + 1)) ^ 2 * D ^ 2 := by
  classical
  let E := annulus b t (t + 1)
  let w := proxyWeight D
  have hcauchy : (∑ a ∈ E, w a) ^ 2 ≤ E.card * ∑ a ∈ E, (w a) ^ 2 := by
    simpa only [one_mul, one_pow, sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_one]
      using sum_mul_sq_le_sq_mul_sq E (fun _ : ℕ => (1 : ℕ)) w
  have hpoint (a : ℕ) (ha : a ∈ E) : 4 ^ t * (w a) ^ 2 ≤ D ^ 2 := by
    have ha4 : 4 ^ t ≤ a := (mem_filter.mp ha).2.le
    exact (Nat.mul_le_mul_right ((w a) ^ 2) ha4).trans (proxy_weight_upper D a)
  have hsum : 4 ^ t * (∑ a ∈ E, (w a) ^ 2) ≤ E.card * D ^ 2 := by
    calc
      _ = ∑ a ∈ E, 4 ^ t * (w a) ^ 2 := mul_sum E _ _
      _ ≤ ∑ _a ∈ E, D ^ 2 := sum_le_sum hpoint
      _ = E.card * D ^ 2 := by
        simp only [sum_const, nsmul_eq_mul, Nat.cast_id]
  have hcard : E.card ≤ count b (t + 1) := by
    dsimp [E, annulus, count]
    exact card_filter_le _ _
  change 4 ^ t * (∑ a ∈ E, w a) ^ 2 ≤ (count b (t + 1)) ^ 2 * D ^ 2
  calc
    _ ≤ 4 ^ t * (E.card * ∑ a ∈ E, (w a) ^ 2) :=
      Nat.mul_le_mul_left _ hcauchy
    _ = E.card * (4 ^ t * ∑ a ∈ E, (w a) ^ 2) := by ring
    _ ≤ E.card * (E.card * D ^ 2) := Nat.mul_le_mul_left E.card hsum
    _ = E.card ^ 2 * D ^ 2 := by ring
    _ ≤ (count b (t + 1)) ^ 2 * D ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hcard 2)

/-- Original eventual two-sided means give the shell upper estimate at
every permitted late scale. The scale D remains arbitrary, including zero. -/
theorem shell_mass_upper (b : ℕ → ℕ) (code : Consistent b) (m M J t D : ℕ)
    (late : 2 * (J + 1) ≤ t + 1)
    (lower : ∀ k ≥ J, 4 ^ k ≤ m * value b (4 ^ k))
    (upper : ∀ k ≥ J, value b (4 ^ k) ≤ M * 4 ^ k) :
    (t + 1) * (∑ a ∈ annulus b t (t + 1), proxyWeight D a) ^ 2 ≤
      4 * (1067008 * m ^ 2 * M ^ 2 + 1) * D ^ 2 := by
  let X := ∑ a ∈ annulus b t (t + 1), proxyWeight D a
  let A := 1067008 * m ^ 2 * M ^ 2 + 1
  have hshell := shell_mass_sq_le_count b t D
  change 4 ^ t * X ^ 2 ≤ (count b (t + 1)) ^ 2 * D ^ 2 at hshell
  have hcount := Erdos1191.UniformCounts.critical_upper b code m M J (t + 1)
    late lower (upper (t + 1) (by omega))
  change (t + 1) * (count b (t + 1)) ^ 2 ≤ A * 4 ^ (t + 1) at hcount
  change (t + 1) * X ^ 2 ≤ 4 * A * D ^ 2
  apply Nat.le_of_mul_le_mul_left (c := 4 ^ t) _ (Nat.pow_pos (by decide))
  calc
    4 ^ t * ((t + 1) * X ^ 2) = (t + 1) * (4 ^ t * X ^ 2) := by ring
    _ ≤ (t + 1) * ((count b (t + 1)) ^ 2 * D ^ 2) :=
      Nat.mul_le_mul_left (t + 1) hshell
    _ = ((t + 1) * (count b (t + 1)) ^ 2) * D ^ 2 := by ring
    _ ≤ (A * 4 ^ (t + 1)) * D ^ 2 := Nat.mul_le_mul_right _ hcount
    _ = 4 ^ t * (4 * A * D ^ 2) := by rw [pow_succ]; ring

end AnnularUpperShell0366
