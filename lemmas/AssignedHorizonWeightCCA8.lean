import lemmas.EndpointGapInvolution3727
import Init.Data.Nat.Sqrt
import Init.Data.Nat.Div.Lemmas

/-!
# Integer endpoint weight at an assigned horizon

This is the finite integer certificate in equation (42) of session 9c42's weighted
mixed-gap incidence note. Session 6b31 supplies the endpoint-weight framework;
the consistent-code interface and marked-gap identity are from session 3727.
The result is partial research support for the open bounded-positive-means H2.
-/

namespace AssignedHorizonWeightCCA8

/-- A positive lower mark retains a definite endpoint weight at any horizon
between the upper mark and four times that upper mark. -/
theorem assigned_horizon_weight (a y N : Nat) (ha : 0 < a) (hay : a ≤ y)
    (hyN : y ≤ N) (hNy : N < 4 * y) :
    N ^ 2 ≤ 16 * a * y * (Nat.sqrt (N / a)) ^ 2 := by
  let s := Nat.sqrt (N / a)
  have hquot : 0 < N / a := Nat.div_pos (Nat.le_trans hay hyN) ha
  have hsupper : N / a < (s + 1) * (s + 1) := by
    simpa only [s, Nat.succ_eq_add_one] using Nat.lt_succ_sqrt (N / a)
  have hspos : 0 < s := by
    by_cases hz : s = 0
    · simp only [hz, Nat.zero_add, Nat.one_mul] at hsupper
      omega
    · omega
  have hsadd : s + 1 ≤ s + s := by omega
  have hssquare : (s + 1) * (s + 1) ≤ 4 * (s * s) := by
    calc
      (s + 1) * (s + 1) ≤ (s + s) * (s + s) := Nat.mul_le_mul hsadd hsadd
      _ = 4 * (s * s) := by
        simp only [Nat.add_mul, Nat.mul_add]
        omega
  have hNupper : N < (4 * (s * s)) * a :=
    Nat.lt_of_lt_of_le ((Nat.div_lt_iff_lt_mul ha).mp hsupper)
      (Nat.mul_le_mul_right a hssquare)
  calc
    N ^ 2 = N * N := Nat.pow_two N
    _ ≤ ((4 * (s * s)) * a) * (4 * y) :=
      Nat.mul_le_mul (Nat.le_of_lt hNupper) (Nat.le_of_lt hNy)
    _ = 16 * a * y * s ^ 2 := by
      rw [Nat.pow_two]
      change ((4 * (s * s)) * a) * (4 * y) = (4 * 4) * a * y * (s * s)
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-- The same certificate applies to the actual positive gap label of two marked
endpoints. The label lies in the range of the endpoint mean at horizon N. -/
theorem consistent_gap_weight {b : Nat → Nat} (code : EndpointGapInvolution.Consistent b)
    {a y N : Nat} (ha : EndpointGapInvolution.Mark b a)
    (hy : EndpointGapInvolution.Mark b y) (hay : a < y)
    (hyN : y ≤ N) (hNy : N < 4 * y) :
    0 < y - a ∧ y - a ≤ N ∧
      N ^ 2 ≤ 16 * a * y * (Nat.sqrt (N / b (y - a))) ^ 2 := by
  have haPos : 0 < a := by
    obtain ⟨i, hi, hbi, hmark⟩ := ha
    rcases hmark with rfl | rfl <;> omega
  refine ⟨by omega, by omega, ?_⟩
  rw [EndpointGapInvolution.difference code ha hy hay]
  exact assigned_horizon_weight a y N haPos (Nat.le_of_lt hay) hyN hNy

end AssignedHorizonWeightCCA8
