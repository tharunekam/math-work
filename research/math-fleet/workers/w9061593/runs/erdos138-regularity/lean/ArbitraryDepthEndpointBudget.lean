import RegisteredEndpointBudget

namespace OMA.ProgressionPartitions

/-- The per-depth loss C in the number of complementary intervals is
absorbed by the *same* final length reserve at all depths. Here Y = √L
for the common lower bound on every true nested window. -/
theorem arbitrary_depth_endpoint_budget {θ X M p B C Y T : ℝ}
    (θpos : 0 < θ) (small : θ ≤ 1/32) (Xpos : 0 < X)
    (M0 : 0 ≤ M) (B0 : 0 ≤ B) (C0 : 0 ≤ C)
    (reserve : θ⁻¹ ≤ θ*X) (tall : X^2 ≤ T)
    (depth : C ≤ X) (width : X^4 ≤ Y) (primeSize : p ≤ 4*M)
    (number : B*Y ≤ C*p) :
    M/T + B*(2+θ*X) ≤ θ*M := by
  have area : (B*X^3)*X ≤ (4*M)*X := by
    calc
      (B*X^3)*X = B*X^4 := by ring
      _ ≤ B*Y := mul_le_mul_of_nonneg_left width B0
      _ ≤ C*p := number
      _ ≤ C*(4*M) := mul_le_mul_of_nonneg_left primeSize C0
      _ ≤ X*(4*M) := mul_le_mul_of_nonneg_right depth (by positivity)
      _ = (4*M)*X := mul_comm _ _
  have few : B*X^3 ≤ 4*M := by
    by_contra! strict
    exact (not_lt_of_ge area) (mul_lt_mul_of_pos_right strict Xpos)
  exact registered_endpoint_budget θpos small Xpos M0 B0 reserve tall
    (by linarith only [few, M0])

end OMA.ProgressionPartitions
