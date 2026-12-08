import Mathlib.Tactic

namespace Erdos132.CrossDiameterLens

/-- The squared diameter bound for any two sites in the common lens of a
pair at horizontal coordinates -a and a. All quantities are real. -/
theorem squared_separation_bound (a M x y u v : ℝ)
    (hx₁ : (x - a) ^ 2 + y ^ 2 ≤ M ^ 2)
    (hx₂ : (x + a) ^ 2 + y ^ 2 ≤ M ^ 2)
    (hu₁ : (u - a) ^ 2 + v ^ 2 ≤ M ^ 2)
    (hu₂ : (u + a) ^ 2 + v ^ 2 ≤ M ^ 2) :
    (x-u)^2 + (y-v)^2 ≤ 4 * (M^2 - a^2) := by
  nlinarith [sq_nonneg (x+u), sq_nonneg (y+v)]

/-- A sufficiently long same-group pair excludes all maximum cross edges
whose two endpoints belong to its complement. -/
theorem squared_separation_lt (a M x y u v : ℝ)
    (hgap : 3*M^2 < 4*a^2)
    (hx₁ : (x - a) ^ 2 + y ^ 2 ≤ M ^ 2)
    (hx₂ : (x + a) ^ 2 + y ^ 2 ≤ M ^ 2)
    (hu₁ : (u - a) ^ 2 + v ^ 2 ≤ M ^ 2)
    (hu₂ : (u + a) ^ 2 + v ^ 2 ≤ M ^ 2) :
    (x-u)^2 + (y-v)^2 < M^2 := by
  linarith [squared_separation_bound a M x y u v hx₁ hx₂ hu₁ hu₂]

#print axioms squared_separation_bound
#print axioms squared_separation_lt

end Erdos132.CrossDiameterLens
