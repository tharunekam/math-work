import Mathlib

namespace W68Erdos552.Spectral

/-- Simplification of the sixth-walk matrix polynomial at one vertex.
Here `d` denotes the number of triangles of the leave through that vertex. -/
theorem sixthDiagonal (k r d : ℤ) :
    let n := k * (k - 1) + 1 + r
    let q := k - 1
    (q ^ 3 + 3 * q ^ 2 + 3 * q * (n - r) + n ^ 2 - 3 * n * r +
      3 * r ^ 2 - 2 * d) - (5 * k - 4) * k * (2 * k - 1) +
      (k - 1) * (6 * k - 3) * k - k * (k - 1) ^ 2 =
      r ^ 2 - (k * (k - 1) + 1) * r + k * (k - 1) ^ 3 - 2 * d := by
  dsimp
  ring

/-- The right side of the aggregate identity as a sum of cubes. -/
theorem totalFactorization (k r : ℤ) :
    let s := k * (k - 1) + 1
    (s + r) * (r ^ 2 - s * r + k * (k - 1) ^ 3) =
      s ^ 3 + r ^ 3 - (s + r) * (k ^ 3 - k + 1) := by
  dsimp
  ring

/-- The order expression is zero for every pair of residues modulo six. -/
theorem totalResidue : ∀ k r : ZMod 6,
    let s := k * (k - 1) + 1
    (s + r) * (r ^ 2 - s * r + k * (k - 1) ^ 3) = 0 := by
  decide

/-- The local expression is even for every possible pair of residues. -/
theorem localResidue : ∀ k r : ZMod 2,
    r ^ 2 - (k * (k - 1) + 1) * r + k * (k - 1) ^ 3 = 0 := by
  decide

end W68Erdos552.Spectral
