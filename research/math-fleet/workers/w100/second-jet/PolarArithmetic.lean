import Mathlib

namespace EuclideanMidpointRigidity.PolarHyperplane

/-- Eight scalar rows of the unrestricted quartic distinguish the normal phase from
all seven two-plane, two-normal jet components. -/
theorem harmonic_phase_zero (x0 x1 x2 x3 x4 x5 x6 phase : ℝ)
    (h0 : 4 * x0 + 8 * x1 + 2 * x2 - 8 * x3 - 4 * x4 - 2 * x5 - 2 * x6 + 14 * phase = 0)
    (h1 : -4 * x0 - 8 * x1 - 2 * x2 - 2 * x3 + 4 * x4 - 2 * x5 - 12 * x6 = 0)
    (h2 : 8 * x1 - 20 * x3 + 8 * x4 + 8 * x5 - 12 * x6 - 12 * phase = 0)
    (h3 : 7 * x2 = 0)
    (h4 : -8 * x1 + 3 * x5 + 7 * phase = 0)
    (h5 : -4 * x0 + 6 * x2 = 0)
    (h6 : 4 * x0 - 8 * x1 + 2 * x2 + 8 * x3 - 4 * x4 + 2 * x5 - 2 * x6 - 14 * phase = 0)
    (h7 : 4 * x0 - 8 * x1 + 2 * x2 - 2 * x3 - 4 * x4 - 2 * x5 + 12 * x6 = 0) :
    phase = 0 := by
  linear_combination (43/3248) * h0 + (-10/3248) * h1 + (-42/3248) * h2 + (96/3248) * h3 + (148/3248) * h4 + (-84/3248) * h5 + (-79/3248) * h6 + (-58/3248) * h7

/-- Polarizing the scalar contraction obtained from every rank-one inverse
metric annihilates the entire unrestricted first jet. -/
theorem zero_of_all_rank_one_contractions
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (J : E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (swap12 : ∀ d x y z, J d x y z = J d y x z)
    (swap23 : ∀ d x y z, J d x y z = J d x z y)
    (contract : ∀ x v, 5 * J v x x x = 2 * J x x x v) :
    ∀ d x y z, J d x y z = 0 := by
  have diagonal (x : E) : J x x x x = 0 := by linarith only [contract x x]
  have pure (d x : E) : J d x x x = 0 := by
    have p₁ := diagonal (x + d)
    have m₁ := diagonal (x - d)
    have p₂ := diagonal (x + (d + d))
    have m₂ := diagonal (x - (d + d))
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at p₁ m₁ p₂ m₂
    linarith only [p₁, m₁, p₂, m₂, contract x d,
      swap12 x d x x, swap23 x x d x]
  intro d x y z
  have xyz := pure d ((x+y)+z)
  have xy := pure d (x+y)
  have xz := pure d (x+z)
  have yz := pure d (y+z)
  simp only [map_add, LinearMap.add_apply] at xyz xy xz yz
  linarith only [xyz, xy, xz, yz, pure d x, pure d y, pure d z,
    swap12 d x y z, swap23 d x y z, swap12 d x z y,
    swap23 d y x z, swap12 d y z x]

end EuclideanMidpointRigidity.PolarHyperplane
