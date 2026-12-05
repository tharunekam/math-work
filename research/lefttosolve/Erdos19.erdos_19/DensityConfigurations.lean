import DensityRange
import UniformConfigurations

namespace Erdos19Packing

/-- The original graph has chromatic number n when its uniformly shared
vertices satisfy the mobile-blocker density bound. -/
theorem density_configuration_chromaticNumber {V : Type*} {n r : ℕ}
    (C : Erdos19.EFLConfig V n) (hr : 2 ≤ r)
    (uniform : ∀ v ∈ C.sharedSet, (cliqueSupport C v).card = r)
    (cutoff : (C.sharedSet.card - 1 - n) * (r * r) <
      (2 * n - r * ((n - r) / (r - 1))) *
      (n + 1 - ((n - 1) / (r - 1) + (r - 1) * (r - 1)))) :
    C.graph.chromaticNumber = n := by
  apply uniform_configuration_of_families C hr uniform
  intro K rank linear size
  apply uniform_density_range K hr rank linear
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) cutoff

end Erdos19Packing
