/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import DensityRange
import UniformConfigurations

/-!
Density criteria for the chromatic number of an Erdős–Faber–Lovász configuration.
-/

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

/-- Numerical specialization retaining the exact number of blockers in both
sides of the count. Shared vertices belong to four of the thousand cliques. -/
theorem rank_four_order_thousand {V : Type*} (C : Erdos19.EFLConfig V 1000)
    (uniform : ∀ v ∈ C.sharedSet, (cliqueSupport C v).card = 4)
    (size : C.sharedSet.card ≤ 29006) : C.graph.chromaticNumber = 1000 := by
  apply uniform_configuration_of_families C (by decide : 2 ≤ 4) uniform
  intro K rank linear small
  apply uniform_density_by_blocker_count K (by decide) (by decide : 2 ≤ 4) rank linear
  intro t lo hi
  change t ≤ 1328 at hi
  change (K.card - 1 - t) * 16 < (2000 - t) * 659
  omega

end Erdos19Packing
