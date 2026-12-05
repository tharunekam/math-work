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
import MinimumRange
import UniformConfigurations

/-!
Chromatic numbers for clique configurations with bounded shared-vertex multiplicities.
-/

namespace Erdos19Packing

/-- A range of allowed multiplicities. Any rank occurring after deletion
must obey the numerical cutoff, so the conclusion permits nonuniform inputs. -/
theorem nonuniform_configuration_chromaticNumber {V : Type*} {n r R : ℕ}
    (C : Erdos19.EFLConfig V n) (hr : 2 ≤ r)
    (bounds : ∀ v ∈ C.sharedSet, r ≤ (cliqueSupport C v).card ∧ (cliqueSupport C v).card ≤ R)
    (cutoff : ∀ t, r ≤ t → t ≤ R →
      C.sharedSet.card + 2 * ((n - 1) / (t - 1) + (t - 1) * (t - 1)) + t * t ≤ 3 * n) :
    C.graph.chromaticNumber = n := by
  apply bounded_configuration_of_families C hr bounds
  intro K ranks linear small
  apply minimum_rank_range K (fun A ha => hr.trans (ranks A ha).1) linear
  intro x hx
  have bound := cutoff x.card (ranks x hx).1 (ranks x hx).2
  exact (Nat.add_le_add_right (Nat.add_le_add_right small _) _).trans bound

/-- One configuration may mix all four allowed shared-vertex multiplicities. -/
theorem multiplicities_five_through_eight {V : Type*} (C : Erdos19.EFLConfig V 1000)
    (bounds : ∀ v ∈ C.sharedSet, 5 ≤ (cliqueSupport C v).card ∧ (cliqueSupport C v).card ≤ 8)
    (size : C.sharedSet.card ≤ 2445) : C.graph.chromaticNumber = 1000 := by
  apply nonuniform_configuration_chromaticNumber C (by decide : 2 ≤ 5) bounds
  intro t lo hi
  interval_cases t <;> omega

end Erdos19Packing
