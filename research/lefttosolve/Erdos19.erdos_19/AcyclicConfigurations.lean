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
import AcyclicOrientation
import ForestConfigurations

/-!
The sparse forest subcase stated with the usual acyclicity predicate on the pair graph.
-/

open Finset

namespace Erdos19Packing

/-- There are at most n heavy supports, and the two-element supports form
an acyclic simple graph on the n clique labels. -/
def SparseAcyclicCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  H.card ≤ n ∧ (W64.PairPalette.pairGraph P).IsAcyclic

/-- Arbitrarily large degrees are allowed in an acyclic pair graph. -/
theorem sparse_acyclic_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : SparseAcyclicCovered C) : C.graph.chromaticNumber = n := by
  classical
  by_cases positive : 0 < n
  · let K := sharedSupports C
    let P := K.filter (fun A => A.card = 2)
    obtain ⟨cap, acyclic⟩ := covered
    obtain ⟨tail, head, level, shape, growth, unique⟩ :=
      W64.PairPalette.orient_pair_forest P positive (fun _ h => (mem_filter.mp h).2) acyclic
    exact sparse_forest_chromaticNumber C ⟨cap, tail, head, level, shape, growth, unique⟩
  · exact Erdos19.erdos_19.variants.le_three C (by omega)

end Erdos19Packing
