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
import NearFullPairs
import ForestConfigurations

/-!
Color sparse configurations by finding distinct representatives for their pair lists.
-/

open Finset

namespace Erdos19Packing

/-- Count the pair and heavy shared supports independently. -/
def SparseFewPairsCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  let p := (K.filter (fun A => A.card = 2)).card
  ((7 ≤ n ∧ p + 2 ≤ n) ∨ (8 ≤ n ∧ p + 1 ≤ n)) ∧ (K.filter (fun A => 3 ≤ A.card)).card ≤ n

/-- The graph can be colored even when the pair supports have arbitrary topology.
One repeated color suffices in the last additional case. -/
theorem sparse_few_pairs_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : SparseFewPairsCovered C) : C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro _ ranks linear
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  obtain ⟨range, cap⟩ := covered
  have positive : 0 < n := by rcases range with h | h <;> omega
  have union : P ∪ H = K := pair_heavy_union K ranks
  have lin : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1 := by
    rw [union]
    exact linear
  obtain ⟨c,inj⟩ := exists_heavy_injection H cap ⟨0,positive⟩
  have result : ∃ color : Finset (Fin n) → Fin n,
      ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → color a ≠ color b := by
    rcases range with ⟨hn,few⟩ | ⟨hn,few⟩
    · obtain ⟨color,_,_,good⟩ := W64.PairPalette.color_sparse_supports P H hn few
        (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2) lin c inj
      exact ⟨color,good⟩
    · obtain ⟨color,_,good⟩ := W64.PairPalette.color_near_full_pairs P H hn few
        (fun _ h => (mem_filter.mp h).2) (fun _ h => (mem_filter.mp h).2) lin c inj
      exact ⟨color,good⟩
  obtain ⟨color,good⟩ := result
  rw [union] at good
  exact ⟨fun A => color A.val, fun A B ne => good A.val A.property B.val B.property
    (fun h => ne (Subtype.ext h))⟩

end Erdos19Packing
