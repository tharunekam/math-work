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
import DecoratedSupports
import ForestConfigurations

/-!
Color sparse configurations whose pairs have an oriented forest attached to a core of degree two.
-/

open Finset

namespace Erdos19Packing

/-- A sparse family of heavy supports together with an explicit decomposition
of the pair supports into a degree-two core and its rooted tree attachments. -/
def SparseDecoratedCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  let Q := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  H.card ≤ n ∧ ∃ (core P : Finset (Finset (Fin n)))
      (tail head : Finset (Fin n) → Fin n) (level : Fin n → ℕ),
    core ∪ P = Q ∧ Disjoint core P ∧
    (∀ A ∈ core ∪ P, A = {tail A, head A}) ∧
    (∀ A ∈ P, level (tail A) < level (head A)) ∧
    Set.InjOn head (P : Set (Finset (Fin n))) ∧
    (∀ a ∈ P, ∀ b ∈ core, head a ≠ tail b ∧ head a ≠ head b) ∧
    ∀ u, (core.filter (fun A => u ∈ A)).card ≤ 2

/-- The exact graph conclusion also holds when cycles and paths in the core
carry arbitrarily branching trees. -/
theorem sparse_decorated_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : SparseDecoratedCovered C) : C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro _ ranks linear
  let K := sharedSupports C
  let H := K.filter (fun A => 3 ≤ A.card)
  obtain ⟨cap,core,P,tail,head,level,partition,separate,shape,growth,unique,clear,small⟩ := covered
  have pair : ∀ a ∈ core ∪ P, a.card = 2 := by
    intro a ha
    rw [partition] at ha
    exact (mem_filter.mp ha).2
  have allSupports : (core ∪ P) ∪ H = K := by
    rw [partition]
    exact pair_heavy_union K ranks
  have lin : ∀ a ∈ (core ∪ P) ∪ H, ∀ b ∈ (core ∪ P) ∪ H, a ≠ b → (a ∩ b).card ≤ 1 := by
    rw [allSupports]
    exact linear
  obtain ⟨c,inj⟩ := exists_heavy_injection H cap (tail ∅)
  obtain ⟨color, _, good⟩ := W64.PairPalette.color_decorated_cycle_supports core P H separate
    tail head level shape pair growth unique clear small (fun _ h => (mem_filter.mp h).2) lin c inj
  rw [allSupports] at good
  exact ⟨fun A => color A.val, fun A B ne => good A.val A.property B.val B.property
    (fun h => ne (Subtype.ext h))⟩

end Erdos19Packing
