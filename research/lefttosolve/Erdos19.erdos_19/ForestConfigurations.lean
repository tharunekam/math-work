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
import ForestSupports
import UniformConfigurations

/-!
Erdős–Faber–Lovász configurations with a sparse family of heavy supports and a pair forest.
-/

open Finset

namespace Erdos19Packing

/-- Split the shared supports into pairs and heavy supports. -/
theorem pair_heavy_union {n : ℕ} (K : Finset (Finset (Fin n)))
    (ranks : ∀ A ∈ K, 2 ≤ A.card) :
    K.filter (fun A => A.card = 2) ∪ K.filter (fun A => 3 ≤ A.card) = K := by
  classical
  ext A
  simp only [mem_union, mem_filter]
  constructor
  · rintro (h | h) <;> exact h.1
  · intro h
    have hr := ranks A h
    by_cases two : A.card = 2
    · exact Or.inl ⟨h,two⟩
    · exact Or.inr ⟨h,by omega⟩

/-- Label a sparse family injectively with the shared palette. -/
theorem exists_heavy_injection {n : ℕ} (H : Finset (Finset (Fin n))) (cap : H.card ≤ n)
    (fallback : Fin n) : ∃ c : Finset (Fin n) → Fin n, Set.InjOn c (H : Set (Finset (Fin n))) := by
  classical
  let c (A : Finset (Fin n)) : Fin n := if h : A ∈ H
    then Fin.castLE cap (H.equivFin ⟨A,h⟩) else fallback
  have inj : Set.InjOn c (H : Set (Finset (Fin n))) := by
    intro A hA B hB eqn
    change A ∈ H at hA
    change B ∈ H at hB
    have labels : Fin.castLE cap (H.equivFin ⟨A,hA⟩) = Fin.castLE cap (H.equivFin ⟨B,hB⟩) := by
      simpa only [c, dif_pos hA, dif_pos hB] using eqn
    exact congrArg Subtype.val (H.equivFin.injective (Fin.castLE_injective cap labels))
  exact ⟨c,inj⟩

/-- An orientation certificate for the forest of two-element shared supports;
there are at most n remaining heavy supports to be colored injectively. -/
def SparseForestCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  H.card ≤ n ∧ ∃ (tail head : Finset (Fin n) → Fin n) (level : Fin n → ℕ),
    (∀ A ∈ P, A = {tail A, head A}) ∧
    (∀ A ∈ P, level (tail A) < level (head A)) ∧ Set.InjOn head (P : Set (Finset (Fin n)))

/-- Under the forest orientation and sparse-heavy hypotheses the entire
original graph has chromatic number n. -/
theorem sparse_forest_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : SparseForestCovered C) : C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro _ ranks linear
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  obtain ⟨cap, tail, head, level, shape, growth, childUnique⟩ := covered
  have union : P ∪ H = K := pair_heavy_union K ranks
  obtain ⟨c,inj⟩ := exists_heavy_injection H cap (tail ∅)
  have l : ∀ A ∈ P ∪ H, ∀ B ∈ P ∪ H, A ≠ B → (A ∩ B).card ≤ 1 := by
    rw [union]
    exact linear
  obtain ⟨color, _, good⟩ := W64.PairPalette.color_oriented_pair_forest P H tail head level
    shape growth childUnique (fun _ h => (mem_filter.mp h).2) l c inj
  rw [union] at good
  exact ⟨fun A => color A.val, fun A B ne => good A.val A.property B.val B.property
    (fun h => ne (Subtype.ext h))⟩

end Erdos19Packing
