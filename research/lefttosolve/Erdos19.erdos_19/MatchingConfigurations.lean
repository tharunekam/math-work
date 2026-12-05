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
import FullUnionPairs
import ForestConfigurations

/-!
Color sparse configurations using a reserved matching or a pair family without a common heavy transversal.
-/

open Finset

namespace Erdos19Packing

/-- One heavy support has few intersecting pairs, and all pairs disjoint
from it form a matching. Alternatively, no heavy support intersects all n pairs. -/
def SparseMatchingCovered {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n) : Prop :=
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  8 ≤ n ∧ H.card ≤ n ∧
    ((∃ D ∈ H, (P.filter (fun e => (e ∩ D).Nonempty)).card + 1 ≤ n ∧
      ∀ a ∈ P, Disjoint a D → ∀ b ∈ P, Disjoint b D → a ≠ b → Disjoint a b) ∨
    (P.card = n ∧ ∀ D ∈ H, ∃ e ∈ P, Disjoint e D))

/-- A matching can use one common color, or Hall supplies representatives when the
full pair family has no common heavy transversal. Both yield the original graph equality. -/
theorem sparse_matching_chromaticNumber {V : Type*} {n : ℕ} (C : Erdos19.EFLConfig V n)
    (covered : SparseMatchingCovered C) : C.graph.chromaticNumber = n := by
  classical
  apply configuration_of_support_family C
  intro _ ranks linear
  let K := sharedSupports C
  let P := K.filter (fun A => A.card = 2)
  let H := K.filter (fun A => 3 ≤ A.card)
  obtain ⟨hn,cap,alternatives⟩ := covered
  have union : P ∪ H = K := pair_heavy_union K ranks
  have lin : ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).card ≤ 1 := by
    rw [union]
    exact linear
  have pair : ∀ a ∈ P, a.card = 2 := fun _ h => (mem_filter.mp h).2
  have large : ∀ A ∈ H, 3 ≤ A.card := fun _ h => (mem_filter.mp h).2
  obtain ⟨c,inj⟩ := exists_heavy_injection H cap ⟨0,by omega⟩
  have forbidden (D) (hD : D ∈ H) (e) :
      c D ∉ W64.PairPalette.supportList H c e ↔ (e ∩ D).Nonempty := by
    rw [W64.PairPalette.not_mem_supportList_iff]
    constructor
    · rintro ⟨A,ha,hit,eqn⟩
      exact inj ha hD eqn ▸ hit
    · intro hit
      exact ⟨D,hD,hit,rfl⟩
  have result : ∃ color : Finset (Fin n) → Fin n, (∀ D ∈ H, color D = c D) ∧
      ∀ a ∈ P ∪ H, ∀ b ∈ P ∪ H, a ≠ b → (a ∩ b).Nonempty → color a ≠ color b := by
    rcases alternatives with ⟨D,hD,few,matching⟩ | ⟨count,miss⟩
    · apply W64.PairPalette.color_of_matching_color P H hn pair large lin c inj (c D)
      · intro a ha ka b hb kb
        have sep (e : Finset (Fin n)) (h : c D ∈ W64.PairPalette.supportList H c e) : Disjoint e D := by
          by_contra bad
          exact (forbidden D hD e).2 (not_disjoint_iff_nonempty_inter.mp bad) h
        exact matching a ha (sep a ka) b hb (sep b kb)
      · have eqn : P.filter (fun e => c D ∉ W64.PairPalette.supportList H c e) =
            P.filter (fun e => (e ∩ D).Nonempty) := by
          ext e
          simp only [mem_filter,forbidden D hD e]
        rw [eqn]
        exact few
    · have allColors : P.biUnion (W64.PairPalette.supportList H c) = univ := by
        apply Subset.antisymm (subset_univ _)
        intro k _
        by_cases used : ∃ D ∈ H, c D = k
        · obtain ⟨D,hD,rfl⟩ := used
          obtain ⟨e,he,apart⟩ := miss D hD
          apply mem_biUnion.mpr
          refine ⟨e,he,?_⟩
          by_contra absent
          exact not_disjoint_iff_nonempty_inter.mpr ((forbidden D hD e).1 absent) apart
        · have countP : P.card = n := count
          have positive : P.Nonempty := card_pos.mp (show 0 < P.card by rw [countP]; omega)
          obtain ⟨e,he⟩ := positive
          apply mem_biUnion.mpr
          refine ⟨e,he,?_⟩
          by_contra absent
          obtain ⟨D,hD,_,col⟩ := W64.PairPalette.not_mem_supportList_iff.mp absent
          exact used ⟨D,hD,col⟩
      exact W64.PairPalette.color_full_union_pairs P H hn count pair large lin c inj allColors
  obtain ⟨color,_,good⟩ := result
  rw [union] at good
  exact ⟨fun A => color A.val, fun A B ne => good A.val A.property B.val B.property
    (fun h => ne (Subtype.ext h))⟩

end Erdos19Packing
