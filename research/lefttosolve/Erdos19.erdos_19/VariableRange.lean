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
import VariableDensity

/-!
A rank-by-rank density test for configurations with different shared-vertex multiplicities.
-/

open Finset

namespace Erdos19Packing

/-- Either deletion criterion may be used at each rank in the family. -/
def admissibleRank (n m t : ℕ) : Prop :=
  m + 2 * ((n - 1) / (t - 1) + (t - 1) * (t - 1)) + t * t ≤ 3 * n ∨
    (m - 1 - n) * densityDenominator n t < densityNumerator n t * densityNumerator n t

private theorem admissibleRank_mono {n a b t : ℕ} (small : a ≤ b)
    (h : admissibleRank n b t) : admissibleRank n a t := by
  rcases h with h | h
  · exact Or.inl (by omega)
  · exact Or.inr (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) h)

/-- The hypothesis is hereditary because the test uses the original size at
every possible minimum rank. The largest ranks need not be uniform. -/
theorem rankwise_density_coloring {n : ℕ} (K : Finset (Finset (Fin n)))
    (rank : ∀ A ∈ K, 2 ≤ A.card)
    (linear : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).card ≤ 1)
    (cutoff : ∀ A ∈ K, admissibleRank n K.card A.card) :
    ∃ d : K → Fin n, ∀ A B : K, A ≠ B → (A.val ∩ B.val).Nonempty → d A ≠ d B := by
  classical
  by_cases empty : K = ∅
  · subst K
    exact ⟨fun A => False.elim (notMem_empty _ A.property),
      fun A => False.elim (notMem_empty _ A.property)⟩
  obtain ⟨A,hA⟩ := nonempty_iff_ne_empty.mpr empty
  have small : A.card ≤ n := by simpa only [Fintype.card_fin] using card_le_univ A
  have hn : 0 < n := by have hr := rank A hA; omega
  apply color_of_min_deletion_extension (fun F => F ⊆ K) hn
    (fun sub good => sub.trans good) _ K Subset.rfl
  intro F x c sub hx minimum old
  have bound := admissibleRank_mono (card_le_card sub) (cutoff x (sub hx))
  have lin (A) (ha : A ∈ F) (B) (hb : B ∈ F) := linear A (sub ha) B (sub hb)
  rcases bound with b | b
  · exact extend_minimum_coloring F x c hx rfl (rank x (sub hx)) minimum lin old b
  · by_contra bad
    exact b.not_ge (failed_minimum_density F x c hx rfl (rank x (sub hx)) minimum lin old bad)

/-- A graph coloring criterion with a range of shared-vertex multiplicities. -/
theorem rankwise_density_chromaticNumber {V : Type*} {n r R : ℕ}
    (C : Erdos19.EFLConfig V n) (hr : 2 ≤ r)
    (bounds : ∀ v ∈ C.sharedSet, r ≤ (cliqueSupport C v).card ∧ (cliqueSupport C v).card ≤ R)
    (cutoff : ∀ t, r ≤ t → t ≤ R → admissibleRank n C.sharedSet.card t) :
    C.graph.chromaticNumber = n := by
  apply bounded_configuration_of_families C hr bounds
  intro K ranks lin small
  apply rankwise_density_coloring K (fun A ha => hr.trans (ranks A ha).1) lin
  intro A ha
  exact admissibleRank_mono small (cutoff A.card (ranks A ha).1 (ranks A ha).2)

/-- A concrete mixed example that uses the quadratic test at both ranks. -/
theorem multiplicities_four_and_five {V : Type*} (C : Erdos19.EFLConfig V 1000)
    (bounds : ∀ v ∈ C.sharedSet, 4 ≤ (cliqueSupport C v).card ∧ (cliqueSupport C v).card ≤ 5)
    (size : C.sharedSet.card ≤ 11916) : C.graph.chromaticNumber = 1000 := by
  apply rankwise_density_chromaticNumber C (by decide : 2 ≤ 4) bounds
  intro t lo hi
  interval_cases t <;> right <;> norm_num [densityDenominator, densityNumerator] <;> omega

end Erdos19Packing
