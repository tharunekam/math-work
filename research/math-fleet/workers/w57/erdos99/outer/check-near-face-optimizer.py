#!/usr/bin/env python3
"""Check the n/14 disjoint-triangle contracts with the pinned W57 native replay."""
import sys

from w57_native_replay import ReplaySpec, main


CONTRACTS = """import W57NearFaceOptimizer
import Lean

open Set Metric EuclideanGeometry

private def expectedFaceFamily (n : ℕ) (A : Finset ℝ²) : Prop :=
  ∃ ts : List (Finset ℝ²), ts.Pairwise Disjoint ∧
    (∀ T ∈ ts, T ⊆ A ∧ T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      dist a b ∈ Set.Icc 1 (1 + 8 / diam (A : Set ℝ²))) ∧ n < 14 * ts.length

example : (type_of% @W57.NearFaceOptimizer.optimizer_many_near_unit_triangles) =
    (∀ {n : ℕ} {A : Finset ℝ²}, A.card = n → Erdos99.HasMinDist1 A →
      IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
        {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A →
      160 ≤ diam (A : Set ℝ²) → expectedFaceFamily n A) := rfl

example : (type_of% @W57.NearFaceOptimizer.optimizer_many_near_unit_triangles_of_card) =
    (∀ {n : ℕ} {A : Finset ℝ²}, 23801 ≤ n → A.card = n → Erdos99.HasMinDist1 A →
      IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
        {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A → expectedFaceFamily n A) := rfl
"""

SPEC = ReplaySpec(
    target="W57NearFaceOptimizer",
    declarations=(
        "W57.NearFaceOptimizer.optimizer_many_near_unit_triangles",
        "W57.NearFaceOptimizer.optimizer_many_near_unit_triangles_of_card",
    ),
    manifest="W57NearFaceDependencies.json",
    scope="Erdős 99 canonical diameter optimizers with more than n/14 disjoint near-unit triangles",
    contracts=CONTRACTS,
    upstream_modules=(
        ("OMAReductions.R_Erdos99_erdos_99_R2", "reductions/Erdos99.erdos_99.R2.lean"),
    ),
)

if __name__ == "__main__":
    sys.exit(main(SPEC))
