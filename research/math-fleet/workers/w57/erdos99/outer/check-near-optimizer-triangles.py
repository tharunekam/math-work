#!/usr/bin/env python3
"""Replay the disjoint near-unit triangle theorem for canonical diameter minimizers."""
import sys

from w57_native_replay import ReplaySpec, main

TARGET = "W57NearTriangleThreshold"
NAMESPACE = "W57.NearUnitTriangles."
DECLARATIONS = (NAMESPACE+"optimizer_many_near_unit_triangles", NAMESPACE+"optimizer_many_near_unit_triangles_of_card")
CONTRACTS = """import W57NearTriangleThreshold
import Lean

open Set Metric EuclideanGeometry

private def expectedNearFamily (n : ℕ) (A : Finset ℝ²) : Prop :=
  ∃ ts : List (Finset ℝ²), ts.Pairwise Disjoint ∧
    (∀ T ∈ ts, T ⊆ A ∧ T.card = 3 ∧ ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      dist a b ∈ Set.Icc 1 (1 + 8 / diam (A : Set ℝ²))) ∧ n < 19 * ts.length

example : (type_of% @W57.NearUnitTriangles.optimizer_many_near_unit_triangles) =
    (∀ {n : ℕ} {A : Finset ℝ²}, A.card = n → Erdos99.HasMinDist1 A →
      IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
        {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A →
      160 ≤ diam (A : Set ℝ²) → expectedNearFamily n A) := rfl

example : (type_of% @W57.NearUnitTriangles.optimizer_many_near_unit_triangles_of_card) =
    (∀ {n : ℕ} {A : Finset ℝ²}, 23801 ≤ n → A.card = n → Erdos99.HasMinDist1 A →
      IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
        {B : Finset ℝ² | B.card = n ∧ Erdos99.HasMinDist1 B} A → expectedNearFamily n A) := rfl
"""

SPEC = ReplaySpec(TARGET, DECLARATIONS, "W57NearTriangleDependencies.json",
                  "Erdős 99 disjoint near-unit triangles in canonical diameter minimizers",
                  CONTRACTS, (("OMAReductions.R_Erdos99_erdos_99_R2",
                               "reductions/Erdos99.erdos_99.R2.lean"),),
                  ("W57NearOptimizerTriangles", "W57NearTriangleThreshold"))

if __name__ == "__main__":
    sys.exit(main(SPEC))
