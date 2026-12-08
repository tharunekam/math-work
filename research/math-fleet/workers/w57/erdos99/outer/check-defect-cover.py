#!/usr/bin/env python3
"""Replay the new defect-cover and arithmetic adapters on the pinned native toolchain."""
import sys
from w57_native_replay import ReplaySpec, main

CONTRACTS = """import W57DefectCoverIntegration
import Lean
open Set Metric EuclideanGeometry

private def optimal (n : ℕ) (A : Finset ℝ²) : Prop :=
  IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
    {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A

private def exactTri (A : Finset ℝ²) : Prop :=
  ∃ p∈A, ∃ r∈A, ∃ s∈A, dist p r=1 ∧ dist r s=1 ∧ dist p s=1

private def pointwiseQuant (A B : Finset ℝ²) : Prop :=
  ∀ x∈A, x∉B → ∀ y∈A, y∉B → dist x y ≤ 1+8/diam (A : Set ℝ²) →
    ∃ q : ℕ, 0 < q ∧ 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < diam (A : Set ℝ²) ∧
      ∃ k : ℤ, (q:ℝ)*(dist x y)^2=(k:ℝ)

example : (type_of% @W57.DefectCoverOptimizer.exact_optimizer_of_pairwise_quantized_squares) =
    (∀ {n : ℕ} {A : Finset ℝ²}, 23801 ≤ n → A.card=n →
      Erdos99.HasMinDist1 A → optimal n A → ∀ B : Finset ℝ²,
      6*B.card ≤ n → pointwiseQuant A B → exactTri A) := rfl

private def badMatching (n : ℕ) (A : Finset ℝ²) : Prop :=
    ∃ M : List (Finset ℝ²), M.Pairwise Disjoint ∧ n < 14*M.length ∧
      ∀ U∈M, ∃ x∈A, ∃ y∈A, x≠y ∧ U={x,y} ∧
        1 < dist x y ∧ dist x y ≤ 1+8/diam (A : Set ℝ²) ∧
        ∀ q : ℕ, 0 < q → 8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < diam (A : Set ℝ²) →
          ∀ k : ℤ, (q:ℝ)*(dist x y)^2 ≠ (k:ℝ)

example : (type_of% @W57.NearUnitQuantization.nonunit_matching_of_optimizer_fourteen) =
    (∀ {n : ℕ} {A : Finset ℝ²}, 23801 ≤ n → A.card=n →
      Erdos99.HasMinDist1 A → optimal n A → ¬ exactTri A → badMatching n A) := rfl
"""

SPEC = ReplaySpec(
    target="W57DefectCoverIntegration",
    declarations=("W57.FacePacking.vertex_faces_le_six", "W57.FacePacking.faces_le_six_cover", "W57.FacePacking.planar_cover_budget", "W57.FacePacking.short_defect_cover_budget", "W57.DefectCoverOptimizer.exact_optimizer_of_pairwise_quantized_squares", "W57.NearUnitQuantization.nonunit_matching_of_optimizer_fourteen", "W57.NearUnitQuantization.exact_optimizer_of_quantized_squares_fourteen"),
    declaration_modules=("W57DefectCoverSix", "W57DefectCoverSix", "W57DefectCoverSix", "W57DefectCoverSix", "W57DefectCoverOptimizer", "W57DenominatorMatchingFourteen", "W57QuantizedOptimizerFourteen"),
    manifest="W57DefectCoverDependencies.json",
    scope="Erdos 99 n/6 conditional exact triangle and n/14 arithmetic matching; not unrestricted root",
    contracts=CONTRACTS,
    upstream_modules=(("OMAReductions.R_Erdos99_erdos_99_R2", "reductions/Erdos99.erdos_99.R2.lean"),),
)

if __name__ == "__main__":
    sys.exit(main(SPEC))
