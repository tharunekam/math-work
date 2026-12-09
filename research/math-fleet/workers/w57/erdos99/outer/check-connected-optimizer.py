#!/usr/bin/env python3
"""Check the connected-optimizer reduction using its independent exact contracts."""
import sys

from w57_native_replay import ReplaySpec, main

TARGET = "W57ConnectedOptimizer"
PREFIX = "W57.ActiveConnectivity."
DECLARATIONS = [PREFIX + name for name in (
    "connected_of_diameter_unit_path", "connected_completion_of_contactMinimal",
    "exists_connected_optimizer", "no_connected_counterexamples_iff",
)]
# Each interface is stated independently. The last one also tests definitional
# equality to the complete iff, referring only to the type of the open conjecture.
CONTRACTS = """import W57ConnectedOptimizer
import Lean

open Set Metric EuclideanGeometry Filter W57.ActiveConnectivity
open scoped Classical

example {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) {a d : ι} (had : UnitReach P a d)
    (hd : dist (P a) (P d) = D) (hD : 0 < D) : ∀ i j, UnitReach P i j :=
  connected_of_diameter_unit_path hM had hd hD

example {n : ℕ} {A : Finset ℝ²} (hA : E99.ContactMinimal.IsContactMinimal n A) :
    ∃ (B : Finset ℝ²) (Q : A → ℂ),
      B = Finset.univ.image (fun i => Complex.orthonormalBasisOneI.repr (Q i)) ∧
      E99.ContactMinimal.TriangleFreeMinimizer n B ∧ diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      TriangleFreeMaximal Q (diam (B : Set ℝ²)) ∧
      KeepsUnitVectors (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) Q ∧
      (∃ v : ℂ, ∀ i : A, i.val ∈ E99.Skeleton.skeleton A →
        Q i = Complex.orthonormalBasisOneI.repr.symm i.val + v) ∧
      (∀ i j, UnitReach Q i j) ∧ (Erdos99.contactGraph B).Connected :=
  connected_completion_of_contactMinimal hA

example {n : ℕ} (h : ∃ A : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n A) :
    ∃ B : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n B ∧
      (Erdos99.contactGraph B).Connected :=
  exists_connected_optimizer h

example : (type_of% @W57.ActiveConnectivity.no_connected_counterexamples_iff) =
    ((∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n A →
      ¬ (Erdos99.contactGraph A).Connected) ↔ type_of% @Erdos99.erdos_99) := rfl
"""


if __name__ == "__main__":
    sys.exit(main(ReplaySpec(TARGET, tuple(DECLARATIONS), "W57ConnectedDependencies.json",
                             "Erdős 99 connected-optimizer research equivalence", CONTRACTS)))
