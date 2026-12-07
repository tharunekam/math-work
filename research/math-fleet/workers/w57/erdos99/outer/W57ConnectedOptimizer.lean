import W57NormalizedConnectivity
import W57NormalizeDiameter
import W57SkeletonDiameterPath

open Set Metric EuclideanGeometry Filter
open scoped Classical

namespace W57.ActiveConnectivity

/-- Relative triangle-free maximality and a unit path between diameter endpoints force
unit-graph connectivity of all labels, in arbitrary planar coordinates. -/
theorem connected_of_diameter_unit_path {ι : Type*} [Fintype ι] {P : ι → ℂ} {D : ℝ}
    (hM : TriangleFreeMaximal P D) {a d : ι} (had : UnitReach P a d)
    (hdiam : dist (P a) (P d) = D) (hD : 0 < D) : ∀ i j, UnitReach P i j :=
  connected_from_normalized hM had hdiam hD
    (fun _ hQ ha hd hpath => normalized_connected hQ hpath ha hd hD)

/-- A connected triangle-free completion for the specified contact-minimal input,
preserving its unit vectors and carrying its entire skeleton by one translation. -/
theorem connected_completion_of_contactMinimal {n : ℕ} {A : Finset ℝ²}
    (hA : E99.ContactMinimal.IsContactMinimal n A) :
    ∃ (B : Finset ℝ²) (Q : A → ℂ),
      B = Finset.univ.image (fun i => Complex.orthonormalBasisOneI.repr (Q i)) ∧
      E99.ContactMinimal.TriangleFreeMinimizer n B ∧ diam (B : Set ℝ²) = diam (A : Set ℝ²) ∧
      TriangleFreeMaximal Q (diam (B : Set ℝ²)) ∧
      KeepsUnitVectors (fun i : A => Complex.orthonormalBasisOneI.repr.symm i.val) Q ∧
      (∃ v : ℂ, ∀ i : A, i.val ∈ E99.Skeleton.skeleton A →
        Q i = Complex.orthonormalBasisOneI.repr.symm i.val+v) ∧
      (∀ i j, UnitReach Q i j) ∧ (Erdos99.contactGraph B).Connected :=
  completion_of_span_principle
    (fun _ _ _ hM _ _ hr hd hD => connected_of_diameter_unit_path hM hr hd hD) hA

/-- If a triangle-free diameter minimizer exists, one exists at the same cardinality
whose entire contact graph is connected. -/
theorem exists_connected_optimizer {n : ℕ}
    (h : ∃ A : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n A) :
    ∃ B : Finset ℝ², E99.ContactMinimal.TriangleFreeMinimizer n B ∧
      (Erdos99.contactGraph B).Connected := by
  obtain ⟨A,hA⟩ := E99.ContactMinimal.exists_isContactMinimal h
  obtain ⟨B,_,_,hB,_,_,_,_,_,hconn⟩ := connected_completion_of_contactMinimal hA
  exact ⟨B,hB,hconn⟩

/-- The canonical eventual Erdős statement is equivalent to excluding triangle-free
minimizers whose full unit graph is connected at all sufficiently large sizes. -/
theorem no_connected_counterexamples_iff :
    (∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ²,
      E99.ContactMinimal.TriangleFreeMinimizer n A → ¬ (Erdos99.contactGraph A).Connected) ↔
      type_of% @Erdos99.erdos_99 := by
  rw [← E99.ContactMinimal.no_isContactMinimal_iff]
  constructor
  · intro h
    filter_upwards [h] with n hn
    intro A hA
    obtain ⟨B,hB,hconnected⟩ := exists_connected_optimizer ⟨A,hA.1⟩
    exact hn B hB hconnected
  · intro h
    filter_upwards [h] with n hn
    intro B hB _
    obtain ⟨A,hA⟩ := E99.ContactMinimal.exists_isContactMinimal ⟨B,hB⟩
    exact hn A hA

#print axioms connected_of_diameter_unit_path
#print axioms connected_completion_of_contactMinimal
#print axioms exists_connected_optimizer
#print axioms no_connected_counterexamples_iff

end W57.ActiveConnectivity
