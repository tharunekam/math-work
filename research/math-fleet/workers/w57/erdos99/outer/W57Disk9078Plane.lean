import W57Disk9078

namespace W57.Disk9078

set_option maxRecDepth 4096
attribute [local irreducible] configuration indices rows

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable def comparator : Finset Plane :=
  configuration.image Complex.orthonormalBasisOneI.repr

/-- This is the minimum-distance condition of Erdős 99, with ordinary
explicit point binders. A unit distance is attained. -/
def minimumOne (A : Finset Plane) : Prop :=
  (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) ∧
  (∃ p ∈ A, ∃ q ∈ A, dist p q = 1)

private theorem mem_comparator {p : Plane} :
    p ∈ comparator ↔ ∃ z ∈ configuration, Complex.orthonormalBasisOneI.repr z = p := by
  unfold comparator
  exact Finset.mem_image

attribute [local irreducible] comparator

theorem plane_card : comparator.card = 9078 := by
  rw [comparator, Finset.card_image_of_injective _ Complex.orthonormalBasisOneI.repr.injective,
    configuration_card]

theorem plane_minimum : minimumOne comparator := by
  constructor
  · intro p hp q hq hne
    obtain ⟨z,hz,hzp⟩ := mem_comparator.mp hp
    obtain ⟨w,hw,hwq⟩ := mem_comparator.mp hq
    rw [← hzp, ← hwq, Complex.orthonormalBasisOneI.repr.dist_map]
    exact configuration_separated hz hw (fun h => hne (hzp.symm.trans
      ((congrArg Complex.orthonormalBasisOneI.repr h).trans hwq)))
  · obtain ⟨z,hz,w,hw,hu⟩ := configuration_attains_unit
    exact ⟨Complex.orthonormalBasisOneI.repr z, mem_comparator.mpr ⟨z,hz,rfl⟩,
      Complex.orthonormalBasisOneI.repr w, mem_comparator.mpr ⟨w,hw,rfl⟩,
      (Complex.orthonormalBasisOneI.repr.dist_map z w).trans hu⟩

theorem plane_diameter : Metric.diam (comparator : Set Plane) ≤ Real.sqrt 9997 := by
  apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
  intro p hp q hq
  change p ∈ comparator at hp
  change q ∈ comparator at hq
  obtain ⟨z,hz,hzp⟩ := mem_comparator.mp hp
  obtain ⟨w,hw,hwq⟩ := mem_comparator.mp hq
  rw [← hzp, ← hwq, Complex.orthonormalBasisOneI.repr.dist_map]
  have hb := Metric.dist_le_diam_of_mem (s := (configuration : Set ℂ))
    configuration.finite_toSet.isBounded hz hw
  exact hb.trans configuration_diameter

/-- Every global optimizer at cardinality 9078 satisfies the concrete strict
diameter bound, even if the optimizer itself has no lattice support. -/
theorem optimizer_bound {A : Finset Plane}
    (hmin : IsMinOn (fun B : Finset Plane => Metric.diam (B : Set Plane))
      {B : Finset Plane | B.card = 9078 ∧ minimumOne B} A) :
    Metric.diam (A : Set Plane) ≤ Real.sqrt 9997 ∧ Metric.diam (A : Set Plane) < 100 := by
  have hcomp : comparator ∈ {B : Finset Plane | B.card = 9078 ∧ minimumOne B} :=
    ⟨plane_card,plane_minimum⟩
  have h := (hmin hcomp).trans plane_diameter
  exact ⟨h, h.trans_lt diameter_lt_hundred⟩

end W57.Disk9078
