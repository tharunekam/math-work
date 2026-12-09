import FiveIntegralPointIdeals
import FiveGenericOddDedekind

open Polynomial

namespace BealCM.FiveFibre.ProjectiveCorrespondence
open IntegralTower GeometricOdd FormalPicard
noncomputable section

/-- A unit difference between the two ordinate generators proves the
conjugate pair relation away from the branch locus. -/
theorem conjugate_pair_of_unit_difference
    {R : Type*} [CommRing R] (t z w b : R)
    (unit : IsUnit (w - z)) (relation : z * w = t * b) :
    (Ideal.span {z} ⊔ Ideal.span {t}) * (Ideal.span {w} ⊔ Ideal.span {t}) =
      Ideal.span {t} := by
  let I : Ideal R := Ideal.span {z} ⊔ Ideal.span {t}
  let J : Ideal R := Ideal.span {w} ⊔ Ideal.span {t}
  have ti : t ∈ I := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have tj : t ∈ J := Submodule.mem_sup_right (Ideal.subset_span rfl)
  have zi : z ∈ I := Submodule.mem_sup_left (Ideal.subset_span rfl)
  have wj : w ∈ J := Submodule.mem_sup_left (Ideal.subset_span rfl)
  apply le_antisymm
  · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
    apply sup_le
    · apply sup_le
      · rw [Ideal.span_singleton_mul_span_singleton]
        apply (Ideal.span_singleton_le_iff_mem _).mpr
        exact Ideal.mem_span_singleton.mpr ⟨b, relation⟩
      · exact Ideal.mul_le_right
    · exact sup_le Ideal.mul_le_left Ideal.mul_le_left
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have product : t * (w - z) ∈ I * J := by
      have member := (I * J).sub_mem (Ideal.mul_mem_mul ti wj) (Ideal.mul_mem_mul zi tj)
      convert member using 1
      ring
    obtain ⟨u, value⟩ := unit
    have recover : t = (t * (w - z)) * (↑u⁻¹ : R) := by
      rw [← value]
      simp [mul_assoc]
    change t ∈ I * J
    simpa only [← recover] using
      (I * J).mul_mem_right (↑u⁻¹ : R) product

/-- Every smooth finite point has the genuine conjugate ideal pair
relation, covering both ramified and unramified fibres. -/
theorem smooth_point_conjugate_pair
    {k : Type*} [Field k] (P : k[X]) (u v : k)
    (point : v ^ 2 = P.eval u)
    (smooth : P.derivative.eval u ≠ 0 ∨ 2 * v ≠ 0) :
    pointIdeal P u v * (pointIdeal P u v).map (starRingEnd (doubleCover P)) =
      Ideal.span {algebraMap k[X] (doubleCover P) (X - C u)} := by
  rcases smooth with derivative | ordinate
  · exact point_ideal_conjugate_pair P u v point (isUnit_iff_ne_zero.mpr derivative)
  rw [point_ideal_conjugate]
  let B := doubleCover P
  let a := algebraMap k[X] B
  let t := xcoord P - scalar P u
  let z := ycoord P - scalar P v
  let w := ycoord P + scalar P v
  obtain ⟨D, secant, _⟩ := secant_and_derivative P u
  have square : (ycoord P) ^ 2 = a P := by
    change (QuadraticAlgebra.omega : B) ^ 2 = _
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    rfl
  have constant_square : (scalar P v) ^ 2 = a (C (P.eval u)) := by
    rw [← point, map_pow, map_pow]
    rfl
  have mapped := congrArg a secant
  simp only [map_sub, map_mul] at mapped
  have relation : z * w = t * a D := by
    dsimp only [z, w, t]
    change _ = (a X - a (C u)) * a D
    linear_combination square - constant_square + mapped
  have difference : w - z = scalar P (2 * v) := by
    dsimp only [w, z]
    rw [map_mul, map_ofNat]
    ring
  have unit : IsUnit (w - z) := by
    rw [difference]
    exact (isUnit_iff_ne_zero.mpr ordinate).map (scalar P)
  have paired := conjugate_pair_of_unit_difference t z w (a D) unit relation
  simpa [pointIdeal, t, z, w, xcoord, ycoord, scalar, a, map_sub] using paired

#print axioms conjugate_pair_of_unit_difference
#print axioms smooth_point_conjugate_pair

end
end BealCM.FiveFibre.ProjectiveCorrespondence
