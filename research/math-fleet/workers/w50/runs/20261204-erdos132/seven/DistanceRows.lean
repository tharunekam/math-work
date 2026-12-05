import PlanarGram
import CircleIncidence

namespace Erdos132.DistanceRows
open Erdos132.PlanarGram Finset EuclideanGeometry
open scoped BigOperators

/-- Write a row of the squared-distance matrix in terms of the first
and second coordinate moments of the common finite set. -/
theorem row_sum (A : Finset Plane) (p : Plane) :
    (∑ z ∈ A, sqDist p z) =
      (A.card : ℝ) * (p 0 ^ 2 + p 1 ^ 2) -
      2 * p 0 * (∑ z ∈ A, z 0) - 2 * p 1 * (∑ z ∈ A, z 1) +
      ∑ z ∈ A, (z 0 ^ 2 + z 1 ^ 2) := by
  calc
    _ = ∑ z ∈ A, ((p 0 ^ 2 + p 1 ^ 2) -
        2 * p 0 * z 0 - 2 * p 1 * z 1 + (z 0 ^ 2 + z 1 ^ 2)) := by
      apply sum_congr rfl
      intro z _
      rw [sqDist_coords]
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
      ring

/-- Equal sums of squared distances put all sites on the circle about
their centroid. The circle may have radius zero for a singleton. -/
theorem on_circle_of_constant_rows (A : Finset Plane) (hA : A.Nonempty)
    (rows : ∀ p ∈ A, ∀ q ∈ A, (∑ z ∈ A, sqDist p z) = ∑ z ∈ A, sqDist q z) :
    ∃ C : Sphere Plane, ∀ p ∈ A, p ∈ C := by
  obtain ⟨q,hq⟩ := hA
  let n : ℝ := A.card
  have hn : 0 < n := by
    change 0 < (A.card : ℝ)
    exact_mod_cast (card_pos.mpr (show A.Nonempty from ⟨q,hq⟩))
  let c : Plane := WithLp.toLp 2 (fun i : Fin 2 => (∑ z ∈ A, z i) / n)
  have moments (i : Fin 2) : (∑ z ∈ A, z i) = n * c i := by
    change (∑ z ∈ A, z i) = n * ((∑ z ∈ A, z i) / n)
    field_simp
  refine ⟨⟨c, dist q c⟩, ?_⟩
  intro p hp
  change dist p c = dist q c
  have h := rows p hp q hq
  rw [row_sum A p, row_sum A q, moments 0, moments 1] at h
  change n * _ - _ - _ + _ = n * _ - _ - _ + _ at h
  have delta : n * (sqDist p c - sqDist q c) = 0 := by
    rw [sqDist_coords, sqDist_coords]
    linear_combination h
  have equal := (mul_eq_zero.mp delta).resolve_left hn.ne'
  unfold sqDist at equal
  exact (sq_eq_sq₀ (show 0 ≤ dist p c from dist_nonneg)
    (show 0 ≤ dist q c from dist_nonneg)).mp (sub_eq_zero.mp equal)

/-- Two circles containing the same three distinct sites coincide. -/
theorem circle_eq_of_common_set (A : Finset Plane) (hA : 3 ≤ A.card)
    (C D : Sphere Plane) (hC : ∀ p ∈ A, p ∈ C) (hD : ∀ p ∈ A, p ∈ D) : C = D := by
  classical
  by_contra ne
  have overlap := Erdos132.CircleIncidence.overlap_le_two A ne
  have sub : A ⊆ Erdos132.CircleIncidence.sitesOn A C ∩
      Erdos132.CircleIncidence.sitesOn A D := by
    exact fun p hp => mem_inter.mpr
      ⟨mem_filter.mpr ⟨hp,hC p hp⟩,mem_filter.mpr ⟨hp,hD p hp⟩⟩
  have := card_le_card sub
  omega

end Erdos132.DistanceRows

#print axioms Erdos132.DistanceRows.row_sum
#print axioms Erdos132.DistanceRows.on_circle_of_constant_rows
#print axioms Erdos132.DistanceRows.circle_eq_of_common_set
