import FourEdgeGeometry

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0

def chart42 : Chart :=
  [[0, 0, 0, 0, 1, 1, 3, 3, 4, 4, 5, 5],
   [0, 0, 1, 1, 0, 2, 1, 4, 3, 5, 4, 5],
   [0, 1, 0, 2, 3, 0, 4, 1, 5, 3, 5, 4],
   [0, 1, 2, 0, 3, 0, 4, 1, 5, 3, 5, 4],
   [1, 0, 3, 3, 0, 4, 0, 5, 1, 5, 3, 4],
   [1, 2, 0, 0, 4, 0, 5, 0, 5, 1, 4, 3],
   [3, 1, 4, 4, 0, 5, 0, 5, 0, 4, 1, 2],
   [3, 4, 1, 1, 5, 0, 5, 0, 4, 0, 3, 1],
   [4, 3, 5, 5, 1, 5, 0, 4, 0, 2, 0, 1],
   [4, 5, 3, 3, 5, 1, 4, 0, 2, 0, 1, 0],
   [5, 4, 5, 5, 3, 4, 1, 3, 0, 1, 0, 0],
   [5, 5, 4, 4, 4, 3, 2, 1, 1, 0, 0, 0]]

theorem exclude42 (x : Nat → ℝ) (p : Site → ℝ × ℝ)
    (hpos : ∀ i, i < 6 → 0 < x i)
    (hdiff : ∀ i j, i < 6 → j < 6 → i ≠ j → x i ≠ x j)
    (h : ∀ i j, sq (p i) (p j) = entry chart42 x i j) : False := by
  have m0 := necessary p (entry chart42 x) h 1 2 3 1 2 4
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 1 - x 0)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 1 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 1 - x 3) = 0 at m0
  have m1 := necessary p (entry chart42 x) h 1 2 3 1 2 5
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 1 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 1 - x 0)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 1 - x 0) = 0 at m1
  have m2 := necessary p (entry chart42 x) h 1 2 3 1 2 7
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 3 - x 1)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 3 - x 1) = 0 at m2
  have m3 := necessary p (entry chart42 x) h 1 2 3 1 2 8
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 4 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 4 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 4 - x 5) = 0 at m3
  have m4 := necessary p (entry chart42 x) h 1 2 3 1 2 11
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 5 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 5 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 5 - x 4) = 0 at m4
  have m5 := necessary p (entry chart42 x) h 1 2 3 2 3 4
  change det3 (x 0 + x 0 - x 1) (x 0 + x 0 - x 1) (x 0 + x 1 - x 0)
    (x 0 + x 0 - 0) (x 0 + x 0 - x 2) (x 0 + x 1 - x 3)
    (x 0 + x 0 - x 2) (x 0 + x 0 - 0) (x 0 + x 1 - x 3) = 0 at m5
  have m6 := necessary p (entry chart42 x) h 1 2 3 2 3 6
  change det3 (x 0 + x 0 - x 1) (x 0 + x 0 - x 1) (x 0 + x 3 - x 1)
    (x 0 + x 0 - 0) (x 0 + x 0 - x 2) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 2) (x 0 + x 0 - 0) (x 0 + x 3 - x 4) = 0 at m6
  unfold det3 at m0 m1 m2 m3 m4 m5 m6
  have hz : (-2 : ℝ) * ((x 2) * (x 2 - x 1) * (x 3 - x 1)) = 0 := by
    linear_combination - m0
      + m1
      - 3 * m2
      + m3
      + m4
      - m5
      + 2 * m6
  exact (mul_ne_zero (by norm_num : (-2 : ℝ) ≠ 0)
    (mul_ne_zero (mul_ne_zero (ne_of_gt (hpos 2 (by decide))) (sub_ne_zero.mpr (hdiff 2 1 (by decide) (by decide) (by decide)))) (sub_ne_zero.mpr (hdiff 3 1 (by decide) (by decide) (by decide))))) hz

#print axioms exclude42

end Erdos132.FourEdgeObstructions
