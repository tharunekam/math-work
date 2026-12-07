import FourEdgeGeometry

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0

def chart04 : Chart :=
  [[0, 0, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3],
   [0, 0, 0, 0, 1, 1, 0, 3, 3, 1, 3, 3],
   [0, 0, 0, 1, 0, 2, 0, 2, 3, 0, 1, 1],
   [0, 0, 1, 0, 2, 0, 2, 3, 2, 3, 4, 5],
   [0, 1, 0, 2, 0, 1, 2, 0, 2, 1, 0, 2],
   [0, 1, 2, 0, 1, 0, 3, 2, 0, 4, 3, 5],
   [1, 0, 0, 2, 2, 3, 0, 4, 5, 0, 3, 2],
   [1, 3, 2, 3, 0, 2, 4, 0, 1, 3, 0, 3],
   [1, 3, 3, 2, 2, 0, 5, 1, 0, 5, 3, 4],
   [2, 1, 0, 3, 1, 4, 0, 3, 5, 0, 2, 0],
   [2, 3, 1, 4, 0, 3, 3, 0, 3, 2, 0, 1],
   [3, 3, 1, 5, 2, 5, 2, 3, 4, 0, 1, 0]]

theorem exclude04 (x : Nat → ℝ) (p : Site → ℝ × ℝ)
    (hpos : ∀ i, i < 6 → 0 < x i)
    (hdiff : ∀ i j, i < 6 → j < 6 → i ≠ j → x i ≠ x j)
    (h : ∀ i j, sq (p i) (p j) = entry chart04 x i j) : False := by
  have m0 := necessary p (entry chart04 x) h 1 2 3 1 2 3
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 0) (x 0 + x 0 - x 0)
    (x 0 + x 0 - x 0) (x 0 + x 0 - 0) (x 0 + x 0 - x 1)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 1) (x 0 + x 0 - 0) = 0 at m0
  have m1 := necessary p (entry chart04 x) h 1 2 3 1 2 5
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 0) (x 0 + x 0 - x 1)
    (x 0 + x 0 - x 0) (x 0 + x 0 - 0) (x 0 + x 0 - x 2)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 1) (x 0 + x 0 - x 0) = 0 at m1
  have m2 := necessary p (entry chart04 x) h 1 2 3 1 2 7
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 0) (x 0 + x 1 - x 3)
    (x 0 + x 0 - x 0) (x 0 + x 0 - 0) (x 0 + x 1 - x 2)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 1) (x 0 + x 1 - x 3) = 0 at m2
  have m3 := necessary p (entry chart04 x) h 1 2 3 1 2 11
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 0) (x 0 + x 3 - x 3)
    (x 0 + x 0 - x 0) (x 0 + x 0 - 0) (x 0 + x 3 - x 1)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 1) (x 0 + x 3 - x 5) = 0 at m3
  have m4 := necessary p (entry chart04 x) h 1 2 3 1 4 5
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 0 - x 1)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 0) (x 0 + x 0 - x 2)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 2) (x 0 + x 0 - x 0) = 0 at m4
  have m5 := necessary p (entry chart04 x) h 1 2 3 1 4 7
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 1 - x 3)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 0) (x 0 + x 1 - x 2)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 2) (x 0 + x 1 - x 3) = 0 at m5
  have m6 := necessary p (entry chart04 x) h 1 2 5 1 2 11
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 0) (x 0 + x 3 - x 3)
    (x 0 + x 0 - x 0) (x 0 + x 0 - 0) (x 0 + x 3 - x 1)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 3 - x 5) = 0 at m6
  unfold det3 at m0 m1 m2 m3 m4 m5 m6
  have hz : (-3 : ℝ) * ((x 0) * (x 0) * (x 0)) = 0 := by
    linear_combination - m0
      + 2 * m1
      - m2
      + m3
      - 2 * m4
      + 2 * m5
      - m6
  exact (mul_ne_zero (by norm_num : (-3 : ℝ) ≠ 0)
    (mul_ne_zero (mul_ne_zero (ne_of_gt (hpos 0 (by decide))) (ne_of_gt (hpos 0 (by decide)))) (ne_of_gt (hpos 0 (by decide))))) hz

#print axioms exclude04

end Erdos132.FourEdgeObstructions
