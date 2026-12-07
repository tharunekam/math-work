import FourEdgeGeometry

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0

def chart65 : Chart :=
  [[0, 0, 0, 0, 1, 1, 2, 3, 3, 4, 4, 5],
   [0, 0, 1, 1, 0, 3, 4, 1, 4, 3, 5, 5],
   [0, 1, 0, 2, 3, 0, 5, 4, 1, 5, 3, 4],
   [0, 1, 2, 0, 3, 0, 5, 4, 1, 5, 3, 4],
   [1, 0, 3, 3, 0, 4, 3, 0, 5, 1, 2, 4],
   [1, 3, 0, 0, 4, 0, 4, 5, 0, 2, 1, 3],
   [2, 4, 5, 5, 3, 4, 0, 1, 3, 0, 1, 0],
   [3, 1, 4, 4, 0, 5, 1, 0, 5, 0, 4, 3],
   [3, 4, 1, 1, 5, 0, 3, 5, 0, 4, 0, 1],
   [4, 3, 5, 5, 1, 2, 0, 0, 4, 0, 3, 1],
   [4, 5, 3, 3, 2, 1, 1, 4, 0, 3, 0, 0],
   [5, 5, 4, 4, 4, 3, 0, 3, 1, 1, 0, 0]]

theorem exclude65 (x : Nat → ℝ) (p : Site → ℝ × ℝ)
    (hpos : ∀ i, i < 6 → 0 < x i)
    (hdiff : ∀ i j, i < 6 → j < 6 → i ≠ j → x i ≠ x j)
    (h : ∀ i j, sq (p i) (p j) = entry chart65 x i j) : False := by
  have m0 := necessary p (entry chart65 x) h 1 2 3 1 2 5
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 1 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 1 - x 0)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 1 - x 0) = 0 at m0
  have m1 := necessary p (entry chart65 x) h 1 2 3 2 3 4
  change det3 (x 0 + x 0 - x 1) (x 0 + x 0 - x 1) (x 0 + x 1 - x 0)
    (x 0 + x 0 - 0) (x 0 + x 0 - x 2) (x 0 + x 1 - x 3)
    (x 0 + x 0 - x 2) (x 0 + x 0 - 0) (x 0 + x 1 - x 3) = 0 at m1
  unfold det3 at m0 m1
  have hz : (1 : ℝ) * ((x 1) * (x 2) * (x 2)) = 0 := by
    linear_combination 2 * m0
      - m1
  exact (mul_ne_zero (by norm_num : (1 : ℝ) ≠ 0)
    (mul_ne_zero (mul_ne_zero (ne_of_gt (hpos 1 (by decide))) (ne_of_gt (hpos 2 (by decide)))) (ne_of_gt (hpos 2 (by decide))))) hz

#print axioms exclude65

end Erdos132.FourEdgeObstructions
