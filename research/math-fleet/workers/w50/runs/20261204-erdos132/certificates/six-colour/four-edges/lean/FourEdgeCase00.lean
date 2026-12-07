import FourEdgeGeometry

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0

def chart00 : Chart :=
  [[0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 3, 3],
   [0, 0, 0, 0, 1, 2, 3, 4, 4, 5, 2, 4],
   [0, 0, 0, 1, 0, 3, 4, 3, 5, 4, 2, 2],
   [0, 0, 1, 0, 1, 3, 2, 5, 3, 4, 4, 1],
   [0, 1, 0, 1, 0, 4, 5, 2, 4, 3, 4, 2],
   [2, 2, 3, 3, 4, 0, 2, 3, 3, 0, 2, 0],
   [2, 3, 4, 2, 5, 2, 0, 0, 2, 3, 0, 4],
   [2, 4, 3, 5, 2, 3, 0, 0, 3, 2, 0, 2],
   [2, 4, 5, 3, 4, 3, 2, 3, 0, 2, 4, 4],
   [2, 5, 4, 4, 3, 0, 3, 2, 2, 0, 4, 0],
   [3, 2, 2, 4, 4, 2, 0, 0, 4, 4, 0, 3],
   [3, 4, 2, 1, 2, 0, 4, 2, 4, 0, 3, 0]]

theorem exclude00 (x : Nat → ℝ) (p : Site → ℝ × ℝ)
    (hpos : ∀ i, i < 6 → 0 < x i)
    (hdiff : ∀ i j, i < 6 → j < 6 → i ≠ j → x i ≠ x j)
    (h : ∀ i j, sq (p i) (p j) = entry chart00 x i j) : False := by
  have m0 := necessary p (entry chart00 x) h 1 2 3 1 2 3
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 0) (x 0 + x 0 - x 0)
    (x 0 + x 0 - x 0) (x 0 + x 0 - 0) (x 0 + x 0 - x 1)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 1) (x 0 + x 0 - 0) = 0 at m0
  have m1 := necessary p (entry chart00 x) h 1 2 3 1 2 4
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 0) (x 0 + x 0 - x 1)
    (x 0 + x 0 - x 0) (x 0 + x 0 - 0) (x 0 + x 0 - x 0)
    (x 0 + x 0 - x 0) (x 0 + x 0 - x 1) (x 0 + x 0 - x 1) = 0 at m1
  unfold det3 at m0 m1
  have hz : (6 : ℝ) * ((x 0) * (x 0) * (x 0)) = 0 := by
    linear_combination m0
      + 2 * m1
  exact (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0)
    (mul_ne_zero (mul_ne_zero (ne_of_gt (hpos 0 (by decide))) (ne_of_gt (hpos 0 (by decide)))) (ne_of_gt (hpos 0 (by decide))))) hz

#print axioms exclude00

end Erdos132.FourEdgeObstructions
