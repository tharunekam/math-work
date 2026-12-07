import FourEdgeGeometry

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0

def chart07 : Chart :=
  [[0, 0, 0, 0, 1, 2, 3, 3, 4, 4, 5, 5],
   [0, 0, 1, 1, 0, 3, 2, 4, 3, 5, 4, 5],
   [0, 1, 0, 2, 0, 3, 2, 4, 3, 5, 4, 5],
   [0, 1, 2, 0, 3, 0, 4, 2, 5, 3, 5, 4],
   [1, 0, 0, 3, 0, 4, 0, 5, 2, 5, 3, 4],
   [2, 3, 3, 0, 4, 0, 5, 0, 5, 2, 4, 3],
   [3, 2, 2, 4, 0, 5, 0, 5, 0, 4, 2, 3],
   [3, 4, 4, 2, 5, 0, 5, 0, 4, 0, 3, 2],
   [4, 3, 3, 5, 2, 5, 0, 4, 0, 3, 0, 2],
   [4, 5, 5, 3, 5, 2, 4, 0, 3, 0, 1, 0],
   [5, 4, 4, 5, 3, 4, 2, 3, 0, 1, 0, 0],
   [5, 5, 5, 4, 4, 3, 3, 2, 2, 0, 0, 0]]

theorem exclude07 (x : Nat → ℝ) (p : Site → ℝ × ℝ)
    (hpos : ∀ i, i < 6 → 0 < x i)
    (hdiff : ∀ i j, i < 6 → j < 6 → i ≠ j → x i ≠ x j)
    (h : ∀ i j, sq (p i) (p j) = entry chart07 x i j) : False := by
  have m0 := necessary p (entry chart07 x) h 1 2 3 1 2 5
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 2 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 2 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 2 - x 0) = 0 at m0
  have m1 := necessary p (entry chart07 x) h 1 2 3 1 2 6
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 3 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 3 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 3 - x 4) = 0 at m1
  have m2 := necessary p (entry chart07 x) h 1 2 3 1 2 7
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 3 - x 2) = 0 at m2
  have m3 := necessary p (entry chart07 x) h 1 2 3 1 2 8
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 4 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 4 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 4 - x 5) = 0 at m3
  have m4 := necessary p (entry chart07 x) h 1 2 3 1 2 9
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 4 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 4 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 4 - x 3) = 0 at m4
  have m5 := necessary p (entry chart07 x) h 1 2 3 1 2 10
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 5 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 5 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 5 - x 5) = 0 at m5
  have m6 := necessary p (entry chart07 x) h 1 2 3 1 2 11
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 5 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 5 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 5 - x 4) = 0 at m6
  have m7 := necessary p (entry chart07 x) h 1 2 3 1 4 5
  change det3 (x 0 + x 0 - 0) (x 0 + x 1 - x 0) (x 0 + x 2 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 0) (x 0 + x 2 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 3) (x 0 + x 2 - x 0) = 0 at m7
  have m8 := necessary p (entry chart07 x) h 1 2 3 1 4 6
  change det3 (x 0 + x 0 - 0) (x 0 + x 1 - x 0) (x 0 + x 3 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 0) (x 0 + x 3 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 3) (x 0 + x 3 - x 4) = 0 at m8
  have m9 := necessary p (entry chart07 x) h 1 2 3 1 4 7
  change det3 (x 0 + x 0 - 0) (x 0 + x 1 - x 0) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 0) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 3) (x 0 + x 3 - x 2) = 0 at m9
  have m10 := necessary p (entry chart07 x) h 1 2 3 1 4 8
  change det3 (x 0 + x 0 - 0) (x 0 + x 1 - x 0) (x 0 + x 4 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 0) (x 0 + x 4 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 3) (x 0 + x 4 - x 5) = 0 at m10
  have m11 := necessary p (entry chart07 x) h 1 2 3 1 4 9
  change det3 (x 0 + x 0 - 0) (x 0 + x 1 - x 0) (x 0 + x 4 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 0) (x 0 + x 4 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 3) (x 0 + x 4 - x 3) = 0 at m11
  have m12 := necessary p (entry chart07 x) h 1 2 3 1 4 10
  change det3 (x 0 + x 0 - 0) (x 0 + x 1 - x 0) (x 0 + x 5 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 0) (x 0 + x 5 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 3) (x 0 + x 5 - x 5) = 0 at m12
  have m13 := necessary p (entry chart07 x) h 1 2 3 1 4 11
  change det3 (x 0 + x 0 - 0) (x 0 + x 1 - x 0) (x 0 + x 5 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 0) (x 0 + x 5 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 1 - x 3) (x 0 + x 5 - x 4) = 0 at m13
  have m14 := necessary p (entry chart07 x) h 1 2 3 1 5 6
  change det3 (x 0 + x 0 - 0) (x 0 + x 2 - x 3) (x 0 + x 3 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 2 - x 3) (x 0 + x 3 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 2 - x 0) (x 0 + x 3 - x 4) = 0 at m14
  unfold det3 at m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14
  have hz : (-116 : ℝ) * ((x 0) * (x 0) * (x 1)) = 0 := by
    linear_combination 13 * m0
      + m1
      - 28 * m2
      - 40 * m3
      - 11 * m4
      - 11 * m5
      - 40 * m6
      + 13 * m7
      + 13 * m8
      - 16 * m9
      - 4 * m10
      + 25 * m11
      + 25 * m12
      - 4 * m13
      - 12 * m14
  exact (mul_ne_zero (by norm_num : (-116 : ℝ) ≠ 0)
    (mul_ne_zero (mul_ne_zero (ne_of_gt (hpos 0 (by decide))) (ne_of_gt (hpos 0 (by decide)))) (ne_of_gt (hpos 1 (by decide))))) hz

#print axioms exclude07

end Erdos132.FourEdgeObstructions
