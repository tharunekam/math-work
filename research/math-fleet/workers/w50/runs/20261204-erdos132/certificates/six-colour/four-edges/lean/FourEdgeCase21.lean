import FourEdgeGeometry

namespace Erdos132.FourEdgeObstructions

set_option maxHeartbeats 0

def chart21 : Chart :=
  [[0, 0, 0, 0, 1, 1, 3, 3, 4, 4, 5, 5],
   [0, 0, 1, 1, 0, 3, 1, 4, 2, 5, 4, 5],
   [0, 1, 0, 2, 2, 0, 4, 1, 5, 3, 5, 4],
   [0, 1, 2, 0, 3, 0, 4, 1, 5, 3, 5, 4],
   [1, 0, 2, 3, 0, 4, 0, 5, 1, 5, 3, 4],
   [1, 3, 0, 0, 4, 0, 5, 0, 5, 1, 4, 3],
   [3, 1, 4, 4, 0, 5, 0, 5, 0, 4, 1, 3],
   [3, 4, 1, 1, 5, 0, 5, 0, 4, 0, 2, 1],
   [4, 2, 5, 5, 1, 5, 0, 4, 0, 3, 0, 1],
   [4, 5, 3, 3, 5, 1, 4, 0, 3, 0, 1, 0],
   [5, 4, 5, 5, 3, 4, 1, 2, 0, 1, 0, 0],
   [5, 5, 4, 4, 4, 3, 3, 1, 1, 0, 0, 0]]

theorem exclude21 (x : Nat → ℝ) (p : Site → ℝ × ℝ)
    (hpos : ∀ i, i < 6 → 0 < x i)
    (hdiff : ∀ i j, i < 6 → j < 6 → i ≠ j → x i ≠ x j)
    (h : ∀ i j, sq (p i) (p j) = entry chart21 x i j) : False := by
  have m0 := necessary p (entry chart21 x) h 1 2 3 1 2 3
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 0 - x 1)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 0 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 0 - 0) = 0 at m0
  have m1 := necessary p (entry chart21 x) h 1 2 3 1 2 4
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 1 - x 0)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 1 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 1 - x 3) = 0 at m1
  have m2 := necessary p (entry chart21 x) h 1 2 3 1 2 5
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 1 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 1 - x 0)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 1 - x 0) = 0 at m2
  have m3 := necessary p (entry chart21 x) h 1 2 3 1 2 6
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 3 - x 1)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 3 - x 4) = 0 at m3
  have m4 := necessary p (entry chart21 x) h 1 2 3 1 2 7
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 3 - x 1)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 3 - x 1) = 0 at m4
  have m5 := necessary p (entry chart21 x) h 1 2 3 1 2 8
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 4 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 4 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 4 - x 5) = 0 at m5
  have m6 := necessary p (entry chart21 x) h 1 2 3 1 2 9
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 4 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 4 - x 3)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 4 - x 3) = 0 at m6
  have m7 := necessary p (entry chart21 x) h 1 2 3 1 2 10
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 5 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 5 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 5 - x 5) = 0 at m7
  have m8 := necessary p (entry chart21 x) h 1 2 3 1 2 11
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 5 - x 5)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 5 - x 4)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 5 - x 4) = 0 at m8
  have m9 := necessary p (entry chart21 x) h 1 2 3 1 3 4
  change det3 (x 0 + x 0 - 0) (x 0 + x 0 - x 1) (x 0 + x 1 - x 0)
    (x 0 + x 0 - x 1) (x 0 + x 0 - x 2) (x 0 + x 1 - x 2)
    (x 0 + x 0 - x 1) (x 0 + x 0 - 0) (x 0 + x 1 - x 3) = 0 at m9
  have m10 := necessary p (entry chart21 x) h 1 2 3 2 3 4
  change det3 (x 0 + x 0 - x 1) (x 0 + x 0 - x 1) (x 0 + x 1 - x 0)
    (x 0 + x 0 - 0) (x 0 + x 0 - x 2) (x 0 + x 1 - x 2)
    (x 0 + x 0 - x 2) (x 0 + x 0 - 0) (x 0 + x 1 - x 3) = 0 at m10
  have m11 := necessary p (entry chart21 x) h 1 2 3 2 3 5
  change det3 (x 0 + x 0 - x 1) (x 0 + x 0 - x 1) (x 0 + x 1 - x 3)
    (x 0 + x 0 - 0) (x 0 + x 0 - x 2) (x 0 + x 1 - x 0)
    (x 0 + x 0 - x 2) (x 0 + x 0 - 0) (x 0 + x 1 - x 0) = 0 at m11
  have m12 := necessary p (entry chart21 x) h 1 2 3 2 3 6
  change det3 (x 0 + x 0 - x 1) (x 0 + x 0 - x 1) (x 0 + x 3 - x 1)
    (x 0 + x 0 - 0) (x 0 + x 0 - x 2) (x 0 + x 3 - x 4)
    (x 0 + x 0 - x 2) (x 0 + x 0 - 0) (x 0 + x 3 - x 4) = 0 at m12
  unfold det3 at m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12
  have hz : (-8 : ℝ) * ((x 0) * (x 0) * (x 2)) = 0 := by
    linear_combination - 3 * m0
      + 6 * m1
      - 6 * m2
      + 6 * m3
      + 6 * m4
      - 8 * m5
      + 6 * m6
      + 6 * m7
      - 8 * m8
      - 6 * m9
      + 4 * m10
      - 7 * m11
      - 7 * m12
  exact (mul_ne_zero (by norm_num : (-8 : ℝ) ≠ 0)
    (mul_ne_zero (mul_ne_zero (ne_of_gt (hpos 0 (by decide))) (ne_of_gt (hpos 0 (by decide)))) (ne_of_gt (hpos 2 (by decide))))) hz

#print axioms exclude21

end Erdos132.FourEdgeObstructions
