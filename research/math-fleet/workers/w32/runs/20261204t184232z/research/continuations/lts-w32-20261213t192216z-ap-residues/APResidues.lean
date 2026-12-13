import Mathlib

namespace W32APResidues

theorem partial_fraction (a d i j : ℚ) (hd : d ≠ 0) (hij : j ≠ i)
    (hi : a + i*d ≠ 0) (hj : a + j*d ≠ 0) :
    1 / ((a+i*d)*(a+j*d)) =
      (1/(a+i*d)-1/(a+j*d))/(d*(j-i)) := by
  field_simp [hd, sub_ne_zero.mpr hij, hi, hj] <;> ring

theorem four_row_conservation (g01 g02 g03 g12 g13 g23 : ℤ) :
    (6*g01+3*g02+2*g03) + (-6*g01+6*g12+3*g13) +
    (-3*g02-6*g12+6*g23) + (-2*g03-3*g13-6*g23) = 0 := by ring

theorem local_energy_threshold (x : ℝ) (hx : 0 ≤ x) (h : x ≤ 1/9) :
    (2+x)^2 ≤ (19/9)^2 := by
  nlinarith [mul_nonneg (show 0 ≤ 1/9-x by linarith)
    (show 0 ≤ 37/9+x by linarith)]

def sqDist (a b : ℤ × ℤ) : ℤ := (a.1-b.1)^2+(a.2-b.2)^2

theorem attained_witness :
    sqDist (40060719543,26163207962) (26163207962,0) =
      877654279006889313005 ∧
    sqDist (40060719543,26163207962) (13349829949,13349829949) =
      877654279006889313005 := by
  norm_num [sqDist]

end W32APResidues
