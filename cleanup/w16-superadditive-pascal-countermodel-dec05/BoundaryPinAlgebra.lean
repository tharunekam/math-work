import Mathlib

namespace Erdos77BoundaryPin

/-- The two complementary intersections of two low-red-degree rows differ by
at most one in the unfavorable direction. The exact partition identity is
supplied as a hypothesis. -/
theorem common_color_balance (N d1 d2 edge red blue : ℤ)
    (h1 : 2 * d1 ≤ N - 1) (h2 : 2 * d2 ≤ N - 1)
    (he : 0 ≤ edge)
    (hbal : blue = N - 2 - d1 - d2 + 2 * edge + red) :
    red - 1 ≤ blue := by
  omega

/-- Scalar endpoint of the three arbitrary-pin obstruction.
The mean intersection c is bounded above by p; the count inequality is
the ordered-pair double count followed by Cauchy–Schwarz. -/
theorem impossible_large (N M p d c : ℝ)
    (hN : 8 ≤ N) (hp : 1 ≤ p) (hM : N ≤ 4 * M)
    (hlo : N ≤ 2 * p * d) (hhi : d ≤ (N - 1) / 2)
    (hc : c ≤ p) (hcount : M * d ^ 2 ≤ N * (d + (M - 1) * c))
    (hbig : 4 * p ^ 2 * (p + 2) ≤ N) : False := by
  have hNp : 0 < N := by linarith
  have hpp : 0 < p := by linarith
  have hMp : 0 < M := by linarith
  have hMm : 0 ≤ M - 1 := by linarith
  have hd : 0 ≤ d := by
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg (show 0 < 2 * p by positivity) hn
    linarith
  have hs : N ^ 2 ≤ (2 * p * d) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlo)
      (show 0 ≤ 2 * p * d + N by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hbig hNp.le
  have hscaled : (4 * p ^ 2) * (N * (p + 2)) ≤ (4 * p ^ 2) * d ^ 2 := by
    nlinarith only [hs, hmul]
  have hd2 : N * (p + 2) ≤ d ^ 2 := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_left h (show 0 < 4 * p ^ 2 by positivity)
    exact (not_lt_of_ge hscaled) hlt
  have hineq : N * (M * (p + 2)) ≤ N * ((N - 1) / 2 + (M - 1) * p) := by
    calc
      N * (M * (p + 2)) = M * (N * (p + 2)) := by ring
      _ ≤ M * d ^ 2 := mul_le_mul_of_nonneg_left hd2 hMp.le
      _ ≤ N * (d + (M - 1) * c) := hcount
      _ ≤ N * ((N - 1) / 2 + (M - 1) * p) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hhi (mul_le_mul_of_nonneg_left hc hMm)) hNp.le
  have hf : M * (p + 2) ≤ (N - 1) / 2 + (M - 1) * p := by
    by_contra! h
    have hlt := mul_lt_mul_of_pos_left h hNp
    exact (not_lt_of_ge hineq) hlt
  nlinarith [hp, hM, hf]

#print axioms common_color_balance
#print axioms impossible_large

end Erdos77BoundaryPin
