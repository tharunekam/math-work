import Mathlib

namespace Erdos77CliqueThinning

theorem triangle_budget (n d t e T : ℝ)
    (he : 2 * e = n * d) (hT : 3 * T ≤ t * e) :
    6 * T ≤ n * d * t := by
  have hh := congrArg (fun x : ℝ => x * t) he
  nlinarith only [hT, hh]

theorem mean_degree_cap (n d t : ℝ)
    (hn : 0 ≤ n) (ht : 0 ≤ t)
    (h : d ^ 2 ≤ d + t * (n - 1)) :
    d ≤ 1 + Real.sqrt (t * n) := by
  have hs := Real.sq_sqrt (mul_nonneg ht hn)
  have hs0 := Real.sqrt_nonneg (t * n)
  by_contra! hb
  have hprod : 0 < (d - 1 - Real.sqrt (t * n)) *
      (d + Real.sqrt (t * n)) := mul_pos (by linarith) (by linarith)
  nlinarith only [h, ht, hs, hs0, hprod]

theorem triangle_thinning_retention (n q D t T eps : ℝ)
    (hn : 0 ≤ n) (hq : 0 ≤ q)
    (hT : 6 * T ≤ n * D * t)
    (heps : q ^ 2 * D * t ≤ 6 * eps) :
    n * q * (1 - eps) ≤ n * q - q ^ 3 * T := by
  have ha := mul_le_mul_of_nonneg_left hT (pow_nonneg hq 3)
  have hb := mul_le_mul_of_nonneg_left heps (mul_nonneg hn hq)
  nlinarith only [ha, hb]

#print axioms triangle_budget
#print axioms mean_degree_cap
#print axioms triangle_thinning_retention

end Erdos77CliqueThinning
