import Mathlib

namespace Erdos552

/-- The cubic row sum after eliminating the edge and diagonal coefficients. -/
theorem cubic_annihilator_row (d a b c g e t : ℤ)
    (hb : b = g - 2*d + 1 - a*e)
    (hc : c = g - a*d - t) :
    d^3 + a*d^2 + b*d + c =
      (d+1)*g + d*(d-1)*(d-1+a) - a*e*d - t := by
  rw [hb, hc]
  ring

/-- Exact defect in the integer all-ones coefficient. -/
theorem cubic_annihilator_defect (d k a g e t : ℤ)
    (h : (d^2+k-d-1)*g =
      d*(d-1)*(d-1+a) - a*e*d - t) :
    (d^2+k-d-1)*(d-1+a-g) =
      (k-1)*(d-1+a) + a*e*d + t := by
  calc
    _ = (d^2+k-d-1)*(d-1+a) - (d^2+k-d-1)*g := by ring
    _ = _ := by rw [h]; ring

/-- An integer multiple of a positive denominator cannot approximate a half-integer
    multiple within half a denominator. -/
theorem cubic_annihilator_integer_gap (H E x j : ℤ)
    (hH : 0 < H) (hE : E = H*x)
    (hgap : |2*E-(4*j+1)*H| < H) : False := by
  have h : |2*x-(4*j+1)| * H < H := by
    have heq : 2*E-(4*j+1)*H = (2*x-(4*j+1))*H := by rw [hE]; ring
    rw [heq, abs_mul, abs_of_pos hH] at hgap
    exact hgap
  have hi : 1 ≤ |2*x-(4*j+1)| := by
    have hn : 2*x-(4*j+1) ≠ 0 := by omega
    rcases le_or_gt 0 (2*x-(4*j+1)) with hp | hm
    · rw [abs_of_nonneg hp]; omega
    · rw [abs_of_neg hm]; omega
  have hle := mul_le_mul_of_nonneg_right hi (le_of_lt hH)
  rw [one_mul] at hle
  exact (not_lt_of_ge hle) h

/-- Expansion of the twice-scaled deviation from the target half-integral offset. -/
theorem cubic_annihilator_error (d k a e t j : ℤ) :
    2*((k-1)*(d-1+a)+a*e*d+t) -
        (4*j+1)*(d^2+k-d-1) =
      (2*k-2-(4*j+1)*d)*(d-1) + 2*(k-1)*a +
        2*a*e*d + 2*t - (4*j+1)*(k-1) := by ring

end Erdos552

#print axioms Erdos552.cubic_annihilator_row
#print axioms Erdos552.cubic_annihilator_defect
#print axioms Erdos552.cubic_annihilator_integer_gap
#print axioms Erdos552.cubic_annihilator_error
