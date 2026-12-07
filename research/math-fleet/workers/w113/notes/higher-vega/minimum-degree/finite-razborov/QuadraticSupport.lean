import Mathlib.Tactic

/-! Two-coordinate elimination for a real quadratic on the nonnegative orthant. -/

namespace W113.MixedDiagonal

noncomputable section

def quadraticFace (a b p l m c x y : ℝ) : ℝ :=
  -a * x ^ 2 - 2*p*x*y - b*y^2 + l*x + m*y + c

/-- The two axis endpoints suffice whenever the adverse cross coefficient is
at least the geometric mean of the two diagonal magnitudes. No square root
appears in the hypotheses or the weights. -/
theorem negative_pair_endpoints (a b p l m c x y : ℝ)
    (ha : 0 < a) (hp : 0 < p) (hab : a*b ≤ p^2)
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h₁ : quadraticFace a b p l m c ((a*x+p*y)/a) 0 ≤ 0)
    (h₂ : quadraticFace a b p l m c 0 ((a*x+p*y)/p) ≤ 0) :
    quadraticFace a b p l m c x y ≤ 0 := by
  by_cases hzero : a*x+p*y = 0
  · have ax : a*x = 0 := by linarith [mul_nonneg ha.le hx, mul_nonneg hp.le hy]
    have py : p*y = 0 := by linarith [mul_nonneg ha.le hx, mul_nonneg hp.le hy]
    have ex : x = 0 := (mul_eq_zero.mp ax).resolve_left (ne_of_gt ha)
    have ey : y = 0 := (mul_eq_zero.mp py).resolve_left (ne_of_gt hp)
    simpa [ex, ey] using h₁
  · have positive : 0 < a*x+p*y := lt_of_le_of_ne
      (add_nonneg (mul_nonneg ha.le hx) (mul_nonneg hp.le hy)) (Ne.symm hzero)
    have identity :
        (a*x) * quadraticFace a b p l m c ((a*x+p*y)/a) 0 +
          (p*y) * quadraticFace a b p l m c 0 ((a*x+p*y)/p) =
        (a*x+p*y) * (quadraticFace a b p l m c x y +
          (p^2-a*b)*x*y/p) := by
      unfold quadraticFace
      field_simp [ne_of_gt ha, ne_of_gt hp]
      <;> ring
    have left := add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha.le hx) h₁)
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le hy) h₂)
    rw [identity] at left
    have inside : quadraticFace a b p l m c x y + (p^2-a*b)*x*y/p ≤ 0 := by
      by_contra! h
      exact (not_lt_of_ge left) (mul_pos positive h)
    have slack : 0 ≤ (p^2-a*b)*x*y/p :=
      div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hab) hx) hy) hp.le
    linarith

/-- Removing one nonnegative coordinate by completing the square only needs
the positive coefficients linking that coordinate to the others. -/
theorem eliminate_coordinate (d x s upper tail : ℝ) (hd : 0 < d) (hx : 0 ≤ x)
    (hs : s ≤ upper) (hbudget : upper^2 + d*tail ≤ 0) :
    -d*x^2 + 2*x*s + tail ≤ 0 := by
  have a : 0 ≤ x*(upper-s) := mul_nonneg hx (sub_nonneg.mpr hs)
  have b := sq_nonneg (d*x-upper)
  by_contra! h
  have impossible := mul_pos hd h
  nlinarith [mul_nonneg hd.le a]

#print axioms negative_pair_endpoints
#print axioms eliminate_coordinate

end
end W113.MixedDiagonal
