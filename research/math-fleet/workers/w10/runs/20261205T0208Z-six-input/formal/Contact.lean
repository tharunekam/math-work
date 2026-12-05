import Mathlib

namespace MO511399.Contact

def cubic (a b c x : ℝ) : ℝ := (1 + a*x) * (1 + b*x) * (1 + c*x)

def slopeNumerator (a b c x : ℝ) : ℝ :=
  3*(a*b*c)*x^2 + 2*(a*b + a*c + b*c)*x + (a + b + c)

def quadraticTerm (a b c x : ℝ) : ℝ := 3*(a*b*c)*x + (a*b + a*c + b*c)

/-- The numerator of the second derivative of the positive square root has fixed sign. -/
theorem curvature_positive (a b c x : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hx : 1 ≤ x) :
    slopeNumerator a b c x ^ 2 < 4 * cubic a b c x * quadraticTerm a b c x := by
  let A := a*b*c
  let B := a*b + a*c + b*c
  let C := a+b+c
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : 0 < c := by linarith
  have hx0 : 0 < x := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hbc : 1 ≤ b*c := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hc0.le, hc]
  have hac : 1 ≤ a*c := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hc0.le, hc]
  have hab : 1 ≤ a*b := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hb0.le, hb]
  have hsum : 0 ≤ 3*A-C := by
    dsimp [A,C]
    nlinarith only [mul_nonneg ha0.le (sub_nonneg.mpr hbc),
      mul_nonneg hb0.le (sub_nonneg.mpr hac), mul_nonneg hc0.le (sub_nonneg.mpr hab)]
  have hx2 : 0 ≤ x^2-1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ x+1 by linarith)]
  have hpos : 0 < 3*A^2*x^4 + 4*A*B*x^3 + 6*A*C*(x^2-1) + C*(3*A-C)
      + 3*A*C + 12*A*x + 4*B := by positivity
  have heq : 4 * cubic a b c x * quadraticTerm a b c x - slopeNumerator a b c x ^ 2
      = 3*A^2*x^4 + 4*A*B*x^3 + 6*A*C*(x^2-1) + C*(3*A-C) + 3*A*C + 12*A*x + 4*B := by
    dsimp [cubic, quadraticTerm, slopeNumerator, A, B, C]
    ring
  apply sub_pos.mp
  rw [heq]
  exact hpos

/-- A real affine line cannot have triple contact with the cubic above a marked input x ≥ 1.
The three identities are the constant, linear and quadratic coefficients at x. -/
theorem no_triple_contact (a b c x : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hx : 1 ≤ x) :
    ¬ ∃ y m : ℝ, y^2 = cubic a b c x ∧
      2*y*m = slopeNumerator a b c x ∧ m^2 = quadraticTerm a b c x := by
  rintro ⟨y,m,hy,hm,hq⟩
  have heq : slopeNumerator a b c x ^ 2 = 4 * cubic a b c x * quadraticTerm a b c x := by
    rw [← hm, ← hy, ← hq]
    ring
  exact (ne_of_lt (curvature_positive a b c x ha hb hc hx)) heq

end MO511399.Contact

#print axioms MO511399.Contact.no_triple_contact
