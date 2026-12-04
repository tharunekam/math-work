import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

namespace Erdos132.ChordSpectrum

/-- Eliminate the squared half-difference from two axis-aligned ellipses.
The first ellipse has center zero. The second is translated along the mean axis. -/
theorem common_midpoint_equation
    {p q r s a b u v : ℝ}
    (h₁ : p * u^2 + q * v^2 = 1)
    (h₂ : r * (a + b*u)^2 + s * (b*v)^2 = 1) :
    (q*r*b^2-s*b^2*p)*u^2 + (2*q*r*a*b)*u +
      (q*r*a^2+s*b^2-q) = 0 := by
  linear_combination q*h₂ - s*b^2*h₁

/-- A quadratic with a nonzero linear coefficient cannot vanish at three
pairwise distinct real numbers, including when its quadratic coefficient vanishes. -/
theorem not_three_midpoints {P Q R x y z : ℝ} (hQ : Q ≠ 0)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : P*x^2+Q*x+R = 0) (hy : P*y^2+Q*y+R = 0)
    (hz : P*z^2+Q*z+R = 0) : False := by
  have secant (u v : ℝ) (hne : u ≠ v)
      (hu : P*u^2+Q*u+R = 0) (hv : P*v^2+Q*v+R = 0) :
      P*(u+v)+Q = 0 := by
    have e : (u-v)*(P*(u+v)+Q) = 0 := by linear_combination hu-hv
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
  have e₁ := secant x y hxy hx hy
  have e₂ := secant x z hxz hx hz
  have e : P*(y-z) = 0 := by linear_combination e₁-e₂
  have hP := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hyz)
  apply hQ
  simpa [hP] using e₁

/-- The mean and half-difference of a pair of cosine samples satisfy
the cleared-denominator ellipse equation. -/
theorem cosine_pair_ellipse (t h : ℝ) :
    Real.sin h ^ 2 * ((Real.cos (t-h)+Real.cos (t+h))/2)^2 +
    Real.cos h ^ 2 * ((Real.cos (t-h)-Real.cos (t+h))/2)^2 =
    Real.sin h ^ 2 * Real.cos h ^ 2 := by
  rw [Real.cos_sub, Real.cos_add]
  linear_combination (Real.sin h ^ 2 * Real.cos h ^ 2) * Real.sin_sq_add_cos_sq t

/-- The fixed-gap obstruction used in the overlap bound. The two arrays hold
the angular midpoints of three alleged matches of the same pair of gaps. -/
theorem no_three_cosine_gaps
    (x y : Fin 3 → ℝ) (h k a b : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : Real.cos h ≠ 0) (hs : Real.sin k ≠ 0)
    (hinj : Function.Injective (fun i => Real.cos (x i)))
    (leftMatch : ∀ i, Real.cos (y i-k) = a+b*Real.cos (x i-h))
    (rightMatch : ∀ i, Real.cos (y i+k) = a+b*Real.cos (x i+h)) : False := by
  let u := fun i : Fin 3 => (Real.cos (x i-h) + Real.cos (x i+h))/2
  let v := fun i : Fin 3 => (Real.cos (x i-h) - Real.cos (x i+h))/2
  let p := Real.sin h ^ 2
  let q := Real.cos h ^ 2
  let r := Real.sin k ^ 2
  let s := Real.cos k ^ 2
  let P := q*r*b^2 - s*b^2*p
  let Q := 2*q*r*a*b
  let R := q*r*a^2 + s*b^2*p*q - q*r*s
  have root (i : Fin 3) : P*(u i)^2 + Q*(u i)+R = 0 := by
    have e₁ : p*(u i)^2 + q*(v i)^2 = p*q := cosine_pair_ellipse (x i) h
    have e₂ := cosine_pair_ellipse (y i) k
    rw [leftMatch i, rightMatch i] at e₂
    have mean : (a+b*Real.cos (x i-h)+(a+b*Real.cos (x i+h)))/2 = a+b*u i := by
      dsimp [u]; ring
    have diff : (a+b*Real.cos (x i-h)-(a+b*Real.cos (x i+h)))/2 = b*v i := by
      dsimp [v]; ring
    rw [mean, diff] at e₂
    change r*(a+b*u i)^2 + s*(b*v i)^2 = r*s at e₂
    dsimp only [P,Q,R]
    linear_combination q*e₂ - s*b^2*e₁
  have hu : Function.Injective u := by
    intro i j eq
    apply hinj
    have formula (t : Fin 3) : u t = Real.cos (x t)*Real.cos h := by
      dsimp [u]; rw [Real.cos_sub, Real.cos_add]; ring
    rw [formula i, formula j] at eq
    exact mul_right_cancel₀ hc eq
  have hQ : Q ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hc))
      (pow_ne_zero _ hs)) ha) hb
  exact not_three_midpoints hQ (hu.ne (by decide : (0 : Fin 3) ≠ 1))
    (hu.ne (by decide : (0 : Fin 3) ≠ 2)) (hu.ne (by decide : (1 : Fin 3) ≠ 2))
    (root 0) (root 1) (root 2)

end Erdos132.ChordSpectrum

#print axioms Erdos132.ChordSpectrum.common_midpoint_equation
#print axioms Erdos132.ChordSpectrum.not_three_midpoints
#print axioms Erdos132.ChordSpectrum.cosine_pair_ellipse

#print axioms Erdos132.ChordSpectrum.no_three_cosine_gaps
