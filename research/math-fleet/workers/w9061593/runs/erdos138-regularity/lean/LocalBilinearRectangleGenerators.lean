import CubicInverseCore

namespace E138Regularity.Higher

/-- After the two nested congruence splits the mixed coefficient has the
cubic step, the linear coefficients have the square step, and the displacement
of the intermediate center contributes exactly the two displayed lower terms. -/
theorem nested_bilinear_frequency_taylor {K : Type*} [CommRing K]
    (q r s t c u v w a b e f i j : K) :
    q*r*s*t*(c+u*(a+r*(e+s*i))+v*(b+r*(f+s*j))+
      w*(a+r*(e+s*i))*(b+r*(f+s*j))) =
    q*r*s*t*(c+u*(a+r*e)+v*(b+r*f)+w*(a+r*e)*(b+r*f))+
      t*i*(q*r^2*s^2*(u+w*b)+q*r^3*s^2*w*f)+
      t*j*(q*r^2*s^2*(v+w*a)+q*r^3*s^2*w*e)+
      t*i*j*(q*r^3*s^3*w) := by ring

/-- The three residual faces are evaluated on original marked vertices.
The two horizontal faces require only their shared interval interpolation. -/
theorem rectangle_residual_two_heights {K : Type*} [Field K]
    (F X Y : K → K) (slope intercept z z₁ z₂ : K) (distinct : z₂ ≠ z₁)
    (atSite : F z - X z - Y z = intercept + slope*z)
    (atFirst : F z₁ - X z₁ - Y z₁ = intercept + slope*z₁)
    (atSecond : F z₂ - X z₂ - Y z₂ = intercept + slope*z₂) :
    F z = X z + Y z +
      ((z₂-z)*(F z₁-X z₁-Y z₁)+(z-z₁)*(F z₂-X z₂-Y z₂))/(z₂-z₁) := by
  rw [atFirst, atSecond]
  have identity : ((z₂-z)*(intercept+slope*z₁)+(z-z₁)*(intercept+slope*z₂))/(z₂-z₁) =
      intercept + slope*z := by
    apply (div_eq_iff (sub_ne_zero.mpr distinct)).mpr
    ring
  rw [identity]
  linear_combination atSite

end E138Regularity.Higher
