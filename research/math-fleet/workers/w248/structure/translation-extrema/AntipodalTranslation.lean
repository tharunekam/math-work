import Init

namespace MO515077.AntipodalTranslation

/-- Clear the denominator in K = I + (n/q)X. -/
theorem scaled_trace (n q a b c d : Int) (hn : n ≠ 0)
    (h : (q+n*a)*(q+n*d)-(n*b)*(n*c)=q*q) :
    q*(a+d) = -(n*(a*d-b*c)) := by
  have eq : n*(q*(a+d)+n*(a*d-b*c))=0 := by
    calc
      _ = (q+n*a)*(q+n*d)-(n*b)*(n*c)-q*q := by grind
      _ = 0 := by rw [h]; omega
  have hz := (Int.mul_eq_zero.mp eq).resolve_left hn
  omega

theorem scaled_matrix_trace (n q a b c d : Int) (hn : n ≠ 0)
    (h : (q+n*a)*(q+n*d)-(n*b)*(n*c)=q*q) :
    q*((q+n*a)+(q+n*d)) = 2*q*q-n*n*(a*d-b*c) := by
  have ht := scaled_trace n q a b c d hn h
  calc
    _ = 2*q*q+n*(q*(a+d)) := by grind
    _ = _ := by rw [ht]; grind

/-- In a basis with its first vector in the kernel, a traceless
two-by-two matrix has only the upper-right entry available. -/
theorem nilpotent_shape (a c d : Int) (h₀ : a=0) (h₁ : c=0)
    (htr : a+d=0) : a=0 ∧ c=0 ∧ d=0 := by omega

/-- The horizontal-coordinate change at i after an integral Möbius matrix
takes an additional right translation. The denominator in the formula is
(c²+d²)(c²+(d+tc)²); the determinant multiplies the numerator. -/
theorem shear_difference (a b c d t : Int) :
    (a*c+(b+t*a)*(d+t*c))*(c*c+d*d) -
      (a*c+b*d)*(c*c+(d+t*c)*(d+t*c)) =
      t*(a*d-b*c)*(d*(d+t*c)-c*c) := by grind

/-- The same identity with a rational translation t=p/q and both
numerator and denominator of the new horizontal coordinate multiplied by q². -/
theorem rational_shear_difference (a b c d p q : Int) :
    ((q*a)*(q*c)+(q*b+p*a)*(q*d+p*c))*(c*c+d*d) -
      (a*c+b*d)*((q*c)*(q*c)+(q*d+p*c)*(q*d+p*c)) =
      p*(a*d-b*c)*(d*(q*d+p*c)-q*c*c) := by grind

/-- Right multiplication by S fixes the base point i exactly. -/
theorem rotation_fixed (a b c d : Int) :
    (b*d+(-a)*(-c)=a*c+b*d) ∧ (d*d+(-c)*(-c)=c*c+d*d) := by
  constructor <;> grind

/-- The real numerator of 1/((d+ci)(e+fi)) is de−cf. -/
theorem reciprocal_real_bound (c d e f : Int) :
    (d*e-c*f)*(d*e-c*f) ≤ (c*c+d*d)*(e*e+f*f) := by
  have sq (x : Int) : 0 ≤ x*x := by cases x <;> exact Int.natCast_nonneg _
  have hs := sq (c*e+d*f)
  have he : (c*c+d*d)*(e*e+f*f) =
      (d*e-c*f)*(d*e-c*f)+(c*e+d*f)*(c*e+d*f) := by grind
  rw [he]
  omega

/-- In the new basis a parabolic with off-diagonal integer m acts on the
horizontal-coordinate ratio by precisely n*m/q. -/
theorem parabolic_horizontal (a b c d m n q : Int) :
    (q*a+n*m*c)*c+(q*b+n*m*d)*d =
      q*(a*c+b*d)+n*m*(c*c+d*d) := by grind

#print axioms scaled_trace
#print axioms scaled_matrix_trace
#print axioms nilpotent_shape
#print axioms shear_difference
#print axioms rational_shear_difference
#print axioms rotation_fixed
#print axioms reciprocal_real_bound
#print axioms parabolic_horizontal

end MO515077.AntipodalTranslation
