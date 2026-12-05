import Contact

namespace MO511399.Orbit

/-- In the tangent chart v² + Muv + Bv = u³, the other two abscissae
of the order-three orbit are measured relative to the inflection point. -/
theorem three_product (u v M B : ℝ) (hu : u ≠ 0)
    (hcurve : v^2 + M*u*v + B*v = u^3) :
    u * (-(B*v)/u^2) * (B*(v+M*u+B)/u^2) = -(B^2) := by
  have hv : v*(v+M*u+B) = u^3 := by nlinarith only [hcurve]
  calc
    _ = -(B^2) * (v*(v+M*u+B)/u^3) := by field_simp [hu] <;> ring
    _ = _ := by rw [hv, div_self (pow_ne_zero 3 hu), mul_one]

/-- The real abscissae of a point and both of its translates along an order-three
orbit cannot all be at least one on the slope model. The hypotheses are the
ordinary tangent and chord equations after subtracting the inflection abscissa. -/
theorem no_three_marks (a b c k u v M B : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hu : u ≠ 0)
    (htan : ∃ y m : ℝ, y^2 = MO511399.Contact.cubic a b c k ∧
      2*y*m = MO511399.Contact.slopeNumerator a b c k ∧
      m^2 = MO511399.Contact.quadraticTerm a b c k)
    (hcurve : v^2 + M*u*v + B*v = u^3) :
    ¬ (1 ≤ k+u ∧ 1 ≤ k+(-(B*v)/u^2) ∧ 1 ≤ k+B*(v+M*u+B)/u^2) := by
  have hk : k < 1 := by
    by_contra! h
    exact MO511399.Contact.no_triple_contact a b c k ha hb hc h htan
  rintro ⟨h0, hp, hm⟩
  have h1 : 0 < u := by linarith only [hk,h0]
  have h2 : 0 < -(B*v)/u^2 := by linarith only [hk,hp]
  have h3 : 0 < B*(v+M*u+B)/u^2 := by linarith only [hk,hm]
  have hpos := mul_pos (mul_pos h1 h2) h3
  rw [three_product u v M B hu hcurve] at hpos
  linarith only [sq_nonneg B,hpos]

end MO511399.Orbit

#print axioms MO511399.Orbit.no_three_marks
