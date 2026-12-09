import Mathlib

namespace Fleet661

/-- A primitive common offset lifts the direction determinant to the full
common modulus, including an extra prime power from an erased slot. -/
theorem shared_reflection_primitive_det (m x y a b c d r s t : ℤ)
    (hbez : r * x + s * y + t * m = 1)
    (ha : m ∣ a * y - b * x) (hb : m ∣ c * y - d * x) :
    m ∣ a * d - b * c := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨r * (c * u - a * v) + s * (d * u - b * v) +
    t * (a * d - b * c), ?_⟩
  linear_combination -(a*d-b*c)*hbez+(r*c+s*d)*hu-(r*a+s*b)*hv

/-- The two isotropic direction signs are distinguished by the two factors. -/
theorem shared_reflection_sign_factor (a b c d : ℤ) :
    (a*d-b*c)*(a*d+b*c)=a^2*(c^2+d^2)-c^2*(a^2+b^2) := by
  ring

/-- Bézout cancellation for the complementary sign factor. -/
theorem shared_reflection_sign_cancel (m a b r s : ℤ)
    (hbez : r*b+s*m=1) (h : m ∣ a*b) : m ∣ a := by
  obtain ⟨k,hk⟩ := h
  refine ⟨r*k+s*a,?_⟩
  linear_combination -a*hbez+r*hk

/-- Opposite direction signs impose coordinate divisibility when their
determinant is a unit. -/
theorem shared_reflection_opposite_coordinates (m a b c d x y r s : ℤ)
    (hbez : r*(a*d-b*c)+s*m=1)
    (h1 : m ∣ a*y-b*x) (h2 : m ∣ c*y-d*x) :
    m ∣ x ∧ m ∣ y := by
  obtain ⟨u,hu⟩ := h1
  obtain ⟨v,hv⟩ := h2
  constructor
  · refine ⟨r*(c*u-a*v)+s*x,?_⟩
    linear_combination -x*hbez+r*c*hu-r*a*hv
  · refine ⟨r*(d*u-b*v)+s*y,?_⟩
    linear_combination -y*hbez+r*d*hu-r*b*hv

end Fleet661
