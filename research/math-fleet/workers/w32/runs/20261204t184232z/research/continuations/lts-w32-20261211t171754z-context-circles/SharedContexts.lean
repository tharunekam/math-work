import Mathlib
namespace Fleet661
theorem context_product_component_dvd (p a b c d : ℤ)
    (hR : p ∣ a*c+b*d) (hI : p ∣ a*d-b*c) :
    p ∣ a*(c^2+d^2) ∧ p ∣ b*(c^2+d^2) ∧
    p ∣ c*(a^2+b^2) ∧ p ∣ d*(a^2+b^2) := by
  obtain ⟨u,hu⟩ := hR
  obtain ⟨v,hv⟩ := hI
  refine ⟨⟨c*u+d*v,?_⟩,⟨d*u-c*v,?_⟩,⟨a*u-b*v,?_⟩,⟨b*u+a*v,?_⟩⟩
  · linear_combination c*hu+d*hv
  · linear_combination d*hu-c*hv
  · linear_combination a*hu-b*hv
  · linear_combination b*hu+a*hv

theorem repeated_context_mixed_norm (a b c d : ℝ) :
    ((3*a-2*b+c-2*d)^2+(2*a+3*b+2*c+d)^2 - 8*(a^2+b^2)) =
    ((2*a-b+2*c-3*d)^2+(a+2*b+3*c+2*d)^2 - 8*(c^2+d^2)) := by
  ring
end Fleet661
