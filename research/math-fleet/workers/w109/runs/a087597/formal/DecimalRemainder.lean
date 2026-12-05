import Mathlib.Tactic.LinearCombination

namespace A087597.MovingCRT

/-- When the scaled modulus is a multiple of ten, the ordinary decimal last-digit
constraint transfers to the signed multiplier in the centered-index identity. -/
theorem scale_remainder (n c M e x g : ℤ)
    (hM : 10 ∣ M) (hg : 10 ∣ g-x)
    (hs : g = 10*x + e*c*(2*n+1) + c^2*M) :
    10 ∣ x - e*c*(2*n+1) := by
  obtain ⟨v, hv⟩ := hM
  obtain ⟨b, hb⟩ := hg
  exact ⟨x + c^2*v - b, by linear_combination hs - hb + c^2*hv⟩

/-- An exact trailing-zero count leaves a quotient not divisible by ten.
Consequently ten cannot divide the affine multiplier. -/
theorem multiplier_not_divisible (n c M e x g : ℤ)
    (hM : 10 ∣ M) (hg : 10 ∣ g-x) (hx : ¬ 10 ∣ x)
    (hs : g = 10*x + e*c*(2*n+1) + c^2*M) :
    ¬ 10 ∣ c := by
  obtain ⟨v, hv⟩ := scale_remainder n c M e x g hM hg hs
  rintro ⟨b, rfl⟩
  exact hx ⟨v + e*b*(2*n+1), by linear_combination hv⟩

end A087597.MovingCRT

#print axioms A087597.MovingCRT.scale_remainder
#print axioms A087597.MovingCRT.multiplier_not_divisible
