import Mathlib

namespace Fleet661

/-- One-group cross-transversal coupling is an exact norm identity. -/
theorem coupledTransversal_one_group (a b : ℤ) :
    (a+a)^2+(b-3*b)^2=4*(a^2+b^2) := by
  ring

/-- A fixed second mismatch pair preserves the variable-row norm identity. -/
theorem coupledTransversal_two_groups (t b : ℤ) :
    ((13*t-2*b)+(3*(-t)-2*(-8*t-b)))^2+
      ((26*t+b)+(2*(-t)+3*(-8*t-b)))^2=4*((13*t)^2+b^2) := by
  ring

/-- Moving the mismatch row between two equal normalized residual ratios
preserves the actual product label. -/
theorem coupledTransversal_transport (Q F p r d₁ d₂ : ℕ)
    (h₁ : d₁=Q*(F*r)*p) (h₂ : d₂=Q*(F*p)*r) : d₁=d₂ := by
  rw [h₁,h₂]
  ring

end Fleet661
