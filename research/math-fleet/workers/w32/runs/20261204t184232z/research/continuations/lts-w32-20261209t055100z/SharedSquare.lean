import Mathlib

namespace Fleet661SharedSquare

/-- Shared rational divisors force a squared norm divisor. -/
theorem norm_shared_dvd (x y d : ℤ) (hx : d ∣ x) (hy : d ∣ y) :
    d^2 ∣ x^2 + y^2 := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  refine ⟨u^2 + v^2, ?_⟩
  ring

/-- Gaussian norm scaling, the algebraic part of gcd-ideal normalization. -/
theorem norm_mul (a b x y : ℤ) :
    (a*x-b*y)^2 + (a*y+b*x)^2 = (a^2+b^2)*(x^2+y^2) := by ring

/-- A shared divisor divides differences of the endpoint coordinates. -/
theorem shared_diff (d a b c f : ℤ)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) (hf : d ∣ f) :
    d^2 ∣ (a-c)^2 + (b-f)^2 :=
  norm_shared_dvd (a-c) (b-f) d (dvd_sub ha hc) (dvd_sub hb hf)

end Fleet661SharedSquare
