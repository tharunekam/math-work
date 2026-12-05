import Init

namespace EllipticDenominators

/-- A monic numerator evaluates to a power of the reduced numerator modulo its denominator.
The extra denominator in a rational map of degree difference one then excludes integral images. -/
theorem no_integral_value {a b lower denominator x : Int} {n : Nat}
    (coprimePower : ¬ b ∣ a^n)
    (value : x*(b*denominator) = a^n+b*lower) : False := by
  apply coprimePower
  refine ⟨x*denominator-lower, ?_⟩
  have h : b*(x*denominator) = a^n+b*lower := by
    calc
      b*(x*denominator) = x*(b*denominator) := by ac_rfl
      _ = _ := value
  rw [Int.mul_sub]
  omega

theorem power_coprimality_obstruction {a b f g : Int} {n : Nat}
    (nonunit : ¬ b ∣ 1) (bezout : f*a^n+g*b=1) : ¬ b ∣ a^n := by
  rintro ⟨z,hz⟩
  apply nonunit
  refine ⟨f*z+g,?_⟩
  rw [← bezout,hz,Int.mul_add]
  ac_rfl

#print axioms no_integral_value
#print axioms power_coprimality_obstruction
end EllipticDenominators
