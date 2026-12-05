prelude
import Init.Grind
import Init.GrindInstances
import Init.Data.Int.OfNat
import Init.Omega

namespace A401119.ReflectedBudget

/-- Endpoint inequality for the reflected Moore-exponent triple with j≥3,
where U=2^j and the quotient curve has degree U-4. The first product counts
the deleted points; the second is the Hasse-Weil error at the endpoint. -/
theorem endpoint (u : Nat) (hu : 8 ≤ u) :
    (u-4)*(u^2+u+8) + (u-5)*(u-6)*u^2 < u^4 := by
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h4 : 8+v-4 = 4+v := by omega
  have h5 : 8+v-5 = 3+v := by omega
  have h6 : 8+v-6 = 2+v := by omega
  rw [h4,h5,h6]
  grind

/-- This cross-multiplied budget works for every Q ≥ U^4. It also applies
when the square root of Q is irrational. -/
theorem scaled (u q : Nat) (hu : 8 ≤ u) (hq : u^4 ≤ q) :
    (u-4)*(u^2+u+8)*u^2 + (u-5)*(u-6)*q < q*u^2 := by
  have base := endpoint u hu
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hq
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le hu
  have h4 : 8+v-4 = 4+v := by omega
  have h5 : 8+v-5 = 3+v := by omega
  have h6 : 8+v-6 = 2+v := by omega
  rw [h4,h5,h6]
  grind

end A401119.ReflectedBudget
#print axioms A401119.ReflectedBudget.endpoint
#print axioms A401119.ReflectedBudget.scaled
