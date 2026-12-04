import Mathlib.Tactic.Ring

/-!
# An exact associativity obstruction for the rescaled pin relation

The polynomial `a - x - y - lam * (a - x) * (a - y)` describes the pin
relation after writing the deficit as `4*lam*a` and the squared blue
coordinates as `4*lam*x` and `4*lam*y`.

The four relations below identify some pin-output parameters with blue-input
parameters. An arbitrary planar configuration does not supply those
identifications. This algebraic obstruction is not an incidence sparsity
theorem and does not prove Erdős Problem 104.
-/

namespace W15PinAssociator

variable {R : Type*} [CommRing R]

def contactPolynomial (lam x y a : R) : R :=
  a - x - y - lam * (a - x) * (a - y)

/-- Exact connection to the squared-coordinate pin equation; here `ε=4*lam`. -/
theorem scaled_pin_equation_identity (lam x y a : R) :
    (4 * lam * x + (4 - 4 * lam * a)) * (4 * lam * y + (4 - 4 * lam * a)) -
        4 * (4 - 4 * lam * a) =
      -16 * lam * contactPolynomial lam x y a := by
  dsimp [contactPolynomial]
  ring

/-- A polynomial combination of four contact equations detects the associator.
No division, resultant algorithm, or nonvanishing assumption is used here. -/
theorem associator_certificate (lam x y z a b w : R) :
    let A := lam * (w - z) - 1
    let E := (w - z) * (lam * w - 1)
    let B := lam * (w - x) - 1
    let F := (w - x) * (lam * w - 1)
    let Cx := 1 - (2 - lam * w) * lam * (w - x)
    let Cz := 1 - (2 - lam * w) * lam * (w - z)
    let Qx := lam * (A * a + E) - (1 + lam * (x + y)) * A
    let Qz := lam * (B * b + F) - (1 + lam * (y + z)) * B
    lam ^ 3 * x * y * z * (x - z) =
      Cx * (A ^ 2 * contactPolynomial lam x y a + Qx * contactPolynomial lam a z w) -
        Cz * (B ^ 2 * contactPolynomial lam y z b + Qz * contactPolynomial lam x b w) := by
  dsimp [contactPolynomial]
  ring

/-- Four associativity-shaped contact equations force a degenerate parameter. -/
theorem associator_obstruction {lam x y z a b w : R}
    (hxy : contactPolynomial lam x y a = 0)
    (hyz : contactPolynomial lam y z b = 0)
    (haz : contactPolynomial lam a z w = 0)
    (hxb : contactPolynomial lam x b w = 0) :
    lam ^ 3 * x * y * z * (x - z) = 0 := by
  have h := associator_certificate lam x y z a b w
  dsimp only at h
  simpa only [hxy, hyz, haz, hxb, mul_zero, zero_add, sub_zero] using h

/-- In a domain, the nondegenerate four-relation pattern is impossible. -/
theorem no_nondegenerate_associative_pattern [NoZeroDivisors R]
    {lam x y z a b w : R} (hlam : lam ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hz : z ≠ 0) (hxz : x ≠ z) :
    ¬ (contactPolynomial lam x y a = 0 ∧ contactPolynomial lam y z b = 0 ∧
      contactPolynomial lam a z w = 0 ∧ contactPolynomial lam x b w = 0) := by
  rintro ⟨hxy, hyz, haz, hxb⟩
  have hne : lam ^ 3 * x * y * z * (x - z) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hlam) hx) hy) hz)
      (sub_ne_zero.mpr hxz)
  exact hne (associator_obstruction hxy hyz haz hxb)

end W15PinAssociator

#print axioms W15PinAssociator.scaled_pin_equation_identity
#print axioms W15PinAssociator.associator_certificate
#print axioms W15PinAssociator.associator_obstruction
#print axioms W15PinAssociator.no_nondegenerate_associative_pattern
