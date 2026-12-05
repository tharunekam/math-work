prelude
import Init.Grind.Ring.Field
import Init.Grind.Ring.CommSolver
import Init.Grind.Lemmas

namespace A401119.SubgroupAgreement
open Lean.Grind
variable {K : Type} [Field K] [IsCharP K 2]

def polynomial117 (x : K) : K := (1+x^5+x^6+x^7+x^8+x^9+x^10+x^11+x^12)

private theorem reduced117_12 (x : K) (hx : polynomial117 x = 0) :
    x^12 = (1+x^5+x^6+x^7+x^8+x^9+x^10+x^11) := by
  have eqn : (x^6) * (x^6) = (1+x^5+x^6+x^7+x^8+x^9+x^10+x^11) + polynomial117 x * (1) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^12 = x^6 * x^6 := Semiring.pow_add x 6 6
    _ = (1+x^5+x^6+x^7+x^8+x^9+x^10+x^11) := eqn

private theorem reduced117_13 (x : K) (hx : polynomial117 x = 0) :
    x^13 = (1+x+x^5) := by
  have eqn : (x^6) * (x^7) = (1+x+x^5) + polynomial117 x * (1+x) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^13 = x^6 * x^7 := Semiring.pow_add x 6 7
    _ = (1+x+x^5) := eqn

private theorem reduced117_14 (x : K) (hx : polynomial117 x = 0) :
    x^14 = (x+x^2+x^6) := by
  have eqn : (x^7) * (x^7) = (x+x^2+x^6) + polynomial117 x * (x+x^2) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^14 = x^7 * x^7 := Semiring.pow_add x 7 7
    _ = (x+x^2+x^6) := eqn

private theorem reduced117_15 (x : K) (hx : polynomial117 x = 0) :
    x^15 = (x^2+x^3+x^7) := by
  have eqn : (x^7) * (x^8) = (x^2+x^3+x^7) + polynomial117 x * (x^2+x^3) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^15 = x^7 * x^8 := Semiring.pow_add x 7 8
    _ = (x^2+x^3+x^7) := eqn

private theorem reduced117_22 (x : K) (hx : polynomial117 x = 0) :
    x^22 = (x+x^2+x^6+x^9+x^10) := by
  have eqn : (x^11) * (x^11) = (x+x^2+x^6+x^9+x^10) + polynomial117 x * (x+x^2+x^9+x^10) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^22 = x^11 * x^11 := Semiring.pow_add x 11 11
    _ = (x+x^2+x^6+x^9+x^10) := eqn

private theorem reduced117_23 (x : K) (hx : polynomial117 x = 0) :
    x^23 = (x^2+x^3+x^7+x^10+x^11) := by
  have eqn : (x^11) * (1+x^5+x^6+x^7+x^8+x^9+x^10+x^11) = (x^2+x^3+x^7+x^10+x^11) + polynomial117 x * (x^2+x^3+x^10) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^23 = x^11 * x^12 := Semiring.pow_add x 11 12
    _ = (x^11) * (1+x^5+x^6+x^7+x^8+x^9+x^10+x^11) := by rw [reduced117_12 x hx]
    _ = (x^2+x^3+x^7+x^10+x^11) := eqn

private theorem reduced117_27 (x : K) (hx : polynomial117 x = 0) :
    x^27 = (x+x^3+x^11) := by
  have eqn : (1+x+x^5) * (x+x^2+x^6) = (x+x^3+x^11) + polynomial117 x * (0) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^27 = x^13 * x^14 := Semiring.pow_add x 13 14
    _ = (1+x+x^5) * (x+x^2+x^6) := by rw [reduced117_13 x hx, reduced117_14 x hx]
    _ = (x+x^3+x^11) := eqn

private theorem reduced117_28 (x : K) (hx : polynomial117 x = 0) :
    x^28 = (1+x^2+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11) := by
  have eqn : (x+x^2+x^6) * (x+x^2+x^6) = (1+x^2+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11) + polynomial117 x * (1) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^28 = x^14 * x^14 := Semiring.pow_add x 14 14
    _ = (x+x^2+x^6) * (x+x^2+x^6) := by rw [reduced117_14 x hx]
    _ = (1+x^2+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11) := eqn

private theorem reduced117_29 (x : K) (hx : polynomial117 x = 0) :
    x^29 = (1+x+x^3) := by
  have eqn : (x+x^2+x^6) * (x^2+x^3+x^7) = (1+x+x^3) + polynomial117 x * (1+x) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^29 = x^14 * x^15 := Semiring.pow_add x 14 15
    _ = (x+x^2+x^6) * (x^2+x^3+x^7) := by rw [reduced117_14 x hx, reduced117_15 x hx]
    _ = (1+x+x^3) := eqn

private theorem reduced117_30 (x : K) (hx : polynomial117 x = 0) :
    x^30 = (x+x^2+x^4) := by
  have eqn : (x^2+x^3+x^7) * (x^2+x^3+x^7) = (x+x^2+x^4) + polynomial117 x * (x+x^2) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^30 = x^15 * x^15 := Semiring.pow_add x 15 15
    _ = (x^2+x^3+x^7) * (x^2+x^3+x^7) := by rw [reduced117_15 x hx]
    _ = (x+x^2+x^4) := eqn

private theorem reduced117_45 (x : K) (hx : polynomial117 x = 0) :
    x^45 = (x^3+x^5+x^6+x^7+x^8+x^9+x^11) := by
  have eqn : (x+x^2+x^6+x^9+x^10) * (x^2+x^3+x^7+x^10+x^11) = (x^3+x^5+x^6+x^7+x^8+x^9+x^11) + polynomial117 x * (x^6+x^7+x^8+x^9) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^45 = x^22 * x^23 := Semiring.pow_add x 22 23
    _ = (x+x^2+x^6+x^9+x^10) * (x^2+x^3+x^7+x^10+x^11) := by rw [reduced117_22 x hx, reduced117_23 x hx]
    _ = (x^3+x^5+x^6+x^7+x^8+x^9+x^11) := eqn

private theorem reduced117_54 (x : K) (hx : polynomial117 x = 0) :
    x^54 = (x+x^9+x^10) := by
  have eqn : (x+x^3+x^11) * (x+x^3+x^11) = (x+x^9+x^10) + polynomial117 x * (x+x^2+x^9+x^10) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^54 = x^27 * x^27 := Semiring.pow_add x 27 27
    _ = (x+x^3+x^11) * (x+x^3+x^11) := by rw [reduced117_27 x hx]
    _ = (x+x^9+x^10) := eqn

private theorem reduced117_55 (x : K) (hx : polynomial117 x = 0) :
    x^55 = (x^2+x^10+x^11) := by
  have eqn : (x+x^3+x^11) * (1+x^2+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11) = (x^2+x^10+x^11) + polynomial117 x * (x+x^2+x^10) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^55 = x^27 * x^28 := Semiring.pow_add x 27 28
    _ = (x+x^3+x^11) * (1+x^2+x^4+x^5+x^6+x^7+x^8+x^9+x^10+x^11) := by rw [reduced117_27 x hx, reduced117_28 x hx]
    _ = (x^2+x^10+x^11) := eqn

private theorem reduced117_58 (x : K) (hx : polynomial117 x = 0) :
    x^58 = (1+x^2+x^6) := by
  have eqn : (1+x+x^3) * (1+x+x^3) = (1+x^2+x^6) + polynomial117 x * (0) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^58 = x^29 * x^29 := Semiring.pow_add x 29 29
    _ = (1+x+x^3) * (1+x+x^3) := by rw [reduced117_29 x hx]
    _ = (1+x^2+x^6) := eqn

private theorem reduced117_59 (x : K) (hx : polynomial117 x = 0) :
    x^59 = (x+x^3+x^7) := by
  have eqn : (1+x+x^3) * (x+x^2+x^4) = (x+x^3+x^7) + polynomial117 x * (0) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^59 = x^29 * x^30 := Semiring.pow_add x 29 30
    _ = (1+x+x^3) * (x+x^2+x^4) := by rw [reduced117_29 x hx, reduced117_30 x hx]
    _ = (x+x^3+x^7) := eqn

private theorem reduced117_109 (x : K) (hx : polynomial117 x = 0) :
    x^109 = (1+x+x^3+x^5+x^6+x^7+x^8+x^9+x^11) := by
  have eqn : (x+x^9+x^10) * (x^2+x^10+x^11) = (1+x+x^3+x^5+x^6+x^7+x^8+x^9+x^11) + polynomial117 x * (1+x+x^6+x^7+x^8+x^9) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^109 = x^54 * x^55 := Semiring.pow_add x 54 55
    _ = (x+x^9+x^10) * (x^2+x^10+x^11) := by rw [reduced117_54 x hx, reduced117_55 x hx]
    _ = (1+x+x^3+x^5+x^6+x^7+x^8+x^9+x^11) := eqn

private theorem reduced117_117 (x : K) (hx : polynomial117 x = 0) :
    x^117 = (1) := by
  have eqn : (1+x^2+x^6) * (x+x^3+x^7) = (1) + polynomial117 x * (1+x) := by
    unfold polynomial117
    grind only
  rw [hx, Semiring.zero_mul, Semiring.add_zero] at eqn
  calc
    x^117 = x^58 * x^59 := Semiring.pow_add x 58 59
    _ = (1+x^2+x^6) * (x+x^3+x^7) := by rw [reduced117_58 x hx, reduced117_59 x hx]
    _ = (1) := eqn

/-- Equal sums of the displayed power pairs hold over every characteristic-two field. -/
theorem order117_relations (x : K) (hx : polynomial117 x = 0) :
    x^117 = 1 ∧ 1+x = x^3+x^29 ∧ 1+x = x^5+x^13 ∧ 1+x = x^14+x^58 ∧ 1+x = x^45+x^109 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact reduced117_117 x hx
  · rw [reduced117_29 x hx] <;> grind only
  · rw [reduced117_13 x hx] <;> grind only
  · rw [reduced117_14 x hx, reduced117_58 x hx] <;> grind only
  · rw [reduced117_45 x hx, reduced117_109 x hx] <;> grind only

#print axioms order117_relations
end A401119.SubgroupAgreement
