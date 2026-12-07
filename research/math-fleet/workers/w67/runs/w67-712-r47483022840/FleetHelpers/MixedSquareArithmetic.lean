prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.MixedSquareArithmetic

def selected (present : Bool) (cost : Int) : Int := if present then cost else 0

theorem selected_nonnegative (present : Bool) (cost : Int) (nonnegative : 0 ≤ cost) :
    0 ≤ selected present cost := by
  cases present <;> simp only [selected] <;> omega

/-- Bound the contribution of a nonempty choice of covering faces. -/
theorem three_face_charge (a b c lower : Int) (x y z : Bool)
    (nonnegativeA : 0 ≤ a) (nonnegativeB : 0 ≤ b)
    (lowerA : lower ≤ a) (lowerB : lower ≤ b) (lowerC : lower ≤ c)
    (covered : (x || y || z) = true) :
    lower ≤ selected x a + selected y b + selected z c := by
  cases x <;> cases y <;> cases z <;> simp_all [selected] <;> omega

/-- If the active face already covers a square, its additional charge is
zero. Otherwise the three faces through the remaining vertex pay the bound. -/
theorem square_charge (a b c lower : Int) (activeMissing x y z : Bool)
    (nonnegativeA : 0 ≤ a) (nonnegativeB : 0 ≤ b) (nonnegativeC : 0 ≤ c)
    (lowerA : lower ≤ a) (lowerB : lower ≤ b) (lowerC : lower ≤ c)
    (covered : (activeMissing || x || y || z) = true) :
    (if activeMissing then 0 else lower) ≤ selected x a + selected y b + selected z c := by
  cases activeMissing with
  | false =>
    change lower ≤ _
    simp only [Bool.false_or] at covered
    exact three_face_charge a b c lower x y z
      nonnegativeA nonnegativeB lowerA lowerB lowerC covered
  | true =>
    change 0 ≤ _
    have first := selected_nonnegative x a nonnegativeA
    have second := selected_nonnegative y b nonnegativeB
    have third := selected_nonnegative z c nonnegativeC
    omega

/-- Transfer a combinatorial marginal lower bound through the stationary
equation at a zero-residual vertex. -/
theorem stationary_charge (coefficient marginal lower mass residual : Int)
    (nonnegative : 0 ≤ coefficient) (bound : lower ≤ marginal)
    (stationary : coefficient * marginal = 6 * mass * residual) :
    coefficient * lower ≤ 6 * mass * residual := by
  have product := Int.mul_nonneg nonnegative (show 0 ≤ marginal - lower by omega)
  rw [Int.mul_sub] at product
  omega

/-- Eliminate the total weight of the witness set without division. For the
mixed-square application, p=E(1-epsilon), q=1-alpha-gamma-E and t=2Kg. -/
theorem eliminate_witness_weight (p witness q t bound : Int)
    (nonnegativeQ : 0 ≤ q) (nonnegativeT : 0 ≤ t)
    (mass_bound : p ≤ witness * q) (charge_bound : t * witness ≤ bound) :
    t * p ≤ q * bound := by
  have lower := Int.mul_nonneg nonnegativeT (show 0 ≤ witness * q - p by omega)
  have upper := Int.mul_nonneg nonnegativeQ (show 0 ≤ bound - t * witness by omega)
  simp only [Int.mul_sub] at lower upper
  have commute : t * (witness * q) = q * (t * witness) :=
    (Int.mul_assoc t witness q).symm.trans (Int.mul_comm (t * witness) q)
  rw [commute] at lower
  omega

#print axioms selected_nonnegative
#print axioms three_face_charge
#print axioms square_charge
#print axioms stationary_charge
#print axioms eliminate_witness_weight
end FleetHelpers.MixedSquareArithmetic
