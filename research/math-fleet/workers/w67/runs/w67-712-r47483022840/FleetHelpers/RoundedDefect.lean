prelude
import Init.Omega
import Init.Data.Int.Lemmas

namespace FleetHelpers.RoundedDefect

theorem division (z d : Nat) (hd : 0 < d) :
    d*(z/d) ≤ z ∧ z < d*(z/d)+d := by
  have q := Nat.mod_add_div z d
  have r := Nat.mod_lt z hd
  omega

/-- The normalized endpoint decreases but its explicitly compensated lower endpoint
strictly increases at every step with nonzero denominator. -/
theorem step (d x y r : Int) (divEq : d*y+r=(d+3)*x)
    (rn : 0≤r) (lt : r<d) :
    d*y ≤ (d+3)*x ∧ (d+3)*(2*x-d) < d*(2*y-(d+1)) := by
  constructor
  · omega
  · have eq : d*(2*y-(d+1))-(d+3)*(2*x-d) =
      (d*y-(d+3)*x+d)+(d*y-(d+3)*x+d) := by
      rw [show 2*y=y+y by omega, show 2*x=x+x by omega]
      simp only [Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_one]
      omega
    omega

/-- Two certified order-256 rational endpoints straddle the limiting deletion ceiling. -/
theorem bracket256 :
    5524*552704 < 10000*305321 ∧ 1000*381683 < 553*690880 := by decide +kernel

/-- With M=100k the integral rounding loss dominates colour-assignment error and
leaves an explicit inverse-support gap. Quantities on both sides are multiplied by 10000. -/
theorem support_margin (k : Nat) (positive : 1 ≤ k) :
    80000*k+60000*k+16060 ≤ 1572*(100*k) := by omega

#print axioms division
#print axioms step
#print axioms bracket256
#print axioms support_margin
end FleetHelpers.RoundedDefect
