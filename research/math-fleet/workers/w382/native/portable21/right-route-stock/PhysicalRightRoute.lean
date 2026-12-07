import RightFootprintComplete
import ExactWidth23
import PopulationTwentyOne

namespace Erdos142Interval90.MixedFront
open FourTermInterval FourTermInterval.PositivePhysical
open Erdos142Interval90.WholeRight

theorem physical_right_coverage (s : Nat → Bool) (free : Free s 90)
    (many : 20 ≤ count s 45 45) : ∃ p, Reaches s p :=
  RightFootprint.right_twenty_has_positive free many

theorem population21_of_finite_left_route {survivors : List Nat} (bank : Bank survivors)
    (route : ∀ w, w < 2^45 → Free w.testBit 45 → count w.testBit 0 45 = 21 →
      w ∈ survivors ∨ excluded MaskCapacity.Width23.cap w = true)
    (s : Nat → Bool) (free : Free s 90) (population : count s 0 45 = 21) :
    count s 0 90 ≤ 40 :=
  population_twenty_one MaskCapacity.Width23.upper bank route physical_right_coverage s free population

#print axioms physical_right_coverage
#print axioms population21_of_finite_left_route
end Erdos142Interval90.MixedFront
