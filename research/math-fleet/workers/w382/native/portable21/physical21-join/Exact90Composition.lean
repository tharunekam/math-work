import PhysicalPopulation21Complete
import OnlyPopulation21

namespace Erdos142Interval90.Exact90
open FourTermInterval

theorem upper90 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 :=
  DenseFinish.sharp_bound_iff_population_twenty_one.mpr
    PhysicalPopulation21.exact_twenty_one s free

#print axioms upper90
end Erdos142Interval90.Exact90
