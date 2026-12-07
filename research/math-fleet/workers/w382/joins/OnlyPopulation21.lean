import DensePair23And24
import Erdos142Upper42

namespace Erdos142Interval90.DenseFinish
open FourTermInterval

theorem upper_of_at_least_twenty_two {s : Nat → Bool} (free : Free s 90)
    (high : 22 ≤ count s 0 45) : count s 0 90 ≤ 40 := by
  by_cases more : 23 ≤ count s 0 45
  · exact upper_of_at_least_twenty_three free more
  · exact DenseHalves.Global42.exact_twenty_two s free (by omega)

theorem remaining_populations {s : Nat → Bool} (free : Free s 90)
    (many : 41 ≤ count s 0 90) :
    (count s 0 45 = 21 ∧ count s 45 45 = 20) ∨
    (count s 0 45 = 20 ∧ count s 45 45 = 21) ∨
    (count s 0 45 = 21 ∧ count s 45 45 = 21) := by
  have left : count s 0 45 ≤ 21 := by
    by_contra neg
    have := upper_of_at_least_twenty_two free (by omega)
    omega
  have right : count s 45 45 ≤ 21 := by
    by_contra neg
    let t := Orientation.reflect 90 s
    have swap : count t 0 45 = count s 45 45 := Orientation.count_reflect s 90 0 45 (by decide)
    have whole : count t 0 90 = count s 0 90 := Orientation.count_reflect s 90 0 90 (by decide)
    have := upper_of_at_least_twenty_two (Orientation.free_reflect free) (by change 22 ≤ count t 0 45; omega)
    change count t 0 90 ≤ 40 at this
    omega
  have total : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

theorem sharp_bound_iff_population_twenty_one :
    (∀ s : Nat → Bool, Free s 90 → count s 0 90 ≤ 40) ↔ AtPopulation 21 := by
  constructor
  · intro all s free _
    exact all s free
  · intro h s free
    exact upper_of_dense h DenseHalves.Global42.exact_twenty_two
      (fun _ f k => DensePopulation.P23.upperRecovered f k)
      (fun _ f k => DensePopulation.P24.upper f k) free

end Erdos142Interval90.DenseFinish
