import OnlyPopulation21
import Fibre21Universal

namespace Erdos142Interval90.Exact90
open FourTermInterval

theorem upper90 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 :=
  DenseFinish.sharp_bound_iff_population_twenty_one.mpr
    (fun _ legal size => Fibre21.Checked.upper21 legal size) s free

end Erdos142Interval90.Exact90
