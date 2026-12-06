import DenseCaseFinish
import Fibre21Universal
import Erdos142Upper42
import DensePhysical23Complete
import DensePhysical24Complete

namespace Erdos142Interval90.Exact90
open FourTermInterval

theorem upper90 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 :=
  DenseFinish.upper_of_dense
    (fun _ h n => Fibre21.Checked.upper21 h n)
    DenseHalves.Global42.exact_twenty_two
    (fun _ h n => DensePopulation.P23.upper h n)
    (fun _ h n => DensePopulation.P24.upper h n)
    free

end Erdos142Interval90.Exact90
