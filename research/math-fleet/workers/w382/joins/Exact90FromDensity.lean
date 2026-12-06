import RemainingCases
import Fibre21Universal
import Erdos142Upper42

namespace Erdos142Interval90.Exact90
open FourTermInterval

theorem upper90 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 40 :=
  CertifiedContiguous.upper40_of_two
    (fun _ legal size => Fibre21.Checked.upper21 legal size)
    DenseHalves.Global42.exact_twenty_two s free

end Erdos142Interval90.Exact90
