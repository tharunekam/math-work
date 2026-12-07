import Thinning42Geometric
import Thinning42Fibre00
import Thinning42Fibre01
import Thinning42Fibre02
import Thinning42Fibre03
import Thinning42Fibre04
import Thinning42Fibre05
import Thinning42Fibre06
import Thinning42Fibre07
import Thinning42Fibre08
import Thinning42Fibre09
import Thinning42Fibre10
import Thinning42Fibre11
import Thinning42Fibre12
import Thinning42Fibre13
import Thinning42Fibre14
import Thinning42Fibre15
import Thinning42Fibre16
import Thinning42Fibre17
import Thinning42Fibre18
import Thinning42Fibre19
import Thinning42Fibre20
import Thinning42Fibre21
import Thinning42Fibre22
import Thinning42Fibre23
import Thinning42Fibre24
import Thinning42Fibre25
import Thinning42Fibre26
import Thinning42Fibre27
import Thinning42Fibre28
import Thinning42Fibre29
import Thinning42Fibre30
import Thinning42Fibre31

namespace Erdos142Interval90.DenseHalves.Global42
open FourTermInterval FourTermInterval.Extrema
open FourTermInterval.CatalogueRouting
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem classified : Within 0 1024 :=
  (extend (extend (extend (extend (extend within00 within01) (extend within02 within03)) (extend (extend within04 within05) (extend within06 within07))) (extend (extend (extend within08 within09) (extend within10 within11)) (extend (extend within12 within13) (extend within14 within15)))) (extend (extend (extend (extend within16 within17) (extend within18 within19)) (extend (extend within20 within21) (extend within22 within23))) (extend (extend (extend within24 within25) (extend within26 within27)) (extend (extend within28 within29) (extend within30 within31)))))
theorem exact_twenty_two (s : Nat → Bool) (free : Free s 90) (size : count s 0 45 = 22) :
    count s 0 90 ≤ 40 := by
  have localFree : Free s 45 := by
    intro a d pos last h0 h1 h2 h3
    exact free a d pos (by omega) h0 h1 h2 h3
  have listed := FourTermInterval.Population22Partition.complete classified s localFree size
  exact all_geometric _ listed s free rfl
theorem upper42 {s : Nat → Bool} (free : Free s 90) : count s 0 90 ≤ 42 :=
  Erdos142Interval90.DenseHalves.upper42_of_thinning exact_twenty_two free
end Erdos142Interval90.DenseHalves.Global42
