import Bound0006144
import Bound0006240
import Bound0006336
import Bound0006432
import Bound0006528
import Bound0006624
import Bound0006720
import Bound0006816
import Bound0006912
import Bound0007008
import Bound0007104
import Bound0007200
import Bound0007296
import Bound0007392
import Bound0007488
import Bound0007584
import Bound0007680
import Bound0007776
import Bound0007872
import Bound0007968
import Bound0008064
import Bound0008160
import Bound0008256
import Bound0008352
import Bound0008448
import Bound0008544
import Bound0008640
import Bound0008736
import Bound0008832
import Bound0008928
import Bound0009024
import Bound0009120
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0002 (b : Fin 32) (j : Fin 96) (hm : (6144+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(6144+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0006144 j hm
  · exact block0006240 j hm
  · exact block0006336 j hm
  · exact block0006432 j hm
  · exact block0006528 j hm
  · exact block0006624 j hm
  · exact block0006720 j hm
  · exact block0006816 j hm
  · exact block0006912 j hm
  · exact block0007008 j hm
  · exact block0007104 j hm
  · exact block0007200 j hm
  · exact block0007296 j hm
  · exact block0007392 j hm
  · exact block0007488 j hm
  · exact block0007584 j hm
  · exact block0007680 j hm
  · exact block0007776 j hm
  · exact block0007872 j hm
  · exact block0007968 j hm
  · exact block0008064 j hm
  · exact block0008160 j hm
  · exact block0008256 j hm
  · exact block0008352 j hm
  · exact block0008448 j hm
  · exact block0008544 j hm
  · exact block0008640 j hm
  · exact block0008736 j hm
  · exact block0008832 j hm
  · exact block0008928 j hm
  · exact block0009024 j hm
  · exact block0009120 j hm
end Erdos203Work.SmallBound
