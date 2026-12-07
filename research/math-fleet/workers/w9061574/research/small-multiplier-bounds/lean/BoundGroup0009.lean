import Bound0027648
import Bound0027744
import Bound0027840
import Bound0027936
import Bound0028032
import Bound0028128
import Bound0028224
import Bound0028320
import Bound0028416
import Bound0028512
import Bound0028608
import Bound0028704
import Bound0028800
import Bound0028896
import Bound0028992
import Bound0029088
import Bound0029184
import Bound0029280
import Bound0029376
import Bound0029472
import Bound0029568
import Bound0029664
import Bound0029760
import Bound0029856
import Bound0029952
import Bound0030048
import Bound0030144
import Bound0030240
import Bound0030336
import Bound0030432
import Bound0030528
import Bound0030624
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0009 (b : Fin 32) (j : Fin 96) (hm : (27648+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(27648+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0027648 j hm
  · exact block0027744 j hm
  · exact block0027840 j hm
  · exact block0027936 j hm
  · exact block0028032 j hm
  · exact block0028128 j hm
  · exact block0028224 j hm
  · exact block0028320 j hm
  · exact block0028416 j hm
  · exact block0028512 j hm
  · exact block0028608 j hm
  · exact block0028704 j hm
  · exact block0028800 j hm
  · exact block0028896 j hm
  · exact block0028992 j hm
  · exact block0029088 j hm
  · exact block0029184 j hm
  · exact block0029280 j hm
  · exact block0029376 j hm
  · exact block0029472 j hm
  · exact block0029568 j hm
  · exact block0029664 j hm
  · exact block0029760 j hm
  · exact block0029856 j hm
  · exact block0029952 j hm
  · exact block0030048 j hm
  · exact block0030144 j hm
  · exact block0030240 j hm
  · exact block0030336 j hm
  · exact block0030432 j hm
  · exact block0030528 j hm
  · exact block0030624 j hm
end Erdos203Work.SmallBound
