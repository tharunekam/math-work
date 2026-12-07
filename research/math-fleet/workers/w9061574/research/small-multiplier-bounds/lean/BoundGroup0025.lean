import Bound0076800
import Bound0076896
import Bound0076992
import Bound0077088
import Bound0077184
import Bound0077280
import Bound0077376
import Bound0077472
import Bound0077568
import Bound0077664
import Bound0077760
import Bound0077856
import Bound0077952
import Bound0078048
import Bound0078144
import Bound0078240
import Bound0078336
import Bound0078432
import Bound0078528
import Bound0078624
import Bound0078720
import Bound0078816
import Bound0078912
import Bound0079008
import Bound0079104
import Bound0079200
import Bound0079296
import Bound0079392
import Bound0079488
import Bound0079584
import Bound0079680
import Bound0079776
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0025 (b : Fin 32) (j : Fin 96) (hm : (76800+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(76800+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0076800 j hm
  · exact block0076896 j hm
  · exact block0076992 j hm
  · exact block0077088 j hm
  · exact block0077184 j hm
  · exact block0077280 j hm
  · exact block0077376 j hm
  · exact block0077472 j hm
  · exact block0077568 j hm
  · exact block0077664 j hm
  · exact block0077760 j hm
  · exact block0077856 j hm
  · exact block0077952 j hm
  · exact block0078048 j hm
  · exact block0078144 j hm
  · exact block0078240 j hm
  · exact block0078336 j hm
  · exact block0078432 j hm
  · exact block0078528 j hm
  · exact block0078624 j hm
  · exact block0078720 j hm
  · exact block0078816 j hm
  · exact block0078912 j hm
  · exact block0079008 j hm
  · exact block0079104 j hm
  · exact block0079200 j hm
  · exact block0079296 j hm
  · exact block0079392 j hm
  · exact block0079488 j hm
  · exact block0079584 j hm
  · exact block0079680 j hm
  · exact block0079776 j hm
end Erdos203Work.SmallBound
