import Bound0018432
import Bound0018528
import Bound0018624
import Bound0018720
import Bound0018816
import Bound0018912
import Bound0019008
import Bound0019104
import Bound0019200
import Bound0019296
import Bound0019392
import Bound0019488
import Bound0019584
import Bound0019680
import Bound0019776
import Bound0019872
import Bound0019968
import Bound0020064
import Bound0020160
import Bound0020256
import Bound0020352
import Bound0020448
import Bound0020544
import Bound0020640
import Bound0020736
import Bound0020832
import Bound0020928
import Bound0021024
import Bound0021120
import Bound0021216
import Bound0021312
import Bound0021408
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0006 (b : Fin 32) (j : Fin 96) (hm : (18432+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(18432+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0018432 j hm
  · exact block0018528 j hm
  · exact block0018624 j hm
  · exact block0018720 j hm
  · exact block0018816 j hm
  · exact block0018912 j hm
  · exact block0019008 j hm
  · exact block0019104 j hm
  · exact block0019200 j hm
  · exact block0019296 j hm
  · exact block0019392 j hm
  · exact block0019488 j hm
  · exact block0019584 j hm
  · exact block0019680 j hm
  · exact block0019776 j hm
  · exact block0019872 j hm
  · exact block0019968 j hm
  · exact block0020064 j hm
  · exact block0020160 j hm
  · exact block0020256 j hm
  · exact block0020352 j hm
  · exact block0020448 j hm
  · exact block0020544 j hm
  · exact block0020640 j hm
  · exact block0020736 j hm
  · exact block0020832 j hm
  · exact block0020928 j hm
  · exact block0021024 j hm
  · exact block0021120 j hm
  · exact block0021216 j hm
  · exact block0021312 j hm
  · exact block0021408 j hm
end Erdos203Work.SmallBound
