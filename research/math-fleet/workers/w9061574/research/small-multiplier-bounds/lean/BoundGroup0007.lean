import Bound0021504
import Bound0021600
import Bound0021696
import Bound0021792
import Bound0021888
import Bound0021984
import Bound0022080
import Bound0022176
import Bound0022272
import Bound0022368
import Bound0022464
import Bound0022560
import Bound0022656
import Bound0022752
import Bound0022848
import Bound0022944
import Bound0023040
import Bound0023136
import Bound0023232
import Bound0023328
import Bound0023424
import Bound0023520
import Bound0023616
import Bound0023712
import Bound0023808
import Bound0023904
import Bound0024000
import Bound0024096
import Bound0024192
import Bound0024288
import Bound0024384
import Bound0024480
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0007 (b : Fin 32) (j : Fin 96) (hm : (21504+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(21504+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0021504 j hm
  · exact block0021600 j hm
  · exact block0021696 j hm
  · exact block0021792 j hm
  · exact block0021888 j hm
  · exact block0021984 j hm
  · exact block0022080 j hm
  · exact block0022176 j hm
  · exact block0022272 j hm
  · exact block0022368 j hm
  · exact block0022464 j hm
  · exact block0022560 j hm
  · exact block0022656 j hm
  · exact block0022752 j hm
  · exact block0022848 j hm
  · exact block0022944 j hm
  · exact block0023040 j hm
  · exact block0023136 j hm
  · exact block0023232 j hm
  · exact block0023328 j hm
  · exact block0023424 j hm
  · exact block0023520 j hm
  · exact block0023616 j hm
  · exact block0023712 j hm
  · exact block0023808 j hm
  · exact block0023904 j hm
  · exact block0024000 j hm
  · exact block0024096 j hm
  · exact block0024192 j hm
  · exact block0024288 j hm
  · exact block0024384 j hm
  · exact block0024480 j hm
end Erdos203Work.SmallBound
