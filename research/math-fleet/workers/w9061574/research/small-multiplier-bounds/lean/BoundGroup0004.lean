import Bound0012288
import Bound0012384
import Bound0012480
import Bound0012576
import Bound0012672
import Bound0012768
import Bound0012864
import Bound0012960
import Bound0013056
import Bound0013152
import Bound0013248
import Bound0013344
import Bound0013440
import Bound0013536
import Bound0013632
import Bound0013728
import Bound0013824
import Bound0013920
import Bound0014016
import Bound0014112
import Bound0014208
import Bound0014304
import Bound0014400
import Bound0014496
import Bound0014592
import Bound0014688
import Bound0014784
import Bound0014880
import Bound0014976
import Bound0015072
import Bound0015168
import Bound0015264
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0004 (b : Fin 32) (j : Fin 96) (hm : (12288+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(12288+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0012288 j hm
  · exact block0012384 j hm
  · exact block0012480 j hm
  · exact block0012576 j hm
  · exact block0012672 j hm
  · exact block0012768 j hm
  · exact block0012864 j hm
  · exact block0012960 j hm
  · exact block0013056 j hm
  · exact block0013152 j hm
  · exact block0013248 j hm
  · exact block0013344 j hm
  · exact block0013440 j hm
  · exact block0013536 j hm
  · exact block0013632 j hm
  · exact block0013728 j hm
  · exact block0013824 j hm
  · exact block0013920 j hm
  · exact block0014016 j hm
  · exact block0014112 j hm
  · exact block0014208 j hm
  · exact block0014304 j hm
  · exact block0014400 j hm
  · exact block0014496 j hm
  · exact block0014592 j hm
  · exact block0014688 j hm
  · exact block0014784 j hm
  · exact block0014880 j hm
  · exact block0014976 j hm
  · exact block0015072 j hm
  · exact block0015168 j hm
  · exact block0015264 j hm
end Erdos203Work.SmallBound
