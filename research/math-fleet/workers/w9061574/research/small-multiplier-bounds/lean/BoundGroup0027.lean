import Bound0082944
import Bound0083040
import Bound0083136
import Bound0083232
import Bound0083328
import Bound0083424
import Bound0083520
import Bound0083616
import Bound0083712
import Bound0083808
import Bound0083904
import Bound0084000
import Bound0084096
import Bound0084192
import Bound0084288
import Bound0084384
import Bound0084480
import Bound0084576
import Bound0084672
import Bound0084768
import Bound0084864
import Bound0084960
import Bound0085056
import Bound0085152
import Bound0085248
import Bound0085344
import Bound0085440
import Bound0085536
import Bound0085632
import Bound0085728
import Bound0085824
import Bound0085920
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0027 (b : Fin 32) (j : Fin 96) (hm : (82944+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(82944+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0082944 j hm
  · exact block0083040 j hm
  · exact block0083136 j hm
  · exact block0083232 j hm
  · exact block0083328 j hm
  · exact block0083424 j hm
  · exact block0083520 j hm
  · exact block0083616 j hm
  · exact block0083712 j hm
  · exact block0083808 j hm
  · exact block0083904 j hm
  · exact block0084000 j hm
  · exact block0084096 j hm
  · exact block0084192 j hm
  · exact block0084288 j hm
  · exact block0084384 j hm
  · exact block0084480 j hm
  · exact block0084576 j hm
  · exact block0084672 j hm
  · exact block0084768 j hm
  · exact block0084864 j hm
  · exact block0084960 j hm
  · exact block0085056 j hm
  · exact block0085152 j hm
  · exact block0085248 j hm
  · exact block0085344 j hm
  · exact block0085440 j hm
  · exact block0085536 j hm
  · exact block0085632 j hm
  · exact block0085728 j hm
  · exact block0085824 j hm
  · exact block0085920 j hm
end Erdos203Work.SmallBound
