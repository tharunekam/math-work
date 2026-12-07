import Bound0024576
import Bound0024672
import Bound0024768
import Bound0024864
import Bound0024960
import Bound0025056
import Bound0025152
import Bound0025248
import Bound0025344
import Bound0025440
import Bound0025536
import Bound0025632
import Bound0025728
import Bound0025824
import Bound0025920
import Bound0026016
import Bound0026112
import Bound0026208
import Bound0026304
import Bound0026400
import Bound0026496
import Bound0026592
import Bound0026688
import Bound0026784
import Bound0026880
import Bound0026976
import Bound0027072
import Bound0027168
import Bound0027264
import Bound0027360
import Bound0027456
import Bound0027552
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0008 (b : Fin 32) (j : Fin 96) (hm : (24576+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(24576+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0024576 j hm
  · exact block0024672 j hm
  · exact block0024768 j hm
  · exact block0024864 j hm
  · exact block0024960 j hm
  · exact block0025056 j hm
  · exact block0025152 j hm
  · exact block0025248 j hm
  · exact block0025344 j hm
  · exact block0025440 j hm
  · exact block0025536 j hm
  · exact block0025632 j hm
  · exact block0025728 j hm
  · exact block0025824 j hm
  · exact block0025920 j hm
  · exact block0026016 j hm
  · exact block0026112 j hm
  · exact block0026208 j hm
  · exact block0026304 j hm
  · exact block0026400 j hm
  · exact block0026496 j hm
  · exact block0026592 j hm
  · exact block0026688 j hm
  · exact block0026784 j hm
  · exact block0026880 j hm
  · exact block0026976 j hm
  · exact block0027072 j hm
  · exact block0027168 j hm
  · exact block0027264 j hm
  · exact block0027360 j hm
  · exact block0027456 j hm
  · exact block0027552 j hm
end Erdos203Work.SmallBound
