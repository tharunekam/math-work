import Bound0036864
import Bound0036960
import Bound0037056
import Bound0037152
import Bound0037248
import Bound0037344
import Bound0037440
import Bound0037536
import Bound0037632
import Bound0037728
import Bound0037824
import Bound0037920
import Bound0038016
import Bound0038112
import Bound0038208
import Bound0038304
import Bound0038400
import Bound0038496
import Bound0038592
import Bound0038688
import Bound0038784
import Bound0038880
import Bound0038976
import Bound0039072
import Bound0039168
import Bound0039264
import Bound0039360
import Bound0039456
import Bound0039552
import Bound0039648
import Bound0039744
import Bound0039840
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0012 (b : Fin 32) (j : Fin 96) (hm : (36864+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(36864+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0036864 j hm
  · exact block0036960 j hm
  · exact block0037056 j hm
  · exact block0037152 j hm
  · exact block0037248 j hm
  · exact block0037344 j hm
  · exact block0037440 j hm
  · exact block0037536 j hm
  · exact block0037632 j hm
  · exact block0037728 j hm
  · exact block0037824 j hm
  · exact block0037920 j hm
  · exact block0038016 j hm
  · exact block0038112 j hm
  · exact block0038208 j hm
  · exact block0038304 j hm
  · exact block0038400 j hm
  · exact block0038496 j hm
  · exact block0038592 j hm
  · exact block0038688 j hm
  · exact block0038784 j hm
  · exact block0038880 j hm
  · exact block0038976 j hm
  · exact block0039072 j hm
  · exact block0039168 j hm
  · exact block0039264 j hm
  · exact block0039360 j hm
  · exact block0039456 j hm
  · exact block0039552 j hm
  · exact block0039648 j hm
  · exact block0039744 j hm
  · exact block0039840 j hm
end Erdos203Work.SmallBound
