import Bound0095232
import Bound0095328
import Bound0095424
import Bound0095520
import Bound0095616
import Bound0095712
import Bound0095808
import Bound0095904
import Bound0096000
import Bound0096096
import Bound0096192
import Bound0096288
import Bound0096384
import Bound0096480
import Bound0096576
import Bound0096672
import Bound0096768
import Bound0096864
import Bound0096960
import Bound0097056
import Bound0097152
import Bound0097248
import Bound0097344
import Bound0097440
import Bound0097536
import Bound0097632
import Bound0097728
import Bound0097824
import Bound0097920
import Bound0098016
import Bound0098112
import Bound0098208
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0031 (b : Fin 32) (j : Fin 96) (hm : (95232+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(95232+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0095232 j hm
  · exact block0095328 j hm
  · exact block0095424 j hm
  · exact block0095520 j hm
  · exact block0095616 j hm
  · exact block0095712 j hm
  · exact block0095808 j hm
  · exact block0095904 j hm
  · exact block0096000 j hm
  · exact block0096096 j hm
  · exact block0096192 j hm
  · exact block0096288 j hm
  · exact block0096384 j hm
  · exact block0096480 j hm
  · exact block0096576 j hm
  · exact block0096672 j hm
  · exact block0096768 j hm
  · exact block0096864 j hm
  · exact block0096960 j hm
  · exact block0097056 j hm
  · exact block0097152 j hm
  · exact block0097248 j hm
  · exact block0097344 j hm
  · exact block0097440 j hm
  · exact block0097536 j hm
  · exact block0097632 j hm
  · exact block0097728 j hm
  · exact block0097824 j hm
  · exact block0097920 j hm
  · exact block0098016 j hm
  · exact block0098112 j hm
  · exact block0098208 j hm
end Erdos203Work.SmallBound
