import Bound0043008
import Bound0043104
import Bound0043200
import Bound0043296
import Bound0043392
import Bound0043488
import Bound0043584
import Bound0043680
import Bound0043776
import Bound0043872
import Bound0043968
import Bound0044064
import Bound0044160
import Bound0044256
import Bound0044352
import Bound0044448
import Bound0044544
import Bound0044640
import Bound0044736
import Bound0044832
import Bound0044928
import Bound0045024
import Bound0045120
import Bound0045216
import Bound0045312
import Bound0045408
import Bound0045504
import Bound0045600
import Bound0045696
import Bound0045792
import Bound0045888
import Bound0045984
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0014 (b : Fin 32) (j : Fin 96) (hm : (43008+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(43008+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0043008 j hm
  · exact block0043104 j hm
  · exact block0043200 j hm
  · exact block0043296 j hm
  · exact block0043392 j hm
  · exact block0043488 j hm
  · exact block0043584 j hm
  · exact block0043680 j hm
  · exact block0043776 j hm
  · exact block0043872 j hm
  · exact block0043968 j hm
  · exact block0044064 j hm
  · exact block0044160 j hm
  · exact block0044256 j hm
  · exact block0044352 j hm
  · exact block0044448 j hm
  · exact block0044544 j hm
  · exact block0044640 j hm
  · exact block0044736 j hm
  · exact block0044832 j hm
  · exact block0044928 j hm
  · exact block0045024 j hm
  · exact block0045120 j hm
  · exact block0045216 j hm
  · exact block0045312 j hm
  · exact block0045408 j hm
  · exact block0045504 j hm
  · exact block0045600 j hm
  · exact block0045696 j hm
  · exact block0045792 j hm
  · exact block0045888 j hm
  · exact block0045984 j hm
end Erdos203Work.SmallBound
