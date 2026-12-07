import Bound0015360
import Bound0015456
import Bound0015552
import Bound0015648
import Bound0015744
import Bound0015840
import Bound0015936
import Bound0016032
import Bound0016128
import Bound0016224
import Bound0016320
import Bound0016416
import Bound0016512
import Bound0016608
import Bound0016704
import Bound0016800
import Bound0016896
import Bound0016992
import Bound0017088
import Bound0017184
import Bound0017280
import Bound0017376
import Bound0017472
import Bound0017568
import Bound0017664
import Bound0017760
import Bound0017856
import Bound0017952
import Bound0018048
import Bound0018144
import Bound0018240
import Bound0018336
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0005 (b : Fin 32) (j : Fin 96) (hm : (15360+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(15360+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0015360 j hm
  · exact block0015456 j hm
  · exact block0015552 j hm
  · exact block0015648 j hm
  · exact block0015744 j hm
  · exact block0015840 j hm
  · exact block0015936 j hm
  · exact block0016032 j hm
  · exact block0016128 j hm
  · exact block0016224 j hm
  · exact block0016320 j hm
  · exact block0016416 j hm
  · exact block0016512 j hm
  · exact block0016608 j hm
  · exact block0016704 j hm
  · exact block0016800 j hm
  · exact block0016896 j hm
  · exact block0016992 j hm
  · exact block0017088 j hm
  · exact block0017184 j hm
  · exact block0017280 j hm
  · exact block0017376 j hm
  · exact block0017472 j hm
  · exact block0017568 j hm
  · exact block0017664 j hm
  · exact block0017760 j hm
  · exact block0017856 j hm
  · exact block0017952 j hm
  · exact block0018048 j hm
  · exact block0018144 j hm
  · exact block0018240 j hm
  · exact block0018336 j hm
end Erdos203Work.SmallBound
