import Bound0098304
import Bound0098400
import Bound0098496
import Bound0098592
import Bound0098688
import Bound0098784
import Bound0098880
import Bound0098976
import Bound0099072
import Bound0099168
import Bound0099264
import Bound0099360
import Bound0099456
import Bound0099552
import Bound0099648
import Bound0099744
import Bound0099840
import Bound0099936
import Bound0100032
import Bound0100128
import Bound0100224
import Bound0100320
import Bound0100416
import Bound0100512
import Bound0100608
import Bound0100704
import Bound0100800
import Bound0100896
import Bound0100992
import Bound0101088
import Bound0101184
import Bound0101280
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0032 (b : Fin 32) (j : Fin 96) (hm : (98304+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(98304+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0098304 j hm
  · exact block0098400 j hm
  · exact block0098496 j hm
  · exact block0098592 j hm
  · exact block0098688 j hm
  · exact block0098784 j hm
  · exact block0098880 j hm
  · exact block0098976 j hm
  · exact block0099072 j hm
  · exact block0099168 j hm
  · exact block0099264 j hm
  · exact block0099360 j hm
  · exact block0099456 j hm
  · exact block0099552 j hm
  · exact block0099648 j hm
  · exact block0099744 j hm
  · exact block0099840 j hm
  · exact block0099936 j hm
  · exact block0100032 j hm
  · exact block0100128 j hm
  · exact block0100224 j hm
  · exact block0100320 j hm
  · exact block0100416 j hm
  · exact block0100512 j hm
  · exact block0100608 j hm
  · exact block0100704 j hm
  · exact block0100800 j hm
  · exact block0100896 j hm
  · exact block0100992 j hm
  · exact block0101088 j hm
  · exact block0101184 j hm
  · exact block0101280 j hm
end Erdos203Work.SmallBound
