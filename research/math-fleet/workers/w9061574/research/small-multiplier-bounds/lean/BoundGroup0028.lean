import Bound0086016
import Bound0086112
import Bound0086208
import Bound0086304
import Bound0086400
import Bound0086496
import Bound0086592
import Bound0086688
import Bound0086784
import Bound0086880
import Bound0086976
import Bound0087072
import Bound0087168
import Bound0087264
import Bound0087360
import Bound0087456
import Bound0087552
import Bound0087648
import Bound0087744
import Bound0087840
import Bound0087936
import Bound0088032
import Bound0088128
import Bound0088224
import Bound0088320
import Bound0088416
import Bound0088512
import Bound0088608
import Bound0088704
import Bound0088800
import Bound0088896
import Bound0088992
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0028 (b : Fin 32) (j : Fin 96) (hm : (86016+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(86016+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0086016 j hm
  · exact block0086112 j hm
  · exact block0086208 j hm
  · exact block0086304 j hm
  · exact block0086400 j hm
  · exact block0086496 j hm
  · exact block0086592 j hm
  · exact block0086688 j hm
  · exact block0086784 j hm
  · exact block0086880 j hm
  · exact block0086976 j hm
  · exact block0087072 j hm
  · exact block0087168 j hm
  · exact block0087264 j hm
  · exact block0087360 j hm
  · exact block0087456 j hm
  · exact block0087552 j hm
  · exact block0087648 j hm
  · exact block0087744 j hm
  · exact block0087840 j hm
  · exact block0087936 j hm
  · exact block0088032 j hm
  · exact block0088128 j hm
  · exact block0088224 j hm
  · exact block0088320 j hm
  · exact block0088416 j hm
  · exact block0088512 j hm
  · exact block0088608 j hm
  · exact block0088704 j hm
  · exact block0088800 j hm
  · exact block0088896 j hm
  · exact block0088992 j hm
end Erdos203Work.SmallBound
