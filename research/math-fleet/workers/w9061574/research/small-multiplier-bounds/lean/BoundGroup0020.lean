import Bound0061440
import Bound0061536
import Bound0061632
import Bound0061728
import Bound0061824
import Bound0061920
import Bound0062016
import Bound0062112
import Bound0062208
import Bound0062304
import Bound0062400
import Bound0062496
import Bound0062592
import Bound0062688
import Bound0062784
import Bound0062880
import Bound0062976
import Bound0063072
import Bound0063168
import Bound0063264
import Bound0063360
import Bound0063456
import Bound0063552
import Bound0063648
import Bound0063744
import Bound0063840
import Bound0063936
import Bound0064032
import Bound0064128
import Bound0064224
import Bound0064320
import Bound0064416
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0020 (b : Fin 32) (j : Fin 96) (hm : (61440+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(61440+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0061440 j hm
  · exact block0061536 j hm
  · exact block0061632 j hm
  · exact block0061728 j hm
  · exact block0061824 j hm
  · exact block0061920 j hm
  · exact block0062016 j hm
  · exact block0062112 j hm
  · exact block0062208 j hm
  · exact block0062304 j hm
  · exact block0062400 j hm
  · exact block0062496 j hm
  · exact block0062592 j hm
  · exact block0062688 j hm
  · exact block0062784 j hm
  · exact block0062880 j hm
  · exact block0062976 j hm
  · exact block0063072 j hm
  · exact block0063168 j hm
  · exact block0063264 j hm
  · exact block0063360 j hm
  · exact block0063456 j hm
  · exact block0063552 j hm
  · exact block0063648 j hm
  · exact block0063744 j hm
  · exact block0063840 j hm
  · exact block0063936 j hm
  · exact block0064032 j hm
  · exact block0064128 j hm
  · exact block0064224 j hm
  · exact block0064320 j hm
  · exact block0064416 j hm
end Erdos203Work.SmallBound
