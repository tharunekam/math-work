import Bound0073728
import Bound0073824
import Bound0073920
import Bound0074016
import Bound0074112
import Bound0074208
import Bound0074304
import Bound0074400
import Bound0074496
import Bound0074592
import Bound0074688
import Bound0074784
import Bound0074880
import Bound0074976
import Bound0075072
import Bound0075168
import Bound0075264
import Bound0075360
import Bound0075456
import Bound0075552
import Bound0075648
import Bound0075744
import Bound0075840
import Bound0075936
import Bound0076032
import Bound0076128
import Bound0076224
import Bound0076320
import Bound0076416
import Bound0076512
import Bound0076608
import Bound0076704
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0024 (b : Fin 32) (j : Fin 96) (hm : (73728+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(73728+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0073728 j hm
  · exact block0073824 j hm
  · exact block0073920 j hm
  · exact block0074016 j hm
  · exact block0074112 j hm
  · exact block0074208 j hm
  · exact block0074304 j hm
  · exact block0074400 j hm
  · exact block0074496 j hm
  · exact block0074592 j hm
  · exact block0074688 j hm
  · exact block0074784 j hm
  · exact block0074880 j hm
  · exact block0074976 j hm
  · exact block0075072 j hm
  · exact block0075168 j hm
  · exact block0075264 j hm
  · exact block0075360 j hm
  · exact block0075456 j hm
  · exact block0075552 j hm
  · exact block0075648 j hm
  · exact block0075744 j hm
  · exact block0075840 j hm
  · exact block0075936 j hm
  · exact block0076032 j hm
  · exact block0076128 j hm
  · exact block0076224 j hm
  · exact block0076320 j hm
  · exact block0076416 j hm
  · exact block0076512 j hm
  · exact block0076608 j hm
  · exact block0076704 j hm
end Erdos203Work.SmallBound
