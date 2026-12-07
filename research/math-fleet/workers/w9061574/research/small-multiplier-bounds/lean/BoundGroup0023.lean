import Bound0070656
import Bound0070752
import Bound0070848
import Bound0070944
import Bound0071040
import Bound0071136
import Bound0071232
import Bound0071328
import Bound0071424
import Bound0071520
import Bound0071616
import Bound0071712
import Bound0071808
import Bound0071904
import Bound0072000
import Bound0072096
import Bound0072192
import Bound0072288
import Bound0072384
import Bound0072480
import Bound0072576
import Bound0072672
import Bound0072768
import Bound0072864
import Bound0072960
import Bound0073056
import Bound0073152
import Bound0073248
import Bound0073344
import Bound0073440
import Bound0073536
import Bound0073632
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0023 (b : Fin 32) (j : Fin 96) (hm : (70656+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(70656+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0070656 j hm
  · exact block0070752 j hm
  · exact block0070848 j hm
  · exact block0070944 j hm
  · exact block0071040 j hm
  · exact block0071136 j hm
  · exact block0071232 j hm
  · exact block0071328 j hm
  · exact block0071424 j hm
  · exact block0071520 j hm
  · exact block0071616 j hm
  · exact block0071712 j hm
  · exact block0071808 j hm
  · exact block0071904 j hm
  · exact block0072000 j hm
  · exact block0072096 j hm
  · exact block0072192 j hm
  · exact block0072288 j hm
  · exact block0072384 j hm
  · exact block0072480 j hm
  · exact block0072576 j hm
  · exact block0072672 j hm
  · exact block0072768 j hm
  · exact block0072864 j hm
  · exact block0072960 j hm
  · exact block0073056 j hm
  · exact block0073152 j hm
  · exact block0073248 j hm
  · exact block0073344 j hm
  · exact block0073440 j hm
  · exact block0073536 j hm
  · exact block0073632 j hm
end Erdos203Work.SmallBound
