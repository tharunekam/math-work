import Bound0009216
import Bound0009312
import Bound0009408
import Bound0009504
import Bound0009600
import Bound0009696
import Bound0009792
import Bound0009888
import Bound0009984
import Bound0010080
import Bound0010176
import Bound0010272
import Bound0010368
import Bound0010464
import Bound0010560
import Bound0010656
import Bound0010752
import Bound0010848
import Bound0010944
import Bound0011040
import Bound0011136
import Bound0011232
import Bound0011328
import Bound0011424
import Bound0011520
import Bound0011616
import Bound0011712
import Bound0011808
import Bound0011904
import Bound0012000
import Bound0012096
import Bound0012192
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0003 (b : Fin 32) (j : Fin 96) (hm : (9216+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(9216+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0009216 j hm
  · exact block0009312 j hm
  · exact block0009408 j hm
  · exact block0009504 j hm
  · exact block0009600 j hm
  · exact block0009696 j hm
  · exact block0009792 j hm
  · exact block0009888 j hm
  · exact block0009984 j hm
  · exact block0010080 j hm
  · exact block0010176 j hm
  · exact block0010272 j hm
  · exact block0010368 j hm
  · exact block0010464 j hm
  · exact block0010560 j hm
  · exact block0010656 j hm
  · exact block0010752 j hm
  · exact block0010848 j hm
  · exact block0010944 j hm
  · exact block0011040 j hm
  · exact block0011136 j hm
  · exact block0011232 j hm
  · exact block0011328 j hm
  · exact block0011424 j hm
  · exact block0011520 j hm
  · exact block0011616 j hm
  · exact block0011712 j hm
  · exact block0011808 j hm
  · exact block0011904 j hm
  · exact block0012000 j hm
  · exact block0012096 j hm
  · exact block0012192 j hm
end Erdos203Work.SmallBound
