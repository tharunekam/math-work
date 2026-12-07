import Bound0046080
import Bound0046176
import Bound0046272
import Bound0046368
import Bound0046464
import Bound0046560
import Bound0046656
import Bound0046752
import Bound0046848
import Bound0046944
import Bound0047040
import Bound0047136
import Bound0047232
import Bound0047328
import Bound0047424
import Bound0047520
import Bound0047616
import Bound0047712
import Bound0047808
import Bound0047904
import Bound0048000
import Bound0048096
import Bound0048192
import Bound0048288
import Bound0048384
import Bound0048480
import Bound0048576
import Bound0048672
import Bound0048768
import Bound0048864
import Bound0048960
import Bound0049056
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0015 (b : Fin 32) (j : Fin 96) (hm : (46080+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(46080+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0046080 j hm
  · exact block0046176 j hm
  · exact block0046272 j hm
  · exact block0046368 j hm
  · exact block0046464 j hm
  · exact block0046560 j hm
  · exact block0046656 j hm
  · exact block0046752 j hm
  · exact block0046848 j hm
  · exact block0046944 j hm
  · exact block0047040 j hm
  · exact block0047136 j hm
  · exact block0047232 j hm
  · exact block0047328 j hm
  · exact block0047424 j hm
  · exact block0047520 j hm
  · exact block0047616 j hm
  · exact block0047712 j hm
  · exact block0047808 j hm
  · exact block0047904 j hm
  · exact block0048000 j hm
  · exact block0048096 j hm
  · exact block0048192 j hm
  · exact block0048288 j hm
  · exact block0048384 j hm
  · exact block0048480 j hm
  · exact block0048576 j hm
  · exact block0048672 j hm
  · exact block0048768 j hm
  · exact block0048864 j hm
  · exact block0048960 j hm
  · exact block0049056 j hm
end Erdos203Work.SmallBound
