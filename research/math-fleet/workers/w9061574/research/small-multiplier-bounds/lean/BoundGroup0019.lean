import Bound0058368
import Bound0058464
import Bound0058560
import Bound0058656
import Bound0058752
import Bound0058848
import Bound0058944
import Bound0059040
import Bound0059136
import Bound0059232
import Bound0059328
import Bound0059424
import Bound0059520
import Bound0059616
import Bound0059712
import Bound0059808
import Bound0059904
import Bound0060000
import Bound0060096
import Bound0060192
import Bound0060288
import Bound0060384
import Bound0060480
import Bound0060576
import Bound0060672
import Bound0060768
import Bound0060864
import Bound0060960
import Bound0061056
import Bound0061152
import Bound0061248
import Bound0061344
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0019 (b : Fin 32) (j : Fin 96) (hm : (58368+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(58368+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0058368 j hm
  · exact block0058464 j hm
  · exact block0058560 j hm
  · exact block0058656 j hm
  · exact block0058752 j hm
  · exact block0058848 j hm
  · exact block0058944 j hm
  · exact block0059040 j hm
  · exact block0059136 j hm
  · exact block0059232 j hm
  · exact block0059328 j hm
  · exact block0059424 j hm
  · exact block0059520 j hm
  · exact block0059616 j hm
  · exact block0059712 j hm
  · exact block0059808 j hm
  · exact block0059904 j hm
  · exact block0060000 j hm
  · exact block0060096 j hm
  · exact block0060192 j hm
  · exact block0060288 j hm
  · exact block0060384 j hm
  · exact block0060480 j hm
  · exact block0060576 j hm
  · exact block0060672 j hm
  · exact block0060768 j hm
  · exact block0060864 j hm
  · exact block0060960 j hm
  · exact block0061056 j hm
  · exact block0061152 j hm
  · exact block0061248 j hm
  · exact block0061344 j hm
end Erdos203Work.SmallBound
