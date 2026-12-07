import Bound0033792
import Bound0033888
import Bound0033984
import Bound0034080
import Bound0034176
import Bound0034272
import Bound0034368
import Bound0034464
import Bound0034560
import Bound0034656
import Bound0034752
import Bound0034848
import Bound0034944
import Bound0035040
import Bound0035136
import Bound0035232
import Bound0035328
import Bound0035424
import Bound0035520
import Bound0035616
import Bound0035712
import Bound0035808
import Bound0035904
import Bound0036000
import Bound0036096
import Bound0036192
import Bound0036288
import Bound0036384
import Bound0036480
import Bound0036576
import Bound0036672
import Bound0036768
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0011 (b : Fin 32) (j : Fin 96) (hm : (33792+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(33792+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0033792 j hm
  · exact block0033888 j hm
  · exact block0033984 j hm
  · exact block0034080 j hm
  · exact block0034176 j hm
  · exact block0034272 j hm
  · exact block0034368 j hm
  · exact block0034464 j hm
  · exact block0034560 j hm
  · exact block0034656 j hm
  · exact block0034752 j hm
  · exact block0034848 j hm
  · exact block0034944 j hm
  · exact block0035040 j hm
  · exact block0035136 j hm
  · exact block0035232 j hm
  · exact block0035328 j hm
  · exact block0035424 j hm
  · exact block0035520 j hm
  · exact block0035616 j hm
  · exact block0035712 j hm
  · exact block0035808 j hm
  · exact block0035904 j hm
  · exact block0036000 j hm
  · exact block0036096 j hm
  · exact block0036192 j hm
  · exact block0036288 j hm
  · exact block0036384 j hm
  · exact block0036480 j hm
  · exact block0036576 j hm
  · exact block0036672 j hm
  · exact block0036768 j hm
end Erdos203Work.SmallBound
