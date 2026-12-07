import Bound0079872
import Bound0079968
import Bound0080064
import Bound0080160
import Bound0080256
import Bound0080352
import Bound0080448
import Bound0080544
import Bound0080640
import Bound0080736
import Bound0080832
import Bound0080928
import Bound0081024
import Bound0081120
import Bound0081216
import Bound0081312
import Bound0081408
import Bound0081504
import Bound0081600
import Bound0081696
import Bound0081792
import Bound0081888
import Bound0081984
import Bound0082080
import Bound0082176
import Bound0082272
import Bound0082368
import Bound0082464
import Bound0082560
import Bound0082656
import Bound0082752
import Bound0082848
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0026 (b : Fin 32) (j : Fin 96) (hm : (79872+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(79872+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0079872 j hm
  · exact block0079968 j hm
  · exact block0080064 j hm
  · exact block0080160 j hm
  · exact block0080256 j hm
  · exact block0080352 j hm
  · exact block0080448 j hm
  · exact block0080544 j hm
  · exact block0080640 j hm
  · exact block0080736 j hm
  · exact block0080832 j hm
  · exact block0080928 j hm
  · exact block0081024 j hm
  · exact block0081120 j hm
  · exact block0081216 j hm
  · exact block0081312 j hm
  · exact block0081408 j hm
  · exact block0081504 j hm
  · exact block0081600 j hm
  · exact block0081696 j hm
  · exact block0081792 j hm
  · exact block0081888 j hm
  · exact block0081984 j hm
  · exact block0082080 j hm
  · exact block0082176 j hm
  · exact block0082272 j hm
  · exact block0082368 j hm
  · exact block0082464 j hm
  · exact block0082560 j hm
  · exact block0082656 j hm
  · exact block0082752 j hm
  · exact block0082848 j hm
end Erdos203Work.SmallBound
