import Bound0092160
import Bound0092256
import Bound0092352
import Bound0092448
import Bound0092544
import Bound0092640
import Bound0092736
import Bound0092832
import Bound0092928
import Bound0093024
import Bound0093120
import Bound0093216
import Bound0093312
import Bound0093408
import Bound0093504
import Bound0093600
import Bound0093696
import Bound0093792
import Bound0093888
import Bound0093984
import Bound0094080
import Bound0094176
import Bound0094272
import Bound0094368
import Bound0094464
import Bound0094560
import Bound0094656
import Bound0094752
import Bound0094848
import Bound0094944
import Bound0095040
import Bound0095136
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0030 (b : Fin 32) (j : Fin 96) (hm : (92160+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(92160+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0092160 j hm
  · exact block0092256 j hm
  · exact block0092352 j hm
  · exact block0092448 j hm
  · exact block0092544 j hm
  · exact block0092640 j hm
  · exact block0092736 j hm
  · exact block0092832 j hm
  · exact block0092928 j hm
  · exact block0093024 j hm
  · exact block0093120 j hm
  · exact block0093216 j hm
  · exact block0093312 j hm
  · exact block0093408 j hm
  · exact block0093504 j hm
  · exact block0093600 j hm
  · exact block0093696 j hm
  · exact block0093792 j hm
  · exact block0093888 j hm
  · exact block0093984 j hm
  · exact block0094080 j hm
  · exact block0094176 j hm
  · exact block0094272 j hm
  · exact block0094368 j hm
  · exact block0094464 j hm
  · exact block0094560 j hm
  · exact block0094656 j hm
  · exact block0094752 j hm
  · exact block0094848 j hm
  · exact block0094944 j hm
  · exact block0095040 j hm
  · exact block0095136 j hm
end Erdos203Work.SmallBound
