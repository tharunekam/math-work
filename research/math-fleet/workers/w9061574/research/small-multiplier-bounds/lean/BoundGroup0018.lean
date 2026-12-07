import Bound0055296
import Bound0055392
import Bound0055488
import Bound0055584
import Bound0055680
import Bound0055776
import Bound0055872
import Bound0055968
import Bound0056064
import Bound0056160
import Bound0056256
import Bound0056352
import Bound0056448
import Bound0056544
import Bound0056640
import Bound0056736
import Bound0056832
import Bound0056928
import Bound0057024
import Bound0057120
import Bound0057216
import Bound0057312
import Bound0057408
import Bound0057504
import Bound0057600
import Bound0057696
import Bound0057792
import Bound0057888
import Bound0057984
import Bound0058080
import Bound0058176
import Bound0058272
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0018 (b : Fin 32) (j : Fin 96) (hm : (55296+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(55296+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0055296 j hm
  · exact block0055392 j hm
  · exact block0055488 j hm
  · exact block0055584 j hm
  · exact block0055680 j hm
  · exact block0055776 j hm
  · exact block0055872 j hm
  · exact block0055968 j hm
  · exact block0056064 j hm
  · exact block0056160 j hm
  · exact block0056256 j hm
  · exact block0056352 j hm
  · exact block0056448 j hm
  · exact block0056544 j hm
  · exact block0056640 j hm
  · exact block0056736 j hm
  · exact block0056832 j hm
  · exact block0056928 j hm
  · exact block0057024 j hm
  · exact block0057120 j hm
  · exact block0057216 j hm
  · exact block0057312 j hm
  · exact block0057408 j hm
  · exact block0057504 j hm
  · exact block0057600 j hm
  · exact block0057696 j hm
  · exact block0057792 j hm
  · exact block0057888 j hm
  · exact block0057984 j hm
  · exact block0058080 j hm
  · exact block0058176 j hm
  · exact block0058272 j hm
end Erdos203Work.SmallBound
