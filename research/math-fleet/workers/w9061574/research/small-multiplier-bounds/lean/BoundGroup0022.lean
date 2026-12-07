import Bound0067584
import Bound0067680
import Bound0067776
import Bound0067872
import Bound0067968
import Bound0068064
import Bound0068160
import Bound0068256
import Bound0068352
import Bound0068448
import Bound0068544
import Bound0068640
import Bound0068736
import Bound0068832
import Bound0068928
import Bound0069024
import Bound0069120
import Bound0069216
import Bound0069312
import Bound0069408
import Bound0069504
import Bound0069600
import Bound0069696
import Bound0069792
import Bound0069888
import Bound0069984
import Bound0070080
import Bound0070176
import Bound0070272
import Bound0070368
import Bound0070464
import Bound0070560
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0022 (b : Fin 32) (j : Fin 96) (hm : (67584+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(67584+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0067584 j hm
  · exact block0067680 j hm
  · exact block0067776 j hm
  · exact block0067872 j hm
  · exact block0067968 j hm
  · exact block0068064 j hm
  · exact block0068160 j hm
  · exact block0068256 j hm
  · exact block0068352 j hm
  · exact block0068448 j hm
  · exact block0068544 j hm
  · exact block0068640 j hm
  · exact block0068736 j hm
  · exact block0068832 j hm
  · exact block0068928 j hm
  · exact block0069024 j hm
  · exact block0069120 j hm
  · exact block0069216 j hm
  · exact block0069312 j hm
  · exact block0069408 j hm
  · exact block0069504 j hm
  · exact block0069600 j hm
  · exact block0069696 j hm
  · exact block0069792 j hm
  · exact block0069888 j hm
  · exact block0069984 j hm
  · exact block0070080 j hm
  · exact block0070176 j hm
  · exact block0070272 j hm
  · exact block0070368 j hm
  · exact block0070464 j hm
  · exact block0070560 j hm
end Erdos203Work.SmallBound
