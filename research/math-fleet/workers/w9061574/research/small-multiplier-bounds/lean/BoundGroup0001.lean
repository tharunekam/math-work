import Bound0003072
import Bound0003168
import Bound0003264
import Bound0003360
import Bound0003456
import Bound0003552
import Bound0003648
import Bound0003744
import Bound0003840
import Bound0003936
import Bound0004032
import Bound0004128
import Bound0004224
import Bound0004320
import Bound0004416
import Bound0004512
import Bound0004608
import Bound0004704
import Bound0004800
import Bound0004896
import Bound0004992
import Bound0005088
import Bound0005184
import Bound0005280
import Bound0005376
import Bound0005472
import Bound0005568
import Bound0005664
import Bound0005760
import Bound0005856
import Bound0005952
import Bound0006048
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0001 (b : Fin 32) (j : Fin 96) (hm : (3072+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3072+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0003072 j hm
  · exact block0003168 j hm
  · exact block0003264 j hm
  · exact block0003360 j hm
  · exact block0003456 j hm
  · exact block0003552 j hm
  · exact block0003648 j hm
  · exact block0003744 j hm
  · exact block0003840 j hm
  · exact block0003936 j hm
  · exact block0004032 j hm
  · exact block0004128 j hm
  · exact block0004224 j hm
  · exact block0004320 j hm
  · exact block0004416 j hm
  · exact block0004512 j hm
  · exact block0004608 j hm
  · exact block0004704 j hm
  · exact block0004800 j hm
  · exact block0004896 j hm
  · exact block0004992 j hm
  · exact block0005088 j hm
  · exact block0005184 j hm
  · exact block0005280 j hm
  · exact block0005376 j hm
  · exact block0005472 j hm
  · exact block0005568 j hm
  · exact block0005664 j hm
  · exact block0005760 j hm
  · exact block0005856 j hm
  · exact block0005952 j hm
  · exact block0006048 j hm
end Erdos203Work.SmallBound
