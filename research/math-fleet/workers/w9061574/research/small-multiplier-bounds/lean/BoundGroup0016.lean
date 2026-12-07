import Bound0049152
import Bound0049248
import Bound0049344
import Bound0049440
import Bound0049536
import Bound0049632
import Bound0049728
import Bound0049824
import Bound0049920
import Bound0050016
import Bound0050112
import Bound0050208
import Bound0050304
import Bound0050400
import Bound0050496
import Bound0050592
import Bound0050688
import Bound0050784
import Bound0050880
import Bound0050976
import Bound0051072
import Bound0051168
import Bound0051264
import Bound0051360
import Bound0051456
import Bound0051552
import Bound0051648
import Bound0051744
import Bound0051840
import Bound0051936
import Bound0052032
import Bound0052128
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0016 (b : Fin 32) (j : Fin 96) (hm : (49152+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(49152+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0049152 j hm
  · exact block0049248 j hm
  · exact block0049344 j hm
  · exact block0049440 j hm
  · exact block0049536 j hm
  · exact block0049632 j hm
  · exact block0049728 j hm
  · exact block0049824 j hm
  · exact block0049920 j hm
  · exact block0050016 j hm
  · exact block0050112 j hm
  · exact block0050208 j hm
  · exact block0050304 j hm
  · exact block0050400 j hm
  · exact block0050496 j hm
  · exact block0050592 j hm
  · exact block0050688 j hm
  · exact block0050784 j hm
  · exact block0050880 j hm
  · exact block0050976 j hm
  · exact block0051072 j hm
  · exact block0051168 j hm
  · exact block0051264 j hm
  · exact block0051360 j hm
  · exact block0051456 j hm
  · exact block0051552 j hm
  · exact block0051648 j hm
  · exact block0051744 j hm
  · exact block0051840 j hm
  · exact block0051936 j hm
  · exact block0052032 j hm
  · exact block0052128 j hm
end Erdos203Work.SmallBound
