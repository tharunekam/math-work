import Bound0030720
import Bound0030816
import Bound0030912
import Bound0031008
import Bound0031104
import Bound0031200
import Bound0031296
import Bound0031392
import Bound0031488
import Bound0031584
import Bound0031680
import Bound0031776
import Bound0031872
import Bound0031968
import Bound0032064
import Bound0032160
import Bound0032256
import Bound0032352
import Bound0032448
import Bound0032544
import Bound0032640
import Bound0032736
import Bound0032832
import Bound0032928
import Bound0033024
import Bound0033120
import Bound0033216
import Bound0033312
import Bound0033408
import Bound0033504
import Bound0033600
import Bound0033696
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0010 (b : Fin 32) (j : Fin 96) (hm : (30720+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(30720+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0030720 j hm
  · exact block0030816 j hm
  · exact block0030912 j hm
  · exact block0031008 j hm
  · exact block0031104 j hm
  · exact block0031200 j hm
  · exact block0031296 j hm
  · exact block0031392 j hm
  · exact block0031488 j hm
  · exact block0031584 j hm
  · exact block0031680 j hm
  · exact block0031776 j hm
  · exact block0031872 j hm
  · exact block0031968 j hm
  · exact block0032064 j hm
  · exact block0032160 j hm
  · exact block0032256 j hm
  · exact block0032352 j hm
  · exact block0032448 j hm
  · exact block0032544 j hm
  · exact block0032640 j hm
  · exact block0032736 j hm
  · exact block0032832 j hm
  · exact block0032928 j hm
  · exact block0033024 j hm
  · exact block0033120 j hm
  · exact block0033216 j hm
  · exact block0033312 j hm
  · exact block0033408 j hm
  · exact block0033504 j hm
  · exact block0033600 j hm
  · exact block0033696 j hm
end Erdos203Work.SmallBound
