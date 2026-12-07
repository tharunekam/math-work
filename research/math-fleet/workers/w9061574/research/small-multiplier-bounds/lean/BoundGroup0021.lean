import Bound0064512
import Bound0064608
import Bound0064704
import Bound0064800
import Bound0064896
import Bound0064992
import Bound0065088
import Bound0065184
import Bound0065280
import Bound0065376
import Bound0065472
import Bound0065568
import Bound0065664
import Bound0065760
import Bound0065856
import Bound0065952
import Bound0066048
import Bound0066144
import Bound0066240
import Bound0066336
import Bound0066432
import Bound0066528
import Bound0066624
import Bound0066720
import Bound0066816
import Bound0066912
import Bound0067008
import Bound0067104
import Bound0067200
import Bound0067296
import Bound0067392
import Bound0067488
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0021 (b : Fin 32) (j : Fin 96) (hm : (64512+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(64512+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0064512 j hm
  · exact block0064608 j hm
  · exact block0064704 j hm
  · exact block0064800 j hm
  · exact block0064896 j hm
  · exact block0064992 j hm
  · exact block0065088 j hm
  · exact block0065184 j hm
  · exact block0065280 j hm
  · exact block0065376 j hm
  · exact block0065472 j hm
  · exact block0065568 j hm
  · exact block0065664 j hm
  · exact block0065760 j hm
  · exact block0065856 j hm
  · exact block0065952 j hm
  · exact block0066048 j hm
  · exact block0066144 j hm
  · exact block0066240 j hm
  · exact block0066336 j hm
  · exact block0066432 j hm
  · exact block0066528 j hm
  · exact block0066624 j hm
  · exact block0066720 j hm
  · exact block0066816 j hm
  · exact block0066912 j hm
  · exact block0067008 j hm
  · exact block0067104 j hm
  · exact block0067200 j hm
  · exact block0067296 j hm
  · exact block0067392 j hm
  · exact block0067488 j hm
end Erdos203Work.SmallBound
