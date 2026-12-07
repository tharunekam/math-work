import Bound0089088
import Bound0089184
import Bound0089280
import Bound0089376
import Bound0089472
import Bound0089568
import Bound0089664
import Bound0089760
import Bound0089856
import Bound0089952
import Bound0090048
import Bound0090144
import Bound0090240
import Bound0090336
import Bound0090432
import Bound0090528
import Bound0090624
import Bound0090720
import Bound0090816
import Bound0090912
import Bound0091008
import Bound0091104
import Bound0091200
import Bound0091296
import Bound0091392
import Bound0091488
import Bound0091584
import Bound0091680
import Bound0091776
import Bound0091872
import Bound0091968
import Bound0092064
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0029 (b : Fin 32) (j : Fin 96) (hm : (89088+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(89088+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0089088 j hm
  · exact block0089184 j hm
  · exact block0089280 j hm
  · exact block0089376 j hm
  · exact block0089472 j hm
  · exact block0089568 j hm
  · exact block0089664 j hm
  · exact block0089760 j hm
  · exact block0089856 j hm
  · exact block0089952 j hm
  · exact block0090048 j hm
  · exact block0090144 j hm
  · exact block0090240 j hm
  · exact block0090336 j hm
  · exact block0090432 j hm
  · exact block0090528 j hm
  · exact block0090624 j hm
  · exact block0090720 j hm
  · exact block0090816 j hm
  · exact block0090912 j hm
  · exact block0091008 j hm
  · exact block0091104 j hm
  · exact block0091200 j hm
  · exact block0091296 j hm
  · exact block0091392 j hm
  · exact block0091488 j hm
  · exact block0091584 j hm
  · exact block0091680 j hm
  · exact block0091776 j hm
  · exact block0091872 j hm
  · exact block0091968 j hm
  · exact block0092064 j hm
end Erdos203Work.SmallBound
