import Bound0039936
import Bound0040032
import Bound0040128
import Bound0040224
import Bound0040320
import Bound0040416
import Bound0040512
import Bound0040608
import Bound0040704
import Bound0040800
import Bound0040896
import Bound0040992
import Bound0041088
import Bound0041184
import Bound0041280
import Bound0041376
import Bound0041472
import Bound0041568
import Bound0041664
import Bound0041760
import Bound0041856
import Bound0041952
import Bound0042048
import Bound0042144
import Bound0042240
import Bound0042336
import Bound0042432
import Bound0042528
import Bound0042624
import Bound0042720
import Bound0042816
import Bound0042912
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0013 (b : Fin 32) (j : Fin 96) (hm : (39936+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(39936+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0039936 j hm
  · exact block0040032 j hm
  · exact block0040128 j hm
  · exact block0040224 j hm
  · exact block0040320 j hm
  · exact block0040416 j hm
  · exact block0040512 j hm
  · exact block0040608 j hm
  · exact block0040704 j hm
  · exact block0040800 j hm
  · exact block0040896 j hm
  · exact block0040992 j hm
  · exact block0041088 j hm
  · exact block0041184 j hm
  · exact block0041280 j hm
  · exact block0041376 j hm
  · exact block0041472 j hm
  · exact block0041568 j hm
  · exact block0041664 j hm
  · exact block0041760 j hm
  · exact block0041856 j hm
  · exact block0041952 j hm
  · exact block0042048 j hm
  · exact block0042144 j hm
  · exact block0042240 j hm
  · exact block0042336 j hm
  · exact block0042432 j hm
  · exact block0042528 j hm
  · exact block0042624 j hm
  · exact block0042720 j hm
  · exact block0042816 j hm
  · exact block0042912 j hm
end Erdos203Work.SmallBound
