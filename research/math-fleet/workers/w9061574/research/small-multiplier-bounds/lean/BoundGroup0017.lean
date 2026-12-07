import Bound0052224
import Bound0052320
import Bound0052416
import Bound0052512
import Bound0052608
import Bound0052704
import Bound0052800
import Bound0052896
import Bound0052992
import Bound0053088
import Bound0053184
import Bound0053280
import Bound0053376
import Bound0053472
import Bound0053568
import Bound0053664
import Bound0053760
import Bound0053856
import Bound0053952
import Bound0054048
import Bound0054144
import Bound0054240
import Bound0054336
import Bound0054432
import Bound0054528
import Bound0054624
import Bound0054720
import Bound0054816
import Bound0054912
import Bound0055008
import Bound0055104
import Bound0055200
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
theorem group0017 (b : Fin 32) (j : Fin 96) (hm : (52224+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(52224+96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0052224 j hm
  · exact block0052320 j hm
  · exact block0052416 j hm
  · exact block0052512 j hm
  · exact block0052608 j hm
  · exact block0052704 j hm
  · exact block0052800 j hm
  · exact block0052896 j hm
  · exact block0052992 j hm
  · exact block0053088 j hm
  · exact block0053184 j hm
  · exact block0053280 j hm
  · exact block0053376 j hm
  · exact block0053472 j hm
  · exact block0053568 j hm
  · exact block0053664 j hm
  · exact block0053760 j hm
  · exact block0053856 j hm
  · exact block0053952 j hm
  · exact block0054048 j hm
  · exact block0054144 j hm
  · exact block0054240 j hm
  · exact block0054336 j hm
  · exact block0054432 j hm
  · exact block0054528 j hm
  · exact block0054624 j hm
  · exact block0054720 j hm
  · exact block0054816 j hm
  · exact block0054912 j hm
  · exact block0055008 j hm
  · exact block0055104 j hm
  · exact block0055200 j hm
end Erdos203Work.SmallBound
