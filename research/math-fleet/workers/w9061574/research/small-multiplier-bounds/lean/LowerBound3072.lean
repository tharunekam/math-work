import Bound0000000
import Bound0000096
import Bound0000192
import Bound0000288
import Bound0000384
import Bound0000480
import Bound0000576
import Bound0000672
import Bound0000768
import Bound0000864
import Bound0000960
import Bound0001056
import Bound0001152
import Bound0001248
import Bound0001344
import Bound0001440
import Bound0001536
import Bound0001632
import Bound0001728
import Bound0001824
import Bound0001920
import Bound0002016
import Bound0002112
import Bound0002208
import Bound0002304
import Bound0002400
import Bound0002496
import Bound0002592
import Bound0002688
import Bound0002784
import Bound0002880
import Bound0002976

namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem verified_blocks (b : Fin 32) (j : Fin 96)
    (hm : (96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(96*b.val+j.val)+1).Prime := by
  fin_cases b
  · exact block0000000 j hm
  · exact block0000096 j hm
  · exact block0000192 j hm
  · exact block0000288 j hm
  · exact block0000384 j hm
  · exact block0000480 j hm
  · exact block0000576 j hm
  · exact block0000672 j hm
  · exact block0000768 j hm
  · exact block0000864 j hm
  · exact block0000960 j hm
  · exact block0001056 j hm
  · exact block0001152 j hm
  · exact block0001248 j hm
  · exact block0001344 j hm
  · exact block0001440 j hm
  · exact block0001536 j hm
  · exact block0001632 j hm
  · exact block0001728 j hm
  · exact block0001824 j hm
  · exact block0001920 j hm
  · exact block0002016 j hm
  · exact block0002112 j hm
  · exact block0002208 j hm
  · exact block0002304 j hm
  · exact block0002400 j hm
  · exact block0002496 j hm
  · exact block0002592 j hm
  · exact block0002688 j hm
  · exact block0002784 j hm
  · exact block0002880 j hm
  · exact block0002976 j hm
theorem multiplier_gt_3072 (m : ℕ) (hm : m.Coprime 6)
    (h : ∀ k l : ℕ, ¬ (2^k*3^l*m+1).Prime) : 3072 < m := by
  by_contra! low
  by_cases edge : m=3072
  · subst m; exact (by decide : ¬ Nat.Coprime 3072 6) hm
  let b : Fin 32 := ⟨m/96, by omega⟩
  let j : Fin 96 := ⟨m%96,Nat.mod_lt _ (by decide)⟩
  have eq : 96*b.val+j.val=m := by dsimp [b,j]; omega
  obtain ⟨k,l,prime⟩ := verified_blocks b j (eq ▸ hm)
  exact h k l (by simpa only [eq] using prime)
end Erdos203Work.SmallBound
