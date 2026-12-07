import Bound0000000
import Bound0000096
import Bound0000192
import Bound0000288
import Bound0000384
import Bound0000480
import Bound0000576
import Bound0000672

namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private theorem verified_blocks (b : Fin 8) (j : Fin 96)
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
theorem multiplier_gt_768 (m : ℕ) (hm : m.Coprime 6)
    (h : ∀ k l : ℕ, ¬ (2^k*3^l*m+1).Prime) : 768 < m := by
  by_contra! low
  by_cases edge : m=768
  · subst m; exact (by decide : ¬ Nat.Coprime 768 6) hm
  let b : Fin 8 := ⟨m/96, by omega⟩
  let j : Fin 96 := ⟨m%96,Nat.mod_lt _ (by decide)⟩
  have eq : 96*b.val+j.val=m := by dsimp [b,j]; omega
  obtain ⟨k,l,prime⟩ := verified_blocks b j (eq ▸ hm)
  exact h k l (by simpa only [eq] using prime)
end Erdos203Work.SmallBound
