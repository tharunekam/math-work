import BoundGroup0000
import BoundGroup0001
import BoundGroup0002
import BoundGroup0003
import BoundGroup0004
import BoundGroup0005
import BoundGroup0006
import BoundGroup0007
import BoundGroup0008
import BoundGroup0009
import BoundGroup0010
import BoundGroup0011
import BoundGroup0012
import BoundGroup0013
import BoundGroup0014
import BoundGroup0015
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem good (g : Fin 16) (b : Fin 32) (j : Fin 96)
    (h : (3072*g.val+96*b.val+j.val).Coprime 6) :
    ∃ k l : ℕ, (2^k*3^l*(3072*g.val+96*b.val+j.val)+1).Prime := by
  fin_cases g
  · exact group0000 b j h
  · exact group0001 b j h
  · exact group0002 b j h
  · exact group0003 b j h
  · exact group0004 b j h
  · exact group0005 b j h
  · exact group0006 b j h
  · exact group0007 b j h
  · exact group0008 b j h
  · exact group0009 b j h
  · exact group0010 b j h
  · exact group0011 b j h
  · exact group0012 b j h
  · exact group0013 b j h
  · exact group0014 b j h
  · exact group0015 b j h
theorem multiplier_gt_49152 (m : ℕ) (hm : m.Coprime 6)
    (h : ∀ k l : ℕ, ¬ (2^k*3^l*m+1).Prime) : 49152 < m := by
  by_contra! low
  by_cases edge : m=49152
  · subst m; exact (by decide : ¬ Nat.Coprime 49152 6) hm
  let g : Fin 16 := ⟨m/3072, by omega⟩
  let b : Fin 32 := ⟨(m/96)%32,Nat.mod_lt _ (by decide)⟩
  let j : Fin 96 := ⟨m%96,Nat.mod_lt _ (by decide)⟩
  have eq : 3072*g.val+96*b.val+j.val=m := by dsimp [g,b,j]; omega
  obtain ⟨k,l,prime⟩ := good g b j (eq ▸ hm)
  exact h k l (by simpa only [eq] using prime)
end Erdos203Work.SmallBound
