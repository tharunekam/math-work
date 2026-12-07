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
import BoundGroup0016
import BoundGroup0017
import BoundGroup0018
import BoundGroup0019
import BoundGroup0020
import BoundGroup0021
import BoundGroup0022
import BoundGroup0023
import BoundGroup0024
import BoundGroup0025
import BoundGroup0026
import BoundGroup0027
import BoundGroup0028
import BoundGroup0029
import BoundGroup0030
import BoundGroup0031
import BoundGroup0032
namespace Erdos203Work.SmallBound
set_option maxHeartbeats 0
set_option maxRecDepth 32768
private theorem good (g : Fin 33) (b : Fin 32) (j : Fin 96)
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
  · exact group0016 b j h
  · exact group0017 b j h
  · exact group0018 b j h
  · exact group0019 b j h
  · exact group0020 b j h
  · exact group0021 b j h
  · exact group0022 b j h
  · exact group0023 b j h
  · exact group0024 b j h
  · exact group0025 b j h
  · exact group0026 b j h
  · exact group0027 b j h
  · exact group0028 b j h
  · exact group0029 b j h
  · exact group0030 b j h
  · exact group0031 b j h
  · exact group0032 b j h
theorem multiplier_gt_101376 (m : ℕ) (hm : m.Coprime 6)
    (h : ∀ k l : ℕ, ¬ (2^k*3^l*m+1).Prime) : 101376 < m := by
  by_contra! low
  by_cases edge : m=101376
  · subst m; exact (by decide : ¬ Nat.Coprime 101376 6) hm
  let g : Fin 33 := ⟨m/3072, by omega⟩
  let b : Fin 32 := ⟨(m/96)%32,Nat.mod_lt _ (by decide)⟩
  let j : Fin 96 := ⟨m%96,Nat.mod_lt _ (by decide)⟩
  have eq : 3072*g.val+96*b.val+j.val=m := by dsimp [g,b,j]; omega
  obtain ⟨k,l,prime⟩ := good g b j (eq ▸ hm)
  exact h k l (by simpa only [eq] using prime)
end Erdos203Work.SmallBound
