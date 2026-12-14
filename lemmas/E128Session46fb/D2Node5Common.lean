import E128Session46fb.D2Domain
import E128Session46fb.D2Assemble

/- Generated exact D2 semantic candidate; not yet Lean checked.
Session sess-20261214-0605-46fb. Original method W9061604/W160/W17;
Compact semantics session82f0, dimension14 session1a4f.
Every signed seed premise remains explicit. -/
set_option autoImplicit false

namespace E128Session46fb.D2Node5Common

open E128Session1a4f.Compact

universe u
def tab {α : Type u} (xs : List α) : Fin xs.length → α := fun i => xs.get i

def emittedAdj : IMat := tab [tab [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 0], tab [0, 0, 0, 0, 1, 1, 1, 0, 1, 0, 0, 1, 0, 0], tab [0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0], tab [1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0], tab [1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0], tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0], tab [0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], tab [0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0], tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1], tab [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 0, 0, 0], tab [0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 0, 1], tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0], tab [0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1], tab [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0]]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16000 in
theorem adjacency_match : ∀ i j : Fin 14,
    emittedAdj i j = E128Session46fb.D2Domain.graph.adj i j := by
  decide +kernel

def seedSystem : LinearSystem 27 := ((((E128Session46fb.D2Domain.baseSystem.append (tab [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 1, 0, 1]) 20).append (tab [0, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 0, 0]) 20).append (tab [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0]) 20).append (tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 1]) 20)

end E128Session46fb.D2Node5Common
