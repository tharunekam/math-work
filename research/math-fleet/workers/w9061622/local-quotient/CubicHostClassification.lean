module

public import CubicFrameRows
public import CubicOrder
public import ExtractMatching

public section

namespace Erdos552.HostCubic

/-- If one entire component of the common-neighbor leave of a finite simple
C4-free graph is a cycle of four vertices of host degree three, the graph
has exactly ten or eleven vertices. No conditions on its other vertices or
on its other leave components are required. -/
theorem cubic_leave_cycle_order {n : Nat} (E : Fin n → Fin n → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (square : SquareFree E)
    (core : Fin 4 → Fin n) (inj : Injective core) (closed : wholeLeave E core)
    (degree : ∀ i, degreeThree E (core i)) : n = 10 ∨ n = 11 := by
  obtain ⟨c, hc, hl, hd, hm⟩ := extract_matching symm loopless square core inj closed degree
  obtain ⟨frame⟩ := frame_exists hc hl square hd hm
  exact order_from_frame c frame.boundary hc frame.injective (fun i j => Ne.symm (frame.outside j i))
    (outside_unique frame hl loopless symm square)

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_leave_cycle_order
