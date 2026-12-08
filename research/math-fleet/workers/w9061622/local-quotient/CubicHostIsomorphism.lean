module

public import CubicModelAlignment
public import CubicIsomorphism

public section

namespace Erdos552.HostCubic

/-- A graph with a cubic leave-cycle component is isomorphic to one of the
two explicit 10- and 11-vertex graphs. The isomorphism is a bijection
preserving every adjacency entry of the published eleven-row table. -/
theorem cubic_leave_cycle_is_model {V : Type} (E : V → V → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (sq : SquareFree E)
    (core : Fin 4 → V) (inj : Injective core) (closed : wholeLeave E core)
    (deg : ∀ i, degreeThree E (core i)) : IsModel E 10 ∨ IsModel E 11 := by
  obtain ⟨s⟩ := cubic_model_alignment E symm loopless sq core inj closed deg
  exact labelled_is_model s symm loopless

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_leave_cycle_is_model
