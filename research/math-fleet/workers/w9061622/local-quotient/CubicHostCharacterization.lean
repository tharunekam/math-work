module

public import CubicModelConverse
public import CubicHostIsomorphism

public section

namespace Erdos552.HostCubic

/-- Complete characterization on arbitrary, possibly infinite, vertex types. -/
theorem cubic_leave_cycle_iff_model {V : Type} (E : V → V → Prop)
    (symm : ∀ a b, E a b → E b a) (loopless : ∀ a, ¬ E a a) (sq : SquareFree E) :
    (∃ c : Fin 4 → V, Injective c ∧ wholeLeave E c ∧ ∀ i, degreeThree E (c i)) ↔
      IsModel E 10 ∨ IsModel E 11 := by
  constructor
  · rintro ⟨c,hc,hl,hd⟩
    exact cubic_leave_cycle_is_model E symm loopless sq c hc hl hd
  · exact cubic_cycle_of_model

end Erdos552.HostCubic

#print axioms Erdos552.HostCubic.cubic_leave_cycle_iff_model
