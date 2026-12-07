import DualBox

/-! The audited size-53 numerators, conditional on their realization by a finite problem. -/

namespace Erdos28.DualBox

theorem excludes_size53_of_parts {V E U : Type*} (p : Certificate V E U)
    (scale : p.scale = 10 ^ 26)
    (rhs : p.rhsPart = -166404148376316561963975928283)
    (boxes : p.boxPart = -114104894902444616198194649541)
    (signs : ∀ j ∈ p.uppers, p.upperMult j ≤ 0)
    (x : V → ℤ) (feasible : p.Feasible x)
    (energy : p.objective x = -(53 ^ 2)) : False := by
  refine p.excludes_value (-(53 ^ 2)) signs ?_ x feasible energy
  rw [scale, rhs, boxes]
  norm_num

end Erdos28.DualBox

#print axioms Erdos28.DualBox.excludes_size53_of_parts
