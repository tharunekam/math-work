import Mathlib.Tactic

namespace FleetHelpers.SeventeenFourteen

/-- Sum four induced-subset flag inequalities about a marked independent nine-set. -/
theorem nineSet (x0 x1 x2 x3 u v q : ℕ)
    (outside : x0≤7)
    (five : 2*x1+x2+9*u+8*v≤630)
    (thirteen : 2*x0+3*x1+4*x2+5*x3≤870)
    (fourteen : x0+x1+x2+x3≤220) (mixed : v≤45)
    (part : q=x0+x1+x2+x3+u+v) : q≤271 := by omega

/-- One old outsider, fourteen neighbours, and the complete marked old caps. -/
theorem upper (E q α : ℕ) (cover : E≤119+q+α) (cap : q≤275) (size : α≤14)
    (tier275 : q=275 → α≤5) (tier274 : q=274 → α≤6) (tier273 : q=273 → α≤6)
    (nine : 9≤α → q≤271) (ordinaryDegree : q+α.choose 2≤311) : E≤399 := by
  by_cases high : 10≤α
  · interval_cases α <;> norm_num [Nat.choose] at ordinaryDegree <;> omega
  · omega

#print axioms nineSet
#print axioms upper
end FleetHelpers.SeventeenFourteen
