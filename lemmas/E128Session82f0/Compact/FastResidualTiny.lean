import E128Session82f0.Compact.FastResidual

/- Tiny closed integer oracle for the separate structural-list checker.
No accepted Leaf3 module or real-weight theorem is imported. -/
set_option autoImplicit false

namespace E128Session82f0.Compact.FastResidual

def toySystem : LinearSystem 0 where
  row := fun t => Fin.elim0 t
  beta := fun t => Fin.elim0 t

def toyGraph : Graph where
  adj := fun _ _ => 0
  symm := by intro _ _; rfl
  diag := by intro _; rfl

def toyLeaf : Leaf 0 where
  den := 1
  productCount := 1
  products := fun _ => { left := 0, right := 1, weight := 1 }
  squareCount := 1
  squares := fun _ => { normal := basis 2, weight := 1 }
  halfCount := 0
  halves := fun t => Fin.elim0 t

/-- This checks a small matrix identity, not a valid half-mixture certificate. -/
theorem tiny_residual_oracle : ∀ i j : V,
    entry (compute toySystem toyGraph toyLeaf) i.val j.val =
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then -36800
      else if i = 2 ∧ j = 2 then -76800 else 3200 := by
  decide +kernel

end E128Session82f0.Compact.FastResidual
