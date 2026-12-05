import FiniteTriangle
import FinitePalettes

namespace OMA.EricksonBoundary

/-- Every entry of the finite exception list is handled by the signed
parent's marked construction or one of the explicit two-class palettes. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem residual_coverage : ∀ i : Fin 70,
    (∃ j : Fin 51, let w := markedCases[j.val]!
       (w.c,w.m) = finiteExceptions[i.val]!) ∨
    (∃ j : Fin 19, let w := homogeneousCases[j.val]!
       (w.c,w.m) = finiteExceptions[i.val]!) := by
  decide +kernel

#print axioms residual_coverage
end OMA.EricksonBoundary
