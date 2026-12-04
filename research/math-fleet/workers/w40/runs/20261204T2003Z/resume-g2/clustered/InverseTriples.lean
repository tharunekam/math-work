import DirectInput

namespace W40FastGeometry
open W40Coloring W40Atoms W40Rules W40Dense W40Bridge

def tripleCheck (p : Fin 16) : Bool :=
  ((List.finRange 16).all fun q => (List.finRange 16).all fun r =>
    decide (p < q → q < r → forward (denseIndex (.inl (p,q,r))) = encode (.inl (p,q,r))))

theorem allTriples : ∀ p : Fin 16, tripleCheck p = true := by decide +kernel
end W40FastGeometry
#print axioms W40FastGeometry.allTriples
