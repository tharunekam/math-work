import Init

/-! Integer first-order coefficients of the planar trace invariant on the
two normalized exceptional cubics. Each pair contains the constant and
linear coefficients of a polynomial in the spatial increment. -/
namespace PlanarInvariant

private structure Jet where
  val : Int
  lin : Int

private instance : Add Jet := ⟨fun p q => ⟨p.val + q.val, p.lin + q.lin⟩⟩
private instance : Neg Jet := ⟨fun p => ⟨-p.val, -p.lin⟩⟩
private instance : Mul Jet :=
  ⟨fun p q => ⟨p.val * q.val, p.lin * q.val + p.val * q.lin⟩⟩

private def invariant (a b c d : Jet) : Jet :=
  let u := a + c
  let v := b + d
  let three : Jet := ⟨3, 0⟩
  (Neg.neg (a * v * v * v)) + three * b * v * v * u +
    Neg.neg (three * c * v * u * u) + d * u * u * u

/-- Spatial direction two of the displayed null vector at Q has coefficient 1. -/
theorem at_Q :
    (invariant ⟨1,0⟩ ⟨0,0⟩ ⟨0,0⟩ ⟨0,1⟩).lin = 1 := by decide +kernel

/-- Spatial direction two of the displayed null vector at R has coefficient −13. -/
theorem at_R :
    (invariant ⟨0,0⟩ ⟨0,-1⟩ ⟨1,0⟩ ⟨0,8⟩).lin = -13 := by decide +kernel

end PlanarInvariant
