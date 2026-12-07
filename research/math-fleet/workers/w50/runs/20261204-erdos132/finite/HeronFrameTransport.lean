import HeronFrameAlgebra
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Nat.Cast.Basic

namespace Erdos132.HeronFrameTransport
open HeronFrameAlgebra

variable {α K L : Type*} [Field K] [Field L]

/-- A polynomial identity expressed only in squared lengths. -/
def Equation (s : α → α → K) (o b c x y : α) : Prop :=
  let d := s o b
  let h := heron d (s o c) (s b c)
  let X := fun v => along d (s o v) (s b v)
  let Y := fun v => transverse d (s o c) (s o v) (s c v) (X c) (X v)
  4*d*h*s x y=h*(X x-X y)^2+(Y x-Y y)^2

/-- The fixed-anchor reconstruction is preserved and reflected by every
field homomorphism, even if it does not preserve ordering. -/
theorem map_iff (f : K →+* L) (s : α → α → K) (o b c x y : α) :
    Equation (fun v w => f (s v w)) o b c x y ↔ Equation s o b c x y := by
  unfold Equation
  constructor
  · intro h
    apply f.injective
    simpa [heron,along,transverse,map_ofNat f 2,map_ofNat f 4] using h
  · intro h
    have eq := congrArg f h
    simpa [heron,along,transverse,map_ofNat f 2,map_ofNat f 4] using eq

/-- Translating the chosen origin to zero realizes the polynomial on every
two-coordinate metric in every field. -/
theorem of_coordinates (v : α → Vector K) (o b c x y : α) (zero : v o=(0,0)) :
    Equation (fun i j => squared (v i) (v j)) o b c x y := by
  have origin (z : α) : squared (v o) (v z)=norm (v z) := by
    rw [zero]
    unfold squared norm
    simp
  unfold Equation
  simp only [origin]
  exact metric_identity (v b) (v c) (v x) (v y)

end Erdos132.HeronFrameTransport

#print axioms Erdos132.HeronFrameTransport.map_iff
#print axioms Erdos132.HeronFrameTransport.of_coordinates
