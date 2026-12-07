import Init

namespace Erdos132.HeronFrameAlgebra
open Lean.Grind
universe uR
variable {R : Type uR} [CommRing R]
abbrev Vector (R : Type uR) := R × R
def norm (a : Vector R) : R := a.1^2+a.2^2
def squared (a b : Vector R) : R := (a.1-b.1)^2+(a.2-b.2)^2
def wedge (a b : Vector R) : R := a.1*b.2-a.2*b.1
def dot (a b : Vector R) : R := a.1*b.1+a.2*b.2

/- All inputs below are squared distances to the origin, the first anchor,
and the second anchor. They are transported by any coefficient-field map. -/
def along (d v bv : R) : R := d+v-bv
def heron (d b ab : R) : R := 4*d*b-(along d b ab)^2
def transverse (d c v cv xc xv : R) : R := 2*d*(c+v-cv)-xc*xv

theorem along_dot (b z : Vector R) :
    along (norm b) (norm z) (squared b z)=2*dot b z := by
  unfold along norm squared dot
  grind

theorem heron_wedge (b c : Vector R) :
    heron (norm b) (norm c) (squared b c)=4*(wedge b c)^2 := by
  unfold heron
  rw [along_dot]
  unfold norm wedge dot
  grind

theorem transverse_wedge (b c z : Vector R) :
    transverse (norm b) (norm c) (norm z) (squared c z)
      (along (norm b) (norm c) (squared b c)) (along (norm b) (norm z) (squared b z)) =
    4*wedge b c*wedge b z := by
  rw [along_dot,along_dot]
  unfold transverse norm squared dot wedge
  grind

/-- Metric-only reconstruction relative to two anchors, with no divisions.
The same identity reconstructs a Euclidean or Lorentz chart according to
the sign of H after applying a real embedding. -/
theorem metric_identity (b c z w : Vector R) :
    let d := norm b
    let h := heron d (norm c) (squared b c)
    let xp (v : Vector R) := along d (norm v) (squared b v)
    let yp (v : Vector R) := transverse d (norm c) (norm v) (squared c v) (xp c) (xp v)
    4*d*h*squared z w = h*(xp z-xp w)^2+(yp z-yp w)^2 := by
  dsimp only
  rw [heron_wedge,transverse_wedge,transverse_wedge,along_dot,along_dot]
  unfold norm squared wedge dot
  grind

end Erdos132.HeronFrameAlgebra

#print axioms Erdos132.HeronFrameAlgebra.along_dot
#print axioms Erdos132.HeronFrameAlgebra.heron_wedge
#print axioms Erdos132.HeronFrameAlgebra.transverse_wedge
#print axioms Erdos132.HeronFrameAlgebra.metric_identity
