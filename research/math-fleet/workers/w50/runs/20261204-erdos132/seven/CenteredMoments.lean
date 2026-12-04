module
public import AnchorGram

public section
namespace Erdos132.Seven
open Erdos132.PlanarGram

/-- For an equilateral triangle on the unit circle about o, the sum and
centered second moment of a site's three squared distances depend only
on its squared radius. The vertices may have any position and orientation. -/
theorem centered_triangle_moments (o u v w z : Plane)
    (hou : sqDist o u = 1) (hov : sqDist o v = 1) (how : sqDist o w = 1)
    (huv : sqDist u v = 3) (huw : sqDist u w = 3) (hvw : sqDist v w = 3) :
    let t := sqDist o z
    let d₁ := sqDist u z
    let d₂ := sqDist v z
    let d₃ := sqDist w z
    d₁+d₂+d₃ = 3*(t+1) ∧
      (d₁-t-1)^2 + (d₂-t-1)^2 + (d₃-t-1)^2 = 6*t := by
  dsimp only
  have hn := extension_residual o u v z
  have hw := pair_residual o u v z w
  have hzw : sqDist z w = sqDist w z := by simp only [sqDist,dist_comm z w]
  rw [hou,hov,huv] at hn
  rw [hou,hov,huv,how,huw,hvw,hzw] at hw
  simp only [residual,ipCode] at hn hw
  have third : sqDist w z = 3*(sqDist o z+1) - sqDist u z - sqDist v z := by
    linarith only [hn,hw]
  rw [third]
  constructor
  · ring
  · linarith only [hn]

end Erdos132.Seven
#print axioms Erdos132.Seven.centered_triangle_moments
