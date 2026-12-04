module
public import SevenBezout
public section

namespace Erdos132.Seven
open Erdos132.PlanarGram

/-- For an equilateral anchor triangle of unit squared side length, the
extension codes (Y,Y,Y) and (1,Y,Y) have no common admissible parameter.
The right-hand side 2 avoids inverse coefficients in the polynomial ring. -/
theorem two_codes_certificate {R : Type*} [CommRing R] (Y : R) :
    (11-3*Y) * residual 1 1 1 (ipCode 1 Y Y) (ipCode 1 Y Y) Y -
    9 * residual 1 1 1 (ipCode 1 1 Y) (ipCode 1 1 Y) 1 = 2 := by
  unfold residual ipCode
  ring

theorem equilateral_two_codes_impossible (o u v z w : Plane) (y : ℝ)
    (ou : sqDist o u = 1) (ov : sqDist o v = 1) (uv : sqDist u v = 1)
    (oz : sqDist o z = y) (uz : sqDist u z = y) (vz : sqDist v z = y)
    (ow : sqDist o w = 1) (uw : sqDist u w = y) (vw : sqDist v w = y) : False := by
  have first := extension_residual o u v z
  have second := extension_residual o u v w
  rw [ou,ov,uv,oz,uz,vz] at first
  rw [ou,ov,uv,ow,uw,vw] at second
  have cert := two_codes_certificate y
  rw [first,second] at cert
  norm_num at cert

end Erdos132.Seven
#print axioms Erdos132.Seven.equilateral_two_codes_impossible
