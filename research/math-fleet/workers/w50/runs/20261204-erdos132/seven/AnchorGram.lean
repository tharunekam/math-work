module
public import PlanarGram
public import Mathlib.Tactic.Linarith
public section

namespace Erdos132.Seven
open Erdos132.PlanarGram

/-- The numerator of the inverse-Gram norm, minus the determinant times
the proposed squared length; no division or square roots are needed. -/
@[expose] def residual {K : Type*} [CommRing K] (a b c p q l : K) : K :=
  let s := a+b-c
  b*p^2-s*p*q+a*q^2-(4*a*b-s^2)*l

/-- Twice the scalar-product coordinates of a site coded by its three
squared distances d,e,f to the ordered triangle anchors. -/
@[expose] def ipCode {K : Type*} [CommRing K] (a d e : K) : K := d+a-e

theorem extension_residual (o u v z : Plane) :
    residual (sqDist o u) (sqDist o v) (sqDist u v)
      (ipCode (sqDist o u) (sqDist o z) (sqDist u z))
      (ipCode (sqDist o v) (sqDist o z) (sqDist v z)) (sqDist o z) = 0 := by
  have h := gram_eq_zero o u v z
  unfold gramPolynomial at h
  unfold residual ipCode
  linarith only [h]

theorem pair_residual (o u v z w : Plane) :
    residual (sqDist o u) (sqDist o v) (sqDist u v)
      (ipCode (sqDist o u) (sqDist o z) (sqDist u z) -
       ipCode (sqDist o u) (sqDist o w) (sqDist u w))
      (ipCode (sqDist o v) (sqDist o z) (sqDist v z) -
       ipCode (sqDist o v) (sqDist o w) (sqDist v w)) (sqDist z w) = 0 := by
  simp only [residual,ipCode,sqDist_coords]
  ring

theorem scale_residual (k a b c p q l : ℝ) :
    residual (k*a) (k*b) (k*c) (k*p) (k*q) (k*l) = k^3 * residual a b c p q l := by
  unfold residual
  ring

end Erdos132.Seven
#print axioms Erdos132.Seven.extension_residual
#print axioms Erdos132.Seven.pair_residual
