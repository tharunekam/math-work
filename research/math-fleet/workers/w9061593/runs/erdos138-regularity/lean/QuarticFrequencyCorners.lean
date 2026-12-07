import Mathlib

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- A general trilinear frequency in the three shift variables. The
eight coefficients are ordered by the three-bit monomial mask. -/
def trilinearFrequency {R : Type*} [CommRing R] (c : ℕ → R) (u v w : R) : R :=
  c 0 + c 1*u + c 2*v + c 3*u*v + c 4*w + c 5*u*w + c 6*v*w + c 7*u*v*w

/-- The sixteen translates of the physical variable in the four-cube.
Bits 0,1,2,3 respectively choose u,v,w and the Fourier difference y. -/
def quarticCornerShift {R : Type*} [CommRing R] (u v w y : R) : ℕ → R
  | 0 => 0
  | 1 => u
  | 2 => v
  | 3 => u+v
  | 4 => w
  | 5 => u+w
  | 6 => v+w
  | 7 => u+v+w
  | 8 => y
  | 9 => u+y
  | 10 => v+y
  | 11 => u+v+y
  | 12 => w+y
  | 13 => u+w+y
  | 14 => v+w+y
  | 15 => u+v+w+y
  | _ => 0

/-- Integer numerators of sixteen fixed univariate polynomials. A
degree-d term receives 24/d! times its alternating vertex sign. -/
def quarticCornerNumerator {R : Type*} [CommRing R] (c : ℕ → R) (x : R) : ℕ → R
  | 0 => -24*c 0*x + 12*c 1*x^2 + 12*c 2*x^2 - 4*c 3*x^3 + 12*c 4*x^2 - 4*c 5*x^3 - 4*c 6*x^3 + c 7*x^4
  | 1 => -12*c 1*x^2 + 4*c 3*x^3 + 4*c 5*x^3 - c 7*x^4
  | 2 => -12*c 2*x^2 + 4*c 3*x^3 + 4*c 6*x^3 - c 7*x^4
  | 3 => -4*c 3*x^3 + c 7*x^4
  | 4 => -12*c 4*x^2 + 4*c 5*x^3 + 4*c 6*x^3 - c 7*x^4
  | 5 => -4*c 5*x^3 + c 7*x^4
  | 6 => -4*c 6*x^3 + c 7*x^4
  | 7 => -c 7*x^4
  | 8 => 24*c 0*x - 12*c 1*x^2 - 12*c 2*x^2 + 4*c 3*x^3 - 12*c 4*x^2 + 4*c 5*x^3 + 4*c 6*x^3 - c 7*x^4
  | 9 => 12*c 1*x^2 - 4*c 3*x^3 - 4*c 5*x^3 + c 7*x^4
  | 10 => 12*c 2*x^2 - 4*c 3*x^3 - 4*c 6*x^3 + c 7*x^4
  | 11 => 4*c 3*x^3 - c 7*x^4
  | 12 => 12*c 4*x^2 - 4*c 5*x^3 - 4*c 6*x^3 + c 7*x^4
  | 13 => 4*c 5*x^3 - c 7*x^4
  | 14 => 4*c 6*x^3 - c 7*x^4
  | 15 => c 7*x^4
  | _ => 0

/-- The m=3 instance of the polarization needed for Gowers' degree
lowering. It covers every trilinear term simultaneously. This is an
exact integer polynomial identity and hence holds in every commutative ring. -/
set_option maxHeartbeats 4000000 in
theorem quartic_frequency_corner_identity {R : Type*} [CommRing R] (c : ℕ → R) (x u v w y : R) :
    24*(y*trilinearFrequency c u v w) =
      ∑ j∈range 16, quarticCornerNumerator c (x+quarticCornerShift u v w y j) j := by
  norm_num [Finset.sum_range_succ,trilinearFrequency,quarticCornerShift,quarticCornerNumerator] <;> ring

/-- Dividing by 24 gives univariate phases on actual physical vertices.
Their coefficients are common to all four-cubes and all basepoints. -/
theorem quartic_frequency_corner_phases {p : ℕ} [Fact p.Prime]
    (good : (24:ZMod p)≠0) (c : ℕ → ZMod p) (x u v w y : ZMod p) :
    y*trilinearFrequency c u v w =
      ∑ j∈range 16, quarticCornerNumerator c (x+quarticCornerShift u v w y j) j/24 := by
  rw [← Finset.sum_div,eq_div_iff good]
  simpa only [mul_comm (y*trilinearFrequency c u v w) 24] using
    quartic_frequency_corner_identity c x u v w y

end E138Regularity.Higher
