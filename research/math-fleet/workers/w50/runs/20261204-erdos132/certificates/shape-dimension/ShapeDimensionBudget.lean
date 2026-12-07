import Mathlib

namespace Erdos132.ShapeDimension

/-- The invariant for any selected subconfiguration of normalized sites. -/
structure Budget (sites dimension labels : ℕ) : Prop where
  anchors : 2≤sites
  capacity : dimension+4≤2*sites
  spectrum : (dimension+3)^2≤8*labels+1

theorem at_two : Budget 2 0 1 := ⟨by decide,by decide,by decide⟩

theorem one_parameter {j e D g : ℕ} (old : Budget j e D) (spokes : j≤2*g) :
    Budget (j+1) (e+1) (D+g) := by
  obtain ⟨hj,he,hD⟩ := old
  constructor
  · omega
  · omega
  · nlinarith

theorem two_parameters {j e D : ℕ} (old : Budget j e D) :
    Budget (j+1) (e+2) (D+j) := by
  obtain ⟨hj,he,hD⟩ := old
  constructor
  · omega
  · omega
  · nlinarith

theorem counterexample_dimension {j e D n R : ℕ} (old : Budget j e D)
    (palette : D<R+n/2) (rare : R≤1) : (e+3)^2≤8*(n/2)+1 := by
  have hs := old.spectrum
  omega

theorem generic_equality (k : ℕ) : (2*k+3)^2 = 4*(k+2)*(k+1)+1 := by ring

#print axioms one_parameter
#print axioms two_parameters
#print axioms counterexample_dimension
#print axioms generic_equality

end Erdos132.ShapeDimension
