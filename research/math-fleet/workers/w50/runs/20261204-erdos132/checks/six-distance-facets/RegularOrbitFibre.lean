import RegularEndpointBoundary
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Erdos132.EndpointDeletions

open Finset
open scoped Classical
open Erdos132.RegularDeletion (powerFibre)
open Erdos132.ScarceColourCover (Plane)

/-- The usual regular polygon obtained by successive rotations through
equal angles is exactly the translated power fibre used by the deletion
rigidity theorem. The nonzero complex factor allows arbitrary radius and phase. -/
theorem rotation_orbit_eq_fibre {n : Nat} (hn : n ≠ 0) (center w u : ℂ)
    (nonzero : w ≠ 0) (primitive : IsPrimitiveRoot u n) :
    (↑((range n).image (fun i => center + w*u^i)) : Set ℂ) = powerFibre n center (w^n) := by
  classical
  letI : NeZero n := ⟨hn⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,_hi,rfl⟩ := mem_image.mp hz
    change (center+w*u^i-center)^n=w^n
    have period : (u^i)^n=1 := by
      rw [← pow_mul,Nat.mul_comm,pow_mul,primitive.pow_eq_one,one_pow]
    simp [mul_pow,period]
  · intro hz
    change (z-center)^n=w^n at hz
    have unity : ((z-center)/w)^n=1 := by rw [div_pow,hz,div_self (pow_ne_zero _ nonzero)]
    obtain ⟨i,hi,step⟩ := primitive.eq_pow_of_pow_eq_one unity
    have scaled := (eq_div_iff nonzero).mp step
    refine mem_image.mpr ⟨i,mem_range.mpr hi,?_⟩
    calc center+w*u^i = center+(z-center) := by rw [mul_comm w,scaled]
         _ = z := by abel

/-- Arithmetic standard-angle regular polygons satisfy the shape predicate
used by the canonical rare-distance endpoint reduction. -/
theorem regularImage_of_standard_rotations {n : Nat} (hn : n ≠ 0) (A : Finset Plane)
    (center w : ℂ) (nonzero : w ≠ 0)
    (vertices : A.map complexChart =
      (range n).image (fun i => center+w*(Complex.exp (2*(Real.pi:ℂ)*Complex.I/(n:ℂ)))^i)) :
    regularImage n A := by
  refine ⟨center,w^n,?_⟩
  rw [vertices]
  exact rotation_orbit_eq_fibre hn center w _ nonzero (Complex.isPrimitiveRoot_exp n hn)

end Erdos132.EndpointDeletions

#print axioms Erdos132.EndpointDeletions.rotation_orbit_eq_fibre
#print axioms Erdos132.EndpointDeletions.regularImage_of_standard_rotations
