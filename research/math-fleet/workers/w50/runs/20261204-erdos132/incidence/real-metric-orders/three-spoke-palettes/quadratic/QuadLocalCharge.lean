import QuadLocal
import QuadCharge

namespace Erdos132.QuadraticPalette.Local
open Erdos132.PlanarGram Finset
open OMA.S_erdos_132 (pairMultiplicity)

theorem bound_extreme {d : K} (extreme : d=low ∨ d=high) : PointwiseBound d := by
  intro A pal
  rcases extreme with rfl|rfl
  · apply physical_ordered A pal low _ low_local low_budget
    have rt := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
    rw [ev_low]
    exact ne_of_gt (by nlinarith [sq_nonneg (Real.sqrt 3-2)])
  · exact physical_ordered A pal high (by rw [ev_high]; positivity) high_local high_budget

/-- The star test supplies its own Pt-wise physical proof, including at arbitrary
scale and after partitioning. This compilation does not import QuadFinite. -/
theorem charge {ι : Type*} (A : Finset Plane) (region : Plane→ι)
    (d : K) (extreme : d=low ∨ d=high) (c r : ℝ) (cp : 0<c)
    (square : c^2*(2*r^2)=ev d)
    (same : ∀ x∈A, ∀ y∈A, dist x y=r → region x=region y)
    (pal : ∀ x∈A, ∀ y∈A, x≠y → region x=region y →
      ∃ t∈palette, c^2*scaled x y=ev t) :
    pairMultiplicity A r ≤ A.card :=
  partitioned_with A region d (bound_extreme extreme) c r cp square same pal

#print axioms bound_extreme
#print axioms charge
end Erdos132.QuadraticPalette.Local
