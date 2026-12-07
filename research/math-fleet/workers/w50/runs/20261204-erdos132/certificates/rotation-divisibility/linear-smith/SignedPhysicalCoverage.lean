import SignedPhysicalBanks
import SignedSmithKneser

namespace Erdos132.SignedPhysicalBanks

open Finset Erdos132.PlanarGram
open scoped Classical Pointwise

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The signed difference set of a generating physical model fills its
finite ambient group. The strict frequency hypothesis uses actual pairs
in the original Euclidean set. -/
theorem differences_cover (A : Finset Plane) (f : Plane → G)
    (zero_mem : (0 : G) ∈ A.image f)
    (spans : AddSubgroup.closure (A.image f : Set G) = ⊤)
    (compat : Compatible A f) (abund : Abundant A f) :
    A.image f-A.image f = univ := by
  classical
  apply SignedSmithKneser.difference_eq_univ _ zero_mem spans
  intro H
  let q := QuotientAddGroup.mk' H
  let v (x : Plane) := q (f x)
  have images : (A.image f).image q = A.image v := by
    simp only [image_image, Function.comp_def, v]
  change 2 ≤ ((A.image f).image q).card →
    ((A.image f).image q-(A.image f).image q).card+2 ≤ 2*((A.image f).image q).card
  rw [images]
  intro many
  refine difference_cap A v ?_ ?_ many
  · intro x hx y hy z hz w hw eq
    rcases compat x hx y hy z hz w hw eq with step|step
    · left
      simpa only [v, ← map_sub] using congrArg q step
    · right
      simpa only [v, ← map_sub] using congrArg q step
  · intro x hx y hy ne
    exact abund x hx y hy (fun eq => ne (congrArg q eq))

#print axioms differences_cover
end Erdos132.SignedPhysicalBanks
