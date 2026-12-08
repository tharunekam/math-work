import CircleIncidence
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace Erdos132.CirclePins
open Finset EuclideanGeometry
open CircleIncidence (Plane sitesOn)
open scoped Classical

/-- Every noncentral site is incident to every ambient distance whenever a
circle contains at least twice as many sites as the whole set has distances. -/
theorem pins_all {A B : Finset Plane} {o : Plane} {r : ℝ}
    (sub : B ⊆ A) (circle : ∀ p ∈ B, dist p o = r)
    {x : Plane} (xa : x ∈ A) (xo : x ≠ o)
    (many : 2 * ((A.offDiag.image (fun p => dist p.1 p.2)).card - 1) < (B.erase x).card)
    {d : ℝ} (seen : d ∈ A.offDiag.image (fun p => dist p.1 p.2)) : ∃ y ∈ B, x ≠ y ∧ dist x y = d := by
  classical
  by_contra! absent
  have cover : (B.erase x).card ≤ 2 * ((A.offDiag.image (fun p => dist p.1 p.2)).erase d).card := by
    refine card_le_mul_card_image_of_maps_to (f := fun y => dist y x) ?_ 2 ?_
    · intro y hy
      obtain ⟨yx,yb⟩ := mem_erase.mp hy
      refine mem_erase.mpr ⟨?_,mem_image.mpr ⟨(y,x),mem_offDiag.mpr ⟨sub yb,xa,yx⟩,rfl⟩⟩
      intro h
      exact absent y yb yx.symm ((dist_comm x y).trans h)
    · intro s _
      let C : Sphere Plane := ⟨o,r⟩
      let T : Sphere Plane := ⟨x,s⟩
      have distinct : C ≠ T := fun eq => xo (congrArg Sphere.center eq).symm
      refine (card_le_card (t := sitesOn B C ∩ sitesOn B T) ?_).trans
        (CircleIncidence.overlap_le_two B distinct)
      intro y hy
      obtain ⟨ye,distEq⟩ := mem_filter.mp hy
      have yb := (mem_erase.mp ye).2
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨yb,circle y yb⟩,mem_filter.mpr ⟨yb,distEq⟩⟩
  have erased := card_erase_add_one seen
  omega

end Erdos132.CirclePins
end
#print axioms Erdos132.CirclePins.pins_all
