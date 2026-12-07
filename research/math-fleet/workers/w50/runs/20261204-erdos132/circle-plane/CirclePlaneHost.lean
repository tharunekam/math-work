import CircleRegularHost
import CirclePlaneMultiplicity

namespace Erdos132.CircleDifferences
open Finset Metric
open Erdos132.CircleIncidence (Plane)
open Erdos132.RegularRingCoordinates (chart)
open scoped Classical

/-- Finite angle and physical Euclidean adapters use the same additive
circle. At small doubling its entire coset is a regular polygon, described
by all h-th roots in the previously checked RegularRingCoordinates chart. -/
theorem contained_in_regular_polygon (B : Finset Angle) (o a : ℂ) (nonzero : a≠0)
    (anchor : Angle) (base : anchor ∈ B)
    (small : 2*(diffs B).card < 3*B.card) :
    ∃ h : ℕ, ∃ positive : NeZero h,
      ∃ scale : ℂ, ∃ valid : scale≠0,
        h=(diffs B).card ∧
        B.map (place o a nonzero) ⊆ @RegularRingCoordinates.polygon h positive o scale valid ∧
        ((@RegularRingCoordinates.polygon h positive o scale valid) \ B.map (place o a nonzero)).card =
          h-B.card := by
  classical
  let h := (diffs B).card
  have angular (x y : Angle) (hx : x∈B) (hy : y∈B) : x-y ∈ diffs B :=
    mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  have present : (diffs B).Nonempty := ⟨_,angular anchor anchor base base⟩
  letI positive : NeZero h := ⟨(card_pos.mpr present).ne'⟩
  let scale := a*point anchor
  have scaleNe : scale≠0 := mul_ne_zero nonzero (Circle.coe_ne_zero _)
  have cover : B.map (place o a nonzero) ⊆ RegularRingCoordinates.polygon h o scale scaleNe := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    have killed := killed_by_card B small (angular x anchor hx base)
    have power : (point (x-anchor))^h=(1:ℂ) := by
      have inCircle : (x-anchor).toMul^h=1 := congrArg Additive.toMul killed
      exact_mod_cast congrArg ((↑) : Circle → ℂ) inCircle
    let u : rootsOfUnity h ℂ := rootsOfUnity.mkOfPowEq (point (x-anchor)) power
    apply mem_map.mpr
    refine ⟨u,mem_univ _,?_⟩
    change chart (o+scale*point (x-anchor))=chart (o+a*point x)
    apply congrArg chart
    change o+(a*point anchor)*(point x/point anchor) = o+a*point x
    field_simp [show point anchor≠0 from Circle.coe_ne_zero _] <;> ring
  refine ⟨h,positive,scale,scaleNe,rfl,cover,?_⟩
  rw [card_sdiff_of_subset cover,RegularRingCoordinates.polygon_card,card_map]

end Erdos132.CircleDifferences
#print axioms Erdos132.CircleDifferences.contained_in_regular_polygon
