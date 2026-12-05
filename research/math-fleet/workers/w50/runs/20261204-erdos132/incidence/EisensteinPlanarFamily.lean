import EisensteinRange
import EisensteinPlanarSites

namespace Erdos132.EisensteinPlanarFamily

open Finset Erdos132.PlanarGram Erdos132.EisensteinTernary Erdos132.EisensteinTriangleFamily
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- There are 3·2^m explicit planar sites, partitioned into 2^m equilateral
triangles. They determine at least m globally rare Euclidean distances. -/
theorem many_rare (m : ℕ) : m ≤ (rareDistances (sites m)).card := by
  classical
  let decode := Function.invFun embed
  have left : ∀ z, decode (embed z)=z := Function.leftInverse_invFun embed_injective
  have metric (x : Plane) (hx : x∈sites m) (y : Plane) (hy : y∈sites m) :
      (normSq (decode x) (decode y) : ℝ) = 1*(dist x y)^2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [left,left,one_mul]
    exact embed_norm _ _
  have omits (k : ℕ) (hk : k ∉ ({m}:Finset ℕ)) (x : Plane) (hx : x∈sites m) :
      tritAt k (decode x)≠2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [left]
    apply outside_tip_omits_two
    simpa using hk
  have bound := EisensteinRare.scaled_bound (sites m) decode 1 zero_lt_one metric
    {m} (fun _ _ => 2) (by intros; decide) omits
  apply EisensteinRare.many_rare_at_threshold (n := (sites m).card) (b := 1)
  · simpa using bound
  · rw [sites_card]; simp

end Erdos132.EisensteinPlanarFamily

#print axioms Erdos132.EisensteinPlanarFamily.sites_card
#print axioms Erdos132.EisensteinPlanarFamily.many_rare
