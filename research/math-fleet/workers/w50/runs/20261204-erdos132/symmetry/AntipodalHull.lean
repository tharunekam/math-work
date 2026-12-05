import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.Convex.Join
import Mathlib.Data.Real.Basic

namespace Erdos132.AntipodalHull

open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Splitting a segment at a point between its ends covers the original segment. -/
private theorem segment_split {a o b x : E} (mid : Wbtw ℝ a o b)
    (hx : x ∈ segment ℝ a b) : x ∈ segment ℝ a o ∨ x ∈ segment ℝ o b := by
  have inLine : o ∈ Set.range (AffineMap.lineMap a b : ℝ → E) := by
    obtain ⟨t,_,eq⟩ := mid
    exact ⟨t,eq⟩
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with h | h | h
  · subst x
    exact Or.inl (left_mem_segment _ _ _)
  · subst x
    exact Or.inr (right_mem_segment _ _ _)
  · rcases openSegment_subset_union a b inLine h with h | h | h
    · subst x
      exact Or.inl (right_mem_segment _ _ _)
    · exact Or.inl (openSegment_subset_segment _ _ _ h)
    · exact Or.inr (openSegment_subset_segment _ _ _ h)

/-- If the segment joining two new sites crosses the old hull, the enlarged
hull is covered by the two hulls that each use one new site. -/
theorem hull_pair_covered (S : Set E) {a o b x : E} (ho : o ∈ convexHull ℝ S)
    (mid : Wbtw ℝ a o b) (hx : x ∈ convexHull ℝ ({a,b} ∪ S)) :
    x ∈ convexHull ℝ (insert a S) ∨ x ∈ convexHull ℝ (insert b S) := by
  have nonempty : S.Nonempty := convexHull_nonempty_iff.mp ⟨o,ho⟩
  rw [convexHull_union (Set.insert_nonempty _ _) nonempty, convexHull_pair] at hx
  obtain ⟨p,hp,q,hq,hx⟩ := mem_convexJoin.mp hx
  have into (v : E) : convexHull ℝ S ⊆ convexHull ℝ (insert v S) :=
    convexHull_mono (Set.subset_insert _ _)
  have vertex (v : E) : v ∈ convexHull ℝ (insert v S) :=
    subset_convexHull ℝ _ (Set.mem_insert _ _)
  rcases segment_split mid hp with h | h
  · exact Or.inl ((convex_convexHull ℝ _).segment_subset
      ((convex_convexHull ℝ _).segment_subset (vertex a) (into a ho) h) (into a hq) hx)
  · exact Or.inr ((convex_convexHull ℝ _).segment_subset
      ((convex_convexHull ℝ _).segment_subset (into b ho) (vertex b) h) (into b hq) hx)

/-- When the old hull contains a point between b and a, adding b cannot
first bring a into the old hull. -/
theorem endpoint_in_old_hull (S : Set E) {a o b : E} (ho : o ∈ convexHull ℝ S)
    (mid : Wbtw ℝ b o a) (ha : a ∈ convexHull ℝ (insert b S)) : a ∈ convexHull ℝ S := by
  have nonempty : S.Nonempty := convexHull_nonempty_iff.mp ⟨o,ho⟩
  rw [convexHull_insert nonempty] at ha
  obtain ⟨p,hp,q,hq,ha⟩ := mem_convexJoin.mp ha
  obtain rfl : p = b := Set.mem_singleton_iff.mp hp
  exact (convex_convexHull ℝ S).mem_of_wbtw ((mem_segment_iff_wbtw.mp ha).trans_left_right mid) ho hq

end Erdos132.AntipodalHull

#print axioms Erdos132.AntipodalHull.hull_pair_covered
#print axioms Erdos132.AntipodalHull.endpoint_in_old_hull
