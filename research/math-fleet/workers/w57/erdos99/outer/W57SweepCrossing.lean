import SkeletonChain.SkeletonRelease

/-! Crossing of polygonal paths with alternating extreme endpoints.
The first proof adapts E99.Release.unit_paths_meet, originally by Naveen Stewart,
using the existing Apache-2.0 release development at commit
d2bab08b0fbd5537310ec2e859107bbc042dd64d of Naveen18888/Erdos-99-Partial.
Its polygonal winding and convex-hull arc theorems are imported intact. -/

open Set E99.Release

namespace W57.SweepCrossing

/-- Two polygonal routes in the same finite hull meet if their extreme endpoints
lie on alternating boundary arcs. There is no restriction on the edge lengths. -/
theorem polylines_meet (Y : Finset ℂ) {a₁ a₂ b₁ b₂ o : ℂ} {P Q : List ℂ}
    (ha₁ : IsHV Y a₁) (ha₂ : IsHV Y a₂) (hb₁ : IsHV Y b₁) (hb₂ : IsHV Y b₂)
    (ho : o ∈ openSegment ℝ a₁ a₂)
    (hpos : 0 < ccr (a₂-o) (b₁-o)) (hneg : ccr (a₂-o) (b₂-o) < 0)
    (hPY : ∀ z ∈ a₁ :: P, z ∈ Y) (hPl : (a₁ :: P).getLast (by simp) = a₂)
    (hQY : ∀ z ∈ b₁ :: Q, z ∈ Y) (hQl : (b₁ :: Q).getLast (by simp) = b₂) :
    (polyline (a₁ :: P) ∩ polyline (b₁ :: Q)).Nonempty := by
  by_contra hn
  have hj : Disjoint (polyline (a₁ :: P)) (polyline (b₁ :: Q)) :=
    Set.disjoint_left.mpr fun z h₁ h₂ => hn ⟨z,h₁,h₂⟩
  obtain ⟨h,L₁,L₂,hAY,hnd,hL₁,hL₂,hchain,hstrict,hside⟩ :=
    exists_arc Y ha₁ ha₂ hb₁ ho hpos
  obtain ⟨u₁,hu₁⟩ := exposed_of_extreme ha₁
  obtain ⟨u₂,hu₂⟩ := exposed_of_extreme ha₂
  obtain ⟨w,hw⟩ := exposed_of_extreme hb₂
  refine paths_cross Y hPY hPl hQY hQl hj hAY hnd hL₁ hL₂ hchain hstrict hu₁ hu₂ hw ho ?_
  intro hm
  rcases hside b₂ hm with h₁ | h₂ | h₃
  · rw [h₁,cr_chord ho] at hneg
    exact lt_irrefl _ hneg
  · rw [h₂,cr_self'] at hneg
    exact lt_irrefl _ hneg
  · exact (not_lt_of_ge h₃.le) hneg

/-- Every boundary point among the sampled vertices is extreme in their hull
when all samples lie in a strictly convex container. -/
theorem isHV_of_not_interior {K : Set ℂ} (hK : StrictConvex ℝ K) {Y : Finset ℂ}
    (hY : (Y : Set ℂ) ⊆ K) {z : ℂ} (hz : z ∈ Y) (hb : z ∉ interior K) : IsHV Y z := by
  have hsub : convexHull ℝ (Y : Set ℂ) ⊆ K := convexHull_min hY hK.convex
  refine mem_extremePoints_iff_left.mpr ⟨subset_convexHull ℝ _ hz,?_⟩
  intro u hu v hv hseg
  by_cases he : u = v
  · subst v
    rw [openSegment_same,Set.mem_singleton_iff] at hseg
    exact hseg.symm
  · exact (hb (hK.openSegment_subset (hsub hu) (hsub hv) he hseg)).elim

/-- The swept-route interface. The list vertices lie in K, all four endpoints
are on its boundary, and the second path changes sides of the first chord. -/
theorem polylines_meet_of_container {K : Set ℂ} (hK : StrictConvex ℝ K)
    {a₁ a₂ b₁ b₂ o : ℂ} {P Q : List ℂ}
    (hPK : ∀ z ∈ a₁ :: P, z ∈ K) (hPl : (a₁ :: P).getLast (by simp) = a₂)
    (hQK : ∀ z ∈ b₁ :: Q, z ∈ K) (hQl : (b₁ :: Q).getLast (by simp) = b₂)
    (ha₁ : a₁ ∉ interior K) (ha₂ : a₂ ∉ interior K)
    (hb₁ : b₁ ∉ interior K) (hb₂ : b₂ ∉ interior K)
    (ho : o ∈ openSegment ℝ a₁ a₂)
    (hpos : 0 < ccr (a₂-o) (b₁-o)) (hneg : ccr (a₂-o) (b₂-o) < 0) :
    (polyline (a₁ :: P) ∩ polyline (b₁ :: Q)).Nonempty := by
  classical
  let Y := (a₁ :: P).toFinset ∪ (b₁ :: Q).toFinset
  have hmem (z : ℂ) : z ∈ Y ↔ z ∈ a₁ :: P ∨ z ∈ b₁ :: Q := by
    simp only [Y,Finset.mem_union,List.mem_toFinset]
  have hPY (z : ℂ) (hz : z ∈ a₁ :: P) : z ∈ Y := (hmem z).mpr (Or.inl hz)
  have hQY (z : ℂ) (hz : z ∈ b₁ :: Q) : z ∈ Y := (hmem z).mpr (Or.inr hz)
  have hsub : (Y : Set ℂ) ⊆ K := fun z hz => ((hmem z).mp hz).elim (hPK z) (hQK z)
  have hAY : a₂ ∈ Y := hPl ▸ hPY _ (List.getLast_mem _)
  have hBY : b₂ ∈ Y := hQl ▸ hQY _ (List.getLast_mem _)
  exact polylines_meet Y (isHV_of_not_interior hK hsub (hPY _ (by simp)) ha₁)
    (isHV_of_not_interior hK hsub hAY ha₂) (isHV_of_not_interior hK hsub (hQY _ (by simp)) hb₁)
    (isHV_of_not_interior hK hsub hBY hb₂) ho hpos hneg hPY hPl hQY hQl

#print axioms polylines_meet
#print axioms polylines_meet_of_container

end W57.SweepCrossing
