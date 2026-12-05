import AntipodalHull
import Mathlib.Data.Finset.Card

namespace Erdos132.AntipodalHull

open Finset
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Every site is a vertex of the convex hull of the finite set. -/
def InConvexPosition (B : Finset E) : Prop :=
  ∀ v ∈ B, v ∉ convexHull ℝ (↑(B.erase v) : Set E)

/-- At least five symmetric sites contain a reflected pair avoiding the
two specified sites and their reflected images. -/
theorem center_away (B : Finset E) (o w v : E)
    (symm : ∀ z ∈ B, AffineEquiv.pointReflection ℝ o z ∈ B) (large : 5 ≤ B.card) :
    o ∈ convexHull ℝ {z | z ∈ B ∧ z ≠ v ∧ z ≠ w ∧ z ≠ AffineEquiv.pointReflection ℝ o w} := by
  classical
  let r := AffineEquiv.pointReflection ℝ o
  have inv : Function.Involutive r := AffineEquiv.pointReflection_involutive ℝ o
  have bound : ({w,r w,v,r v} : Finset E).card ≤ 4 := Finset.card_le_four
  obtain ⟨z,hz,out⟩ := exists_mem_notMem_of_card_lt_card (bound.trans_lt (by omega : 4 < B.card))
  simp only [mem_insert,mem_singleton,not_or] at out
  apply (convex_convexHull ℝ _).mem_of_wbtw (wbtw_pointReflection ℝ o z)
  · exact subset_convexHull ℝ _ ⟨hz,out.2.2.1,out.1,out.2.1⟩
  · apply subset_convexHull ℝ _
    refine ⟨symm z hz,?_,?_,?_⟩
    · exact fun h => out.2.2.2 ((inv z).symm.trans (congrArg r h))
    · exact fun h => out.2.1 ((inv z).symm.trans (congrArg r h))
    · exact fun h => out.1 (r.injective h)

private theorem reflected_erase (B : Finset E) (o w : E)
    (symm : ∀ z ∈ B, AffineEquiv.pointReflection ℝ o z ∈ B)
    (vertices : InConvexPosition (B.erase w)) :
    InConvexPosition (B.erase (AffineEquiv.pointReflection ℝ o w)) := by
  classical
  let r := AffineEquiv.pointReflection ℝ o
  have inv : Function.Involutive r := AffineEquiv.pointReflection_involutive ℝ o
  intro v hv h
  obtain ⟨ne,hvB⟩ := mem_erase.mp hv
  have rv : r v ∈ B.erase w :=
    mem_erase.mpr ⟨fun e => ne ((inv v).symm.trans (congrArg r e)),symm v hvB⟩
  apply vertices (r v) rv
  have himage := Set.mem_image_of_mem r.toAffineMap h
  rw [AffineMap.image_convexHull] at himage
  refine convexHull_mono ?_ himage
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨zv,hz⟩ := mem_erase.mp hz
  obtain ⟨zw,zb⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨fun e => zv (r.injective e),mem_erase.mpr
    ⟨fun e => zw ((inv z).symm.trans (congrArg r e)),symm z zb⟩⟩

/-- Removing a single nonfixed site cannot put a centrally symmetric
finite set with at least five sites in convex position unless it already
was in convex position. The center is arbitrary. -/
theorem recover_erased_vertex (B : Finset E) (o w : E)
    (symm : ∀ z ∈ B, AffineEquiv.pointReflection ℝ o z ∈ B) (large : 5 ≤ B.card)
    (hw : w ∈ B) (distinct : w ≠ AffineEquiv.pointReflection ℝ o w)
    (vertices : InConvexPosition (B.erase w)) : InConvexPosition B := by
  classical
  let r := AffineEquiv.pointReflection ℝ o
  have opposite := reflected_erase B o w symm vertices
  have mid : Wbtw ℝ w o (r w) := wbtw_pointReflection ℝ o w
  intro v hv bad
  let S : Set E := {z | z ∈ B ∧ z ≠ v ∧ z ≠ w ∧ z ≠ r w}
  have center : o ∈ convexHull ℝ S := center_away B o w v symm large
  have addLeft : S ⊆ (↑((B.erase w).erase v) : Set E) := fun z hz =>
    mem_erase.mpr ⟨hz.2.1,mem_erase.mpr ⟨hz.2.2.1,hz.1⟩⟩
  have addRight : S ⊆ (↑((B.erase (r w)).erase v) : Set E) := fun z hz =>
    mem_erase.mpr ⟨hz.2.1,mem_erase.mpr ⟨hz.2.2.2,hz.1⟩⟩
  by_cases vw : v = w
  · have source : (↑(B.erase v) : Set E) ⊆ insert (r w) S := by
      intro z hz
      obtain ⟨zv,zb⟩ := mem_erase.mp hz
      by_cases e : z = r w
      · exact Or.inl e
      · exact Or.inr ⟨zb,zv,vw ▸ zv,e⟩
    have endpoint : v ∈ convexHull ℝ S := endpoint_in_old_hull S center
      (by simpa only [vw] using mid.symm) (convexHull_mono source bad)
    exact opposite v (mem_erase.mpr ⟨by simpa only [vw] using distinct,hv⟩) (convexHull_mono addRight endpoint)
  by_cases vr : v = r w
  · have source : (↑(B.erase v) : Set E) ⊆ insert w S := by
      intro z hz
      obtain ⟨zv,zb⟩ := mem_erase.mp hz
      by_cases e : z = w
      · exact Or.inl e
      · exact Or.inr ⟨zb,zv,e,vr ▸ zv⟩
    have endpoint : v ∈ convexHull ℝ S := endpoint_in_old_hull S center
      (by simpa only [vr] using mid) (convexHull_mono source bad)
    exact vertices v (mem_erase.mpr ⟨vw,hv⟩) (convexHull_mono addLeft endpoint)
  have source : (↑(B.erase v) : Set E) ⊆ ({w,r w} ∪ S) := by
    intro z hz
    obtain ⟨zv,zb⟩ := mem_erase.mp hz
    by_cases e : z = w
    · exact Or.inl (Or.inl e)
    by_cases f : z = r w
    · exact Or.inl (Or.inr f)
    exact Or.inr ⟨zb,zv,e,f⟩
  rcases hull_pair_covered S center mid (convexHull_mono source bad) with left | right
  · apply opposite v (mem_erase.mpr ⟨vr,hv⟩)
    refine convexHull_mono ?_ left
    intro z hz
    rcases hz with h | h
    · subst z
      exact mem_erase.mpr ⟨fun e => vw e.symm,mem_erase.mpr ⟨distinct,hw⟩⟩
    · exact addRight h
  · apply vertices v (mem_erase.mpr ⟨vw,hv⟩)
    refine convexHull_mono ?_ right
    intro z hz
    rcases hz with h | h
    · subst z
      exact mem_erase.mpr ⟨fun e => vr e.symm,mem_erase.mpr ⟨distinct.symm,symm w hw⟩⟩
    · exact addLeft h

end Erdos132.AntipodalHull

#print axioms Erdos132.AntipodalHull.center_away
#print axioms Erdos132.AntipodalHull.recover_erased_vertex
