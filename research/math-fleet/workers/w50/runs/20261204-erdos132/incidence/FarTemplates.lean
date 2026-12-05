import TemplateCircleBound
import TwoRingGeometry

namespace Erdos132.FarTemplates

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (crossSpectrum spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

private theorem cross_large {A B : Finset Plane} {H d : ℝ}
    (far : ∀ x ∈ A, ∀ y ∈ B, H < dist x y) (seen : d ∈ crossSpectrum A B) : H < d := by
  obtain ⟨⟨x,y⟩,edge,len⟩ := mem_image.mp seen
  obtain ⟨hx,hy⟩ := mem_product.mp edge
  exact len ▸ far x hx y hy

private theorem to_opposite {A B : Finset Plane} {x : Plane} {H d : ℝ}
    (diam : ∀ y ∈ A, ∀ z ∈ A, dist y z ≤ H) (hx : x∈A) (large : H<d) :
    ((A∪B).filter (fun y => dist y x=d)) ⊆ (B.filter (fun y => dist x y=d)) := by
  intro y hy
  obtain ⟨inside,len⟩ := mem_filter.mp hy
  refine mem_filter.mpr ⟨?_,(dist_comm x y).trans len⟩
  rcases mem_union.mp inside with ya|yb
  · exact False.elim ((not_le_of_gt large) (len ▸ diam y ya x hx))
  · exact yb

/-- A high cross distance is rare whenever each template has at most two
sites on circles of that radius and its internal distances are smaller. -/
theorem cross_rare {A B : Finset Plane} {H : ℝ} (Hpos : 0≤H)
    (first : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ H) (second : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ H)
    (thinA : ∀ o d, H<d → (A.filter (fun x => dist o x=d)).card ≤ 2)
    (thinB : ∀ o d, H<d → (B.filter (fun x => dist o x=d)).card ≤ 2)
    (far : ∀ x ∈ A, ∀ y ∈ B, H<dist x y) :
    crossSpectrum A B ⊆ rareDistances (A∪B) := by
  intro d seen
  have large := cross_large far seen
  apply SeparatedCircles.short_rare
  · intro x hx
    rcases mem_union.mp hx with a|b
    · exact (card_le_card (to_opposite first a large)).trans (thinB x d large)
    · rw [Finset.union_comm A B]
      exact (card_le_card (to_opposite second b large)).trans (thinA x d large)
  · obtain ⟨⟨x,y⟩,edge,len⟩ := mem_image.mp seen
    obtain ⟨hx,hy⟩ := mem_product.mp edge
    have positive : 0 < dist x y := Hpos.trans_lt (far x hx y hy)
    exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr
      ⟨mem_union_left _ hx,mem_union_right _ hy,dist_pos.mp positive⟩,len⟩

private theorem pin_bound (S : Finset Plane) (D : Finset ℝ) (p : Plane)
    (images : ∀ x ∈ S, dist p x ∈ D) (thin : ∀ d ∈ D, (S.filter (fun x => dist p x=d)).card ≤ 2) :
    S.card ≤ 2*D.card := by
  calc
    S.card = ∑ d ∈ D, (S.filter (fun x => dist p x=d)).card := card_eq_sum_card_fiberwise images
    _ ≤ ∑ _d ∈ D, 2 := sum_le_sum thin
    _ = _ := by simp [Nat.mul_comm]

/-- The total number of distinct cross distances is at least half the
cardinality of either of the two nonempty templates. -/
theorem cross_count {A B : Finset Plane} {H : ℝ}
    (nonA : A.Nonempty) (nonB : B.Nonempty)
    (thinA : ∀ o d, H<d → (A.filter (fun x => dist o x=d)).card ≤ 2)
    (thinB : ∀ o d, H<d → (B.filter (fun x => dist o x=d)).card ≤ 2)
    (far : ∀ x ∈ A, ∀ y ∈ B, H<dist x y) :
    max A.card B.card ≤ 2*(crossSpectrum A B).card := by
  obtain ⟨a,ha⟩ := nonA
  obtain ⟨b,hb⟩ := nonB
  apply max_le
  · apply pin_bound A _ b
    · intro x hx
      exact mem_image.mpr ⟨(x,b),mem_product.mpr ⟨hx,hb⟩,dist_comm x b⟩
    · exact fun d hd => thinA b d (cross_large far hd)
  · apply pin_bound B _ a
    · intro y hy
      exact mem_image.mpr ⟨(a,y),mem_product.mpr ⟨ha,hy⟩,rfl⟩
    · exact fun d hd => thinB a d (cross_large far hd)

end Erdos132.FarTemplates
#print axioms Erdos132.FarTemplates.cross_rare
#print axioms Erdos132.FarTemplates.cross_count
