import AngularBound

namespace Erdos132.AngularExceptions

open Erdos132.CollinearRare Erdos132.AngularCount Erdos132.AngularBound Finset
open OMA.S_erdos_132 (rareDistances)
open scoped Classical InnerProductSpace BigOperators

/-- Exceptional lengths may use arbitrarily many displacements. Their
cost is at most their number times the maximum occupancy of a pinned circle. -/
theorem exceptional_bound (A : Finset Plane) (T : Finset ℝ) (m B h : ℕ) (size : m < A.card)
    (capacity : m*B ≤ A.card) (ordinary : ∀ d ∉ T, (axes A d).card ≤ B)
    (circles : ∀ p ∈ A, ∀ d ∈ T, (A.filter (fun x => dist x p=d)).card ≤ h) :
    m ≤ (rareDistances A).card*B + T.card*h := by
  classical
  obtain ⟨p,hp,w,S,n,inside,forward,small⟩ := translation_witness A m size
  let G := S.filter (fun x => dist x p ∉ T)
  let F := S \ G
  have good : G.card ≤ (rareDistances A).card*B := by
    have sub : G ⊆ S := filter_subset _ _
    let D := rareDistances A \ T
    have bound : G.card ≤ D.card*B := by
      apply pin_bound_in A G p w D B hp (sub.trans inside) (fun x hx => forward x (sub hx))
      · intro x hx
        obtain ⟨hs,ht⟩ := mem_filter.mp hx
        apply mem_sdiff.mpr
        refine ⟨?_,ht⟩
        have ne : x ≠ p := by
          intro eq
          simpa [eq] using forward x hs
        have hd : dist x p ∈ A.offDiag.image (fun e => dist e.1 e.2) :=
          mem_image.mpr ⟨(x,p),mem_offDiag.mpr ⟨inside hs,hp,ne⟩,rfl⟩
        apply mem_filter.mpr
        refine ⟨hd,realized_pos hd,(multiplicity_bound A _ m (small x hs)).trans ?_⟩
        exact (Nat.mul_le_mul_right m (ordinary _ ht)).trans (by simpa only [Nat.mul_comm] using capacity)
      · intro d hd
        exact ordinary d (mem_sdiff.mp hd).2
    exact bound.trans (Nat.mul_le_mul_right B (card_le_card sdiff_subset))
  have bad : F.card ≤ T.card*h := by
    have map (x : Plane) (hx : x ∈ F) : dist x p ∈ T := by
      obtain ⟨hs,hg⟩ := mem_sdiff.mp hx
      by_contra no
      exact hg (mem_filter.mpr ⟨hs,no⟩)
    have each (d : ℝ) (hd : d ∈ T) : (F.filter fun x => dist x p=d).card ≤ h := by
      apply le_trans _ (circles p hp d hd)
      apply card_le_card
      intro x hx
      obtain ⟨hf,eq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨inside (mem_sdiff.mp hf).1,eq⟩
    calc
      F.card = ∑ d ∈ T, (F.filter fun x => dist x p=d).card := card_eq_sum_card_fiberwise map
      _ ≤ ∑ _ ∈ T, h := sum_le_sum each
      _ = _ := by simp
  have total : F.card+G.card=S.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  omega

end Erdos132.AngularExceptions

#print axioms Erdos132.AngularExceptions.exceptional_bound
