import TenDeletionSpectrum
import Mathlib.Data.Set.Card

namespace Erdos132.FourDistancePacking

open Finset Erdos132.PlanarGram

/-- A finite set of at least ten plane points determines at least five distances,
assuming the complete nine-site classification. -/
theorem five_of_ten_le (classify : TenDeletionGeometry.NineClassification)
    (A : Finset Plane) (size : 10 ≤ A.card) :
    5 ≤ (A.offDiag.image (fun e => dist e.1 e.2)).card := by
  classical
  obtain ⟨B, sub, ten⟩ := Finset.exists_subset_card_eq size
  apply (TenDeletionSpectrum.five_distances classify B ten).trans
  apply Finset.card_le_card
  intro r hr
  obtain ⟨⟨x,y⟩, he, rfl⟩ := Finset.mem_image.mp hr
  obtain ⟨hx,hy,ne⟩ := Finset.mem_offDiag.mp he
  exact Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨sub hx, sub hy, ne⟩, rfl⟩

/-- An arbitrary plane point set whose pairwise distances are restricted to
four prescribed values is finite and contains at most nine points. -/
theorem finite_and_card_le_nine (classify : TenDeletionGeometry.NineClassification)
    (X : Set Plane) (D : Finset ℝ) (four : D.card ≤ 4)
    (allowed : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y ∈ D) :
    X.Finite ∧ X.ncard ≤ 9 := by
  classical
  have cap (B : Finset Plane) (sub : (B : Set Plane) ⊆ X) : B.card ≤ 9 := by
    by_contra! big
    have low := five_of_ten_le classify B (by omega)
    have contained : B.offDiag.image (fun e => dist e.1 e.2) ⊆ D := by
      intro r hr
      obtain ⟨⟨x,y⟩, he, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨hx,hy,ne⟩ := Finset.mem_offDiag.mp he
      exact allowed x (sub hx) y (sub hy) ne
    have bound := Finset.card_le_card contained
    omega
  have finite : X.Finite := by
    by_contra infinite
    obtain ⟨B, sub, ten⟩ := Set.Infinite.exists_subset_card_eq infinite 10
    have := cap B sub
    omega
  refine ⟨finite, ?_⟩
  rw [Set.ncard_eq_toFinset_card X finite]
  exact cap finite.toFinset (by simp)

end Erdos132.FourDistancePacking

#print axioms Erdos132.FourDistancePacking.five_of_ten_le
#print axioms Erdos132.FourDistancePacking.finite_and_card_le_nine
