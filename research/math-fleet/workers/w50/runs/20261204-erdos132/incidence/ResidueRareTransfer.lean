import Mathlib

namespace W50.ResidueRareTransfer

variable {E L R : Type*} [DecidableEq E] [DecidableEq L] [DecidableEq R]

def fiberCount {T : Type*} [DecidableEq T] (edges : Finset E)
    (label : E → T) (a : T) : ℕ :=
  (edges.filter fun e => label e = a).card

def rareLabels {T : Type*} [DecidableEq T] (edges : Finset E)
    (label : E → T) (n : ℕ) : Finset T :=
  (edges.image label).filter fun a => fiberCount edges label a ≤ n

/-- Coarsening the label of every edge can only increase its fiber size. -/
theorem fiberCount_le (edges : Finset E) (label : E → L)
    (residue : E → R) (reduce : L → R)
    (h : ∀ e ∈ edges, reduce (label e) = residue e) (a : L) :
    fiberCount edges label a ≤ fiberCount edges residue (reduce a) := by
  unfold fiberCount
  apply Finset.card_le_card
  intro e he
  obtain ⟨hedge, hlabel⟩ := Finset.mem_filter.mp he
  exact Finset.mem_filter.mpr ⟨hedge, by rw [← h e hedge, hlabel]⟩

/-- Each realized rare residue label has a realized rare original label
above it; no unrealized palette element is counted. -/
theorem rareLabels_subset_image (edges : Finset E) (label : E → L)
    (residue : E → R) (reduce : L → R)
    (h : ∀ e ∈ edges, reduce (label e) = residue e) (n : ℕ) :
    rareLabels edges residue n ⊆ (rareLabels edges label n).image reduce := by
  intro r hr
  unfold rareLabels at hr ⊢
  obtain ⟨hrImage, hrCount⟩ := Finset.mem_filter.mp hr
  obtain ⟨e, he, hres⟩ := Finset.mem_image.mp hrImage
  have hred : reduce (label e) = r := (h e he).trans hres
  have hcount := fiberCount_le edges label residue reduce h (label e)
  rw [hred] at hcount
  exact Finset.mem_image.mpr
    ⟨label e, Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨e, he, rfl⟩, hcount.trans hrCount⟩, hred⟩

/-- All distinct rare reduced labels lift, including the four labels
in the F27 seven-palette computation. This is an edge-set lemma;
the physical quotient and canonical unordered-edge encoding are separate. -/
theorem card_rareLabels_le (edges : Finset E) (label : E → L)
    (residue : E → R) (reduce : L → R)
    (h : ∀ e ∈ edges, reduce (label e) = residue e) (n : ℕ) :
    (rareLabels edges residue n).card ≤ (rareLabels edges label n).card := by
  exact (Finset.card_le_card (rareLabels_subset_image edges label residue reduce h n)).trans
    Finset.card_image_le

end W50.ResidueRareTransfer

#print axioms W50.ResidueRareTransfer.fiberCount_le
#print axioms W50.ResidueRareTransfer.rareLabels_subset_image
#print axioms W50.ResidueRareTransfer.card_rareLabels_le
